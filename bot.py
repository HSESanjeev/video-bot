#!/usr/bin/env python3
"""
Hindi true-story video bot: every video is made on a story that is trending in India right now (real, documented cases).

Flow:  topic -> research -> script -> Hindi voice (natural, no effects) -> one picture / clip per spoken sentence
       -> plain video (zoom in and zoom out transitions through a 16:9 frame from each picture into the next) + music -> thumbnail -> Telegram / YouTube

Modes:
  python bot.py              full run (one video)
  python bot.py --check      health check of all keys / services (sends result to Telegram)
  python bot.py --voices     send short samples of the available voices to Telegram
  python bot.py --selftest   offline build test (no internet, fake art, fake voice)

The video has only ONE editing technique: the seamless transition between two pictures: zoom in and zoom out, the next picture always fades in small and grows out of the first one (no blur, no cut).
No overlays, labels, source cards, maps, colour grades, film effects, sound effects or burned-in subtitles. Every still picture is in very slow motion all the time (a slow push-in, SLOW_PUSH). Only pictures / stock clips that match the spoken sentence, the voice and quiet music.
The voice is the plain TTS voice: no equaliser, compressor, echo, loudness processing. Only its SPEED is set (variable VOICE_SPEED); in the final mix it gets one constant volume gain to a normal level.
"""
import asyncio
import base64
import difflib
import glob
import io
import json
import math
import os
import random

BOT_VERSION = "round-14 plain video: no editing techniques, natural voice with speed variable"
import re
import shutil
import subprocess
import sys
import time
import traceback
from datetime import datetime, timezone
from functools import lru_cache
from pathlib import Path
from urllib.parse import quote

import requests
from PIL import Image, ImageChops, ImageDraw, ImageEnhance, ImageFilter, ImageFont, ImageOps, features

ROOT = Path(__file__).resolve().parent
WORK = Path(os.environ.get("WORK_DIR", str(ROOT / "work")))
STATE = ROOT / "state"
DONE_FILE = STATE / "done.json"
WPM_FILE = STATE / "wpm.json"

W, H, FPS = 1280, 720, 30

# ------------------------------------------------------------------ voice (natural, no effects; only the speed is set)
VOICE = os.environ.get("TTS_VOICE", "hi-IN-MadhurNeural")
# VOICE_SPEED comes from the GitHub Variable VOICE_SPEED: 1.0 = the voice's own natural speed, 1.1 = 10% faster, 0.9 = 10% slower.
def _parse_speed(v):
    """'1.2', '1,2', '1.2x', '120%' -> 1.2 ; anything unreadable -> 1.0"""
    v = (v or "").strip().lower().replace(",", ".").replace("x", "")
    try:
        if v.endswith("%"):
            return float(v[:-1]) / 100.0
        return float(v) if v else 1.0
    except ValueError:
        return 1.0


VOICE_SPEED = min(1.6, max(0.7, _parse_speed(os.environ.get("VOICE_SPEED"))))
VOICE_STYLE = os.environ.get("VOICE_STYLE", (
    "Speak as ONE single male Hindi storyteller - the same voice, the same average pitch and the same average speed from the very first word to the very last - "
    "telling a gripping true story to a friend late at night: warm, natural, conversational and full of real emotion. "
    "Natural rise and fall of intonation in every sentence, never flat or robotic, "
    "never shouting, never acting out different characters, no sudden change of voice"))
TTS_PROVIDER = os.environ.get("TTS_PROVIDER", "auto").strip().lower()  # auto | gemini | edge
GEMINI_VOICE = os.environ.get("GEMINI_VOICE", "Charon")
GEMINI_TTS_MODELS = [m for m in os.environ.get(
    "GEMINI_TTS_MODELS", "gemini-3.1-flash-tts-preview,gemini-2.5-flash-preview-tts").split(",") if m.strip()]
GEMINI_TTS_GAP = float(os.environ.get("GEMINI_TTS_GAP", "4"))
GEMINI_CHUNK_WORDS = int(os.environ.get("GEMINI_CHUNK_WORDS") or "110")  # the narration is spoken in pieces of whole sentences (a long single request makes glitches)
EDGE_CHUNK_WORDS = int(os.environ.get("EDGE_CHUNK_WORDS") or "60")
VOICE_GAP = float(os.environ.get("VOICE_GAP") or "0.35")  # silence between two spoken pieces (seconds)
# used only to estimate how many words a script needs: spoken Hindi words per minute at VOICE_SPEED = 1.0
BASE_WPM = float(os.environ.get("BASE_WPM") or "165")
WPM = float(os.environ.get("WPM_ESTIMATE") or (BASE_WPM * VOICE_SPEED))
WPM_MIN, WPM_MAX = 90.0, 330.0
MUSIC_VOLUME = float(os.environ.get("MUSIC_VOLUME") or "0.06")

MIN_SEC, MAX_SEC = 180, 300


def _fixed_sec():
    v = (os.environ.get("VIDEO_SECONDS") or os.environ.get("TEST_SECONDS") or "0").strip().lower()
    return int(v) if v.isdigit() else 0  # 0 / off / no / full / empty = normal 3-5 minute video


FIXED_SEC = _fixed_sec()  # >0 = the video is made about this many seconds long, whatever the length of the story
TEST_SEC = FIXED_SEC if 0 < FIXED_SEC < 120 else 0  # only really short videos use the cheap "test" limits
UPLOAD_MODE = os.environ.get("UPLOAD_MODE", "telegram").strip().lower()
ALLOW_POLLI = os.environ.get("ALLOW_POLLINATIONS", "") == "1"  # watermarked + very slow, off by default


def _load_keys():
    """GEMINI_API_KEY plus backups GEMINI_API_KEY_2 / _3 / _4 (or GEMINI_API_KEYS = "k1,k2,k3"). Duplicates and empty ones are ignored."""
    raw = [os.environ.get(n, "") for n in ("GEMINI_API_KEY", "GEMINI_API_KEY_2", "GEMINI_API_KEY_3", "GEMINI_API_KEY_4", "GEMINI_API_KEYS")]
    out = []
    for r_ in raw:
        for k_ in re.split(r"[,\s;]+", r_ or ""):
            if k_.strip() and k_.strip() not in out:
                out.append(k_.strip())
    return out


GEMINI_KEYS = _load_keys()


GEMINI_KEY = GEMINI_KEYS[0] if GEMINI_KEYS else ""


_KEYS = {"cur": 0, "dead": {}}  # which key is in use / until when a limited key rests


def gkey():
    """The Gemini key to use now: the current one, or (if it is resting) the first backup that is ready."""
    if not GEMINI_KEYS:
        return ""
    now = time.time()
    ok = [i for i in range(len(GEMINI_KEYS)) if _KEYS["dead"].get(i, 0) <= now]
    cur = _KEYS["cur"] if _KEYS["cur"] in ok else (ok[0] if ok else min(range(len(GEMINI_KEYS)), key=lambda i: _KEYS["dead"].get(i, 0)))
    _KEYS["cur"] = cur
    return GEMINI_KEYS[cur]


def rotate_key(status, text=""):
    """The current key hit its limit (429) or is refused (403): let it rest and switch to a backup key. True = another key is ready."""
    if len(GEMINI_KEYS) < 2:
        return False
    daily = bool(re.search(r"PerDay|per day|daily", text or "", re.I))
    refused = status == 403 and bool(re.search(r"API key|leaked|PERMISSION|denied", text or "", re.I))
    cool = 86400 if refused else (3 * 3600 if daily else 75)
    old = _KEYS["cur"]
    _KEYS["dead"][old] = time.time() + cool
    now = time.time()
    ok = [i for i in range(len(GEMINI_KEYS)) if i != old and _KEYS["dead"].get(i, 0) <= now]
    if not ok:
        return False
    _KEYS["cur"] = ok[0]
    log(f"Gemini key {old + 1} is {'refused' if refused else 'limited'} (HTTP {status}): switched to backup key {ok[0] + 1} of {len(GEMINI_KEYS)}")
    return True


PEXELS_KEY = os.environ.get("PEXELS_API_KEY", "")


PIXABAY_KEY = os.environ.get("PIXABAY_API_KEY", "")


POLLI_KEY = os.environ.get("POLLINATIONS_KEY", "")


CF_ACCOUNT = os.environ.get("CF_ACCOUNT_ID", "")


CF_TOKEN = os.environ.get("CF_API_TOKEN", "")


CF_ACCOUNTS = [(a_, t_) for a_, t_ in ((CF_ACCOUNT, CF_TOKEN),
                                       (os.environ.get("CF_ACCOUNT_ID_2", ""), os.environ.get("CF_API_TOKEN_2", "")),
                                       (os.environ.get("CF_ACCOUNT_ID_3", ""), os.environ.get("CF_API_TOKEN_3", ""))) if a_ and t_]


TG_TOKEN = os.environ.get("TELEGRAM_BOT_TOKEN", "")


TG_CHAT = os.environ.get("TELEGRAM_CHAT_ID", "")


REAL_LOOK = ("a real unedited photograph taken with a smartphone camera, candid, natural available light, ordinary real-life colours, "
             "real skin texture with pores and small blemishes, real fabric creases, slightly imperfect framing, mild sensor noise, "
             "NOT a studio shot, NOT cinematic colour grading, NOT airbrushed or plastic skin, NOT an illustration, NOT 3D render, NOT AI art")
STYLE_PHOTO = (REAL_LOOK + ", one clear main subject, no text, no letters, no watermark, no logo, no real person's face")


STYLE_CARD = ("vibrant detailed digital illustration, one clear centered subject, clean simple soft-colored background, "
              "bright saturated colors, soft studio lighting, polished game-art quality, "
              "no text, no letters, no watermark, no logo")


STYLE_THUMB = ("ultra dramatic hero shot, one single main subject large and centered (close-up), bright rim light, vivid saturated colors, "
               "shallow depth of field, simple uncluttered background, high contrast, professional youtube thumbnail background, "
               "no text, no letters, no watermark")


STYLES = [  # how the story is told (true-story channel)
    ("shock", "Open inside the most shocking real moment of the story, then go back and tell how it began, step by step, and come back to that moment."),
    ("kahani", "Tell it as one flowing story along a timeline, from beginning to end."),
    ("investigation", "Tell it as an investigation: a question or a mystery first, then the real clues one by one, then what the records finally show."),
    ("sawaal", "Open with a gripping question and answer it step by step with what the sources report."),
    ("twist", "Build towards one surprising documented twist that changes how the viewer sees the whole story, and keep it for the end."),
    ("person", "Follow one real person (hero or villain) through the story, scene by scene, and end with what happened to them."),
]


VOICE_USED = ["edge"]


def log(*a):
    print(time.strftime("%H:%M:%S"), *a, flush=True)


def run(cmd, **kw):
    r = subprocess.run([str(c) for c in cmd], capture_output=True, text=True, **kw)
    if r.returncode != 0:
        raise RuntimeError("command failed: " + " ".join(str(c) for c in cmd[:6]) + "\n" + r.stderr[-1500:])
    return r


def ffprobe_dur(path):
    r = run(["ffprobe", "-v", "error", "-show_entries", "format=duration", "-of", "default=nw=1:nk=1", path])
    return float(r.stdout.strip())


def load_json(path, default):
    try:
        return json.loads(Path(path).read_text(encoding="utf-8"))
    except Exception:
        return default


def save_json(path, data):
    Path(path).parent.mkdir(parents=True, exist_ok=True)
    Path(path).write_text(json.dumps(data, ensure_ascii=False, indent=1), encoding="utf-8")


GBASE = "https://generativelanguage.googleapis.com/v1beta"


_models_cache = []


def gemini_models():
    global _models_cache
    if _models_cache:
        return _models_cache
    if os.environ.get("GEMINI_MODEL"):
        _models_cache = [os.environ["GEMINI_MODEL"]]
        return _models_cache
    r = requests.get(f"{GBASE}/models", headers={"x-goog-api-key": gkey()},
                     params={"pageSize": 200}, timeout=30)
    r.raise_for_status()
    names = [m["name"].split("/")[-1] for m in r.json().get("models", [])
             if "generateContent" in m.get("supportedGenerationMethods", [])]

    def ver(n):
        m = re.search(r"gemini-(\d+(?:\.\d+)?)", n)
        return float(m.group(1)) if m else 0.0

    skip = ("image", "tts", "live", "audio", "embedding", "robotics", "computer", "learnlm", "gemma", "vision")
    flash = [n for n in names if "flash" in n and not any(s in n for s in skip)]
    stable = sorted([n for n in flash if "preview" not in n and "exp" not in n and "lite" not in n],
                    key=ver, reverse=True)
    lite = sorted([n for n in flash if "lite" in n and "preview" not in n], key=ver, reverse=True)
    prev = sorted([n for n in flash if "preview" in n or "exp" in n], key=ver, reverse=True)
    _models_cache = (stable[:2] + prev[:1] + lite[:1]) or flash[:3]
    if not _models_cache:
        raise RuntimeError("No usable Gemini model found for this API key")
    log("Gemini models:", _models_cache)
    return _models_cache


GROUND_SRC = []


GOV = {"t0": time.time(), "opt": 0, "skipped": 0, "slow": 0, "cool": 0.0}


RUN_BUDGET_MIN = float(os.environ.get("RUN_BUDGET_MIN", "200"))  # the workflow is cancelled after 240 min: everything optional stops long before


OPT_MAX = int(os.environ.get("OPTIONAL_LLM_MAX", "150"))


def optional_model():
    """Editing passes use the light model (its own quota bucket) so they never starve the script / director calls."""
    names = gemini_models()
    return os.environ.get("OPTIONAL_MODEL") or next((n for n in names if "flash-lite" in n), names[0])


def elapsed_min():
    return (time.time() - GOV["t0"]) / 60.0


def llm_optional_ok():
    """Optional Gemini calls (picture checks, editing passes) run only while the key is healthy, the budget is not used up and there is plenty of time left."""
    return bool(GEMINI_KEY) and GOV["opt"] < OPT_MAX and time.time() >= GOV["cool"] and elapsed_min() < 175


def gemini(prompt, json_mode=False, temperature=0.8, search=False, image=None, optional=False):
    """Returns (text, grounding_titles). optional=True: one quick try, skipped completely while Gemini is slow / rate limited."""
    if optional:
        if not llm_optional_ok():
            GOV["skipped"] += 1
            raise RuntimeError("optional Gemini call skipped (rate limit / budget / time)")
        GOV["opt"] += 1
    t_call = time.time()
    try:
        return _gemini_raw(prompt, json_mode, temperature, search, image, optional)
    finally:
        dur = time.time() - t_call
        if dur > 30:
            GOV["slow"] += 1
            if GOV["slow"] >= 2 and time.time() >= GOV["cool"]:
                GOV["cool"] = time.time() + 900
                log(f"Gemini is slow / rate limited ({dur:.0f}s for one call): optional passes and picture checks pause for 15 minutes")
        elif dur < 12:
            GOV["slow"] = 0


class GeminiQuotaError(RuntimeError):
    """Gemini cannot be used any more in this run (daily quota used up for every model / key, or the run time budget is over): stop at once instead of waiting for hours."""


_DAYLIM = set()  # (key number, model) pairs whose DAILY quota is used up in this run


RUN_START = time.time()


RUN_BUDGET_SEC = int(os.environ.get("RUN_BUDGET_MIN", "200")) * 60  # Gemini work must end by then: the workflow is cancelled at 350 minutes and the picture / video rendering still needs ~1 hour


def _retry_delay(text):
    m = re.search(r'"retryDelay":\s*"(\d+(?:\.\d+)?)s"', text or "") or re.search(r"retry in (\d+(?:\.\d+)?)s", text or "", re.I)
    return float(m.group(1)) if m else 0.0


def _is_daily(text):
    return bool(re.search(r"PerDay|per day|daily", text or "", re.I))


def _gemini_raw(prompt, json_mode, temperature, search, image, optional):
    if time.time() - RUN_START > RUN_BUDGET_SEC:
        raise GeminiQuotaError(f"the run time budget of {RUN_BUDGET_SEC // 60} minutes is over")
    parts_ = [{"text": prompt}]
    if image:
        parts_.append({"inline_data": {"mime_type": "image/jpeg", "data": image}})
    body = {"contents": [{"parts": parts_}],
            "generationConfig": {"temperature": temperature}}
    if json_mode:
        body["generationConfig"]["responseMimeType"] = "application/json"
    if search:
        body["tools"] = [{"google_search": {}}]
    GOV["calls"] = GOV.get("calls", 0) + 1
    if GOV["calls"] % 25 == 0:
        log(f"Gemini calls so far: {GOV['calls']} (rate-limit hits: {GOV.get('hits', 0)})")
    last = None
    models = [optional_model()] if optional else gemini_models()
    nkeys = max(1, len(GEMINI_KEYS))
    for rnd in range(1 if optional else 2):
        waits = [0.0]
        for model in models:
            for attempt in range(nkeys):
                gkey()
                if (_KEYS["cur"], model) in _DAYLIM:
                    break  # this model's daily quota is gone for this key
                try:
                    r = requests.post(f"{GBASE}/models/{model}:generateContent",
                                      headers={"x-goog-api-key": gkey()}, json=body, timeout=60 if optional else 240)
                    if r.status_code == 429:
                        last = f"{model} HTTP 429"
                        GOV["hits"] = GOV.get("hits", 0) + 1
                        waits.append(_retry_delay(r.text))
                        if _is_daily(r.text):
                            _DAYLIM.add((_KEYS["cur"], model))
                        if rotate_key(429, r.text):
                            continue  # a backup key is ready: same model, next key at once
                        break  # next model at once (no sleeping between models)
                    if r.status_code in (500, 503):
                        last = f"{model} HTTP {r.status_code}"
                        time.sleep(2 if optional else 6)
                        continue
                    if r.status_code in (400, 403, 404):
                        last = f"{model} HTTP {r.status_code}: {r.text[:300]}"
                        if r.status_code == 403 and rotate_key(403, r.text):
                            continue
                        break
                    r.raise_for_status()
                    j = r.json()
                    cand = (j.get("candidates") or [{}])[0]
                    parts = cand.get("content", {}).get("parts", [])
                    text = "".join(p.get("text", "") for p in parts).strip()
                    if not text:
                        last = f"{model} empty response ({cand.get('finishReason')})"
                        continue
                    titles = []
                    for ch in cand.get("groundingMetadata", {}).get("groundingChunks", []):
                        t = (ch.get("web") or {}).get("title")
                        u = (ch.get("web") or {}).get("uri")
                        if u and all(u != x["uri"] for x in GROUND_SRC):
                            GROUND_SRC.append({"title": t or "", "uri": u})
                        if t and t not in titles:
                            titles.append(t)
                    return text, titles
                except requests.RequestException as e:
                    last = f"{model} {type(e).__name__}"
                    time.sleep(2 if optional else 5)
        if optional:
            break
        if all(((ki, m) in _DAYLIM) or (_KEYS["dead"].get(ki, 0) > time.time() + 600) for ki in range(nkeys) for m in models):  # a key that rests for hours = its daily quota is gone
            raise GeminiQuotaError("the DAILY Gemini quota is used up for every model and key (" + str(last) + "): add a backup key from another project or enable billing")
        if rnd == 0 and last and "429" in last:
            wait = min(max(waits) or 20.0, 65.0)
            log(f"Gemini limit hit on every model: waiting {wait:.0f}s once, then one more round")
            time.sleep(wait)
    raise RuntimeError(f"Gemini failed: {last}")


def gemini_json_opt(prompt, temperature=0.2):
    return gemini_json(prompt, temperature, optional=True)


def parse_json(text):
    t = text.strip()
    t = re.sub(r"^```(?:json)?", "", t).strip()
    t = re.sub(r"```$", "", t).strip()
    starts = [i for i in (t.find("{"), t.find("[")) if i >= 0]
    if starts:
        s = min(starts)
        e = max(t.rfind("}"), t.rfind("]"))
        t = t[s:e + 1]
    return json.loads(t)


def gemini_json(prompt, temperature=0.8, optional=False):
    for _ in range(2 if optional else 3):
        text, _t = gemini(prompt, json_mode=True, temperature=temperature, optional=optional)
        try:
            return parse_json(text)
        except Exception as e:
            log("JSON parse failed, retrying:", e)
    raise RuntimeError("Gemini did not return valid JSON")


STORY_CTX = {"on": False, "adj": "", "look": "", "text": ""}


HUMAN_RE = re.compile(r"\b(man|men|woman|women|girl|boy|child|children|baby|infant|mother|father|family|parents|villager\w*|people|farmer|doctor|teacher|priest|house|home|hut|village|street|kitchen|crowd|wedding|funeral|school|neighbou?r\w*|relative\w*|husband|wife|daughter|son|grandmother|grandfather)\b", re.I)


def story_context(topic, story, script):
    """One call: where and among whom does the story happen? Every picture then stays inside that country / culture / era."""
    STORY_CTX.update({"on": False, "adj": "", "look": "", "text": ""})
    if not GEMINI_KEY:
        return STORY_CTX
    try:
        out = gemini_json(f"""Topic / story: {topic}
{_ctx_text(story, script)[:2500]}
Does this story happen among PEOPLE of a specific country / culture (a family, a village, a case, a historical event)? Answer with JSON only:
{{"people": true or false, "country": "India", "adjective": "Indian", "region": "e.g. rural Uttar Pradesh village", "era": "e.g. 1980s", "look": "10-18 English words describing how every picture must look: architecture, clothes, objects, light, e.g. 'rural Indian village, mud-brick houses, hand pump, charpai, women in sarees, warm cinematic light, 1980s'"}}
people=false only when no person is involved in the story (a place, an animal, an object or a natural event).""", 0.1)
        if out.get("people") and str(out.get("adjective") or "").isascii() and out.get("adjective"):
            STORY_CTX.update({"on": True, "adj": str(out["adjective"])[:20], "look": str(out.get("look") or "")[:160],
                              "text": f"{out.get('country', '')} / {out.get('region', '')} / {out.get('era', '')}: {out.get('look', '')}"[:260]})
    except Exception as e:  # noqa
        log("story context failed:", str(e)[:100])
    log("story context:", STORY_CTX["text"] or "none (no people in this story)")
    return STORY_CTX


def apply_context(scenes):
    """Every picture about people / places gets the story's country, culture and era: a girl's mother is an Indian woman, never a buffalo or a Russian."""
    if not STORY_CTX["on"]:
        return 0
    n = 0
    adj, look = STORY_CTX["adj"], STORY_CTX["look"]
    for sc in scenes:
        for sh in sc.get("shots") or []:
            q = str(sh.get("query_en") or "")
            if q and HUMAN_RE.search(q):
                if adj.lower() not in q.lower():
                    sh["query_en"] = f"{adj} {q}"[:60]
                    n += 1
                if sh.get("clip_en") and adj.lower() not in str(sh["clip_en"]).lower() and HUMAN_RE.search(str(sh["clip_en"])):
                    sh["clip_en"] = f"{adj} {sh['clip_en']}"[:60]
                if look and look.split(",")[0].lower() not in str(sh.get("prompt_en") or "").lower():
                    sh["prompt_en"] = (str(sh.get("prompt_en") or ("a realistic photo of " + q)) + ", " + look)[:420]
                sh["entity_en"] = ""  # a Wikipedia lookup would return a different country's photo
    log("story context applied to pictures:", n)
    return n


def sentence_ranges(wds):
    """[(first word, end word)] per spoken sentence (very short ones are joined to a neighbour)."""
    rs, a = [], 0
    for k, w in enumerate(wds):
        if w.rstrip("\"')”’").endswith(("।", "?", "!", ".")) or k == len(wds) - 1:
            rs.append([a, k + 1])
            a = k + 1
    out = []
    for r in rs:
        if out and (out[-1][1] - out[-1][0]) < 4:
            out[-1][1] = r[1]
        else:
            out.append(r)
    if len(out) > 1 and (out[-1][1] - out[-1][0]) < 4:
        out[-2][1] = out[-1][1]
        out.pop()
    return out


def snap_to_sentences(scenes, topic=""):
    """ONE picture or clip per spoken sentence: it starts with the sentence and stays exactly as long as the sentence lasts;
    the next sentence gets the next picture/clip."""
    need = []  # (scene index, new shot) that had no picture of its own
    for i, sc in enumerate(scenes):
        if sc.get("type") != "photo" or not sc.get("shots"):
            continue
        wds = sc["narration_hi"].split()
        rng = sentence_ranges(wds)
        cnts = [max(1, len(str(sh.get("text_hi") or "").split())) for sh in sc["shots"]]
        starts, acc = [], 0
        for c_ in cnts:  # same proportional rule build_shots uses
            starts.append(min(len(wds) - 1, int(round(acc * len(wds) / sum(cnts)))))
            acc += c_
        new = []
        for (a, b) in rng:
            inside = [k for k, st in enumerate(starts) if a <= st < b and (sc["shots"][k].get("prompt_en") or sc["shots"][k].get("clip_en") or sc["shots"][k].get("image"))]
            if inside:
                src, fresh = sc["shots"][next((k for k in inside if sc["shots"][k].get("clip_en")), inside[0])], False
            else:
                cov = max((k for k, st in enumerate(starts) if st <= a), default=0)
                src, fresh = sc["shots"][cov], True
            sh = dict(src)
            sh["text_hi"] = " ".join(wds[a:b])
            if fresh:
                sh["prompt_en"] = ""  # filled below: this sentence needs its own picture
                sh["motion"], sh["clip_en"] = False, ""
                need.append((i, len(new)))
            new.append(sh)
        sc["shots"] = new
    # sentences without their own picture: ask for exactly what that sentence talks about
    rows = [f'S{i}.{k}: {scenes[i]["shots"][k]["text_hi"]}' for i, k in need]
    for a in range(0, len(rows), 12):
        part = rows[a:a + 12]
        prompt = f"""Hindi documentary sentences (topic: {topic}). For each sentence give the ONE picture that shows what that sentence talks about, in English:
"query_en" (1-3 plain words for a real stock photo of the main thing named), "entity_en" (exact Wikipedia title if a specific named place/animal/thing, else ""), "prompt_en" (realistic description of that single subject), "clip_en" (subject + exact action like "lion drinking water" ONLY if the sentence describes a visible action, else "").
Return ONLY JSON: {{"shots":[{{"id":"S0.1","query_en":"","entity_en":"","prompt_en":"","clip_en":""}}]}}
""" + "\n".join(part)
        try:
            out = gemini_json(prompt, 0.2)
        except Exception as e:  # noqa
            log("sentence pictures failed:", str(e)[:100])
            continue
        for c in (out.get("shots") or []):
            m_ = re.match(r"S(\d+)\.(\d+)$", str(c.get("id") or ""))
            if not m_:
                continue
            i, k = int(m_.group(1)), int(m_.group(2))
            if (i, k) not in need:
                continue
            sh = scenes[i]["shots"][k]
            q_, pr_ = clean_short(c.get("query_en"), 50), clean_short(c.get("prompt_en"), 300)
            if q_ or pr_:
                sh["prompt_en"] = pr_ or ("a real smartphone photo of " + q_)
                sh["query_en"], sh["entity_en"] = q_, clean_short(c.get("entity_en"), 70)
                ce = clean_short(c.get("clip_en"), 40)
                if ce and ce.isascii():
                    sh["motion"], sh["clip_en"] = True, ce
    return len(need)


_GEM_LIMITED = [False]


def norm_words(s):
    s = re.sub(r"[^a-z0-9 ]", " ", s.lower())
    stop = {"the", "a", "an", "of", "how", "why", "what", "did", "do", "does", "and", "in", "to", "is",
            "are", "was", "were", "for", "on", "our", "their", "its", "from", "with", "that", "this"}
    return {w for w in s.split() if w not in stop and len(w) > 2}


def is_dup(topic_en, done):
    a = norm_words(topic_en)
    for v in done.get("videos", []):
        old = v.get("topic_en", "")
        if difflib.SequenceMatcher(None, topic_en.lower(), old.lower()).ratio() > 0.72:
            return True
        b = norm_words(old)
        if a and b and len(a & b) / len(a | b) >= 0.6:
            return True
    return False


STORY_STYLE = True  # this is a TRUE-STORY channel (the old nature / science mode no longer exists): every prompt below speaks about real documented stories


CH_DESC = "Hindi true-story documentary (real, documented cases)"


FALLBACK_SCENE = "a dramatic cinematic scene from the story, natural light"


TRUSTED_ONLY = os.environ.get("TRUSTED_ONLY", "1") != "0"  # source cards come only from trusted organisations


TRUSTED_MIN = int(os.environ.get("TRUSTED_MIN", "3"))  # a topic needs at least this many DIFFERENT trusted organisations covering it


TRUSTED_DOMAINS = {
    "wikipedia.org", "britannica.com", "bbc.com", "bbc.co.uk", "reuters.com", "apnews.com", "theguardian.com", "nytimes.com", "washingtonpost.com",
    "wsj.com", "economist.com", "npr.org", "pbs.org", "cnn.com", "aljazeera.com", "time.com", "newyorker.com", "theatlantic.com", "smithsonianmag.com",
    "si.edu", "nationalgeographic.com", "history.com", "nasa.gov", "noaa.gov", "nih.gov", "ncbi.nlm.nih.gov", "who.int", "un.org", "unesco.org", "icrc.org",
    "nature.com", "science.org", "sciencedirect.com", "springer.com", "jstor.org", "cell.com", "thelancet.com", "bmj.com", "pnas.org", "plos.org",
    "thehindu.com", "indianexpress.com", "hindustantimes.com", "timesofindia.indiatimes.com", "ndtv.com", "livemint.com", "pib.gov.in", "loc.gov",
    "archives.gov", "fbi.gov", "cia.gov", "scientificamerican.com", "newscientist.com", "vox.com", "bloomberg.com", "ft.com", "forbes.com",
}


TRUSTED_SUFFIX = (".edu", ".gov", ".gov.in", ".nic.in", ".ac.uk", ".ac.in", ".edu.au", ".gov.uk", ".int")


STORY_CATEGORIES = [  # the kind of stories of the owner's favourite videos
    "a real incident where one alert officer, pilot or ordinary person stopped a disaster or caught dangerous criminals (a terror plot, a hijack attempt, a smuggling ring), documented by news agencies and official statements",
    "a real undercover investigation or exposé by a journalist or an officer that shocked a country, documented by news outlets and court or police records",
    "a real honey-trap, espionage, big scam, corporate fraud or smuggling case that was reported by major news agencies, courts or government agencies",
    "a famous 'unexplained' or paranormal CASE (a haunted object or place, a reincarnation case, a strange disappearance) that was documented by researchers or the press and that science or officials have also explained",
    "a place, mountain, river, forest or monument in India that suddenly became big news (a legal fight, a warning, a mystery), explained in simple steps with the real documents behind it",
    "a shocking real crime or manhunt with court or police records, told without graphic detail",
    "a real disaster, survival or rescue story that the whole world followed, documented by governments and major news agencies",
    "a real strange historical mystery or an incredible true event that few people know, documented by historians, museums or encyclopedias",
]


def is_trusted(url):
    """url or plain host name (grounding results give the site name as a title, e.g. "britannica.com")."""
    u = (url or "").strip().lower()
    host = _dom(u) if "/" in u else (u[4:] if u.startswith("www.") else u)
    if not host or " " in host:
        return False
    return host in TRUSTED_DOMAINS or any(host.endswith("." + d) for d in TRUSTED_DOMAINS) or host.endswith(TRUSTED_SUFFIX)


def trusted_domains_for(topic_en):
    """How many DIFFERENT trusted organisations have a page about this topic (found with a real web search)?"""
    before = len(GROUND_SRC)
    try:
        gemini(f"Find the best web pages (encyclopedias, universities, major news agencies, governments, journals) about this real story: {topic_en}. Summarise the verified facts in 5 lines.",
               search=True, temperature=0.1, optional=True)
    except Exception as e:  # noqa
        log("  trusted-source check failed:", str(e)[:100])
        if "429" in str(e):
            _GEM_LIMITED[0] = True  # stop asking Gemini for the other candidates: the free Wikipedia check is used
        return set()
    found = set()
    for x in GROUND_SRC[before:]:
        ttl = (x.get("title") or "").strip().lower()
        host = ttl if re.fullmatch(r"[a-z0-9][a-z0-9.\-]*\.[a-z]{2,}", ttl) else _dom(x.get("uri", ""))  # grounding links are redirect addresses; the title is the site name
        if is_trusted(host):
            found.add(host[4:] if host.startswith("www.") else host)
    return found


STORY_SEED = [  # well documented real stories (each has an encyclopedia article and many news / university sources): used when Gemini cannot propose topics
    ("Apollo 13", "अपोलो 13 का बचाव"), ("Chernobyl disaster", "चेर्नोबिल हादसा"), ("Tunguska event", "तुंगुस्का का विस्फोट"), ("Mary Celeste", "मैरी सेलेस्ट: खाली जहाज़ का रहस्य"),
    ("Dyatlov Pass incident", "डायटलोव पास हादसा"), ("2010 Copiapó mining accident", "चिली के 33 खनिकों का बचाव"), ("Bhopal disaster", "भोपाल गैस त्रासदी"),
    ("Thai cave rescue 2018", "थाईलैंड की गुफा का बचाव"), ("Endurance expedition Shackleton", "शैकलटन की एंड्योरेंस यात्रा"), ("Operation Mincemeat", "ऑपरेशन मिंसमीट"), ("Annabelle doll Ed and Lorraine Warren", "एनाबेल गुड़िया का केस"), ("Miracle on the Hudson Sully", "हडसन नदी पर विमान की चमत्कारी लैंडिंग"),
    ("Charles Sobhraj", "चार्ल्स शोभराज"), ("Bhangarh Fort", "भानगढ़ किले की चेतावनी"), ("Kuldhara village", "कुलधरा गाँव का रहस्य"), ("Hope Diamond curse", "होप डायमंड का श्राप"), ("2008 Mumbai attacks", "मुंबई हमला 2008"),
    ("D. B. Cooper hijacking", "डी बी कूपर का अपहरण"), ("Roopkund skeleton lake", "रूपकुंड के कंकाल"),
    ("Dancing plague of 1518", "1518 का नाचने वाला प्लेग"), ("Uruguayan Air Force Flight 571", "एंडीज़ का विमान हादसा"), ("Hindenburg disaster", "हिंडनबर्ग हादसा"),
    ("Krakatoa 1883 eruption", "क्राकाटोआ का विस्फोट"), ("Disappearance of Amelia Earhart", "अमेलिया इयरहार्ट का रहस्य"), ("1996 Mount Everest disaster", "एवरेस्ट 1996 की त्रासदी"),
    ("Cottingley Fairies", "कॉटिंगली की परियाँ"), ("Piltdown Man", "पिल्टडाउन मानव का धोखा"), ("Kursk submarine disaster", "कुर्स्क पनडुब्बी हादसा"), ("Lost Colony of Roanoke", "रोअनोक की खोई बस्ती"),
]


def trusted_domains_wiki(topic_en):
    """Free check (no Gemini quota): the Wikipedia article about the story and how many DIFFERENT trusted organisations it cites (BBC, Britannica, universities, governments, journals...)."""
    try:
        api = "https://en.wikipedia.org/w/api.php"
        r = requests.get(api, params={"action": "query", "list": "search", "srsearch": topic_en, "srlimit": 1, "format": "json"}, headers=WIKI_UA, timeout=20).json()
        hits = (r.get("query") or {}).get("search") or []
        if not hits:
            return set()
        title = hits[0]["title"]
        found = {"wikipedia.org"}
        params = {"action": "query", "prop": "extlinks", "titles": title, "ellimit": "max", "format": "json"}
        for _ in range(4):
            j = requests.get(api, params=params, headers=WIKI_UA, timeout=20).json()
            for pg in ((j.get("query") or {}).get("pages") or {}).values():
                for el in pg.get("extlinks") or []:
                    u = el.get("*") or el.get("url") or ""
                    if is_trusted(u):
                        found.add(_dom(u))
            if "continue" not in j:
                break
            params.update(j["continue"])
        return found
    except Exception as e:  # noqa
        log("  wikipedia source check failed:", type(e).__name__, str(e)[:80])
        return set()


TREND_SHARE = float(os.environ.get("TREND_SHARE", "1"))  # share of the videos that are made on a topic trending in India RIGHT NOW (1 = every video)


TREND_STRICT = os.environ.get("TREND_STRICT", "1") != "0"  # 1 = an old / evergreen story is NEVER used instead: when nothing trending can be verified the run stops with a message


TREND_FEEDS = [
    "https://trends.google.com/trending/rss?geo=IN",
    "https://news.google.com/rss?hl=hi&gl=IN&ceid=IN:hi",
    "https://news.google.com/rss/headlines/section/topic/NATION?hl=hi&gl=IN&ceid=IN:hi",
    "https://news.google.com/rss/headlines/section/topic/WORLD?hl=hi&gl=IN&ceid=IN:hi",
]


TREND_FEEDS_MORE = [  # added on the second, wider try
    "https://news.google.com/rss/headlines/section/topic/BUSINESS?hl=hi&gl=IN&ceid=IN:hi",
    "https://news.google.com/rss/headlines/section/topic/TECHNOLOGY?hl=hi&gl=IN&ceid=IN:hi",
    "https://news.google.com/rss/headlines/section/topic/HEALTH?hl=hi&gl=IN&ceid=IN:hi",
    "https://news.google.com/rss/search?q=when:2d&hl=hi&gl=IN&ceid=IN:hi",
]


TREND_KINDS = """a shocking real incident, an officer / pilot / journalist who stopped or exposed something, a crime or terror plot that was busted, a honey-trap / espionage / big scam / fraud,
a strange or paranormal case with an explanation, a place or monument suddenly in the news, a disaster or rescue, a big business or technology collapse, scandal or breakthrough with real people behind it. It needs a clear beginning, middle and end, real names, dates and places, and must be documented by news agencies."""


TREND_AVOID = """DO NOT pick: elections, party politics, statements of politicians, religious disputes or riots, sports scores, cricket, film / TV / OTT releases, celebrity gossip, stock prices, weather, anything about a living private person's private life, anything that glorifies violence."""


def trending_headlines(limit=70, more=False):
    """What India is searching / reading right now (Google Trends daily feed + Google News top stories): plain headlines, no Gemini needed."""
    import xml.etree.ElementTree as ET
    out = []
    for url in TREND_FEEDS + (TREND_FEEDS_MORE if more else []):
        try:
            r = requests.get(url, headers={"User-Agent": "Mozilla/5.0 (compatible; story-video-bot/1.0)"}, timeout=20)
            if not r.ok:
                continue
            root = ET.fromstring(r.content)
            for it in root.iter("item"):
                t = (it.findtext("title") or "").strip()
                if t:
                    out.append(re.sub(r"\s+-\s+[^-]{2,40}$", "", t))  # "headline - Publisher" -> headline
                for ch in it.iter():
                    if ch.tag.endswith("news_item_title") and (ch.text or "").strip():
                        out.append(ch.text.strip())
        except Exception as e:  # noqa
            log("  trend feed failed:", type(e).__name__, str(e)[:60])
    seen, uniq = set(), []
    for t in out:
        k = re.sub(r"\W+", " ", t.lower()).strip()
        if k and k not in seen:
            seen.add(k)
            uniq.append(t)
    return uniq[:limit]


def news_trusted_domains(topic):
    """How many different trusted news organisations / agencies reported this topic (Google News search feed, no Gemini)."""
    import xml.etree.ElementTree as ET
    from urllib.parse import quote
    found = set()
    try:
        r = requests.get(f"https://news.google.com/rss/search?q={quote(topic)}&hl=en-IN&gl=IN&ceid=IN:en", headers={"User-Agent": "Mozilla/5.0 (compatible; story-video-bot/1.0)"}, timeout=20)
        if r.ok:
            for it in ET.fromstring(r.content).iter("item"):
                for ch in it:
                    if ch.tag.endswith("source") and ch.get("url") and is_trusted(ch.get("url")):
                        found.add(_dom(ch.get("url")))
    except Exception as e:  # noqa
        log("  news source check failed:", type(e).__name__, str(e)[:60])
    return found


def _verify_trending(items, done, min_orgs):
    """Keep the candidate that is covered by the most DIFFERENT trusted organisations (news agencies first, Wikipedia as the second check)."""
    best = None
    for it in items if isinstance(items, list) else []:
        t = (it.get("topic_en") or "").strip()
        if not t or is_dup(t, done):
            continue
        orgs = news_trusted_domains(t)
        if len(orgs) < min_orgs:
            orgs = orgs | trusted_domains_wiki(t)
        log(f"  trending candidate: {t[:70]} | trusted organisations found: {len(orgs)} {sorted(orgs)[:4]}")
        if len(orgs) >= min_orgs and (best is None or len(orgs) > best[0]):
            best = (len(orgs), t, it.get("topic_hi") or t)
    return best


def pick_trending_topic(done, relaxed=False):
    """A topic that is trending now AND is a story of the channel's kind. relaxed=True is the second, wider try: more news sections, up to 8 picks, one trusted organisation is enough."""
    heads = trending_headlines(110 if relaxed else 70, more=relaxed)
    if len(heads) < 3:
        log("trending: no headlines (feeds not reachable)")
        return None
    log("TRENDING NOW in India (sample):", " | ".join(h[:55] for h in heads[:6]))
    covered = [v.get("topic_en", "") for v in done.get("videos", [])][-300:]
    prompt = f"""You choose topics for a Hindi true-story YouTube channel (gripping real stories told in simple spoken Hindi, 5-10 minutes).
These are the headlines trending in India right now:
{chr(10).join('- ' + h for h in heads)}

Pick up to {8 if relaxed else 5} that can become a STORY of this kind: {TREND_KINDS}
{TREND_AVOID}
Do not repeat or rephrase these already-covered topics: {json.dumps(covered, ensure_ascii=False)}
Return ONLY JSON: [{{"topic_en": "specific English title with the name / place / year", "topic_hi": "the same in Hindi", "why": "one short line"}}]. Return [] if nothing fits."""
    try:
        items = gemini_json(prompt, temperature=0.4)
    except Exception as e:  # noqa
        log("trending: Gemini could not choose (limit?):", str(e)[:90])
        return None
    best = _verify_trending(items, done, 1 if relaxed else 2)
    if best:
        log(f"trending topic chosen: {best[1]}")
        return "trending", best[1], best[2]
    return None


def pick_trending_by_search(done):
    """Third try (feeds unreachable or nothing fitted): Gemini with Google Search itself finds what India is talking about today."""
    if not GEMINI_KEY or _GEM_LIMITED[0]:
        return None
    covered = [v.get("topic_en", "") for v in done.get("videos", [])][-300:]
    prompt = f"""Use Google Search. Today is {time.strftime('%d %B %Y')}. Which news stories are people in India searching for and talking about RIGHT NOW (the last 48 hours)?
From them pick up to 6 that can become a gripping true story of this kind: {TREND_KINDS}
{TREND_AVOID}
Do not repeat these already-covered topics: {json.dumps(covered, ensure_ascii=False)}
Answer with exactly one line per story and nothing else, in this form:
English title with name / place / year | Hindi title"""
    try:
        txt = gemini(prompt, search=True, temperature=0.3)[0]
    except Exception as e:  # noqa
        log("trending (search): Gemini could not answer:", str(e)[:90])
        return None
    items = []
    for line in (txt or "").splitlines():
        line = re.sub(r"^[\s\-\*\d\.\)]+", "", line).strip()
        if "|" in line:
            en, hi = [x.strip() for x in line.split("|", 1)]
            if 8 <= len(en) <= 160:
                items.append({"topic_en": en, "topic_hi": hi or en})
    best = _verify_trending(items, done, 1)
    if best:
        log(f"trending topic chosen (web search): {best[1]}")
        return "trending", best[1], best[2]
    return None


def pick_story_topic(done):
    if random.random() < TREND_SHARE:
        for relaxed in (False, True):  # normal try, then a wider one
            try:
                tr = pick_trending_topic(done, relaxed)
            except Exception as e:  # noqa
                log("trending failed:", type(e).__name__, str(e)[:90])
                tr = None
            if tr:
                return tr
        try:
            tr = pick_trending_by_search(done)
        except Exception as e:  # noqa
            log("trending (search) failed:", type(e).__name__, str(e)[:90])
            tr = None
        if tr:
            return tr
        if TREND_STRICT:
            log("trending: nothing could be verified right now. TREND_STRICT=1, so no old / evergreen story is used instead.")
            return None
        log("trending: nothing could be verified; an evergreen documented story is used (TREND_STRICT=0)")
    cat = random.choice(STORY_CATEGORIES)
    covered = [v.get("topic_en", "") for v in done.get("videos", [])][-300:]
    prompt = f"""You plan videos for a Hindi true-story YouTube channel for general viewers in India. The videos open inside the most shocking moment and are told in very simple spoken Hindi.
Category: {cat}
Suggest 10 REAL, specific stories that actually happened. Prefer stories that people search for and talk about, with a hero or a villain, a surprising twist and a lesson. About 6 of 10 should be from India or about Indians. Each must have a well-known name, place and year, be gripping in 5-10 minutes, and be
documented by SEVERAL trusted organisations (universities, encyclopedias such as Britannica / Wikipedia, major news agencies such as BBC / Reuters / AP,
governments, scientific journals, museums) so that real source pages exist. No rumours, no legends without records, no invented cases.
Do NOT repeat or rephrase any of these already-covered topics: {json.dumps(covered, ensure_ascii=False)}
Return JSON: [{{"topic_en": "...", "topic_hi": "...", "organisations": ["names of 3+ trusted organisations that documented it"]}}]"""
    try:
        items = gemini_json(prompt, temperature=1.0)
    except Exception as e:  # noqa
        log("Story topic generation failed (Gemini limit?), a documented story from the built-in list is used:", str(e)[:100])
        items = [{"topic_en": a, "topic_hi": b} for a, b in random.sample(STORY_SEED, len(STORY_SEED))]
    best = None
    tried = 0
    for it in items if isinstance(items, list) else []:
        t = (it.get("topic_en") or "").strip()
        if not t or is_dup(t, done):
            continue
        tried += 1
        if tried > 6:
            break
        found = trusted_domains_wiki(t)
        if len(found) < TRUSTED_MIN and not _GEM_LIMITED[0]:
            found |= trusted_domains_for(t)
        log(f"  story candidate: {t[:70]} | trusted organisations found: {len(found)} {sorted(found)[:5]}")
        if best is None or len(found) > best[0]:
            best = (len(found), t, it.get("topic_hi") or t)
        if len(found) >= TRUSTED_MIN:
            return "story", t, (it.get("topic_hi") or t)
    if best:
        log(f"  no story reached {TRUSTED_MIN} trusted organisations; the best one ({best[0]}) is still used (this is a story channel)")
        return "story", best[1], best[2]
    for a, b in random.sample(STORY_SEED, len(STORY_SEED)):
        if not is_dup(a, done):
            return "story", a, b
    return None


def pick_topic_any(done):
    """The topic of a run = a story that is trending in India right now (Google Trends + Google News, checked against trusted sources)."""
    if not GEMINI_KEY:
        raise RuntimeError("GEMINI_API_KEY is missing: the bot needs it to choose a trending story")
    r = pick_story_topic(done)
    if r:
        return r
    raise RuntimeError("Abhi koi trending topic nahi mila jisse bharosemand sources (news agencies / Wikipedia) jude hon, ya Gemini ki limit lag gayi. Bot agle schedule par dobara koshish karega.")


SRC_PARAS = {}   # "1.2" -> {"title","url","text"}


SRC_LIST = []    # [{"title","url"}]


def trim_words(t, n=36):
    w = t.split()
    if len(w) <= n:
        return t
    cut = " ".join(w[:n])
    k = max(cut.rfind(". "), cut.rfind("? "), cut.rfind("! "))
    return cut[:k + 1] if k > len(cut) * 0.5 else cut.rstrip(",;:") + "."


def wiki_sources(topic, extra_text="", want=6):
    """Wikipedia articles that document the topic (plain-text paragraphs, always reachable): a guaranteed supply of REAL source text."""
    import html as _html
    titles = []
    if GEMINI_KEY:
        try:
            out = gemini_json_opt(f"Topic / story: {topic}\n{extra_text[:1500]}\nList up to 5 EXACT English Wikipedia article titles that document the real facts, people, places or studies behind this (no guesses: only articles that surely exist). "
                              'Return ONLY JSON: {"titles": ["..."]}', 0.1)
            titles = [str(t).strip() for t in (out.get("titles") or []) if str(t).strip().isascii()][:5]
        except Exception as e:  # noqa
            log("  wiki title suggestion failed:", str(e)[:80])
    if topic and topic.isascii():
        titles.append(topic[:80])
    got = 0
    seen = {x["url"] for x in SRC_LIST}
    for t in titles:
        if got >= want:
            break
        try:
            r = requests.get("https://en.wikipedia.org/w/api.php", headers=WIKI_UA, timeout=25, params={
                "action": "query", "format": "json", "redirects": 1, "generator": "search", "gsrsearch": t, "gsrlimit": 1,
                "prop": "extracts|info", "explaintext": 1, "exsectionformat": "plain", "inprop": "url"})
            pg = list(((r.json().get("query") or {}).get("pages") or {}).values())
            if not pg:
                continue
            pg = pg[0]
            url = pg.get("fullurl") or ""
            if not url or url in seen:
                continue
            paras = []
            for para in (pg.get("extract") or "").split("\n"):
                para = re.sub(r"\s+", " ", para).strip()
                nw = len(para.split())
                if 25 <= nw <= 160 and sum(c.isascii() and c.isalpha() for c in para) > 0.75 * len(para):
                    paras.append(trim_words(para))
                if len(paras) >= 6:
                    break
            if not paras:
                continue
            title = "Wikipedia - " + str(pg.get("title", t))[:70]
            k = len(SRC_LIST) + 1
            SRC_LIST.append({"title": title, "url": url})
            seen.add(url)
            for j, para in enumerate(paras, 1):
                SRC_PARAS[f"{k}.{j}"] = {"title": title, "url": url, "text": para}
            got += 1
        except Exception as e:  # noqa
            log("  wikipedia source failed:", type(e).__name__)
    return got


def _page_paragraphs(h, max_n=10):
    import html as _html
    paras = []
    for m in re.findall(r"<p[^>]*>(.*?)</p>", h, re.S | re.I):
        t = _html.unescape(_strip_html(m))
        nw = len(t.split())
        if 25 <= nw <= 150 and sum(c.isascii() and c.isalpha() for c in t) > 0.7 * len(t) and "cookie" not in t.lower() and "subscribe" not in t.lower() and "javascript" not in t.lower():
            paras.append(trim_words(t, 60))
        if len(paras) >= max_n:
            break
    return paras


def free_trusted_sources(topic_en, max_pages=8):
    """Source pages WITHOUT Gemini (works when its quota is used up): the Wikipedia article of the story (all its paragraphs) and the trusted pages that article cites
    (BBC, Britannica, universities, governments, journals...). Real text only, copied from the page."""
    added = 0
    try:
        api = "https://en.wikipedia.org/w/api.php"
        r = requests.get(api, params={"action": "query", "list": "search", "srsearch": topic_en, "srlimit": 1, "format": "json"}, headers=WIKI_UA, timeout=20).json()
        hits = (r.get("query") or {}).get("search") or []
        if not hits:
            return 0
        title = hits[0]["title"]
        j = requests.get(api, params={"action": "query", "prop": "extracts", "explaintext": 1, "exsectionformat": "plain", "titles": title, "redirects": 1, "format": "json"}, headers=WIKI_UA, timeout=25).json()
        text = ""
        for pg in ((j.get("query") or {}).get("pages") or {}).values():
            text = pg.get("extract") or ""
        paras = [trim_words(p.strip(), 60) for p in re.split(r"\n+", text) if 25 <= len(p.split()) <= 150][:14]
        if paras:
            k = len(SRC_LIST) + 1
            url = "https://en.wikipedia.org/wiki/" + title.replace(" ", "_")
            SRC_LIST.append({"title": title + " - Wikipedia", "url": url})
            for n_, t in enumerate(paras, 1):
                SRC_PARAS[f"{k}.{n_}"] = {"title": title + " - Wikipedia", "url": url, "text": t}
            added += 1
        params = {"action": "query", "prop": "extlinks", "titles": title, "ellimit": "max", "format": "json"}
        links = []
        for _ in range(3):
            jj = requests.get(api, params=params, headers=WIKI_UA, timeout=20).json()
            for pg in ((jj.get("query") or {}).get("pages") or {}).values():
                for el in pg.get("extlinks") or []:
                    u = el.get("*") or el.get("url") or ""
                    if u.startswith("http") and is_trusted(u) and "wikipedia.org" not in u and u not in links:
                        links.append(u)
            if "continue" not in jj:
                break
            params.update(jj["continue"])
        seen_hosts = set()
        for u in links:
            if added >= max_pages:
                break
            host = _dom(u)
            if host in seen_hosts:
                continue
            seen_hosts.add(host)
            try:
                rr = requests.get(u, headers={"User-Agent": "Mozilla/5.0 (compatible; story-video-bot/1.0)"}, timeout=20, allow_redirects=True)
                if not rr.ok or "html" not in rr.headers.get("content-type", "html"):
                    continue
                h = rr.text[:1_500_000]
                ps = _page_paragraphs(h)
                if not ps:
                    continue
                tt = re.search(r"<title[^>]*>(.*?)</title>", h, re.S | re.I)
                import html as _html
                ttl = _html.unescape(_strip_html(tt.group(1))).replace("|", "-")[:90] if tt else host
                k = len(SRC_LIST) + 1
                SRC_LIST.append({"title": ttl, "url": rr.url})
                for n_, t in enumerate(ps, 1):
                    SRC_PARAS[f"{k}.{n_}"] = {"title": ttl, "url": rr.url, "text": t}
                added += 1
            except Exception as e:  # noqa
                log("  trusted page failed:", type(e).__name__)
    except Exception as e:  # noqa
        log("  free trusted sources failed:", type(e).__name__, str(e)[:80])
    return added


def collect_sources(max_src=14, topic="", story=""):
    """Open the pages the web-search research was grounded on and keep their REAL paragraphs for on-screen source captions."""
    import html as _html
    SRC_PARAS.clear()
    SRC_LIST.clear()
    for g in GROUND_SRC[:20]:
        if len(SRC_LIST) >= max_src:
            break
        try:
            r = requests.get(g["uri"], headers={"User-Agent": "Mozilla/5.0 (compatible; story-video-bot/1.0)"}, timeout=25, allow_redirects=True)
            if not r.ok or "html" not in r.headers.get("content-type", "html"):
                continue
            h = r.text[:1_500_000]
            tt = re.search(r"<title[^>]*>(.*?)</title>", h, re.S | re.I)
            title = _html.unescape(_strip_html(tt.group(1))).replace("|", "-")[:90] if tt else (g["title"] or r.url)
            paras = []
            for m in re.findall(r"<p[^>]*>(.*?)</p>", h, re.S | re.I):
                t = _html.unescape(_strip_html(m))
                nw = len(t.split())
                if 25 <= nw <= 150 and sum(c.isascii() and c.isalpha() for c in t) > 0.7 * len(t) and "cookie" not in t.lower() and "subscribe" not in t.lower() and "javascript" not in t.lower():
                    paras.append(trim_words(t, 60))
                if len(paras) >= 10:
                    break
            if not paras:
                continue
            k = len(SRC_LIST) + 1
            SRC_LIST.append({"title": title, "url": r.url})
            for j, t in enumerate(paras, 1):
                SRC_PARAS[f"{k}.{j}"] = {"title": title, "url": r.url, "text": t}
        except Exception as e:  # noqa
            log("  source page failed:", type(e).__name__)
    if len(SRC_LIST) < 4 and (topic or story):
        try:
            n_ = wiki_sources(topic, story)
            log(f"  Wikipedia fallback added {n_} source articles")
        except Exception as e:  # noqa
            log("  wiki fallback failed:", type(e).__name__, str(e)[:80])
    if len(SRC_PARAS) < 24 and (topic or story) and TRUSTED_ONLY:  # too few real paragraphs (Gemini limit?): the free Wikipedia + cited trusted pages
        try:
            n2 = free_trusted_sources(topic or story[:80])
            log(f"  free trusted sources added {n2} pages (Wikipedia and the trusted pages it cites)")
        except Exception as e:  # noqa
            log("  free trusted sources failed:", type(e).__name__, str(e)[:80])
    log(f"real sources collected: {len(SRC_LIST)} pages, {len(SRC_PARAS)} paragraphs")


def research_story(story, topic):
    """Sources for the owner's own story: search the web for pages that confirm its facts (the story itself is never changed)."""
    body = " ".join(story.split())
    parts = [body[i:i + 1500] for i in range(0, min(len(body), 9000), 1500)] or [topic]
    for k, part in enumerate(parts):
        prompt = (f"Story topic: {topic}\nStory excerpt (Hindi or English):\n{part}\n\nUsing web search, find reliable English-language sources "
                  "(Wikipedia, NASA, Britannica, WWF, government or university pages, major news) that confirm the specific facts, names, numbers and places in this excerpt. "
                  "Find the REAL article / report / page about exactly this story or event (the same people, place and case) and list the facts it states as short English bullets.")
        try:
            gemini(prompt, search=True, temperature=0.2)
        except Exception as e:  # noqa
            log("story source search failed:", str(e)[:100])


def research(topic):
    """ARTICLE FIRST: three differently-angled web searches so that several REAL articles (NASA, Britannica, Smithsonian, universities, news) are found.
    The pages themselves are opened afterwards (collect_sources) and the story is written FROM their passages."""
    angles = [
        "the verified facts of this real story: who, where, exactly when, and what happened step by step according to official records, investigators or researchers",
        "the best reports from trusted organisations (universities, Britannica, Wikipedia, BBC, Reuters, AP, national newspapers, government and museum pages) - what each one reports",
        "exact names, dates, places, numbers, quoted findings, what investigators concluded and which parts are still debated or unexplained",
    ]
    texts, titles_all = [], []
    for ang in angles:
        prompt = (f"Topic: {topic}\nUsing web search, find REAL articles about this topic and collect {ang}. "
                  "Write 10-15 short bullet facts in English, each tied to what the article actually says. Mark anything still debated as 'debated'.")
        try:
            text, titles = gemini(prompt, search=True, temperature=0.3)
            texts.append(text)
            titles_all += [t for t in titles if t not in titles_all]
        except Exception as e:
            log("Research (search grounding) failed for one angle, continuing:", e)
    return "\n".join(texts), titles_all[:8]


def passages_block(limit=70):
    """The real article passages the story must be built from (numbered, so a scene can name the passage it is based on)."""
    if not SRC_PARAS:
        return ""
    out = ["REAL ARTICLE PASSAGES (the story MUST be built from these; [id] is used in the scene field \"src\"):"]
    for k, v in list(SRC_PARAS.items())[:limit]:
        out.append(f'[{k}] ({v["title"][:55]}) {v["text"]}')
    return "\n".join(out)


STORY_VOICE = """
=== THE STORYTELLING VOICE OF THIS CHANNEL (learned from the owner's favourite video: study the STYLE, then write in your own words) ===
It sounds like a smart friend telling a shocking TRUE story in a Hindi-English mix, face to face: fast, direct, a little informal, full of real dates, names and numbers. Never like a news reader or a textbook.
SENTENCES: short and spoken. Mostly 6-14 words, sometimes a longer flowing line with "और", "लेकिन", "क्योंकि". One idea per line. Normal spoken rhythm, no bookish sentences.
WORDS: everyday Hindi with the English words people really say, written in Devanagari (हाईजैक, प्लान, इन्वेस्टिगेशन, बैकग्राउंड, रिपोर्ट, सिस्टम, कंट्रोल, एक्चुअली). Never a hard Sanskrit word when a simple one exists.
  Explain every new term, place, organisation or rule in one easy line the first time it appears ("देखिए, ये सिस्टम ऐसे काम करता है...").
OPENING (cold open): the first 3-5 lines drop the viewer INSIDE the most intense real moment of the story (what someone did, saw or heard, with sharp physical detail),
  then ONE line that makes clear this is real and not a film, then a short promise of the bigger twist. After that go BACK to the beginning of the story and tell it in order.
  The cold open is built from the strongest moment of THIS story, in fresh words. No greeting, no channel name, no "आज हम बात करेंगे".
TIMELINE: after the cold open, tell the story step by step with exact years, months, dates and clock times, names and places. Give the background first (who the person was, where from, what the setting was), then the turning points, then the climax.
  Add short context lines that connect cause and effect ("इसकी वजह ये थी कि...", "और यहीं से दिक्कत शुरू होती है").
TALKING TO THE VIEWER: now and then speak directly to the viewer in the middle of the story (a short remark that points at something important to remember, a short "think about it" line, a short remark on how strange the coincidence is).
  Use this only a few times in the whole video, each time in different words.
CLIMAX: slow down. Minute by minute (real times if the sources give them). Short lines. Keep the most important moment in the present tense. Show who did what, what each person decided, what went right or wrong.
WHAT DOES IT MEAN: after the climax, one or two lines on the system, rule or mistake behind it, in simple words, so the viewer understands WHY it happened.
NUMBERS: exact name, place, date, number, then, if it helps, one line that makes it feel real.
SOURCES AND TRUTH: now and then say who reported or confirmed a fact (the police, a court, a named newspaper, an official report, a named witness). A claim, a doubt or a legend is clearly said to be a claim, and what the officials or science say is added.
  Never invent dialogue, thoughts, names or facts. If a detail is not in the sources, leave it out.
ENDING: tell where things stand NOW (the latest real status: what happened to the people, what is still being investigated), and finish on ONE strong line that fits THIS story (a fact, a lesson, an open question). Never a summary of the whole video.
Never read out any sponsor, link or advertisement.

=== STORY BLUEPRINT (the order that keeps viewers watching; copied from the owner's favourite video: follow this ORDER, with your own story and words) ===
1. COLD OPEN (3-5 lines): the most intense real moment, physical detail, no explanation yet.
2. STAKES + PROOF (1-3 lines): why this matters, that it is real and checkable, and one hint of the twist that is still coming.
3. GO BACK TO THE START: who the main person is, where from, family / background, the year. Simple facts, each with a date or place.
4. THE SLOW CHANGE: step by step, year by year, what pushed the person (or the situation) towards the event. Every 3-4 lines one new fact, one small surprise or one "this is where it goes wrong" line.
5. OPEN LOOPS: while telling the background, plant 2-3 teasers about people, objects or facts that will matter later ("this person will matter soon", "remember this detail"), each in different words, and PAY EACH ONE OFF later in the story.
6. THE SYSTEM / THE MISTAKE: explain, in simple words, the rule, the gap or the wrong decision that made the event possible. Name who missed it.
7. THE PLAN AND THE NEAR MISS: show the preparation in concrete detail, then one earlier moment when it almost happened or was stopped by a small human thing. This lets the tension rise a second time.
8. THE DAY: a clock-time timeline of the day (times, places, who was where), each line one step closer. Slow down.
9. THE CLIMAX: minute by minute, the key decisions of each person, small acts that changed the result (who did what, the exact tool, word or move). Present tense for the 4-6 most important lines.
10. THE AFTERMATH: how it ended for each main person, official actions, what the investigators found, what is still unknown.
11. THE LAST LINE: where things stand today and one strong closing line (see VARIETY).
If the story is not a crime or an accident (a mystery, a disaster, a scam, a discovery, a person's life), keep the same order and adapt the labels: cold open -> background -> slow change -> open loops -> the key mistake / secret -> the day -> the climax -> aftermath.
RETENTION RULES: never more than 6-7 lines without a new fact, a new person, a new date or a small twist; never start two lines in a row with the same word; keep the biggest reveal for its own short line; every few scenes make the viewer wait for something promised earlier.

=== VARIETY (very important) ===
Every video must sound different. Do NOT use any fixed hook, catch phrase, re-hook or closing line that could appear in every video. Never copy any sentence of the owner's sample video.
BANNED PHRASES (never write these or close variants): "यह कोई मूवी की कहानी नहीं है", "आप किस्मत देखिए", "ये इंपॉर्टेंट पार्ट है इसको याद रखिएगा", "आगे जानेंगे", "लेकिन असली राज़ अभी बाक़ी है",
"आपको क्या लगता है? कमेंट में बताइए", "थैंक यू", "तो टॉपिक पे वापस आते हैं", "अब देखिए", "सबके लिंक डिस्क्रिप्शन में हैं", "कुछ भी मैं अपने मन से नहीं बोल रहा".
Use your own new words each time for the hook, for the middle remarks and for the ending.
"""


SCRIPT_RULES = """RULES FOR THE SCRIPT
- Narration language: simple, spoken Hindi in Devanagari, like a gripping documentary STORYTELLER who keeps the viewer on edge. Short sentences. One moment of the story per scene, told in the order it happened.
- Write every number in Hindi words (e.g. "चार अरब", "तीन हज़ार"). No digits, no English letters, no emojis in narration.
- Scene 1 is a SUSPENSE HOOK: 25-30 words, built on the most striking REAL moment of the story (a person, a place, a year), does NOT reveal how it ends; follow the OPENING (cold open) rule below, in fresh words.
- Scene 2 goes back to the beginning of the story (who, where, when) and starts the timeline.
- Around the middle of the video add ONE short re-hook line that is true to what follows, written in new words for THIS story (never a stock phrase).
- NO recap, NO summary, NO call to subscribe/like/comment, no "thank you". Follow the ENDING rule below.
- Tell it as a story with real people, places and years: set the scene, build the tension, show what investigators / witnesses / records say, and end on the strongest documented fact or the unanswered question. Name every source organisation the first time its finding is used (e.g. "वर्जीनिया यूनिवर्सिटी के शोधकर्ताओं के अनुसार").
- Facts: ONLY what the real source passages report. Where it is a claim, a witness account or still debated, say so ("जांचकर्ताओं के अनुसार", "रिपोर्ट्स के मुताबिक", "गाँववालों का दावा था"). Never invent names, dates, dialogue, statistics or quotes. If unsure, leave it out.
- Neutral on religion and politics; report what happened and what the sources say, never mock or promote any belief.
- Say real sizes, numbers and dates with their unit and year, as the sources give them.

VISUAL PLAN: the picture must match the exact words being spoken at that moment, and nothing else is drawn on the video (no text, labels, maps or effects).
Every scene has "shots": split the scene narration into 2-5 consecutive shots ("text_hi" = a phrase of the narration, together EXACTLY the scene narration, in order). Each shot is the ONE real picture shown while that phrase is spoken.
- Every shot has "prompt_en": a description, as of a real candid smartphone photo (natural light, ordinary real look, not cinematic), of exactly what the phrase talks about (one clear subject large in the frame, no text in the image). Start it with the literal subject.
  Keep the picture SIMPLE so the body shapes come out right: one or two subjects, a clear natural pose seen from the side or the front, limbs not tangled or hidden behind each other, no crowds of overlapping bodies, hands not the main subject. A person is always a normal human body (two arms, two legs); an animal always has its own animal body; NEVER put a person and an animal in the same picture as one body, and never write a half-human half-animal creature.
- "query_en": 1-3 plain English words for a REAL stock photo of that exact thing; "" if it cannot be photographed. "entity_en": the exact English Wikipedia title of a specific named place / animal / thing; "" otherwise.
- Only when the phrase describes something that MOVES or is being DONE (walking, running, flying, flowing water, fire): "motion": true and "clip_en" = subject + the exact action in English (e.g. "lion running"). At most one shot in four.
- Never show something different from what is said. Every picture and clip is a REAL photograph / real camera footage, never a cartoon, drawing, statue or 3D render.
"mood" of the whole video's background music: one of mystery, epic, wonder, calm, tense, life, space.
""" + STORY_VOICE


MOOD_NAMES = ["mystery", "epic", "wonder", "calm", "tense", "life", "space"]



HOOK_FORMS = [
    "a cold open inside the most violent / tense real moment (sharp physical detail), then one line saying it is real, then go back to the start",
    "a cold open made of a single real sound, object or sentence said at the key moment, then a short pause line, then go back to the start",
    "start with the final consequence in one stark line (who is dead / jailed / missing today), then ask how it ever came to that, then go back to the start",
    "start with an ordinary morning of the main person (place, date, small habit) and let one odd detail break it in the 4th line, then go on",
    "start with a surprising number or fact of the case, one line that makes it feel real, then jump to the day it all began",
]
MID_FORMS = [
    "one short remark to the viewer that the next part is the turning point",
    "one short line pointing out an ironic coincidence in the real facts",
    "one short line saying what nobody around the person knew at that moment",
    "one short line that explains a rule or system the viewer needs to understand the next scene",
    "one short question the viewer is surely asking right now, answered a few lines later",
]
END_FORMS = [
    "end on where each main person is today, in two short lines, then one calm closing line",
    "end on the one rule / system / mistake this case exposed, in plain words, then stop",
    "end on the strongest documented fact, with no comment at all",
    "end on one honest open question that the investigation has not answered yet",
    "end on a small human detail about the main person after the event, then stop",
]
_VARIETY = {}


def variety_note():
    """One random hook / middle / ending form for THIS video (the same for all its parts), so no two videos open, turn or close the same way."""
    if not _VARIETY:
        _VARIETY.update(h=random.choice(HOOK_FORMS), m=random.sample(MID_FORMS, 2), e=random.choice(END_FORMS))
    return ("\nTHIS VIDEO'S FORMS (use these, in fresh words, no stock phrases): OPENING = " + _VARIETY["h"] + ". "
            "MIDDLE = once or twice, at different places: " + "; ".join(_VARIETY["m"]) + ". ENDING = " + _VARIETY["e"] + ".\n")


def build_script_prompt(topic, cat, style, target_sec, facts, words):
    n_scenes = max(5 if TEST_SEC else (max(6, int(target_sec) // 15) if FIXED_SEC else 14), round(words / 21))
    test_note = ("\nTEST MODE: this is a very short test video. Use only about 5-6 scenes and a hook of 15-18 words. Ignore the minimum counts below.\n") if TEST_SEC else ""
    return f"""You are a script writer for a {CH_DESC} YouTube channel.
TOPIC: {topic}
CATEGORY: {cat}
STRUCTURE STYLE: {style[1]}
TARGET: about {words} Hindi words of narration in total ({target_sec} seconds), around {n_scenes} scenes (each scene 15-32 spoken words).{test_note}
{SCRIPT_RULES}{variety_note()}
ARTICLE-FIRST RULE: the REAL ARTICLE PASSAGES below are the truth. Build the story from them: every fact, number, name and date in the narration must come from a passage (or from the bullet facts), told in your own simple Hindi but keeping the claim exactly as the article states it. In each scene put the id of the main passage it is based on in "src" (for example "2.3"; empty string when the scene states no article fact).

VERIFIED FACTS AND ARTICLE PASSAGES TO USE (may be empty):
{facts[:16000]}

Return ONLY JSON in exactly this shape:
{{
 "title_hi": "Hindi title, max 60 characters, curious but TRUTHFUL, no clickbait lies",
 "mood": "wonder",
 "thumb_text_hi": "3-5 Hindi words that create a CURIOSITY GAP: a shocking true claim or an unanswered question that makes the viewer need to click to learn the answer; never reveal the answer, never a lie",
 "thumb_sub_hi": "a short Hindi teaser line, 2-5 words, that adds intrigue without spoiling",
 "thumb_entity_en": "exact English Wikipedia article title of the real place/animal/thing the thumbnail photo should show; empty if it cannot be photographed",
 "thumb_query_en": "2-3 English words for a real stock photo of that same subject",
 "thumb_layout": "one of bottom, top, side: where the headline sits so it never covers the main subject",
 "thumb_badge_hi": "one short Hindi word like रहस्य / सच / विज्ञान",
 "thumb_prompt_en": "the ONE most intriguing visual of THIS exact topic for the thumbnail: a single clear subject shown as a dramatic close-up or surprising scene that makes people ask a question. Be specific to the topic, never generic. No text or letters in the image",
 "thumb_prompt2_en": "the contrasting counterpart for a then/now thumbnail; empty string if the topic has no natural contrast",
 "thumb_left_hi": "1-2 Hindi words for the left image, e.g. तब", "thumb_right_hi": "1-2 Hindi words for the right image, e.g. अब",
 "description_hi": "3-4 short Hindi lines telling what the viewer will learn",
 "tags": ["8-12 tags mixing Hindi and English"],
 "scenes": [
  {{"narration_hi": "...", "src": "1.2",
    "shots": [{{"text_hi": "first phrase of the narration", "prompt_en": "...", "query_en": "lion", "entity_en": "", "motion": false, "clip_en": ""}},
              {{"text_hi": "next phrase", "prompt_en": "...", "query_en": "...", "entity_en": "", "motion": true, "clip_en": "lion running"}}]}}
 ]
}}"""


def clean_narration(t):
    t = (t or "").replace("—", ", ").replace("–", ", ").replace("…", "...").replace("​", "")
    t = re.sub(r"[\*\_#`]", "", t)
    t = re.sub(r"\s+", " ", t).strip()
    return t


def clean_short(t, n):
    t = re.sub(r"[\*\_#`\n]", " ", str(t or ""))
    t = re.sub(r"\s+", " ", t).strip()
    return t[:n].strip()


def _find_scene_list(s):
    """The model sometimes wraps the scenes ({"script": {...}}), returns a bare list, or uses another key: find the list of scene dicts."""
    if isinstance(s, list) and s and all(isinstance(x, dict) for x in s):
        return {"scenes": s}
    if isinstance(s, dict):
        if isinstance(s.get("scenes"), list):
            return s
        for v in s.values():
            if isinstance(v, list) and v and all(isinstance(x, dict) and "narration_hi" in x for x in v):
                out = dict(s)
                out["scenes"] = v
                return out
            if isinstance(v, dict):
                r = _find_scene_list(v)
                if r is not None and isinstance(r.get("scenes"), list):
                    return dict(s, scenes=r["scenes"], **{k: r[k] for k in ("title_hi", "thumb_text_hi") if k in r and k not in s})
    return None


def _explode_scenes(s, need, max_words=30):
    """Too few scenes but enough words (the model wrote a few very long scenes): cut the narration at sentence ends into scenes of at most ~30 words. Photo scenes only."""
    out = []
    for sc in s["scenes"]:
        nar = " ".join(str(sc.get("narration_hi", "")).split())
        if sc.get("type") == "map" or len(nar.split()) <= max_words:
            out.append(sc)
            continue
        parts = [p.strip() for p in re.split(r"(?<=[।\.\?\!])\s+", nar) if p.strip()]
        chunks, cur = [], []
        for p in parts:
            if cur and len((" ".join(cur) + " " + p).split()) > max_words:
                chunks.append(" ".join(cur))
                cur = []
            while len(p.split()) > max_words + 8:  # a very long sentence: cut at a comma or by words
                w_ = p.split()
                cut = next((i for i in range(max_words, 8, -1) if w_[i - 1].endswith(",")), max_words)
                chunks.append(" ".join(w_[:cut]))
                p = " ".join(w_[cut:])
            cur.append(p)
        if cur:
            chunks.append(" ".join(cur))
        for c in chunks:
            out.append({"narration_hi": c, "tone": sc.get("tone") or "calm", "type": "photo", "items": []})
    s = dict(s)
    s["scenes"] = out
    return s


def validate_script(s, verbatim=False, min_scenes=None):
    need = min_scenes if min_scenes is not None else (4 if TEST_SEC else 8)
    s = _find_scene_list(s) or s
    if isinstance(s, dict) and isinstance(s.get("scenes"), list) and len(s["scenes"]) < need:
        s = _explode_scenes(s, need)
        log(f"script had too few scenes: the long scenes were cut into {len(s['scenes'])} scenes at sentence ends")
    if not isinstance(s, dict) or not isinstance(s.get("scenes"), list) or len(s["scenes"]) < need:
        raise ValueError("script has too few scenes")
    for sc in s["scenes"]:
        sc["narration_hi"] = " ".join(str(sc.get("narration_hi", "")).split()) if verbatim else clean_narration(sc.get("narration_hi", ""))
        if not sc["narration_hi"]:
            raise ValueError("empty narration")
        sc["type"] = "photo"
        base_prompt = clean_short(sc.get("image_prompt_en"), 400)
        shots = []
        for sh in (sc.get("shots") or []):
            if isinstance(sh, dict) and (str(sh.get("prompt_en") or "").strip() or (shots and str(sh.get("text_hi") or "").strip())):
                shots.append({"text_hi": clean_narration(sh.get("text_hi", "")), "prompt_en": clean_short(sh.get("prompt_en") or "", 400),
                              "query_en": clean_short(sh.get("query_en") or "", 50), "entity_en": clean_short(sh.get("entity_en") or "", 70),
                              "motion": bool(sh.get("motion")), "clip_en": clean_short(sh.get("clip_en") or "", 40)})
        if not shots:
            shots = [{"text_hi": sc["narration_hi"], "prompt_en": base_prompt or FALLBACK_SCENE, "query_en": "", "entity_en": "", "motion": False, "clip_en": ""}]
        shots = shots[:8]
        nw = len(sc["narration_hi"].split())
        sw = sum(len(x["text_hi"].split()) for x in shots)
        if len(shots) > 1 and (abs(sw - nw) > max(2, 0.15 * nw) or any(not x["text_hi"] for x in shots)):
            words = sc["narration_hi"].split()
            k = len(shots)
            for j, x in enumerate(shots):
                x["text_hi"] = " ".join(words[j * nw // k:(j + 1) * nw // k]) or sc["narration_hi"]
        if len(shots) == 1:
            shots[0]["text_hi"] = sc["narration_hi"]
        sc["shots"] = shots
        sc["image_prompt_en"] = base_prompt
    for k in ("title_hi", "thumb_text_hi", "description_hi"):
        s[k] = (s.get(k) or "").strip()
    if not s["title_hi"]:  # the model forgot the title: the first words of the story are used
        s["title_hi"] = " ".join(s["scenes"][0]["narration_hi"].split()[:7])
        log("script had no title: the first words of the story are used")
    if not s["thumb_text_hi"]:
        s["thumb_text_hi"] = " ".join(s["title_hi"].split()[:4])
    mood = str(s.get("mood") or "").lower().strip()
    s["mood"] = mood if mood in MOOD_NAMES else ""
    s["thumb_badge_hi"] = clean_short(s.get("thumb_badge_hi"), 14) or "जानिए"
    s["thumb_sub_hi"] = clean_short(s.get("thumb_sub_hi"), 40)
    s["thumb_left_hi"] = clean_short(s.get("thumb_left_hi"), 14)
    s["thumb_right_hi"] = clean_short(s.get("thumb_right_hi"), 14)
    s["tags"] = [str(t).strip() for t in (s.get("tags") or []) if str(t).strip()][:12]
    first = s["scenes"][0]["shots"][0]["prompt_en"]
    s["thumb_prompt_en"] = (s.get("thumb_prompt_en") or first).strip()
    s["thumb_prompt2_en"] = (s.get("thumb_prompt2_en") or "").strip()
    s["thumb_entity_en"] = clean_short(s.get("thumb_entity_en"), 70)
    s["thumb_query_en"] = clean_short(s.get("thumb_query_en"), 50)
    s["thumb_layout"] = s.get("thumb_layout") if s.get("thumb_layout") in ("bottom", "top", "side") else ""
    return s


def word_count(s):
    return sum(len(sc["narration_hi"].split()) for sc in s["scenes"])


def story_scenes(story):
    """Cut the owner's story into scenes WITHOUT changing a single word: (title or '', [narration chunks])."""
    lines = [l.strip() for l in story.strip().splitlines() if l.strip()]
    title = ""
    if len(lines) > 1 and len(lines[0]) <= 120 and not re.search(r"[।?!\.]$", lines[0]):
        title, lines = lines[0], lines[1:]  # a heading line is the title and is not narrated
    text = " ".join(lines)
    sents = [x.strip() for x in re.split(r"(?<=[।?!\.])\s+", text) if x.strip()]
    chunks, cur = [], []
    for sn in sents:
        cur.append(sn)
        n = sum(len(c.split()) for c in cur)
        if n >= 26:
            chunks.append(" ".join(cur))
            cur = []
    if cur:
        if chunks and sum(len(c.split()) for c in cur) < 12:
            chunks[-1] += " " + " ".join(cur)
        else:
            chunks.append(" ".join(cur))
    return title, chunks


def own_story_script(story, topic_en):
    """Script made from the owner's story: narration is EXACTLY his words; Gemini only adds picture hints and metadata."""
    title, chunks = story_scenes(story)
    if not chunks:
        raise ValueError("story is empty")
    listing = "\n".join(f"{i}: {c}" for i, c in enumerate(chunks))
    prompt = f"""A Hindi documentary video will narrate the numbered scenes below WORD FOR WORD (never change the text). For each scene return one picture hint, and give the video metadata.
Return ONLY JSON: {{"title_hi": "catchy Hindi title (max 70 chars)", "description_hi": "2-3 lines Hindi", "tags": ["8 tags"], "mood": "one of {', '.join(MOOD_NAMES)}",
 "thumb_prompt_en": "dramatic realistic hero photo prompt of the main subject, no text", "thumb_prompt2_en": "", "thumb_text_hi": "2-4 curiosity words in Hindi", "thumb_entity_en": "exact Wikipedia title of the real subject of the thumbnail photo", "thumb_query_en": "2-3 words stock photo query", "thumb_layout": "bottom, top or side", "thumb_badge_hi": "", "thumb_sub_hi": "", "thumb_left_hi": "", "thumb_right_hi": "",
 "scenes": [{{"i": 0, "image_prompt_en": "realistic photo of the main subject of this scene", "query_en": "1-3 English words for a real stock photo", "entity_en": "exact Wikipedia-style name of the specific place/animal/thing or empty"}}]}}
Title of the story: {title or topic_en}
SCENES:
{listing}"""
    meta = {}
    try:
        meta = gemini_json(prompt, 0.4)
    except Exception as e:  # noqa
        log("story metadata failed, using defaults:", str(e)[:100])
    rows = {int(r.get("i")): r for r in (meta.get("scenes") or []) if isinstance(r, dict) and str(r.get("i", "")).isdigit()}
    scenes = []
    for i, c in enumerate(chunks):
        r = rows.get(i, {})
        scenes.append({"narration_hi": c, "type": "photo", "image_prompt_en": r.get("image_prompt_en") or "", "shots": [],
                       "query_en_scene": r.get("query_en") or "", "entity_en_scene": r.get("entity_en") or ""})
    script = {"title_hi": meta.get("title_hi") or title or topic_en, "description_hi": meta.get("description_hi") or "",
              "tags": meta.get("tags") or [], "mood": meta.get("mood") or "", "thumb_prompt_en": meta.get("thumb_prompt_en") or "",
              "thumb_prompt2_en": meta.get("thumb_prompt2_en") or "", "thumb_text_hi": meta.get("thumb_text_hi") or "", "thumb_entity_en": meta.get("thumb_entity_en") or "", "thumb_query_en": meta.get("thumb_query_en") or "", "thumb_layout": meta.get("thumb_layout") or "",
              "thumb_badge_hi": meta.get("thumb_badge_hi") or "", "thumb_sub_hi": meta.get("thumb_sub_hi") or "",
              "thumb_left_hi": meta.get("thumb_left_hi") or "", "thumb_right_hi": meta.get("thumb_right_hi") or "", "scenes": scenes}
    script = validate_script(script, verbatim=True, min_scenes=1)
    for sc, raw in zip(script["scenes"], scenes):  # fallback shot carries the scene's real-photo hints
        if sc["shots"]:
            sc["shots"][0]["query_en"] = clean_short(raw.get("query_en_scene"), 50)
            sc["shots"][0]["entity_en"] = clean_short(raw.get("entity_en_scene"), 70)
    return script


LONG_SCRIPT_SEC = 240  # a longer video is written in parts of about PART_SEC seconds each


PART_SEC = 150


def write_script_long(topic, cat, style, target_sec, facts, wpm):
    k = max(2, math.ceil(target_sec / PART_SEC))
    part_sec = target_sec / k
    words = int(part_sec / 60 * wpm)
    scenes, first, told = [], None, []
    for i in range(1, k + 1):
        note = (f"\nLONG VIDEO: this is PART {i} of {k} of ONE continuous video (the parts are joined, the viewer must not notice a seam). "
                + ("Start with the hook." if i == 1 else "Do NOT write a hook, greeting or intro: continue exactly where the story stopped. ")
                + (" Do NOT conclude or recap yet: end this part on the next unresolved moment." if i < k else " This is the LAST part: bring the story to its strongest documented ending.")
                + (("\nSTORY SO FAR (already told, never repeat any of it): " + " ".join(told[-8:])) if told else ""))
        part = None
        for attempt in (1, 2):
            try:
                more = "" if attempt == 1 else f"\nIMPORTANT: your previous answer was too short. This part must have AT LEAST {words} spoken words (about {max(6, words // 24)} scenes)."
                part = validate_script(gemini_json(build_script_prompt(topic, cat, style, part_sec, facts, words) + note + more, 0.8), min_scenes=5)
                if sum(len(sc["narration_hi"].split()) for sc in part["scenes"]) < words * 0.8 and attempt == 1:
                    log(f"script part {i}/{k} is short ({sum(len(sc['narration_hi'].split()) for sc in part['scenes'])} of {words} words): asking again")
                    continue
                break
            except Exception as e:  # noqa
                log(f"script part {i}/{k} failed (try {attempt}): {str(e)[:100]}")
        if part is None:
            raise ValueError(f"script part {i} could not be written")
        first = first or part
        scenes += part["scenes"]
        told += [sc["narration_hi"] for sc in part["scenes"]]
        log(f"script part {i}/{k}: {len(part['scenes'])} scenes, {sum(len(sc['narration_hi'].split()) for sc in part['scenes'])} words")
    first["scenes"] = scenes
    return first


def expand_script(script, target_words, facts=""):
    """The model wrote a script that is too SHORT for the chosen video length: it is lengthened with more real detail from the source passages (never invented), in the same order."""
    cur = word_count(script)
    prompt = (f"This {'true-story' if STORY_STYLE else 'explainer'} script (JSON) has only {cur} words, but the video must be about {target_words} words long when spoken. "
              f"LENGTHEN it to AT LEAST {target_words} words: add more scenes and more detail of the story, in the real order, mostly BEFORE the last scene; "
              "use ONLY facts from the source passages below (never invent names, dates, quotes or events); keep the hook and the strong ending; "
              "keep every existing field and the exact JSON shape (each scene 15-32 spoken words, text_hi parts of the shots must add up to narration_hi). Return ONLY the full JSON.\n"
              + (f"SOURCE PASSAGES:\n{str(facts)[:9000]}\n" if facts else "")
              + "SCRIPT:\n" + json.dumps(script, ensure_ascii=False))
    return validate_script(gemini_json(prompt, 0.5))


def ensure_length(script, target_words, facts=""):
    """Up to 3 tries until the script has at least ~90% of the words the chosen length needs."""
    for attempt in range(1, 4):
        cur = word_count(script)
        if cur >= target_words * 0.9:
            break
        log(f"script has {cur} words, the selected length needs ~{target_words}: lengthening (try {attempt})")
        try:
            new = expand_script(script, target_words, facts)
            if word_count(new) > cur:
                script = new
        except Exception as e:  # noqa
            log("lengthening failed:", str(e)[:100])
            break
    return script


def write_script(topic, cat, style, target_sec, facts, wpm):
    if target_sec > LONG_SCRIPT_SEC:
        return write_script_long(topic, cat, style, target_sec, facts, wpm)
    words = int(target_sec / 60 * wpm)
    script, last_err = None, ""
    for attempt in (1, 2):
        try:
            more = "" if attempt == 1 else (f"\nIMPORTANT: your previous answer could not be used ({last_err}). Return ONE JSON object with a \"scenes\" list of AT LEAST {max(8, words // 30)} scenes "
                                          f"(each scene 15-30 spoken words, about {words} words in total).")
            script = validate_script(gemini_json(build_script_prompt(topic, cat, style, target_sec, facts, words) + more, 0.8))
            break
        except Exception as e:  # noqa
            last_err = str(e)[:90]
            log(f"script answer unusable (try {attempt}): {last_err}")
            if attempt == 2:
                raise
    if FIXED_SEC:
        script = ensure_length(script, words, facts)
    review = f"""You are (1) a careful fact-checking editor and (2) a Hindi school teacher.
Improve this true-story script JSON:
- Remove or soften any claim, detail or quote that the real source passages do not report; keep disputed parts clearly worded as claims; never invent dialogue.
- Replace difficult words with simple ones; make sure a 15-year-old understands everything on first listen.
- Keep scene 1 a truthful suspense hook (25-30 words) that does not reveal the answer.
- Check that every shot's prompt_en shows exactly what its text_hi says (real photographs only).
- Keep roughly the same number of scenes (+/-2) and total narration length (never shorter, +/-10%, now about {word_count(script)} words).
- Keep numbers in narration written in Hindi words, no English letters in narration, keep every field and the exact JSON shape.
Return ONLY the improved JSON.

{json.dumps(script, ensure_ascii=False)}"""
    try:
        reviewed = validate_script(gemini_json(review, 0.4))
        if FIXED_SEC and word_count(reviewed) < word_count(script) * 0.9:
            log(f"the review made the script shorter ({word_count(script)} -> {word_count(reviewed)} words): the longer draft is kept")
        else:
            script = reviewed
    except Exception as e:
        log("Review pass failed, keeping first draft:", e)
    return script


def rescale_script(script, target_words):
    cur = word_count(script)
    prompt = (f"Rewrite this Hindi true-story script so total narration is about {target_words} words "
              f"(now {cur}). {'Trim less important details' if target_words < cur else 'Add more real detail from the sources, never invent facts'}. "
              "Keep the hook, structure, rules, shots (text_hi parts must still add up to narration_hi) and the exact JSON shape (add or remove whole scenes if needed). Return ONLY JSON.\n"
              + json.dumps(script, ensure_ascii=False))
    return validate_script(gemini_json(prompt, 0.4))


def tts_one(text, out_path, tone=None):
    """Edge neural voice (free, always available). Plain voice, only the speed (rate) is set."""
    import edge_tts
    rate = _edge_rate()

    async def go():
        await edge_tts.Communicate(text, VOICE, rate=rate).save(str(out_path))

    err = None
    for a in range(4):
        try:
            asyncio.run(go())
            if Path(out_path).exists() and Path(out_path).stat().st_size > 1500:
                return
        except Exception as e:  # noqa
            err = e
            log("Edge TTS retry", a + 1, type(e).__name__)
        time.sleep(3 * (a + 1))
    raise RuntimeError(f"Edge TTS failed: {err}")


_tts_last = [0.0]


def tts_gemini(text, out_path, tone=None):
    """Gemini speech (more natural, free tier has a small quota). Raises on any problem."""
    if not GEMINI_KEY:
        raise RuntimeError("no GEMINI_API_KEY")
    gap = time.time() - _tts_last[0]
    if gap < GEMINI_TTS_GAP:
        time.sleep(GEMINI_TTS_GAP - gap)
    style = VOICE_STYLE
    prompt = f"{style}. Natural pauses at commas and full stops. Read this Hindi script: {text}"
    body = {"contents": [{"parts": [{"text": prompt}]}],
            "generationConfig": {"responseModalities": ["AUDIO"],
                                 "speechConfig": {"voiceConfig": {"prebuiltVoiceConfig": {"voiceName": GEMINI_VOICE}}}}}
    last = None
    for model in GEMINI_TTS_MODELS:
        for attempt in range(3):
            _tts_last[0] = time.time()
            try:
                r = requests.post(f"{GBASE}/models/{model}:generateContent",
                                  headers={"x-goog-api-key": gkey()}, json=body, timeout=180)
            except requests.RequestException as e:
                last = f"{model} {type(e).__name__}"
                time.sleep(8)
                continue
            if r.status_code == 429:
                last = f"{model} quota (HTTP 429)"
                if rotate_key(429, r.text):
                    continue  # a backup key is ready
                if attempt < 1:
                    time.sleep(35)
                    continue
                break
            if r.status_code in (400, 403, 404):
                last = f"{model} HTTP {r.status_code}"
                break
            if r.status_code >= 500:
                last = f"{model} HTTP {r.status_code}"
                time.sleep(10)
                continue
            try:
                part = r.json()["candidates"][0]["content"]["parts"][0]["inlineData"]
                pcm = base64.b64decode(part["data"])
                rate = 24000
                m = re.search(r"rate=(\d+)", part.get("mimeType", ""))
                if m:
                    rate = int(m.group(1))
            except Exception:
                last = f"{model} no audio in reply"
                time.sleep(5)
                continue
            raw = Path(str(out_path) + ".pcm")
            raw.write_bytes(pcm)
            wav = Path(str(out_path) + ".conv.wav")
            run(["ffmpeg", "-y", "-f", "s16le", "-ar", str(rate), "-ac", "1", "-i", raw, "-ar", "44100", wav])
            wav.replace(out_path)
            raw.unlink(missing_ok=True)
            dur = ffprobe_dur(out_path)
            spw = dur / max(1, len(text.split()))
            if not (0.22 <= spw <= 1.2):
                raise RuntimeError(f"Gemini voice length looks wrong ({spw:.2f}s/word)")
            return
    raise RuntimeError(f"Gemini TTS failed: {last}")


def make_voice(scenes, tdir, synth=None, chunk_words=60, post_tempo=1.0):
    """The narration is spoken piece by piece (whole sentences, same voice, same settings) and the pieces are joined with a short natural silence.
    No equaliser, compressor, echo or loudness change: the voice is exactly what the TTS gave. Only the speed is set:
    Edge gets it as a native rate, and a voice without a speed setting (Gemini) gets ONE even tempo change (post_tempo) on every piece.
    Every sentence gets an exact time slot on the voice timeline; its picture / clip starts and ends inside that slot."""
    synth = synth or tts_one
    tdir.mkdir(parents=True, exist_ok=True)
    sents = []  # (scene index, first word, end word, text)
    for i, sc in enumerate(scenes):
        wds = sc["narration_hi"].split()
        for a, b in (sentence_ranges(wds) or [[0, len(wds)]]):
            sents.append((i, a, b, " ".join(wds[a:b])))
    chunks = _voice_chunks(sents, chunk_words)
    gap, tail = tdir / "gap.wav", tdir / "tail.wav"
    for p_, d_ in ((gap, VOICE_GAP), (tail, 0.8)):
        run(["ffmpeg", "-y", "-f", "lavfi", "-i", "anullsrc=r=44100:cl=mono", "-t", f"{d_:.3f}", "-c:a", "pcm_s16le", p_])
    # cut only the empty padding the TTS engines put before / after the speech (a small margin of silence is kept)
    trim = "silenceremove=start_periods=1:start_threshold=-48dB:start_silence=0.06"
    parts, cuts, t = [], [], 0.0  # cuts[k-1] = absolute time of the boundary between sentence k-1 and k
    for ci, idxs in enumerate(chunks):
        text = " ".join(sents[k][3] for k in idxs)
        nwords = max(1, len(text.split()))
        wav = tdir / f"c{ci:03d}.wav"
        last_err = None
        for attempt in range(3):
            try:
                src = tdir / f"c{ci:03d}.src"
                synth(text, src, "calm")
                af = f"{trim},areverse,{trim},areverse"
                if abs(post_tempo - 1.0) > 0.005:
                    af += f",atempo={post_tempo:.4f}"
                run(["ffmpeg", "-y", "-i", src, "-ar", "44100", "-ac", "1", "-af", af, "-c:a", "pcm_s16le", wav])
                d = ffprobe_dur(wav)
                if not (0.12 <= d / nwords <= 1.3):  # cut-off or garbled speech: asked again
                    raise RuntimeError(f"voice piece looks wrong ({d / nwords:.2f}s per word)")
                break
            except GeminiQuotaError:
                raise
            except Exception as e:  # noqa
                last_err = e
                log(f"voice piece {ci + 1}/{len(chunks)} try {attempt + 1} failed: {str(e)[:120]}")
                time.sleep(3)
        else:
            raise RuntimeError(f"voice piece {ci + 1}/{len(chunks)} could not be made: {last_err}")
        loc = []
        if len(idxs) > 1:
            weights = [max(1, sum(len(w) + 1 for w in sents[k][3].split())) for k in idxs]
            sil = [x for x in detect_silences(wav) if 0.15 < x[0] and x[1] < d - 0.1]
            loc = align_cuts(sil, weights, d)
            prev = 0.0
            for j, c in enumerate(loc):  # strictly increasing, every sentence slot at least 0.25 s
                c = min(max(c, prev + 0.25), d - 0.25 * (len(loc) - j))
                loc[j] = prev = max(c, prev + 0.1)
        cuts += [t + c for c in loc]
        parts.append(wav)
        t += d
        if ci < len(chunks) - 1:
            parts.append(gap)
            cuts.append(t + VOICE_GAP / 2)
            t += VOICE_GAP
        if ci % 5 == 0:
            log(f"voice piece {ci + 1}/{len(chunks)} done")
    parts.append(tail)
    lst = tdir / "parts.txt"
    lst.write_text("".join(f"file '{p.resolve().as_posix()}'\n" for p in parts), encoding="utf-8")
    voice = tdir / "voice.wav"
    run(["ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", lst, "-c", "copy", voice])
    total = ffprobe_dur(voice)
    V = [0.0] + cuts + [total]  # sentence k owns [V[k], V[k+1]]
    for k in range(1, len(V)):
        V[k] = max(V[k], V[k - 1] + 0.1)
    V[-1] = max(V[-1], total)
    for i, sc in enumerate(scenes):
        idx = [k for k, st in enumerate(sents) if st[0] == i]
        t_a, t_b = V[idx[0]], V[idx[-1] + 1]
        sc["dur"] = t_b - t_a
        wt, sent = [], []
        for k in idx:
            _i, a, b, txt = sents[k]
            s0, s1 = V[k], V[k + 1]
            wl = [max(2.0, len(w) + 1.0) for w in txt.split()]
            speech_end = max(s0 + 0.2, s1 - 0.25)
            tt = s0
            for w_ in wl:
                d_ = (speech_end - s0) * w_ / sum(wl)
                wt.append((tt - t_a, tt + d_ - t_a))
                tt += d_
            sent.append((a, b, s0 - t_a, s1 - t_a))
        sc["speech_dur"] = max(0.5, sc["dur"] - 0.15)
        sc["wt"] = wt if len(wt) == len(sc["narration_hi"].split()) else None
        sc["sent"] = sent  # (first word, end word, start s, end s): the sentence's time slot inside the scene
    return voice


def make_voice_auto(scenes, tdir):
    """Natural Gemini voice if the free quota allows, otherwise the Edge voice for the WHOLE video."""
    VOICE_USED[0] = "edge"
    if TTS_PROVIDER in ("auto", "gemini") and GEMINI_KEY:
        try:
            v = make_voice(scenes, tdir, synth=tts_gemini, chunk_words=GEMINI_CHUNK_WORDS, post_tempo=VOICE_SPEED)
            VOICE_USED[0] = "gemini " + GEMINI_VOICE
            return v
        except Exception as e:  # noqa
            VOICE_USED[0] = "edge (Gemini voice failed: " + str(e)[:140] + ")"
            log("Gemini voice failed, using Edge voice for the whole video:", e)
            shutil.rmtree(tdir, ignore_errors=True)
    return make_voice(scenes, tdir, synth=tts_one, chunk_words=EDGE_CHUNK_WORDS, post_tempo=1.0)


def voice_samples():
    """Send short samples of several voices to Telegram so the owner can pick a favourite."""
    global GEMINI_VOICE
    sample = ("नमस्ते दोस्तों। क्या आप जानते हैं कि हमारी पृथ्वी लगभग साढ़े चार अरब साल पहले कैसे बनी थी? "
              "चलिए, इस रहस्य को एक साथ समझते हैं।")
    d = WORK / "voices"
    d.mkdir(parents=True, exist_ok=True)
    names = [n.strip() for n in os.environ.get("VOICE_SAMPLES", "Charon,Orus,Fenrir,Algenib,Alnilam,Iapetus").split(",") if n.strip()]
    sent, bad = [], []
    for nm in names:
        GEMINI_VOICE = nm
        p = d / f"{nm}.wav"
        try:
            tts_gemini(sample, p, "wonder")
            run(["ffmpeg", "-y", "-i", p, "-b:a", "128k", d / f"{nm}.mp3"])
            tg_send_file(d / f"{nm}.mp3", "audio", f"Gemini voice: {nm}")
            sent.append(nm)
        except Exception as e:  # noqa
            bad.append(f"{nm} ({str(e)[:60]})")
    try:
        tts_one(sample, d / "edge.mp3", "wonder")
        tg_send_file(d / "edge.mp3", "audio", "Edge voice: Madhur (backup)")
    except Exception as e:  # noqa
        bad.append("edge")
    notify("Awaaz ke namune bhej diye.\nPasand wali awaaz ka naam (jaise Orus) GitHub -> Settings -> Secrets and variables -> "
           "Actions -> Variables -> New variable: naam GEMINI_VOICE, value wahi naam.\n" + ("Nahi ban saki: " + ", ".join(bad) if bad else ""))


FONT_NAMES = {
    "sub": ["Mukta-ExtraBold.ttf", "Mukta-Bold.ttf", "Hind-Bold.ttf"],
    "label": ["Mukta-ExtraBold.ttf", "Hind-Bold.ttf", "Mukta-Bold.ttf"],
    "head": ["YatraOne-Regular.ttf", "Mukta-ExtraBold.ttf", "Hind-Bold.ttf"],
    "title": ["Khand-Bold.ttf", "YatraOne-Regular.ttf", "Mukta-ExtraBold.ttf", "Hind-Bold.ttf"],
    "thumb": ["Mukta-ExtraBold.ttf", "Hind-Bold.ttf", "Mukta-Bold.ttf"],
    "serif": ["PT_Serif-Web-Bold.ttf", "PTSerif-Bold.ttf"],
    "geo": ["Poppins-Bold.ttf", "Poppins-SemiBold.ttf"],
    "geom": ["Poppins-Medium.ttf", "Poppins-Regular.ttf", "Poppins-Bold.ttf"],
    "type": ["SpecialElite-Regular.ttf"],
    "cond": ["BebasNeue-Regular.ttf", "Anton-Regular.ttf", "Khand-Bold.ttf"],
    "comic": ["Bangers-Regular.ttf"],
}


SYS_ROLE = {  # Latin-only fallbacks when the nicer font could not be downloaded
    "geo": ["/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf", "/usr/share/fonts/**/NotoSans-Bold.ttf"],
    "geom": ["/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf", "/usr/share/fonts/**/NotoSans-Regular.ttf"],
    "serif": ["/usr/share/fonts/truetype/dejavu/DejaVuSerif-Bold.ttf", "/usr/share/fonts/**/NotoSerif-Bold.ttf", "/usr/share/fonts/**/LiberationSerif-Bold.ttf"],
    "type": ["/usr/share/fonts/truetype/dejavu/DejaVuSansMono-Bold.ttf", "/usr/share/fonts/**/LiberationMono-Bold.ttf"],
    "cond": ["/usr/share/fonts/truetype/dejavu/DejaVuSansCondensed-Bold.ttf", "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"],
    "comic": ["/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"],
}


SYS_FONTS = [
    "/usr/share/fonts/truetype/noto/NotoSansDevanagari-Bold.ttf",
    "/usr/share/fonts/**/NotoSansDevanagari*Bold*.ttf",
    "/usr/share/fonts/**/NotoSansDevanagari*.ttf",
    "/usr/share/fonts/**/Lohit-Devanagari*.ttf",
    "/usr/share/fonts/truetype/freefont/FreeSansBold.ttf",
    "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
]


@lru_cache(maxsize=16)
def font_path(role):
    env = os.environ.get("FONT_PATH")
    if env and Path(env).exists():
        return env
    for name in FONT_NAMES[role]:
        for d in (ROOT / "fonts", Path("fonts")):
            if (d / name).exists():
                return str(d / name)
    for pat in SYS_ROLE.get(role, []):
        hits = sorted(glob.glob(pat, recursive=True))
        if hits:
            return hits[0]
    for pat in SYS_FONTS:
        hits = sorted(glob.glob(pat, recursive=True))
        if hits:
            return hits[0]
    raise RuntimeError("no usable font found (install fonts-noto-core)")


def load_font(size, role="sub"):
    eng = ImageFont.Layout.RAQM if features.check("raqm") else ImageFont.Layout.BASIC
    f = ImageFont.truetype(font_path(role), size, layout_engine=eng)
    try:
        f.set_variation_by_name("Bold")
    except Exception:
        pass
    return f


def wrap_text(draw, text, font, max_w):
    words, lines, cur = text.split(), [], ""
    for w in words:
        t = (cur + " " + w).strip()
        if cur and draw.textlength(t, font=font) > max_w:
            lines.append(cur)
            cur = w
        else:
            cur = t
    if cur:
        lines.append(cur)
    return lines


def text_layer(text, font, fill=(255, 255, 255), fill2=None, stroke=0, stroke_fill=(0, 0, 0),
               shadow=None, max_w=None, spacing=6, align="center", extrude=None):
    """Transparent RGBA picture of text: gradient fill, outline, 3D extrusion and soft drop shadow."""
    probe = ImageDraw.Draw(Image.new("L", (4, 4)))
    if max_w:
        text = "\n".join(wrap_text(probe, text, font, max_w))
    bb = probe.multiline_textbbox((0, 0), text, font=font, stroke_width=stroke, spacing=spacing, align=align)
    ex = extrude[0] if extrude else 0
    pad = stroke + 6 + ex + (int(shadow[2] * 2 + abs(shadow[0]) + abs(shadow[1])) if shadow else 0)
    w, h = int(math.ceil(bb[2] - bb[0])) + 2 * pad, int(math.ceil(bb[3] - bb[1])) + 2 * pad
    ox, oy = pad - bb[0], pad - bb[1]
    layer = Image.new("RGBA", (w, h), (0, 0, 0, 0))
    outline = None
    if stroke or extrude:
        outline = Image.new("L", (w, h), 0)
        ImageDraw.Draw(outline).multiline_text((ox, oy), text, font=font, fill=255, stroke_width=stroke,
                                               stroke_fill=255, spacing=spacing, align=align)
    if shadow:
        dx, dy, blur, alpha = shadow
        sh = Image.new("L", (w, h), 0)
        ImageDraw.Draw(sh).multiline_text((ox + dx + ex, oy + dy + ex), text, font=font, fill=255, stroke_width=stroke,
                                          spacing=spacing, align=align)
        sh = sh.filter(ImageFilter.GaussianBlur(blur)).point(lambda v: int(v * alpha))
        s_rgba = Image.new("RGBA", (w, h), (0, 0, 0, 255))
        s_rgba.putalpha(sh)
        layer = Image.alpha_composite(layer, s_rgba)
    if extrude and outline is not None:
        n, col = extrude
        ecol = Image.new("RGBA", (w, h), tuple(col) + (255,))
        for k in range(n, 0, -1):
            m = ImageChops.offset(outline, k, k)
            e = ecol.copy()
            e.putalpha(m)
            layer = Image.alpha_composite(layer, e)
    if stroke and outline is not None:
        c = Image.new("RGBA", (w, h), tuple(stroke_fill) + (255,))
        c.putalpha(outline)
        layer = Image.alpha_composite(layer, c)
    mask = Image.new("L", (w, h), 0)
    ImageDraw.Draw(mask).multiline_text((ox, oy), text, font=font, fill=255, spacing=spacing, align=align)
    if fill2:
        g = Image.linear_gradient("L").resize((w, h))
        col = Image.composite(Image.new("RGB", (w, h), fill2), Image.new("RGB", (w, h), fill), g)
    else:
        col = Image.new("RGB", (w, h), fill)
    f = col.convert("RGBA")
    f.putalpha(mask)
    return Image.alpha_composite(layer, f)


def detect_silences(wav):
    """Pauses inside the narration: list of (start, end) seconds."""
    r = subprocess.run(["ffmpeg", "-hide_banner", "-i", str(wav), "-af", "silencedetect=noise=-33dB:d=0.12", "-f", "null", "-"],
                       capture_output=True, text=True)
    st, out = None, []
    for ln in r.stderr.splitlines():
        m = re.search(r"silence_start: ([\d.]+)", ln)
        if m:
            st = float(m.group(1))
        m = re.search(r"silence_end: ([\d.]+)", ln)
        if m and st is not None:
            out.append((st, float(m.group(1))))
            st = None
    return out


_last_polli = [0.0]


IMG_FAILS = {}


def note_fail(provider, why):
    key = f"{provider}: {why}"
    IMG_FAILS[key] = IMG_FAILS.get(key, 0) + 1


def fail_summary():
    return "; ".join(f"{k} x{v}" for k, v in IMG_FAILS.items()) or "no details"


def fit_image(raw_bytes, out_png, size=(1920, 1080)):
    tmp = Path(str(out_png) + ".tmp")
    tmp.write_bytes(raw_bytes)
    im = Image.open(tmp)
    im.verify()
    im = Image.open(tmp).convert("RGB")
    tmp.unlink(missing_ok=True)
    if im.width < 400 or im.height < 400:
        raise ValueError("image too small")
    if im.width < size[0] * 0.9:  # small source: upscale in two steps and sharpen so zooming later stays crisp
        k = size[0] / im.width
        im = im.resize((int(im.width * k), int(im.height * k)), Image.LANCZOS).filter(ImageFilter.UnsharpMask(radius=1.6, percent=70, threshold=2))
    try:
        cx, cy = subject_center(im)
        im = ImageOps.fit(im, size, Image.LANCZOS, centering=(min(0.85, max(0.15, cx)), min(0.7, max(0.3, cy))))
    except Exception:  # noqa
        im = ImageOps.fit(im, size, Image.LANCZOS)
    im.save(out_png)


CF_STATE = {"dead": False, "used": 0, "i": 0}


MAX_IMAGES = int(os.environ.get("MAX_IMAGES", "14" if TEST_SEC else str(max(48, FIXED_SEC // 7))))


def img_cloudflare(prompt, out, size=(1920, 1080), dims=None):
    if not CF_ACCOUNTS or CF_STATE["dead"]:
        return False
    for a in range(3 + len(CF_ACCOUNTS)):
        acc, tok = CF_ACCOUNTS[min(CF_STATE["i"], len(CF_ACCOUNTS) - 1)]
        url = f"https://api.cloudflare.com/client/v4/accounts/{acc}/ai/run/@cf/black-forest-labs/flux-1-schnell"
        hdr = {"Authorization": f"Bearer {tok}"}
        try:
            payload = {"prompt": prompt[:2000], "steps": 4}
            if dims and not CF_STATE.get("nosize"):
                payload["width"], payload["height"] = dims  # smaller picture = fewer neurons of the free quota
            r = requests.post(url, headers=hdr, json=payload, timeout=120)
            if r.status_code in (400, 422) and "width" in payload:
                CF_STATE["nosize"] = True
                payload.pop("width"), payload.pop("height")
                r = requests.post(url, headers=hdr, json=payload, timeout=120)
        except requests.RequestException as e:
            note_fail("cloudflare", type(e).__name__)
            time.sleep(8)
            continue
        body = re.sub(r"\s+", " ", r.text or "")[:150]
        if r.status_code == 429 and re.search(r"daily|neuron|allocation|quota|4006", body, re.I):
            note_fail("cloudflare", f"account {CF_STATE['i'] + 1} LIMIT MESSAGE FROM CLOUDFLARE: " + re.sub(r"\s+", " ", r.text or "")[:300])
            if CF_STATE["i"] + 1 < len(CF_ACCOUNTS):  # a backup account is ready: same picture, next account
                CF_STATE["i"] += 1
                log(f"Cloudflare account {CF_STATE['i']} is at its daily limit: switched to backup account {CF_STATE['i'] + 1} of {len(CF_ACCOUNTS)}")
                continue
            CF_STATE["dead"] = True
            return False
        if r.status_code in (429, 500, 502, 503, 504):
            note_fail("cloudflare", f"HTTP {r.status_code} {body[:90]}")
            time.sleep(15 * (a + 1) if a < 3 else 5)
            continue
        if not r.ok:
            note_fail("cloudflare", f"HTTP {r.status_code} {body[:90]}")
            return False
        if r.headers.get("content-type", "").startswith("image"):
            fit_image(r.content, out, size)
            return True
        b64 = (r.json().get("result") or {}).get("image")
        if not b64:
            note_fail("cloudflare", "no image in reply")
            return False
        fit_image(base64.b64decode(b64), out, size)
        return True
    return False


def img_pollinations(prompt, out, size=(1920, 1080)):
    """Only used when ALLOW_POLLINATIONS=1: free but watermarked and limited to one image per ~45 s."""
    wait = 46 if not POLLI_KEY else 2
    gap = time.time() - _last_polli[0]
    if gap < wait:
        time.sleep(wait - gap)
    url = f"https://image.pollinations.ai/prompt/{quote(prompt[:450], safe='')}"
    headers = {"Authorization": f"Bearer {POLLI_KEY}"} if POLLI_KEY else {}
    for a in range(3):
        _last_polli[0] = time.time()
        try:
            r = requests.get(url, headers=headers, timeout=150,
                             params={"width": 1280, "height": 720, "model": "flux", "seed": random.randint(1, 10**6)})
        except requests.RequestException as e:
            note_fail("pollinations", type(e).__name__)
            time.sleep(15)
            continue
        if r.ok and r.headers.get("content-type", "").startswith("image"):
            fit_image(r.content, out, size)
            return True
        note_fail("pollinations", f"HTTP {r.status_code}")
        time.sleep(min(60, 25 * (a + 1)))
    return False


def pexels_photo(query, out, size=(1920, 1080)):
    if not PEXELS_KEY or not query:
        return False
    r = requests.get("https://api.pexels.com/v1/search", headers={"Authorization": PEXELS_KEY},
                     params={"query": query, "per_page": 15, "orientation": "landscape"}, timeout=30)
    if not r.ok or not r.json().get("photos"):
        return False
    qw = norm_words(query)
    ph = r.json()["photos"]
    good = [x for x in ph if qw & norm_words(x.get("alt") or "") and not unreal(x.get("alt") or "", query)]  # the photo's own description must mention the thing
    if not good:
        return False
    fit_image(requests.get(good[0]["src"]["large2x"], timeout=60).content, out, size)
    return True


VERIFY = {"n": 0, "off": os.environ.get("VERIFY_IMAGES", "1") == "0", "no": 0, "slow": 0}


def verify_image(path, subject):
    """Ask Gemini to LOOK at the picture: does it clearly show this subject? (True when unsure or when the check is unavailable.)"""
    if VERIFY["off"] or not GEMINI_KEY or not subject or VERIFY["n"] >= int(os.environ.get("VERIFY_MAX", "100")) or not llm_optional_ok():
        return True
    try:
        t_v = time.time()
        im = Image.open(path).convert("RGB")
        im.thumbnail((640, 640))
        buf = io.BytesIO()
        im.save(buf, "JPEG", quality=80)
        VERIFY["n"] += 1
        txt, _t = gemini(f'Look at this picture. Is "{subject}" clearly the main thing shown, as a REAL photograph (not a different animal, object or place that merely looks similar)? '
                         "Answer NO if the picture is a cartoon, animation, 3D render, drawing, painting, toy, statue, sculpture, carving or mural, unless the subject itself is such a thing. "
                         "Answer with one word: YES or NO.", temperature=0.0, image=base64.b64encode(buf.getvalue()).decode(), optional=True)
        if time.time() - t_v > 25:
            VERIFY["slow"] += 1
            if VERIFY["slow"] >= 2:
                VERIFY["off"] = True
                log("picture checks switched off: Gemini answers too slowly")
        ok = not txt.strip().upper().startswith("NO")
        if not ok:
            VERIFY["no"] += 1
            log(f"  picture rejected by vision check (not '{subject}')")
        return ok
    except Exception as e:  # noqa
        log("  vision check unavailable:", str(e)[:80])
        VERIFY["n"] += 10
        return True


BAD_TAGS = {"man", "woman", "people", "girl", "boy", "child", "children", "person", "portrait", "model", "baby", "couple", "family",
            "face", "lady", "men", "women", "kid", "kids", "student", "crowd", "wedding", "bride", "text", "logo"}


UNREAL_RE = re.compile(r"\b(cartoon\w*|animat\w*|3d|render\w*|cgi|illustrat\w*|vector|clipart|clip art|drawing|sketch|painting|statue\w*|sculpt\w*|figurine\w*|toy|toys|"
                       r"mascot\w*|emoji|comic\w*|anime|pixar|disney|lego|puppet\w*|doll|dolls|miniature\w*|plush|monument\w*|carving\w*|idol|idols|mural\w*|graffiti|motion graphic\w*|"
                       r"stock footage animation|loop|looping|abstract)\b", re.I)


def unreal(text, query=""):
    """True when a stock result's tags / title / slug say it is a cartoon, animation, 3D render, statue, toy... (unless the thing we search for IS such a thing)."""
    t = (text or "").replace("-", " ").replace("_", " ")
    hits = {m.group(0).lower() for m in UNREAL_RE.finditer(t)}
    if not hits:
        return False
    q = (query or "").lower()
    return not all(h in q for h in hits)


GREEN_TAGS = {"green screen", "greenscreen", "chroma", "chroma key", "chromakey", "green background", "alpha", "transparent", "overlay"}


def green_frac(img):
    """Share of pixels that look like a chroma-key green screen (0..1)."""
    np = _np()
    a = np.asarray(img.convert("RGB").resize((96, 54)), dtype=np.int16)
    r, g, b = a[..., 0], a[..., 1], a[..., 2]
    m = (g > 110) & (g > r * 1.45) & (g > b * 1.35) & (r < 140)
    return float(m.mean())


def tags_of(h):
    return {x.strip().lower() for x in h.get("tags", "").split(",")}


def first_frame_ok(path):
    """True if the clip's frames (start, middle) are not a green screen."""
    try:
        d = ffprobe_dur(path)
        for ts in (0.3, max(0.4, d / 2)):
            raw = subprocess.run(["ffmpeg", "-v", "error", "-ss", f"{ts:.2f}", "-i", str(path), "-frames:v", "1", "-vf", "scale=192:108",
                                  "-f", "rawvideo", "-pix_fmt", "rgb24", "-"], capture_output=True, timeout=60).stdout
            if len(raw) == 192 * 108 * 3 and green_frac(Image.frombytes("RGB", (192, 108), raw)) > 0.18:
                return False
    except Exception:  # noqa
        pass
    return True


def _stems(txt):
    stop = {"the", "and", "with", "from", "into", "over", "for", "its"}
    return {w[:4] for w in re.findall(r"[a-z]+", (txt or "").lower()) if len(w) > 2 and w not in stop}


def _clip_judge(path, query):
    """2 = the clip shows the subject doing the action, 1 = right subject, action unclear, 0 = wrong subject.
    Gemini looks at three frames of the clip side by side (a still frame alone cannot show 'running')."""
    if VERIFY["off"] or not GEMINI_KEY or VERIFY["n"] >= int(os.environ.get("VERIFY_MAX", "300")):
        return 1
    try:
        d = ffprobe_dur(path)
        frames = []
        for f_ in (0.2, 0.5, 0.8):
            raw = subprocess.run(["ffmpeg", "-v", "error", "-ss", f"{max(0.1, d * f_):.2f}", "-i", str(path), "-frames:v", "1", "-vf", "scale=384:216",
                                  "-f", "rawvideo", "-pix_fmt", "rgb24", "-"], capture_output=True, timeout=60).stdout
            if len(raw) == 384 * 216 * 3:
                frames.append(Image.frombytes("RGB", (384, 216), raw))
        if not frames:
            return 1
        strip = Image.new("RGB", (384 * len(frames), 216))
        for k, fr_ in enumerate(frames):
            strip.paste(fr_, (384 * k, 0))
        buf = io.BytesIO()
        strip.save(buf, "JPEG", quality=80)
        VERIFY["n"] += 1
        txt, _t = gemini(f'These {len(frames)} frames (left to right) come from ONE stock video clip. We need a clip of: "{query}". '
                         "The clip must be REAL live-action camera footage. Answer NO if it is a cartoon, animation, 3D render, toy, puppet, statue, sculpture, drawing or any other non-real imitation (unless the query itself asks for that). "
                         "Answer with exactly one word: MATCH (the clip shows that subject doing that action), SUBJECT (right subject but the action is different or unclear), or NO (a different subject or not real footage).",
                         temperature=0.0, image=base64.b64encode(buf.getvalue()).decode())
        t_ = txt.strip().upper()
        return 2 if t_.startswith("MATCH") else 0 if t_.startswith("NO") else 1
    except Exception as e:  # noqa
        log("  clip check unavailable:", str(e)[:80])
        VERIFY["n"] += 10
        return 1


def _download_clip(url, out, max_mb=60):
    with requests.get(url, stream=True, timeout=90) as rr:
        rr.raise_for_status()
        n = 0
        with open(out, "wb") as f:
            for chunk in rr.iter_content(1 << 20):
                n += len(chunk)
                if n > max_mb << 20:
                    raise RuntimeError("clip too big")
                f.write(chunk)
    return Path(out).exists() and Path(out).stat().st_size > 20000


def _clip_cands_pixabay(query):
    qs_ = _stems(query)
    subj = _stems(query.split()[0]) if query.split() else set()
    res, seen = [], set()
    for q in [query[:90]] + ([query.split()[0]] if len(query.split()) > 1 else []):
        r = requests.get("https://pixabay.com/api/videos/", params={"key": PIXABAY_KEY, "q": q, "per_page": 30, "safesearch": "true"}, timeout=30)
        if not r.ok:
            raise RuntimeError(f"Pixabay video HTTP {r.status_code}")
        for h in r.json().get("hits", []):
            if h.get("id") in seen or h.get("duration", 0) < 3 or ((BAD_TAGS | GREEN_TAGS) & tags_of(h)) or "green" in h.get("tags", "").lower() or unreal(h.get("tags", ""), query):
                continue
            seen.add(h.get("id"))
            tg = _stems(h.get("tags", ""))
            if subj and not (subj & tg):
                continue  # the subject itself must be tagged
            v = h.get("videos", {})
            pick = next((v[k] for k in ("medium", "large", "small") if v.get(k, {}).get("url")), None)
            if pick:
                res.append((len(qs_ & tg), pick["url"]))
    return res


def _clip_cands_pexels(query):
    if not PEXELS_KEY:
        return []
    qs_ = _stems(query)
    subj = _stems(query.split()[0]) if query.split() else set()
    r = requests.get("https://api.pexels.com/videos/search", headers={"Authorization": PEXELS_KEY},
                     params={"query": query, "per_page": 20, "orientation": "landscape"}, timeout=30)
    res = []
    if not r.ok:
        return res
    for v in r.json().get("videos", []):
        slug_txt = (v.get("url") or "").rstrip("/").split("/")[-1].replace("-", " ")
        if unreal(slug_txt, query):
            continue
        slug = _stems(slug_txt)
        files = [f for f in v.get("video_files", []) if f.get("file_type") == "video/mp4" and (f.get("width") or 0) >= 1280]
        if v.get("duration", 0) >= 3 and files and (not subj or subj & slug):
            res.append((len(qs_ & slug), sorted(files, key=lambda x: x["width"])[0]["link"]))
    return res


def find_clip(query, out):
    """Real stock footage of exactly the subject + action that is being narrated ('lion walking' is not 'lion running').
    Candidates from Pixabay and Pexels are ranked by tags, downloaded, and Gemini checks three frames of each."""
    query = (query or "").strip()
    if not query:
        return False
    cands = []
    for fn, ok_ in ((_clip_cands_pixabay, bool(PIXABAY_KEY)), (_clip_cands_pexels, bool(PEXELS_KEY))):
        if ok_:
            try:
                cands += fn(query)
            except Exception as e:  # noqa
                log(f"  clip search {fn.__name__} failed:", type(e).__name__, str(e)[:80])
    cands.sort(key=lambda x: -x[0])
    best, tested = None, 0
    for _sc, url in cands[:8]:
        if tested >= 5:
            break
        tmp = Path(str(out) + f".c{tested}.mp4")
        try:
            if not (_download_clip(url, tmp) and first_frame_ok(tmp)):
                tmp.unlink(missing_ok=True)
                continue
        except Exception:  # noqa
            tmp.unlink(missing_ok=True)
            continue
        tested += 1
        lvl = _clip_judge(tmp, query)
        if lvl == 0:
            tmp.unlink(missing_ok=True)
            continue
        if best is None or lvl > best[0]:
            if best:
                best[1].unlink(missing_ok=True)
            best = (lvl, tmp)
        else:
            tmp.unlink(missing_ok=True)
        if lvl == 2:
            break
    if best:
        best[1].replace(out)
        log(f"  clip for '{query}': {'exact action' if best[0] == 2 else 'right subject'}")
        return True
    log(f"  no suitable clip for '{query}'")
    return False


def query_from_prompt(prompt):
    """Short English search words taken from an AI picture prompt (first clause, without filler words)."""
    c = re.split(r"[,;.]", prompt)[0].lower().replace("\u2019s", "").replace("'s", "")
    c = re.sub(r"\b(a|an|the|of|at|in|on|with|during|over|under|night|day|close-up|closeup|wide|shot|photo|picture|image|view|dramatic|cinematic|realistic|beautiful|large|giant|single|detailed|glowing)\b", " ", c)
    w = [x for x in re.findall(r"[a-z]+", c)]
    return " ".join(w[:3])


def pixabay_photo(query, out, size=(1920, 1080), kind="photo"):
    """REAL photo of the named thing from Pixabay (free key, no daily image limit, commercial use allowed, no people)."""
    if not PIXABAY_KEY or not query:
        return False
    hits = []
    qs = [query[:90]]
    if len(query.split()) > 1:
        qs.append(query.split()[-1])  # last word is usually the thing itself
    for q in qs:
        for it in (("photo",) if kind == "photo" else ("all",)):
            r = requests.get("https://pixabay.com/api/", params={"key": PIXABAY_KEY, "q": q, "image_type": it,
                                                                  "orientation": "horizontal" if kind != "card" else "all",
                                                                  "min_width": 1000 if kind != "card" else 400, "safesearch": "true",
                                                                  "per_page": 30, "order": "popular"}, timeout=30)
            if not r.ok:
                raise RuntimeError(f"Pixabay HTTP {r.status_code}")
            hits = [h for h in r.json().get("hits", []) if not ((BAD_TAGS | GREEN_TAGS) & tags_of(h))
                    and "green" not in h.get("tags", "").lower() and not unreal(h.get("tags", ""), query)]
            if hits:
                break
        if hits:
            break
    if not hits:
        return False
    qw = norm_words(query)
    scored = sorted(hits, key=lambda h: -len(qw & {w for t in tags_of(h) for w in norm_words(t)}))
    best = len(qw & {w for t in tags_of(scored[0]) for w in norm_words(t)})
    if best == 0:
        return False  # no picture is even tagged with the thing: better no picture than a wrong one
    top = [h for h in scored if len(qw & {w for t in tags_of(h) for w in norm_words(t)}) == best][:8]
    random.shuffle(top)
    nv = 0
    for h in top[:4]:
        data = requests.get(h.get("largeImageURL") or h["webformatURL"], timeout=60).content
        try:
            if kind == "photo" and green_frac(Image.open(io.BytesIO(data))) > 0.22:
                log("  photo rejected (green screen), trying next")
                continue
        except Exception:  # noqa
            continue
        fit_image(data, out, size)
        nv += 1
        if kind == "photo" and nv <= 2 and not verify_image(out, query):
            continue
        return True
    return False


LOCAL_SD = {"pipe": None, "dead": os.environ.get("LOCAL_SD", "1") == "0", "n": 0}


def img_local_sd(prompt, out, size, kind="photo"):
    """Unlimited free AI pictures made on the GitHub runner itself (SD-Turbo on CPU, ~20-60 s per picture, no quota, no key)."""
    cap = int(os.environ.get("LOCAL_SD_MAX", "30"))
    if CF_STATE["dead"] or not CF_ACCOUNTS:  # the cloud picture quota is used up: the runner makes more pictures itself (the 125-minute time guard still stops it)
        cap = max(cap, int(os.environ.get("LOCAL_SD_EMERGENCY", "90")))
    if LOCAL_SD["dead"] or LOCAL_SD["n"] >= cap:
        return False
    try:
        import torch
        if LOCAL_SD["pipe"] is None:
            from diffusers import AutoPipelineForText2Image
            log("loading local SD-Turbo model (first time ~2 GB download)...")
            torch.set_num_threads(max(1, os.cpu_count() or 2))
            pipe = AutoPipelineForText2Image.from_pretrained("stabilityai/sd-turbo", torch_dtype=torch.float32, variant="fp16",
                                                             low_cpu_mem_usage=True)
            pipe.set_progress_bar_config(disable=True)
            try:
                pipe.enable_attention_slicing()
            except Exception:  # noqa
                pass
            LOCAL_SD["pipe"] = pipe
        w, h = (512, 512) if kind in ("card", "obj") else (768, 432)
        t0 = time.time()
        img = LOCAL_SD["pipe"](prompt=prompt[:300], num_inference_steps=2, guidance_scale=0.0, width=w, height=h).images[0]
        LOCAL_SD["n"] += 1
        if LOCAL_SD["n"] <= 3 or LOCAL_SD["n"] % 10 == 0:
            log(f"  local picture {LOCAL_SD['n']} made in {time.time() - t0:.0f}s")
        buf = io.BytesIO()
        img.save(buf, "PNG")
        fit_image(buf.getvalue(), out, size)
        return True
    except Exception as e:  # noqa
        LOCAL_SD["dead"] = True
        note_fail("local-sd", f"{type(e).__name__}: {str(e)[:160]}")
        log("local SD-Turbo unavailable:", type(e).__name__, str(e)[:200])
        return False


STYLE_OBJ = ("single isolated object, centered, whole object visible, plain pure white background, studio product photo, "
             "soft even light, sharp, no shadow, no text, no watermark")


IMG_CREDITS = []


WIKI_UA = {"User-Agent": "story-video-bot/1.0 (educational video project; https://github.com)"}


BAD_TITLE = ("map", "diagram", "logo", "flag", "stamp", "drawing", "svg", "icon", "chart", "graph", "coat of arms", "poster", "cover", "screenshot",
             "illustration", "painting", "skeleton", "locator", "location", "plan of", "scheme", "emblem", "signature", "portrait of",
             "engraving", "woodcut", "lithograph", "etching", "sketch", "print ", "illustrated", "cartoon", "clipart", "caricature", "drawn", "manuscript", "newspaper", "book ")


OK_LIC = ("cc by", "cc0", "public domain", "pd", "cc-by", "attribution", "gfdl", "no restrictions")


def _lic_ok(meta):
    lic = (meta.get("LicenseShortName", {}).get("value") or "").lower()
    if not lic:
        return False
    if "nc" in lic.split() or "-nc" in lic or " nc" in lic or "nd" in lic.split() or "-nd" in lic:
        return False
    return any(x in lic for x in OK_LIC)


def _strip_html(t):
    return re.sub(r"\s+", " ", re.sub(r"<[^>]+>", "", t or "")).strip()


def wiki_real_photo(query, out, size):
    """Find a REAL, openly licensed photo of exactly this thing (Wikipedia article lead image, else Wikimedia Commons search)."""
    q = (query or "").strip()
    if not q:
        return False
    cands = []  # (url, title, author, license, page)
    try:
        r = requests.get("https://en.wikipedia.org/w/api.php", headers=WIKI_UA, timeout=25, params={
            "action": "query", "format": "json", "generator": "search", "gsrsearch": q, "gsrlimit": 4, "prop": "pageimages|info",
            "piprop": "original", "inprop": "url"})
        pages = sorted((r.json().get("query", {}) or {}).get("pages", {}).values(), key=lambda x: x.get("index", 99))
        for pg in pages:
            o = pg.get("original") or {}
            tw_, qw_ = norm_words(pg.get("title", "")), norm_words(q)
            if tw_ and qw_ and not (tw_ <= qw_ or qw_ <= tw_ or len(tw_ & qw_) >= max(1, min(len(tw_), len(qw_)) - 0)):
                continue  # article is about something else (e.g. "lion and rabbit" must not give the Miniature Lion Lop rabbit breed)
            if o.get("source") and (o.get("width") or 0) >= 1000 and (o.get("width") or 1) / (o.get("height") or 1) >= 1.15 \
                    and o["source"].lower().split("?")[0].endswith((".jpg", ".jpeg", ".png")) and not any(b in o["source"].lower() for b in BAD_TITLE) and not unreal(o["source"].rsplit("/", 1)[-1], q) and not unreal(pg.get("title", ""), q):
                cands.append((o["source"], pg.get("title", q), "", "see Wikipedia", pg.get("fullurl", "")))
    except Exception as e:  # noqa
        log("  wikipedia lookup failed:", type(e).__name__)
    try:
        r = requests.get("https://commons.wikimedia.org/w/api.php", headers=WIKI_UA, timeout=25, params={
            "action": "query", "format": "json", "generator": "search", "gsrsearch": q + " filetype:bitmap", "gsrnamespace": 6, "gsrlimit": 12,
            "prop": "imageinfo", "iiprop": "url|extmetadata|mime|size", "iiurlwidth": 1920})
        pages = sorted((r.json().get("query", {}) or {}).get("pages", {}).values(), key=lambda x: x.get("index", 99))
        for pg in pages:
            ii = (pg.get("imageinfo") or [{}])[0]
            title = pg.get("title", "")
            meta = ii.get("extmetadata", {})
            if ii.get("mime") not in ("image/jpeg", "image/png") or (ii.get("width") or 0) < 1400 or (ii.get("width") or 1) / (ii.get("height") or 1) < 1.3:
                continue
            if any(b in title.lower() for b in BAD_TITLE) or not _lic_ok(meta) or unreal(title, q):
                continue
            if not (norm_words(title) & norm_words(q)):
                continue  # the file name must share a word with what the narrator talks about
            cands.append((ii.get("thumburl") or ii.get("url"), title, _strip_html(meta.get("Artist", {}).get("value")),
                          meta.get("LicenseShortName", {}).get("value", ""), ii.get("descriptionurl", "")))
    except Exception as e:  # noqa
        log("  commons lookup failed:", type(e).__name__)
    for url, title, author, lic, page in cands[:6]:
        try:
            data = requests.get(url, headers=WIKI_UA, timeout=60).content
            im = Image.open(io.BytesIO(data))
            if im.width < 900 or green_frac(im) > 0.22:
                continue
            fit_image(data, out, size)
            IMG_CREDITS.append(f"{title.replace('File:', '')[:60]} — {author[:40] or 'Wikimedia'} ({lic or 'open licence'}) {page}".strip())
            log(f"  real photo found on Wikimedia for '{q}': {title[:50]}")
            return True
        except Exception:  # noqa
            continue
    return False


EN_CACHE = {}


def english_search(txt):
    """Every picture search runs in ENGLISH ('शेर' -> 'lion'): Hindi words are translated once (cached); anything non-Latin that cannot be translated is dropped."""
    txt = (txt or "").strip()
    if not txt or txt.isascii():
        return txt
    if txt in EN_CACHE:
        return EN_CACHE[txt]
    en = ""
    if GEMINI_KEY:
        try:
            t, _x = gemini(f'Translate this to the plain English words you would type into an image search to find a photo of exactly that thing (1-3 words, no punctuation): "{txt}"', temperature=0.0)
            en = re.sub(r"[^A-Za-z ]", " ", t).strip()[:50]
        except Exception:  # noqa
            en = ""
    EN_CACHE[txt] = en
    return en


def gen_image(prompt, out, kind="photo", fallback_query="", query="", entity="", bg="", ai_only=False, refs=()):
    if ai_only:  # true-story cast pictures: AI only, built from the story bible (see CAST)
        return gen_image_cast(prompt, out, refs)
    query, entity, fallback_query = english_search(query), english_search(entity), english_search(fallback_query)
    suffix = {"photo": STYLE_PHOTO, "card": STYLE_CARD, "thumb": STYLE_THUMB, "obj": STYLE_OBJ}[kind]
    if kind == "obj" and bg == "green":
        suffix = suffix.replace("plain pure white background", "plain flat bright green background")
    size = (1080, 1080) if kind in ("card", "obj") else (1920, 1080)
    full = f"{prompt}, {suffix}" + (f", {ANATOMY}" if kind in ("photo", "thumb") else "")
    dims = {"photo": (1344, 756), "thumb": (1344, 756), "card": (512, 512), "obj": (512, 512)}[kind]
    chain = [("cloudflare", lambda: img_cloudflare(full, out, size, dims))]
    rq = query or fallback_query or query_from_prompt(prompt)
    if kind in ("photo", "thumb") and rq and os.environ.get("REAL_PHOTOS") != "0":
        # REAL free picture of the exact subject first: the named place/animal/thing from Wikipedia & Commons, then stock photos; AI is the last resort
        real = []
        if os.environ.get("REAL_WIKI", "1") != "0" and kind == "photo":
            real.append(("wikimedia", lambda: wiki_real_photo(entity or rq, out, size)))
        if PIXABAY_KEY:
            real.append(("pixabay", lambda: pixabay_photo(rq, out, size)))
        if kind == "photo":
            real.append(("pexels-real", lambda: pexels_photo(rq, out, size)))
        chain = real + chain
    chain.append(("local-sd", lambda: img_local_sd(prompt.split(", no text")[0] + ", " + {"photo": "a real smartphone photo, natural light, real skin texture",
                                                  "thumb": "ultra dramatic hero shot, vivid, highly detailed", "card": "polished digital illustration, vibrant",
                                                  "obj": "single isolated object on a plain white background, studio photo"}[kind], out, size, kind)))
    if ALLOW_POLLI:
        chain.append(("pollinations", lambda: img_pollinations(full, out, size)))
    if PIXABAY_KEY:  # last resort when the AI quota is used up: a real photo of the main thing in the prompt
        chain.append(("pixabay-fallback", lambda: pixabay_photo(query or fallback_query or query_from_prompt(prompt), out, size, kind)))
    if kind in ("photo", "thumb"):
        chain.append(("pexels-photo", lambda: pexels_photo(fallback_query or prompt[:60], out, size)))
    subj = entity or rq
    for name, fn in chain:
        try:
            if fn() and Path(out).exists():
                if name in ("wikimedia", "pexels-real") and kind == "photo" and not verify_image(out, subj):
                    Path(out).unlink(missing_ok=True)
                    continue
                if kind == "photo" and name in ("cloudflare", "local-sd", "pollinations"):
                    phone_look(out)
                return True
        except Exception as e:  # noqa
            note_fail(name, type(e).__name__)
            log(f"  image source {name} failed: {type(e).__name__}: {str(e)[:120]}")
    return False


SR = 44100


MOOD_MAP = {  # default mood when the script does not give one
    "earth_formation": "epic", "solar_system": "space", "stars_universe": "space", "insects": "life",
    "wild_animals": "tense", "ocean_life": "wonder", "forests_plants": "calm", "human_evolution": "mystery",
    "natural_phenomena": "epic", "extinct_life": "tense", "ecosystems": "life", "animal_senses": "wonder",
}


MOODS = {
    "mystery": dict(scale=[0, 2, 3, 5, 7, 8, 10], bpm=60, prog=[0, 5, 3, 6], bright=3, arp="bell", drum=None),
    "epic": dict(scale=[0, 2, 3, 5, 7, 8, 10], bpm=80, prog=[0, 5, 3, 4], bright=7, arp=None, drum="boom"),
    "wonder": dict(scale=[0, 2, 4, 6, 7, 9, 11], bpm=72, prog=[0, 4, 5, 3], bright=4, arp="pluck", drum=None),
    "calm": dict(scale=[0, 2, 4, 5, 7, 9, 11], bpm=60, prog=[0, 3, 4, 0], bright=3, arp="soft", drum=None),
    "tense": dict(scale=[0, 1, 3, 5, 7, 8, 10], bpm=92, prog=[0, 1, 0, 6], bright=5, arp=None, drum="heart"),
    "life": dict(scale=[0, 2, 4, 5, 7, 9, 11], bpm=92, prog=[0, 5, 3, 4], bright=4, arp="pluck", drum="shaker"),
    "space": dict(scale=[0, 2, 3, 5, 7, 9, 10], bpm=54, prog=[0, 3, 5, 2], bright=3, arp="shimmer", drum=None),
}


def _np():
    import numpy as np
    return np


def _filt(x, kind, f, order=2):
    from scipy import signal
    np = _np()
    nyq = SR / 2
    if kind == "bp":
        sos = signal.butter(order, [max(20, f[0]) / nyq, min(nyq * 0.95, f[1]) / nyq], btype="band", output="sos")
    else:
        sos = signal.butter(order, min(nyq * 0.95, f) / nyq, btype=kind, output="sos")
    return signal.sosfilt(sos, x).astype(np.float32)


def _decay(n, k):
    np = _np()
    return np.exp(-np.arange(n) / SR * k).astype(np.float32)


def sfx_impact(gain=1.0, dur=1.3):
    np = _np()
    n = int(dur * SR)
    t = np.arange(n, dtype=np.float32) / SR
    f = 42 + 120 * np.exp(-t * 20)
    ph = 2 * np.pi * np.cumsum(f) / SR
    body = np.sin(ph) * np.exp(-t * 4.2)
    burst = _filt(np.random.randn(n).astype(np.float32), "lowpass", 900) * np.exp(-t * 26) * 0.9
    crack = _filt(np.random.randn(n).astype(np.float32), "highpass", 2500) * np.exp(-t * 60) * 0.25
    return (body * 0.95 + burst + crack) * gain


def write_wav(path, x):
    import wave
    np = _np()
    pcm = (np.clip(np.nan_to_num(x), -1, 1) * 32000).astype(np.int16)
    with wave.open(str(path), "wb") as w:
        w.setnchannels(1)
        w.setsampwidth(2)
        w.setframerate(SR)
        w.writeframes(pcm.tobytes())


def midi_hz(m):
    return 440.0 * 2 ** ((m - 69) / 12)


def _pad_note(freq, dur, bright):
    np = _np()
    n = int(dur * SR)
    t = np.arange(n, dtype=np.float32) / SR
    y = np.zeros(n, dtype=np.float32)
    for det in (0.996, 1.004):
        for h in range(1, bright + 1):
            y += np.sin(2 * np.pi * freq * det * h * t) / (h ** 1.25)
    a, r = min(1.6, dur * 0.35), min(1.8, dur * 0.4)
    env = np.minimum(1, t / a) * np.minimum(1, (dur - t) / r)
    return y * env * 0.11


def _pluck(freq, kind):
    np = _np()
    dur = {"bell": 2.6, "pluck": 1.0, "soft": 1.6, "shimmer": 2.2}[kind]
    n = int(dur * SR)
    t = np.arange(n, dtype=np.float32) / SR
    if kind == "bell":
        y = (np.sin(2 * np.pi * freq * t) + 0.5 * np.sin(2 * np.pi * freq * 2.76 * t) + 0.3 * np.sin(2 * np.pi * freq * 5.4 * t))
        y *= np.exp(-t * 1.8)
    elif kind == "pluck":
        y = (np.sin(2 * np.pi * freq * t) + 0.35 * np.sin(2 * np.pi * freq * 2 * t) + 0.15 * np.sin(2 * np.pi * freq * 3 * t))
        y *= np.exp(-t * 5.5)
    elif kind == "soft":
        y = np.sin(2 * np.pi * freq * t) * np.minimum(1, t / 0.05) * np.exp(-t * 2.2)
    else:
        y = (np.sin(2 * np.pi * freq * 2 * t) + 0.4 * np.sin(2 * np.pi * freq * 3.01 * t)) * np.minimum(1, t / 0.4) * np.exp(-t * 1.5)
    return (y * 0.16).astype(np.float32)


def _drum_hit(kind):
    np = _np()
    if kind == "boom":
        return sfx_impact(0.5, 1.0) * 0.8
    if kind == "heart":
        a = sfx_impact(0.38, 0.55)
        b = np.zeros(int(0.55 * SR), dtype=np.float32)
        s = int(0.22 * SR)
        b[s:] += sfx_impact(0.26, 0.55)[:len(b) - s]
        return a[:len(b)] + b
    n = int(0.09 * SR)  # shaker
    return _filt(np.random.randn(n).astype(np.float32), "highpass", 6000) * _decay(n, 45) * 0.22


MUSIC_STYLES = {
    "bhairav_flute": dict(tags=["mystery", "calm", "epic"], scale=[0, 1, 4, 5, 7, 8, 11], bpm=64, prog=[0, 3, 0, 4], pad="warm", arp=None, lead="flute", drum=None, drone=True),
    "yaman_dawn": dict(tags=["wonder", "calm", "life"], scale=[0, 2, 4, 6, 7, 9, 11], bpm=70, prog=[0, 4, 5, 3], pad="glass", arp="pluck", lead="flute", drum=None, drone=True),
    "dark_strings": dict(tags=["tense", "mystery"], scale=[0, 1, 3, 5, 7, 8, 10], bpm=84, prog=[0, 5, 0, 6], pad="strings", arp=None, lead=None, drum="heart", drone=False),
    "cinematic_epic": dict(tags=["epic", "tense"], scale=[0, 2, 3, 5, 7, 8, 10], bpm=78, prog=[0, 5, 3, 4], pad="strings", arp="bell", lead=None, drum="boom", drone=False),
    "space_glass": dict(tags=["space", "wonder"], scale=[0, 2, 3, 5, 7, 9, 10], bpm=54, prog=[0, 3, 5, 2], pad="glass", arp="shimmer", lead=None, drum=None, drone=True),
    "marimba_nature": dict(tags=["life", "wonder", "calm"], scale=[0, 2, 4, 5, 7, 9, 11], bpm=96, prog=[0, 5, 3, 4], pad="warm", arp="marimba", lead=None, drum="shaker", drone=False),
    "piano_calm": dict(tags=["calm", "wonder", "mystery"], scale=[0, 2, 4, 5, 7, 9, 11], bpm=62, prog=[0, 3, 4, 0], pad="warm", arp="piano", lead=None, drum=None, drone=False),
    "choir_mystery": dict(tags=["mystery", "epic", "space"], scale=[0, 2, 3, 5, 7, 8, 10], bpm=58, prog=[0, 5, 3, 6], pad="choir", arp="bell", lead=None, drum=None, drone=False),
    "tabla_journey": dict(tags=["life", "epic", "wonder"], scale=[0, 2, 4, 5, 7, 9, 10], bpm=100, prog=[0, 3, 0, 4], pad="warm", arp=None, lead="flute", drum="tabla", drone=True),
    "ambient_drone": dict(tags=["space", "calm", "mystery"], scale=[0, 2, 4, 7, 9, 11, 12], bpm=50, prog=[0, 2, 4, 2], pad="drone", arp="shimmer", lead=None, drum=None, drone=True),
    "pulse_tension": dict(tags=["tense", "epic"], scale=[0, 1, 3, 5, 6, 8, 10], bpm=104, prog=[0, 1, 0, 5], pad="strings", arp="pluck", lead=None, drum="heart", drone=False),
    "folk_pluck": dict(tags=["mystery", "life", "tense"], scale=[0, 2, 3, 5, 7, 8, 10], bpm=88, prog=[0, 6, 5, 6], pad="warm", arp="pluck", lead=None, drum="shaker", drone=True),
    "sitar_dusk": dict(tags=["mystery", "calm", "life"], scale=[0, 1, 3, 5, 7, 8, 10], bpm=72, prog=[0, 5, 0, 3], pad="glass", arp="sitar", lead="flute", drum=None, drone=True),
}


MUSIC_USED = ["-"]


def _tone_env(n, dur, a, r):
    np = _np()
    t = np.arange(n, dtype=np.float32) / SR
    return np.minimum(1, t / max(0.01, a)) * np.minimum(1, np.maximum(0, (dur - t)) / max(0.01, r)), t


def _strings_note(freq, dur):
    np = _np()
    n = int(dur * SR)
    env, t = _tone_env(n, dur, min(1.2, dur * 0.4), min(1.6, dur * 0.4))
    y = np.zeros(n, dtype=np.float32)
    tv = t + 0.0007 * np.sin(2 * np.pi * 5.2 * t)
    for det in (0.994, 1.0, 1.006):
        for h in range(1, 10):
            y += np.sin(2 * np.pi * freq * det * h * tv) / (h ** 1.05)
    return y * env * 0.042


def _choir_note(freq, dur):
    np = _np()
    n = int(dur * SR)
    env, t = _tone_env(n, dur, min(1.0, dur * 0.4), min(1.5, dur * 0.4))
    y = np.zeros(n, dtype=np.float32)
    tv = t + 0.0009 * np.sin(2 * np.pi * 4.6 * t)
    for h in range(1, 15):
        fh = freq * h
        wgt = math.exp(-((fh - 700) / 260) ** 2) + 0.7 * math.exp(-((fh - 1150) / 300) ** 2) + 0.3 * math.exp(-((fh - 2600) / 500) ** 2)
        if wgt > 0.02:
            y += np.sin(2 * np.pi * fh * tv) * wgt / (h ** 0.5)
    return y * env * 0.05


def _glass_note(freq, dur):
    np = _np()
    n = int(dur * SR)
    env, t = _tone_env(n, dur, min(1.4, dur * 0.4), min(1.8, dur * 0.4))
    y = np.zeros(n, dtype=np.float32)
    for det in (0.997, 1.003):
        y += np.sin(2 * np.pi * freq * det * t) + 0.4 * np.sin(2 * np.pi * freq * 2.0 * det * t) + 0.2 * np.sin(2 * np.pi * freq * 3.01 * det * t)
    return y * env * 0.07


def _drone_note(freq, dur):
    np = _np()
    n = int(dur * SR)
    env, t = _tone_env(n, dur, min(2.2, dur * 0.45), min(2.4, dur * 0.45))
    trem = 0.8 + 0.2 * np.sin(2 * np.pi * 0.17 * t)
    y = np.sin(2 * np.pi * freq * t) + 0.55 * np.sin(2 * np.pi * freq * 1.5 * t) + 0.3 * np.sin(2 * np.pi * freq * 2 * t)
    return y * env * trem * 0.08


def _flute_note(freq, dur):
    np = _np()
    n = int(dur * SR)
    t = np.arange(n, dtype=np.float32) / SR
    vib = 0.006 * np.sin(2 * np.pi * 5.0 * t) * np.minimum(1, t / 0.45)
    ph = 2 * np.pi * np.cumsum(freq * (1 + vib)) / SR
    y = np.sin(ph) + 0.22 * np.sin(2 * ph) + 0.07 * np.sin(3 * ph)
    breath = _filt(np.random.randn(n).astype(np.float32), "bp", (900, 3600)) * 0.10
    env = np.minimum(1, t / 0.09) * np.minimum(1, np.maximum(0, dur - t) / 0.28)
    return ((y + breath) * env * 0.2).astype(np.float32)


def _tanpura_note(freq, dur=2.6):
    np = _np()
    n = int(dur * SR)
    t = np.arange(n, dtype=np.float32) / SR
    y = np.zeros(n, dtype=np.float32)
    for det in (1.0, 1.0025):
        for h in range(1, 15):
            y += np.sin(2 * np.pi * freq * det * h * t) / (h ** 0.62)
    return (y * np.exp(-t * 1.05) * np.minimum(1, t / 0.01) * 0.045).astype(np.float32)


def _marimba_note(freq):
    np = _np()
    n = int(1.1 * SR)
    t = np.arange(n, dtype=np.float32) / SR
    y = np.sin(2 * np.pi * freq * t) * np.exp(-t * 6) + 0.3 * np.sin(2 * np.pi * freq * 4 * t) * np.exp(-t * 15) + 0.1 * np.sin(2 * np.pi * freq * 10 * t) * np.exp(-t * 28)
    return (y * 0.2).astype(np.float32)


def _piano_note(freq):
    np = _np()
    n = int(2.6 * SR)
    t = np.arange(n, dtype=np.float32) / SR
    y = np.zeros(n, dtype=np.float32)
    for h in range(1, 8):
        fh = freq * h * math.sqrt(1 + 0.0004 * h * h)
        y += np.sin(2 * np.pi * fh * t) / (h ** 1.1) * np.exp(-t * (1.6 + 0.8 * h))
    y[:int(0.006 * SR)] += np.random.randn(int(0.006 * SR)).astype(np.float32) * 0.15
    return (y * 0.2).astype(np.float32)


def _sitar_note(freq):
    np = _np()
    n = int(1.6 * SR)
    t = np.arange(n, dtype=np.float32) / SR
    y = np.zeros(n, dtype=np.float32)
    for h in range(1, 13):
        y += np.sin(2 * np.pi * freq * h * t * (1 + 0.0006 * math.sin(h))) / (h ** 0.75) * np.exp(-t * (2.2 + 0.25 * h))
    return (y * 0.13).astype(np.float32)


def _tabla_hit(kind):
    np = _np()
    if kind == "ge":
        n = int(0.5 * SR)
        t = np.arange(n, dtype=np.float32) / SR
        f = 68 + 95 * np.exp(-t * 16)
        return (np.sin(2 * np.pi * np.cumsum(f) / SR) * np.exp(-t * 6.5) * 0.5).astype(np.float32)
    if kind == "tin":
        n = int(0.28 * SR)
        t = np.arange(n, dtype=np.float32) / SR
        return ((np.sin(2 * np.pi * 560 * t) + 0.4 * np.sin(2 * np.pi * 1120 * t)) * np.exp(-t * 22) * 0.2).astype(np.float32)
    n = int(0.16 * SR)  # "na"
    t = np.arange(n, dtype=np.float32) / SR
    return ((np.sin(2 * np.pi * 410 * t) * np.exp(-t * 26) + _filt(np.random.randn(n).astype(np.float32), "highpass", 2500) * np.exp(-t * 60) * 0.3) * 0.22).astype(np.float32)


PAD_FN = {"warm": lambda f, d: _pad_note(f, d, 4), "glass": _glass_note, "strings": _strings_note, "choir": _choir_note, "drone": _drone_note}


def pick_music_style(mood):
    """A different style almost every video: styles that fit the mood, never one of the last three used (remembered in state/)."""
    f = STATE / "music_recent.json"
    try:
        recent = json.loads(f.read_text()) if f.exists() else []
    except Exception:  # noqa
        recent = []
    cands = [k for k, v in MUSIC_STYLES.items() if mood in v["tags"]] or list(MUSIC_STYLES)
    fresh = [k for k in cands if k not in recent[-3:]] or [k for k in MUSIC_STYLES if k not in recent[-3:]] or cands
    k = random.choice(fresh)
    try:
        STATE.mkdir(parents=True, exist_ok=True)
        f.write_text(json.dumps((recent + [k])[-8:]))
    except Exception:  # noqa
        pass
    return k


def make_music(duration, out, mood="wonder"):
    """Original music: one of 13 styles (Indian flute / sitar / tabla, strings, choir, glass, piano, marimba, drone...), different every video."""
    np = _np()
    style = pick_music_style(mood)
    cfg = MUSIC_STYLES[style]
    MUSIC_USED[0] = style
    log(f"music style: {style} (mood {mood})")
    rnd = random.Random()
    root = rnd.choice([38, 40, 41, 43, 45, 46, 48])
    bpm = cfg["bpm"] + rnd.choice([-4, 0, 4])
    beat = 60.0 / bpm
    chord_len = beat * 8
    total = duration + 4
    n = int(total * SR)
    buf = np.zeros(n, dtype=np.float32)
    sc_ = cfg["scale"]
    prog = cfg["prog"][:]
    if rnd.random() < 0.5:
        prog = prog[2:] + prog[:2]

    def semi(k):
        return sc_[k % 7] + 12 * (k // 7)

    def chord_notes(d):
        return [root + semi(d), root + semi(d + 2), root + semi(d + 4), root + 12 + semi(d)]

    def add(sig, t0, gain=1.0):
        a = int(t0 * SR)
        m = min(len(sig), n - a)
        if m > 0 and a >= 0:
            buf[a:a + m] += sig[:m] * gain
    padf = PAD_FN[cfg["pad"]]
    pads = {}
    for d in set(prog):
        notes = chord_notes(d)
        seg = sum(padf(midi_hz(m), chord_len + 1.8) for m in notes)
        bass = _pad_note(midi_hz(notes[0] - 12), chord_len + 1.8, 2) * 1.5
        pads[d] = seg + bass
    t0, k = 0.0, 0
    while t0 < total:
        add(pads[prog[k % len(prog)]], t0)
        t0 += chord_len
        k += 1
    if cfg["drone"]:  # tanpura: Pa - Sa - Sa - low Sa, over and over
        pat = [root + 7 - 12, root, root, root - 12]
        cache = {}
        t0, j = 0.0, 0
        while t0 < total:
            m_ = pat[j % 4]
            if m_ not in cache:
                cache[m_] = _tanpura_note(midi_hz(m_ + 12))
            add(cache[m_], t0, 0.9)
            t0 += beat * 1.6
            j += 1
    if cfg["arp"]:
        a_kind = cfg["arp"]
        step = beat / 2 if a_kind in ("pluck", "marimba", "sitar") else beat
        cache = {}
        t0 = 0.0
        while t0 < total:
            d = prog[int(t0 // chord_len) % len(prog)]
            tones = [x + 12 * rnd.choice([1, 2]) for x in chord_notes(d)[:3]]
            if rnd.random() < (0.6 if a_kind in ("pluck", "marimba", "sitar") else 0.42):
                f = midi_hz(rnd.choice(tones))
                key = round(f, 1)
                if key not in cache:
                    cache[key] = (_marimba_note(f) if a_kind == "marimba" else _piano_note(f) if a_kind == "piano" else _sitar_note(f) if a_kind == "sitar" else _pluck(f, a_kind))
                add(cache[key], t0)
            t0 += step
    if cfg["lead"] == "flute":  # a slow bansuri-like phrase in every second chord
        t0, j = chord_len * 0.5, 0
        while t0 < total - 2:
            seg_end = min(total - 1.5, t0 + chord_len * 0.9)
            d = prog[int(t0 // chord_len) % len(prog)]
            if j % 2 == 0:
                deg = d + rnd.choice([0, 2, 4])
                tt = t0
                while tt < seg_end - beat:
                    dur = beat * rnd.choice([1, 1.5, 2, 3])
                    if rnd.random() < 0.18:
                        tt += beat
                        continue
                    deg = max(0, deg + rnd.choice([-2, -1, 1, 1, 2]))
                    add(_flute_note(midi_hz(root + 12 + semi(deg)), dur + 0.3), tt, 0.85)
                    tt += dur
            t0 += chord_len
            j += 1
    if cfg["drum"]:
        if cfg["drum"] == "tabla":
            pat = ["ge", "na", "tin", "na", "ge", "na", "tin", "na"]
            cache = {k_: _tabla_hit(k_) for k_ in ("ge", "na", "tin")}
            t0, j = chord_len, 0
            while t0 < total:
                if rnd.random() < 0.9:
                    add(cache[pat[j % 8]], t0, 0.7)
                t0 += beat / 2
                j += 1
        else:
            hit = _drum_hit(cfg["drum"])
            step = {"boom": beat * 2, "heart": beat * 2, "shaker": beat / 2}[cfg["drum"]]
            t0 = chord_len
            while t0 < total:
                swell = 0.55 + 0.45 * (0.5 + 0.5 * math.sin(t0 / (chord_len * 2)))
                add(hit, t0, swell)
                t0 += step
    peak = float(np.max(np.abs(buf))) or 1.0
    buf = buf / peak * 0.9
    raw = Path(str(out) + ".raw.wav")
    write_wav(raw, buf)
    run(["ffmpeg", "-y", "-i", raw, "-af",
         "lowpass=f=6200,aecho=0.8:0.85:600|1100:0.26|0.16,"
         f"afade=t=in:d=3,afade=t=out:st={max(1, total - 4):.1f}:d=4,aformat=channel_layouts=stereo", "-t", f"{total:.1f}", out])
    raw.unlink(missing_ok=True)


def rounded_mask(size, r):
    k = 3
    m = Image.new("L", (size[0] * k, size[1] * k), 0)
    ImageDraw.Draw(m).rounded_rectangle([0, 0, size[0] * k - 1, size[1] * k - 1], r * k, fill=255)
    return m.resize(size, Image.LANCZOS)


def glow_sprite(size, color, alpha):
    np = _np()
    c = size / 2.0
    yy, xx = np.mgrid[0:size, 0:size].astype(np.float32)
    d = np.sqrt(((xx - c) / c) ** 2 + ((yy - c) / c) ** 2)
    a = (np.clip(1 - d, 0, 1) ** 1.8 * alpha * 255).astype(np.uint8)
    sp = Image.new("RGBA", (size, size), tuple(color) + (255,))
    sp.putalpha(Image.fromarray(a))
    return sp


def _dom(url):
    try:
        from urllib.parse import urlparse
        d = urlparse(url).netloc.lower()
        return d[4:] if d.startswith("www.") else d
    except Exception:  # noqa
        return ""


def ensure_sources(topic, story=""):
    """Runs after collect_sources: never leave a video without real source text."""
    if len(SRC_PARAS) >= 6:
        return
    try:
        qs = []
        if GEMINI_KEY:
            out = gemini_json_opt(f"Topic / story: {topic}\n{story[:1200]}\nGive 4 short ENGLISH Wikipedia search phrases (people, places, events, studies, concepts) that document the real facts of this. "
                              'Return ONLY JSON: {"queries": ["..."]}', 0.1)
            qs = [str(q).strip() for q in (out.get("queries") or []) if str(q).strip().isascii()][:4]
        if topic and topic.isascii():
            qs.append(topic[:80])
        seen = {x["url"] for x in SRC_LIST}
        for q in qs:
            if len(SRC_LIST) >= 10:
                break
            r = requests.get("https://en.wikipedia.org/w/api.php", headers=WIKI_UA, timeout=25, params={
                "action": "query", "format": "json", "redirects": 1, "generator": "search", "gsrsearch": q, "gsrlimit": 2,
                "prop": "extracts|info", "explaintext": 1, "exsectionformat": "plain", "inprop": "url", "exlimit": "max", "exintro": 1})
            for pg in ((r.json().get("query") or {}).get("pages") or {}).values():
                url = pg.get("fullurl") or ""
                if not url or url in seen:
                    continue
                paras = []
                for para in (pg.get("extract") or "").split("\n"):
                    para = re.sub(r"\s+", " ", para).strip()
                    if 22 <= len(para.split()) <= 160 and sum(c.isascii() and c.isalpha() for c in para) > 0.75 * len(para):
                        paras.append(trim_words(para))
                if not paras:
                    continue
                seen.add(url)
                title = "Wikipedia - " + str(pg.get("title", q))[:70]
                k = len(SRC_LIST) + 1
                SRC_LIST.append({"title": title, "url": url})
                for j, para in enumerate(paras[:5], 1):
                    SRC_PARAS[f"{k}.{j}"] = {"title": title, "url": url, "text": para}
    except Exception as e:  # noqa
        log("ensure_sources failed:", type(e).__name__, str(e)[:100])
    log(f"sources after guarantee step: {len(SRC_LIST)} pages, {len(SRC_PARAS)} paragraphs")


def empty_side(img):
    """'left' or 'right': the half of the picture with less detail / no skin tones, where overlay text will not cover a face or body."""
    np = _np()
    a = np.asarray(img.convert("RGB").resize((128, 72)), np.float32)
    lum = a.mean(2)
    gy, gx = np.gradient(lum)
    en = np.hypot(gx, gy)
    r, g, b = a[..., 0], a[..., 1], a[..., 2]
    skin = ((r > 95) & (g > 40) & (b > 20) & (r > g) & (g > b) & (r - g > 12)).astype(np.float32)
    best, side = 1e9, "right"
    for nm, x0, x1 in (("left", 0, 56), ("right", 72, 128)):
        zone = (slice(20, 68), slice(x0, x1))
        sc_ = float(en[zone].mean() + 0.35 * lum[zone].std() + 40.0 * skin[zone].mean())
        if sc_ < best - (0.0 if nm == "left" else 0.0):
            best, side = sc_, nm
    return side


def build_video(scenes, tdir, kinds=None):
    """One picture / clip per spoken sentence. Between two different pictures one of the zoom transitions is used (none of the last three is used again, every one a little different in length): the next picture grows out of a dot, so the change never
    looks like a cut. Every still picture is in very slow motion all the time, also during the transitions. A picture that stays for several sentences is ONE shot."""
    _np()
    if VIDEO_MODE in ("scroll", "mixed"):  # the other mechanism: a continuous 3D flight over all pictures (mixed: some changes are a glide, some are a transition effect)
        return build_video_scroll(scenes, tdir, mixed=(VIDEO_MODE == "mixed"))
    tdir.mkdir(parents=True, exist_ok=True)
    segs, T = [], 0.0
    for sc in scenes:
        for sh, s0, s1 in _shot_slots(sc):
            clip, img = sh.get("clip"), sh.get("image")
            media = ("clip", str(clip)) if clip else ("img", str(img)) if img else None
            t1 = T + s1
            if segs and (media is None or (media == segs[-1]["media"] and media[0] == "img")):
                segs[-1]["t1"] = t1  # same picture continues (or nothing new to show): the previous shot is simply longer
            else:
                segs.append({"media": media, "clip": clip and str(clip), "img": img and str(img), "t1": t1})
        T += sc["dur"]
    if not segs or any(s["media"] is None for s in segs):
        raise RuntimeError("no picture for the first shot of the video")
    mrnd, last_mode = random.Random(), None
    for s in segs:
        if not s["clip"]:
            s["img"], s["focus"] = _prep_still(s["img"], tdir)
        # push-in and pull-out alternate (sometimes the same twice), like a camera operator would, not the same move on every picture
        s["mode"] = ("pull" if last_mode == "push" else "push") if (last_mode and mrnd.random() < 0.75) else mrnd.choice(["push", "pull"])
        last_mode = s["mode"]
    N = int(round(T * FPS))
    fb, prev = [], 0
    for s in segs[:-1]:  # frame number of every boundary between two shots
        f = max(int(round(s["t1"] * FPS)), prev + 6)
        fb.append(f)
        prev = f
    if fb and fb[-1] > N - 6:
        fb = [min(f, N - 6 * (len(fb) - i)) for i, f in enumerate(fb)]
    bounds = [0] + fb + [N]
    rnd = random.Random()
    hf = []  # half length (frames) of the transition at every boundary: a little different every time, never more than a third of the shorter neighbouring shot
    for k in range(len(fb)):
        lenA, lenB = bounds[k + 1] - bounds[k], bounds[k + 2] - bounds[k + 1]
        half = int(round(TRANSITION_SEC * FPS / 2 * rnd.uniform(0.75, 1.25)))
        hf.append(max(0, min(half, int(0.33 * min(lenA, lenB)))))
    used = []
    body, trans = [], []
    for k, s in enumerate(segs):
        a = bounds[k] + (hf[k - 1] if k > 0 else 0)          # first frame of the shot's own part
        b = bounds[k + 1] - (hf[k] if k < len(fb) else 0)    # frame after its last
        origin = bounds[k] - (hf[k - 1] if k > 0 else 0)     # frame where this shot's own time 0 is
        s["clip_off"] = (a - origin) / FPS
        s["origin"] = origin
        body.append((s, b - a, tdir / f"shot_{k:04d}.mp4"))
        if k < len(fb) and hf[k] > 0:
            nxt = segs[k + 1]
            tauA = (bounds[k + 1] - hf[k] - origin) / FPS    # where A's motion is when the transition starts: it simply carries on
            A = ("still", s["img"], s["focus"], tauA, s["mode"]) if not s["clip"] else ("clip", s["clip"], tauA)
            Bm = ("still", nxt["img"], nxt["focus"], 0.0, nxt["mode"]) if not nxt["clip"] else ("clip", nxt["clip"], 0.0)
            if kinds:
                kind = kinds[len(trans) % len(kinds)]
            else:  # a different effect every time: none of the last three is used again
                kind = rnd.choice([x for x in FX_KINDS if x not in used[-1:]] or FX_KINDS)
            used.append(kind)
            trans.append({"kind": kind, "seed": rnd.randint(0, 10 ** 6), "A": A, "B": Bm, "n": 2 * hf[k], "out": tdir / f"move_{k:04d}.mp4", "k": k})
    from concurrent.futures import ThreadPoolExecutor
    workers = max(1, min(4, os.cpu_count() or 1))
    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(_encode_segment, s, n, p) for s, n, p in body if n > 0]
        futs += [ex.submit(_render_transition, j) for j in trans]
        for k, f in enumerate(futs):
            f.result()
            if k % 20 == 0:
                log(f"video part {k + 1}/{len(futs)} done")
    tmap = {j["k"]: j["out"] for j in trans}
    order = []
    for k, (s, n, p) in enumerate(body):
        if n > 0:
            order.append(p)
        if k in tmap:
            order.append(tmap[k])
    lst = tdir / "shots.txt"
    lst.write_text("".join(f"file '{p.resolve().as_posix()}'\n" for p in order), encoding="utf-8")
    silent = tdir / "silent.mp4"
    run(["ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", lst, "-c", "copy", silent])
    log(f"video built: {len(segs)} shots, {len(trans)} transitions, {N / FPS:.1f}s")
    log("transitions used: " + ", ".join(f"{j['kind']}" for j in trans))
    return silent


def mux_final(silent, voice, music, out, max_mb=None):
    """Voice (only one constant gain) + quiet music that fades in at the start and out at the end. No ducking, no compressor, no processing of the voice."""
    dur = ffprobe_dur(voice)
    g = _voice_gain_db(voice)
    log(f"voice level: constant gain {g:+.1f} dB (the voice itself is untouched)")
    fc = (f"[1:a]aresample=44100,aformat=channel_layouts=stereo,volume={g}dB[v];"
          f"[2:a]aresample=44100,aformat=channel_layouts=stereo,volume={MUSIC_VOLUME},afade=t=in:st=0:d=1.2,afade=t=out:st={max(0.0, dur - 2.5):.2f}:d=2.5[m];"
          "[v][m]amix=inputs=2:duration=first:dropout_transition=0:normalize=0[a]")
    run(["ffmpeg", "-y", "-i", silent, "-i", voice, "-i", music, "-filter_complex", fc,
         "-map", "0:v", "-map", "[a]", "-c:v", "copy", "-c:a", "aac", "-b:a", "192k", "-movflags", "+faststart", "-shortest", out])
    # the full-quality file stays in out/ (GitHub artifact, 3 days). Telegram only takes 50 MB: a smaller copy is made for it, never by lowering the master.
    if max_mb and Path(out).stat().st_size > max_mb * 1024 * 1024:
        log("master is bigger than the Telegram limit: making a smaller Telegram copy (master kept in artifacts)")
        small = Path(str(out).replace("video.mp4", "video_telegram.mp4"))
        kb = int(max(600, (max_mb * 8 * 1024) / dur - 200))
        run(["ffmpeg", "-y", "-i", out, "-c:v", "libx264", "-preset", "slow", "-b:v", f"{kb}k", "-maxrate", f"{int(kb * 1.25)}k",
             "-bufsize", f"{2 * kb}k", "-x264-params", "aq-mode=3", "-c:a", "copy", "-movflags", "+faststart", small])
        MASTER_NOTE[0] = str(small)


MASTER_NOTE = [""]


def grade_photo(im):
    """Punchy colour grade: contrast, saturation, teal shadows / warm highlights."""
    im = ImageOps.autocontrast(im, cutoff=1)
    im = ImageEnhance.Contrast(im).enhance(1.14)
    im = ImageEnhance.Color(im).enhance(1.35)
    im = ImageEnhance.Brightness(im).enhance(1.06)
    lum = im.convert("L")
    shadows = lum.point(lambda v: int(((255 - v) / 255) ** 2 * 70))
    highs = lum.point(lambda v: int((v / 255) ** 2 * 45))
    im = Image.composite(Image.new("RGB", im.size, (0, 110, 150)), im, shadows)
    im = Image.composite(Image.new("RGB", im.size, (255, 170, 70)), im, highs)
    return im


def bloom(im, strength=0.35, radius=26):
    g = ImageEnhance.Brightness(im.filter(ImageFilter.GaussianBlur(radius))).enhance(strength)
    return ImageChops.screen(im, g)


def ov_of(size):
    return -int(size * 0.06)  # negative overlap = small gap between tight-cropped lines


def tight(lay):
    box = lay.getchannel("A").point(lambda v: 255 if v > 60 else 0).getbbox()
    return lay.crop(box) if box else lay


def _style_line(l, f, key, size):
    stroke = max(6, min(15, int(size * 0.075)))
    ext = max(4, int(size * 0.05))
    return tight(_style_line_raw(l, f, key, size))


THUMB_ACC = [(255, 224, 0)]


def _style_line_raw(l, f, key, size):
    """Plain, readable thumbnail text: flat white (accent colour for the key line), thick dark outline, soft shadow. No 3D, no gradient."""
    stroke = max(6, min(16, int(size * 0.08)))
    return text_layer(l, f, fill=THUMB_ACC[0] if key else (255, 255, 255), stroke=stroke, stroke_fill=(8, 8, 12), shadow=(4, 7, 8, 0.75))


def _partitions(words, k):
    n = len(words)
    if k == 1:
        yield [" ".join(words)]
        return
    import itertools
    for cuts in itertools.combinations(range(1, n), k - 1):
        c = (0,) + cuts + (n,)
        yield [" ".join(words[c[x]:c[x + 1]]) for x in range(k)]


def title_layers(lines, max_w, max_h, key_last=True, start=210, text=None, max_lines=3):
    """Largest bold headline that REALLY fits the box (measured on the finished layers).
    If `text` is given, the best 1..max_lines line-split is searched; otherwise `lines` is used as is."""
    probe = ImageDraw.Draw(Image.new("L", (4, 4)))
    words = (text or " ".join(lines)).split()
    options = [lines]
    if text:
        options = []
        for k in range(1, min(max_lines, len(words)) + 1):
            best = min(_partitions(words, k), key=lambda p: max(len(x) for x in p))
            options.append(best)
    best = None
    for opt in options:
        size = start
        while size >= 56:
            f = load_font(size, "thumb")
            if max(probe.textlength(l, font=f) for l in opt) + 2 * (size * 0.1) <= max_w:
                layers = [(_style_line(l, f, key_last and k == len(opt) - 1, size), key_last and k == len(opt) - 1)
                          for k, l in enumerate(opt)]
                ov = ov_of(size)
                tot = sum(l.height for l, _ in layers) - ov * (len(layers) - 1)
                if tot <= max_h and max(l.width for l, _ in layers) <= max_w + 40:
                    if best is None or size > best[1]:
                        best = (layers, size)
                    break
            size -= 6
    if best is None:
        f = load_font(56, "thumb")
        opt = options[-1]
        best = ([(_style_line(l, f, key_last and k == len(opt) - 1, 56), key_last and k == len(opt) - 1) for k, l in enumerate(opt)], 56)
    return best


def pill(text, size, bg, border=(255, 255, 255), fg=(255, 255, 255), role="label"):
    lay = text_layer(text, load_font(size, role), fill=fg)
    w, h = lay.width + 56, lay.height + 18
    out = Image.new("RGBA", (w + 8, h + 8), (0, 0, 0, 0))
    b = Image.new("RGBA", (w + 8, h + 8), border + (255,))
    b.putalpha(rounded_mask((w + 8, h + 8), (h + 8) // 2))
    out.alpha_composite(b)
    c = Image.new("RGBA", (w, h), bg + (255,))
    c.putalpha(rounded_mask((w, h), h // 2))
    out.alpha_composite(c, (4, 4))
    out.alpha_composite(lay, ((w + 8 - lay.width) // 2, (h + 8 - lay.height) // 2))
    return out


THUMB_FONTS = ["Mukta-ExtraBold.ttf"]  # plain, normal bold Hindi font (no decorative fonts)


THUMB_ACCENT = [(255, 224, 0), (255, 86, 70), (90, 225, 255), (150, 240, 90), (255, 160, 40)]


def shuffle_thumb_font():
    """Pick a different stylish bold Hindi display font for each video's thumbnail (only fonts that were downloaded)."""
    have = [f for f in THUMB_FONTS if (ROOT / "fonts" / f).exists() or (Path("fonts") / f).exists()]
    FONT_NAMES["thumb"] = have + ["Mukta-ExtraBold.ttf", "Hind-Bold.ttf", "Mukta-Bold.ttf"]
    font_path.cache_clear()


def subject_center(im):
    """Where the main subject (animal / person / object) is, as fractions 0..1: pixels that differ from the typical background colour
    and carry detail; the centre of the strongest area."""
    np = _np()
    small = im.convert("RGB").resize((128, 72))
    a = np.asarray(small, dtype=np.float32)
    g = a.mean(2)
    en = np.abs(np.diff(g, axis=1))[:-1, :] + np.abs(np.diff(g, axis=0))[:, :-1]
    a2 = a[:-1, :-1]
    border = np.concatenate([a2[:6].reshape(-1, 3), a2[-6:].reshape(-1, 3), a2[:, :6].reshape(-1, 3), a2[:, -6:].reshape(-1, 3)])
    bg = np.median(border, axis=0)
    dist = np.sqrt(((a2 - bg) ** 2).sum(2))
    sat = np.asarray(small.convert("HSV"), dtype=np.float32)[:-1, :-1, 1] / 255.0
    wgt = 0.55 * dist / (dist.max() + 1e-6) + 0.30 * en / (en.max() + 1e-6) + 0.15 * sat
    yy, xx = np.mgrid[0:wgt.shape[0], 0:wgt.shape[1]].astype(np.float32)
    wgt = wgt * np.exp(-(((xx / wgt.shape[1] - 0.5) / 1.1) ** 2 + ((yy / wgt.shape[0] - 0.5) / 1.3) ** 2))
    thr = np.percentile(wgt, 75)
    m = np.where(wgt >= thr, wgt, 0.0)
    tot = float(m.sum()) + 1e-6
    return float((m * xx).sum() / tot / wgt.shape[1]), float((m * yy).sum() / tot / wgt.shape[0])


def crop_to(path_or_img, size, cx_frac=None):
    """Cover-crop to size, centred on the subject (horizontally)."""
    im = Image.open(path_or_img).convert("RGB") if not isinstance(path_or_img, Image.Image) else path_or_img
    tw, th = size
    sc = max(tw / im.width, th / im.height)
    im2 = im.resize((max(tw, int(im.width * sc + 0.5)), max(th, int(im.height * sc + 0.5))), Image.LANCZOS)
    if cx_frac is None:
        cx_frac = subject_center(im)[0]
    left = int(min(im2.width - tw, max(0, cx_frac * im2.width - tw / 2)))
    top = (im2.height - th) // 2
    return im2.crop((left, top, left + tw, top + th))


def dominant_color(im):
    np = _np()
    a = np.asarray(im.convert("RGB").resize((32, 18)), dtype=np.float32).reshape(-1, 3)
    sat = a.max(1) - a.min(1)
    idx = np.argsort(-sat)[: max(8, len(a) // 8)]
    c = a[idx].mean(0)
    return tuple(int(x) for x in c)


def make_thumb_hero(img_path, text, sub, badge, out, side="left"):
    """Left: bold headline on a clean colour panel. Right: the subject, centred and graded. Nothing overlaps the subject."""
    np = _np()
    base = Image.open(img_path).convert("RGB")
    x0 = int(W * 0.47)
    cx, _cy = subject_center(base)
    pic = grade_photo(crop_to(base, (W - x0 + 120, H), cx))
    pic = bloom(pic, 0.3, 24)
    dom = dominant_color(pic)
    canvas = Image.new("RGB", (W, H))
    # clean panel: deep colour gradient tinted by the picture's own colour
    top_c, bot_c = (26, 14, 84), (6, 10, 40)
    grad = Image.linear_gradient("L").resize((W, H))
    canvas = Image.composite(Image.new("RGB", (W, H), bot_c), Image.new("RGB", (W, H), top_c), grad)
    glow = glow_sprite(900, dom, 0.30).convert("RGBA")
    cv = canvas.convert("RGBA")
    cv.alpha_composite(glow, (-380, int(H * 0.75) - 450))
    k = 2
    m = Image.new("L", (W * k, H * k), 0)
    ImageDraw.Draw(m).polygon([(( x0 + 70) * k, 0), (W * k, 0), (W * k, H * k), ((x0 - 70) * k, H * k)], fill=255)
    m = m.resize((W, H), Image.LANCZOS)
    full = Image.new("RGB", (W, H))
    full.paste(pic, (x0 - 120, 0))
    cv = Image.composite(full, cv.convert("RGB"), m).convert("RGBA")
    edge = Image.new("RGBA", (W, H), (0, 0, 0, 0))
    ImageDraw.Draw(edge).line([(x0 + 70, 0), (x0 - 70, H)], fill=(255, 255, 255, 255), width=7)
    gl = edge.filter(ImageFilter.GaussianBlur(12))
    col = Image.new("RGBA", (W, H), (255, 214, 90, 255))
    col.putalpha(gl.getchannel("A").point(lambda v: min(255, int(v * 1.5))))
    cv.alpha_composite(col)
    cv.alpha_composite(edge)
    tx = 14
    if side == "right":
        cv = ImageOps.mirror(cv.convert("RGB")).convert("RGBA")
        tx = W - x0 + 70
    # headline inside the text panel only
    shuffle_thumb_font()
    layers, size = title_layers([text], x0 - 110, H * (0.60 if sub else 0.72), start=200, text=text)
    ov = ov_of(size)
    total_h = sum(l.height for l, _ in layers) - ov * (len(layers) - 1)
    y = max(70, (H - total_h) // 2 - (26 if sub else 0))
    for lay, key in layers:
        if key:
            padg = 60
            big = Image.new("L", (lay.width + 2 * padg, lay.height + 2 * padg), 0)
            big.paste(lay.getchannel("A"), (padg, padg))
            g = big.filter(ImageFilter.GaussianBlur(max(8, size // 8))).point(lambda v: int(v * 0.55))
            gl2 = Image.new("RGBA", big.size, (255, 190, 0, 255))
            gl2.putalpha(g)
            cv.alpha_composite(gl2, (tx - padg, y - padg)) if (y - padg) >= 0 and (tx - padg) >= 0 else cv.alpha_composite(gl2, (max(0, tx - padg), max(0, y - padg)), (max(0, padg - tx), max(0, padg - y)))
        cv.alpha_composite(lay, (tx, y))
        y += lay.height - ov
    if sub:
        sp = pill(sub, 40, (214, 30, 50))
        if sp.width > x0 - 30:
            sp = sp.resize((x0 - 30, int(sp.height * (x0 - 30) / sp.width)), Image.LANCZOS)
        cv.alpha_composite(sp, (30, min(H - sp.height - 30, y + 10)))
    if badge:
        bp = pill(badge, 42, (230, 36, 56))
        cv.alpha_composite(bp, (30, 28))
    final = cv.convert("RGB").filter(ImageFilter.UnsharpMask(radius=2, percent=80, threshold=3))
    final.save(out, "JPEG", quality=93)


def make_thumb_split(img_a, img_b, text, left, right, out):
    """Headline on its own bar at the top; two worlds (then / now) below, split by a glowing diagonal."""
    np = _np()
    BH = 240
    ph = H - BH
    A0, B0 = Image.open(img_a).convert("RGB"), Image.open(img_b).convert("RGB")
    A = Image.blend(grade_photo(crop_to(A0, (W, ph), subject_center(A0)[0] * 0.8 + 0.1)), Image.new("RGB", (W, ph), (255, 80, 20)), 0.14)
    B = Image.blend(grade_photo(crop_to(B0, (W, ph), subject_center(B0)[0] * 0.8 + 0.1)), Image.new("RGB", (W, ph), (20, 140, 255)), 0.14)
    k = 2
    m = Image.new("L", (W * k, ph * k), 0)
    ImageDraw.Draw(m).polygon([(0, 0), (W * 0.55 * k, 0), (W * 0.45 * k, ph * k), (0, ph * k)], fill=255)
    m = m.resize((W, ph), Image.LANCZOS)
    pic = bloom(Image.composite(A, B, m), 0.28, 20).convert("RGBA")
    seam = Image.new("RGBA", (W, ph), (0, 0, 0, 0))
    ImageDraw.Draw(seam).line([(W * 0.55, 0), (W * 0.45, ph)], fill=(255, 255, 255, 255), width=8)
    for blur, colr in ((30, (255, 200, 80)), (12, (255, 255, 255))):
        g = seam.filter(ImageFilter.GaussianBlur(blur))
        c = Image.new("RGBA", (W, ph), colr + (255,))
        c.putalpha(g.getchannel("A").point(lambda v: min(255, int(v * 1.6))))
        pic.alpha_composite(c)
    pic.alpha_composite(seam)
    canvas = Image.new("RGBA", (W, H), (8, 14, 50, 255))
    canvas.alpha_composite(pic, (0, BH))
    # headline bar
    xs = np.linspace(0, 1, W)
    bar = Image.new("RGB", (W, BH))
    bar = Image.composite(Image.new("RGB", (W, BH), (34, 20, 92)), Image.new("RGB", (W, BH), (8, 16, 62)),
                          Image.fromarray(np.tile((xs * 255).astype(np.uint8), (BH, 1))))
    canvas.alpha_composite(bar.convert("RGBA"), (0, 0))
    stripe = Image.new("RGBA", (W, 9), (255, 200, 20, 255))
    canvas.alpha_composite(stripe, (0, BH - 9))
    shuffle_thumb_font()
    layers, size = title_layers([text], W * 0.94, BH - 26, start=150, text=text, max_lines=2)
    ov = ov_of(size)
    total_h = sum(l.height for l, _ in layers) - ov * (len(layers) - 1)
    y = max(0, (BH - 9 - total_h) // 2)
    for lay, key in layers:
        canvas.alpha_composite(lay, ((W - lay.width) // 2, y))
        y += lay.height - ov
    if left:
        lp = pill(left, 60, (214, 24, 44), role="thumb")
        canvas.alpha_composite(lp, (36, H - lp.height - 28))
    if right:
        rp = pill(right, 60, (22, 100, 230), role="thumb")
        canvas.alpha_composite(rp, (W - rp.width - 36, H - rp.height - 28))
    final = canvas.convert("RGB").filter(ImageFilter.UnsharpMask(radius=2, percent=80, threshold=3))
    final.save(out, "JPEG", quality=93)


def sharpness(im):
    np = _np()
    g = np.asarray(im.convert("L").resize((640, 360)), dtype=np.float32)
    return float((np.abs(np.diff(g, axis=0)).mean() + np.abs(np.diff(g, axis=1)).mean()) / 2)


def make_thumb_clean(img, text, out, layout="bottom", accent=None, size=(1920, 1080)):
    """Full real photo (no cut-outs, nothing pasted on the subject), plain bold headline on a soft dark gradient.
    layout: bottom | top | side (text goes to the emptier side of the picture, away from faces/bodies)."""
    np = _np()
    TW, TH = size
    base = Image.open(img).convert("RGB") if not isinstance(img, Image.Image) else img.convert("RGB")
    sc_ = max(TW / base.width, TH / base.height)
    base = base.resize((max(TW, int(base.width * sc_ + .5)), max(TH, int(base.height * sc_ + .5))), Image.LANCZOS)
    cx = subject_center(base)[0]
    left = int(min(base.width - TW, max(0, cx * base.width - TW / 2)))
    pic = base.crop((left, (base.height - TH) // 2, left + TW, (base.height - TH) // 2 + TH))
    pic = ImageEnhance.Contrast(ImageEnhance.Color(ImageOps.autocontrast(pic, cutoff=0.5)).enhance(1.12)).enhance(1.08)
    pic = pic.filter(ImageFilter.UnsharpMask(radius=2, percent=70, threshold=3)).convert("RGBA")
    THUMB_ACC[0] = accent or THUMB_ACCENT[0]
    shuffle_thumb_font()
    ys = np.linspace(0, 1, TH)[:, None]
    xs = np.linspace(0, 1, TW)[None, :]
    side = empty_side(pic) if layout == "side" else None
    if layout == "top":
        a = np.clip((0.55 - ys) / 0.55, 0, 1) ** 1.15 * 225 * np.ones((1, TW))
        box = (int(TW * 0.04), int(TH * 0.04), int(TW * 0.92), int(TH * 0.40))
    elif layout == "side":
        d = xs if side == "left" else 1 - xs
        a = np.clip((0.62 - d) / 0.62, 0, 1) ** 1.1 * 225 * np.ones((TH, 1))
        box = (int(TW * (0.03 if side == "left" else 0.45)), int(TH * 0.12), int(TW * 0.52), int(TH * 0.76))
    else:
        a = np.clip((ys - 0.50) / 0.50, 0, 1) ** 1.15 * 230 * np.ones((1, TW))
        box = (int(TW * 0.04), int(TH * 0.58), int(TW * 0.92), int(TH * 0.38))
    shade = np.zeros((TH, TW, 4), np.uint8)
    shade[..., 0:3] = (4, 5, 16)
    shade[..., 3] = a.astype(np.uint8)
    pic.alpha_composite(Image.fromarray(shade))
    bx, by, bw, bh = box
    layers, fs = title_layers([text], bw, bh, start=330, text=text, max_lines=3)
    ov = ov_of(fs)
    tot = sum(l.height for l, _ in layers) - ov * (len(layers) - 1)
    y = by + (bh - tot) // 2 if layout != "bottom" else by + bh - tot
    for lay, key in layers:
        if layout == "side":
            x = bx if side == "left" else bx + bw - lay.width
        else:
            x = bx + (bw - lay.width) // 2
        pic.alpha_composite(lay, (max(0, x), max(0, y)))
        y += lay.height - ov
    im = pic.convert("RGB")
    q = 94
    while True:  # YouTube accepts thumbnails up to 2 MB
        im.save(out, "JPEG", quality=q, optimize=True, subsampling=0 if q > 90 else 2)
        if Path(out).stat().st_size <= 1_900_000 or q <= 70:
            break
        q -= 4


THUMB_STYLES = ["hero_right", "top_title", "banner_zoom", "doc_tag"]


T_YEL, T_RED, T_WHITE, T_BLK, T_GREEN = (255, 214, 0), (222, 24, 32), (255, 255, 255), (14, 14, 16), (28, 164, 72)


def thumb_plan_prompt(script, topic_en, avoid):
    return f"""You design YouTube thumbnails for a {CH_DESC} channel. Study the story and plan ONE thumbnail picture that makes people curious (curiosity gap, never a lie).
STORY: {topic_en}
HINDI TITLE: {script.get('title_hi')}
STORY HOOK (Hindi): {script['scenes'][0]['narration_hi'][:300]}
The same picture will be used in the style that fits the story best. The four styles (reference thumbnails of top channels):
 hero_right  = huge subject on the LEFT, 2-3 big Hindi words stacked on the RIGHT (first line yellow, others white) and a small caption line under them (e.g. "66 MILLION YEARS AGO...") - for dramatic / danger / extinction / disaster stories.
 top_title   = one clean white title across the TOP, a spectacular subject below - for origin / space / planet / big-picture stories.
 banner_zoom = a full-width yellow banner on top with a 5-8 word curiosity sentence (key words red), and a round magnified inset of one creepy / surprising DETAIL joined by a line - for mystery / hidden / shocking-detail stories.
 doc_tag     = small white tag + two huge words (yellow + white) at the right and a green corner banner - for calm documentary stories.
Return ONLY JSON:
{{"subject_en": "the single real subject the story is about (e.g. Tyrannosaurus rex, Earth, Amazon anaconda)",
 "photo_prompt_en": "ONE clear ultra-detailed photorealistic image of that subject: a single large sharp subject, dramatic cinematic lighting, a vivid colour scene around it; subject large on the left-centre of the frame with calmer darker space on the right and a little space above; no text, no letters, no watermark, no logo, no person's face",
 "zoom_x": 0.30, "zoom_y": 0.35,
 "ranking": ["best style first", "...", "...", "..."],
 "hero_right": {{"lines": ["1-2 Hindi words", "1-2 Hindi words", "1-2 Hindi words (optional)"], "tag": "short caption 2-5 words, English or Hindi, may contain a year/number"}},
 "top_title": {{"title": "3-5 Hindi words, a curiosity question or claim"}},
 "banner_zoom": {{"banner": "5-8 Hindi words, curiosity gap", "red": ["the 1-2 most shocking words of the banner, copied exactly"]}},
 "doc_tag": {{"lines": ["1-2 Hindi words", "1-2 Hindi words"], "tag": "tiny label 1-2 words", "corner": "2-3 Hindi words like पूरी कहानी"}}}}
"zoom_x"/"zoom_y" = where in YOUR described picture (0..1, x from left, y from top) the most interesting detail (eye, mouth, claw, crack, surprise) is. ALL text short and punchy: never more than 5 big words in total per style. Vary your wording from earlier videos. Avoid these styles this time if possible: {', '.join(avoid) or 'none'}."""


def thumb_plan(script, topic_en, avoid):
    out = gemini_json(thumb_plan_prompt(script, topic_en, avoid), 0.8)
    if not isinstance(out, dict):
        raise ValueError("bad thumbnail plan")
    base_t = clean_short(script.get("thumb_text_hi") or script.get("title_hi"), 40)
    w = base_t.split()
    hr = out.get("hero_right") if isinstance(out.get("hero_right"), dict) else {}
    tt = out.get("top_title") if isinstance(out.get("top_title"), dict) else {}
    bz = out.get("banner_zoom") if isinstance(out.get("banner_zoom"), dict) else {}
    dt = out.get("doc_tag") if isinstance(out.get("doc_tag"), dict) else {}
    lines = [clean_short(x, 22) for x in (hr.get("lines") or []) if clean_short(x, 22)][:3] or [" ".join(w[:2]), " ".join(w[2:4]) or "कैसे?"]
    dl = [clean_short(x, 22) for x in (dt.get("lines") or []) if clean_short(x, 22)][:2] or lines[:2]
    ban = clean_short(bz.get("banner"), 70) or base_t
    red = [clean_short(x, 24) for x in (bz.get("red") or []) if clean_short(x, 24)][:2]
    try:
        zx, zy = min(0.9, max(0.1, float(out.get("zoom_x")))), min(0.85, max(0.15, float(out.get("zoom_y"))))
    except Exception:  # noqa
        zx, zy = 0.3, 0.38
    rank = [x for x in (out.get("ranking") or []) if x in THUMB_STYLES]
    rank += [x for x in THUMB_STYLES if x not in rank]
    return {"subject": clean_short(out.get("subject_en"), 70), "prompt": clean_short(out.get("photo_prompt_en"), 600), "zx": zx, "zy": zy, "rank": rank,
            "hero_right": {"lines": lines, "tag": clean_short(hr.get("tag"), 30)}, "top_title": {"title": clean_short(tt.get("title"), 40) or base_t},
            "banner_zoom": {"banner": ban, "red": red}, "doc_tag": {"lines": dl, "tag": clean_short(dt.get("tag"), 18), "corner": clean_short(dt.get("corner"), 22) or "पूरी कहानी"}}


def _tfit(lines, role, max_w, max_h, start=300, lo=60):
    probe = ImageDraw.Draw(Image.new("L", (4, 4)))
    size = start
    while size > lo:
        f = load_font(size, role)
        if max(probe.textlength(l, font=f) for l in lines) <= max_w and size * 1.1 * len(lines) <= max_h:
            return size
        size -= 6
    return lo


def _tline(text, size, fill, role="thumb", extrude=True):
    f = load_font(size, role)
    st = max(3, int(size * 0.07))
    return text_layer(text, f, fill=fill, stroke=st, stroke_fill=(10, 10, 14), shadow=(0, max(3, int(size * 0.05)), max(3, int(size * 0.06)), 0.85),
                      extrude=((max(3, int(size * 0.045)), (10, 10, 14)) if extrude else None))


def _tshade(pic, where, strength=215, reach=0.62):
    np = _np()
    TW, TH = pic.size
    ys, xs = np.linspace(0, 1, TH)[:, None], np.linspace(0, 1, TW)[None, :]
    if where == "right":
        a = np.clip((xs - (1 - reach)) / reach, 0, 1) ** 1.2 * strength * np.ones((TH, 1))
    elif where == "top":
        a = np.clip((reach - ys) / reach, 0, 1) ** 1.2 * strength * np.ones((1, TW))
    else:
        a = np.clip((ys - (1 - reach)) / reach, 0, 1) ** 1.2 * strength * np.ones((1, TW))
    sh = np.zeros((TH, TW, 4), np.uint8)
    sh[..., :3] = (3, 4, 12)
    sh[..., 3] = a.astype(np.uint8)
    pic.alpha_composite(Image.fromarray(sh))


def _tstack(pic, layers, box, align="center", gap_k=0.14):
    bx, by, bw, bh = box
    ov = int(layers[0].height * gap_k)
    tot = sum(l.height for l in layers) - ov * (len(layers) - 1)
    y = by + (bh - tot) // 2
    for l in layers:
        x = bx + (bw - l.width) // 2 if align == "center" else bx
        pic.alpha_composite(l, (max(0, x), max(0, y)))
        y += l.height - ov
    return y + ov


def thumb_style_hero_right(pic, v):
    TW, TH = pic.size
    _tshade(pic, "right", 225, 0.60)
    lines = v["lines"]
    size = _tfit(lines, "thumb", int(TW * 0.44), int(TH * 0.52), 260)
    layers = [_tline(l, size, T_YEL if i == 0 else T_WHITE) for i, l in enumerate(lines)]
    y_end = _tstack(pic, layers, (int(TW * 0.52), int(TH * 0.12), int(TW * 0.45), int(TH * 0.62)))
    if v.get("tag"):
        ts = _tfit([v["tag"]], "cond", int(TW * 0.44), int(TH * 0.10), 64, 30)
        tl = _tline(v["tag"], ts, T_WHITE, "cond", extrude=False)
        pic.alpha_composite(tl, (int(TW * 0.52) + (int(TW * 0.45) - tl.width) // 2, min(TH - tl.height - 20, y_end + 4)))


def thumb_style_top_title(pic, v):
    TW, TH = pic.size
    _tshade(pic, "top", 215, 0.42)
    words = v["title"].split()
    opts = [[" ".join(words)]] + ([[" ".join(words[:len(words) // 2]), " ".join(words[len(words) // 2:])]] if len(words) > 2 else [])
    best = None
    for o in opts:
        sz = _tfit(o, "thumb", int(TW * 0.92), int(TH * 0.30), 230)
        if best is None or sz > best[0]:
            best = (sz, o)
    f = load_font(best[0], "thumb")
    layers = [text_layer(l, f, fill=T_WHITE, stroke=0, shadow=(0, 6, 12, 0.9)) for l in best[1]]
    _tstack(pic, layers, (int(TW * 0.04), int(TH * 0.015), int(TW * 0.92), int(TH * 0.30)), gap_k=0.06)


def thumb_style_banner_zoom(pic, v, zx, zy):
    TW, TH = pic.size
    bar = int(TH * 0.135)
    d = ImageDraw.Draw(pic)
    d.rectangle([0, 0, TW, bar], fill=T_YEL + (255,))
    d.rectangle([0, bar, TW, bar + 5], fill=(40, 30, 0, 255))
    words = v["banner"].split()
    reds = " ".join(v["red"]).split()
    probe = ImageDraw.Draw(Image.new("L", (4, 4)))
    size = int(bar * 0.82)
    while size > 40:
        f = load_font(size, "thumb")
        if sum(probe.textlength(w, font=f) for w in words) + size * 0.3 * (len(words) - 1) <= TW * 0.95:
            break
        size -= 4
    f = load_font(size, "thumb")
    tot = sum(probe.textlength(w, font=f) for w in words) + size * 0.3 * (len(words) - 1)
    x = (TW - tot) / 2
    for w in words:
        hit = any(w.strip("?!।,.") == r.strip("?!।,.") for r in reds)
        lay = text_layer(w, f, fill=T_RED if hit else T_BLK, stroke=0)
        pic.alpha_composite(lay, (int(x - (lay.width - probe.textlength(w, font=f)) / 2), int(bar / 2 - lay.height / 2 + 2)))
        x += probe.textlength(w, font=f) + size * 0.3
    D = int(TH * 0.46)
    cw = int(TW * 0.20)
    src = pic.convert("RGB")
    l0 = int(min(TW - cw, max(0, zx * TW - cw / 2)))
    t0 = int(min(TH - cw * 9 // 16 * 1.0 - 1, max(0, zy * TH - cw / 2)))
    crop = src.crop((l0, t0, l0 + cw, t0 + cw)).resize((D, D), Image.LANCZOS)
    cx, cy = int(TW * 0.745), int(TH * 0.53)
    ox, oy = int(zx * TW), int(zy * TH)
    ln = Image.new("RGBA", pic.size, (0, 0, 0, 0))
    ld = ImageDraw.Draw(ln)
    ang = math.atan2(cy - oy, cx - ox)
    ex, ey = cx - math.cos(ang) * D / 2, cy - math.sin(ang) * D / 2
    ld.line([(ox, oy), (ex, ey)], fill=(255, 255, 255, 255), width=6)
    ld.ellipse([ox - 11, oy - 11, ox + 11, oy + 11], outline=(255, 255, 255, 255), width=5)
    sh = Image.new("RGBA", pic.size, (0, 0, 0, 0))
    ImageDraw.Draw(sh).ellipse([cx - D // 2 + 6, cy - D // 2 + 10, cx + D // 2 + 6, cy + D // 2 + 10], fill=(0, 0, 0, 150))
    pic.alpha_composite(sh.filter(ImageFilter.GaussianBlur(12)))
    pic.alpha_composite(ln)
    m = Image.new("L", (D, D), 0)
    ImageDraw.Draw(m).ellipse([0, 0, D - 1, D - 1], fill=255)
    pic.paste(crop, (cx - D // 2, cy - D // 2), m)
    ImageDraw.Draw(pic).ellipse([cx - D // 2, cy - D // 2, cx + D // 2, cy + D // 2], outline=(255, 255, 255, 255), width=8)


def thumb_style_doc_tag(pic, v):
    TW, TH = pic.size
    _tshade(pic, "right", 170, 0.55)
    d = ImageDraw.Draw(pic)
    if v.get("tag"):
        tl = text_layer(v["tag"], load_font(64, "thumb"), fill=T_BLK, stroke=0)
        w, h = tl.width + 60, tl.height + 18
        x0, y0 = int(TW * 0.58), int(TH * 0.12)
        d.polygon([(x0 + 16, y0), (x0 + w + 16, y0), (x0 + w, y0 + h), (x0, y0 + h)], fill=(255, 255, 255, 255))
        pic.alpha_composite(tl, (x0 + 30, y0 + 8))
    lines = v["lines"]
    size = _tfit(lines, "thumb", int(TW * 0.42), int(TH * 0.46), 250)
    layers = [_tline(l, size, T_YEL if i == len(lines) - 1 else T_WHITE) for i, l in enumerate(lines)]
    _tstack(pic, layers, (int(TW * 0.54), int(TH * 0.26), int(TW * 0.43), int(TH * 0.50)))
    d.polygon([(0, int(TH * 0.80)), (int(TW * 0.40), int(TH * 0.80)), (int(TW * 0.35), TH), (0, TH)], fill=T_GREEN + (255,))
    cs = _tfit([v["corner"]], "thumb", int(TW * 0.30), int(TH * 0.15), 120, 40)
    cl_ = text_layer(v["corner"], load_font(cs, "thumb"), fill=T_WHITE, stroke=0, shadow=(0, 3, 4, 0.5))
    pic.alpha_composite(cl_, (int(TW * 0.02), int(TH * 0.80 + (TH * 0.20 - cl_.height) / 2)))


def render_thumb(style, plan, hero, out):
    base = Image.open(hero).convert("RGB") if not isinstance(hero, Image.Image) else hero.convert("RGB")
    base = ImageOps.fit(base, (1920, 1080), Image.LANCZOS)
    base = ImageEnhance.Contrast(ImageEnhance.Color(base).enhance(1.18)).enhance(1.1).filter(ImageFilter.UnsharpMask(radius=2, percent=80, threshold=3))
    pic = base.convert("RGBA")
    shuffle_thumb_font()
    if style == "hero_right":
        thumb_style_hero_right(pic, plan["hero_right"])
    elif style == "top_title":
        thumb_style_top_title(pic, plan["top_title"])
    elif style == "banner_zoom":
        thumb_style_banner_zoom(pic, plan["banner_zoom"], plan["zx"], plan["zy"])
    else:
        thumb_style_doc_tag(pic, plan["doc_tag"])
    im = pic.convert("RGB")
    q = 94
    while True:
        im.save(out, "JPEG", quality=q, optimize=True, subsampling=0 if q > 90 else 2)
        if Path(out).stat().st_size <= 1_900_000 or q <= 70:
            break
        q -= 4


def make_thumbs_ai(script, topic_en, imgdir, outdir):
    """Returns [(path, caption)]: main thumbnail + an alternative in a different style. Raises when the AI plan or picture is unavailable (caller falls back)."""
    st = load_json(STATE / "thumb.json", {})
    recent = st.get("styles", [])[-2:]
    plan = thumb_plan(script, topic_en, recent)
    hero = imgdir / "thumb_ai.png"
    prompt = plan["prompt"] or script.get("thumb_prompt_en") or topic_en
    ok = img_cloudflare(prompt + ", " + STYLE_THUMB, hero, (1920, 1080), (1344, 756))
    if not ok:
        raise RuntimeError("Cloudflare could not paint the thumbnail picture: " + fail_summary())
    order = [x for x in plan["rank"] if x != (recent[-1] if recent else "")] or plan["rank"]
    main = order[0]
    alt = next((x for x in order[1:] if x != main), THUMB_STYLES[0])
    res = []
    for k, (sty, cap) in enumerate(((main, "Thumbnail (best: " + main + ")"), (alt, "Thumbnail alternative (" + alt + ")"))):
        p = outdir / ("thumbnail.jpg" if k == 0 else "thumbnail_alt.jpg")
        render_thumb(sty, plan, hero, p)
        res.append((p, cap))
    save_json(STATE / "thumb.json", {**st, "styles": (st.get("styles", []) + [main])[-6:]})
    log(f"AI thumbnails: {main} + {alt} (subject: {plan['subject']})")
    return res


def pick_thumb_layout(script, topic):
    """Different layout and accent colour for different stories (and never the same as last time)."""
    st = load_json(STATE / "thumb.json", {})
    opts = ["bottom", "side", "top"]
    h = sum(ord(c) for c in topic)
    want = script.get("thumb_layout") if script.get("thumb_layout") in opts else opts[h % 3]
    if want == st.get("layout"):
        want = opts[(opts.index(want) + 1) % 3]
    acc = [i for i in range(len(THUMB_ACCENT)) if i != st.get("accent")]
    ai = acc[h % len(acc)]
    save_json(STATE / "thumb.json", {"layout": want, "accent": ai})
    return want, THUMB_ACCENT[ai]


def real_thumb_image(script, topic_en, imgdir, fallback):
    """Real photo of exactly what the story is about (Wikipedia/Commons first, then stock), else the sharpest picture used in the video."""
    ent = script.get("thumb_entity_en") or ""
    q = script.get("thumb_query_en") or ""
    cands = []
    for k, (e, qq) in enumerate(((ent, q), (q, q), (topic_en, topic_en))):
        if not (e or qq):
            continue
        pth = imgdir / f"thumb_real{k}.png"
        try:
            if os.environ.get("REAL_WIKI", "1") != "0" and e and wiki_real_photo(e, pth, (1920, 1080)):
                cands.append((sharpness(Image.open(pth)), pth))
                break
            if PIXABAY_KEY and qq and pixabay_photo(qq, pth, (1920, 1080)):
                cands.append((sharpness(Image.open(pth)), pth))
                break
        except Exception as ex:  # noqa
            log("  real thumbnail lookup failed:", type(ex).__name__)
    if cands:
        return max(cands)[1]
    ai = imgdir / "thumb.png"
    if gen_image(script["thumb_prompt_en"], ai, "thumb", query=q):
        return ai
    return fallback


def tg_api(method, **kw):
    return requests.post(f"https://api.telegram.org/bot{TG_TOKEN}/{method}", timeout=300, **kw)


def notify(text):
    log("NOTIFY:", text[:200].replace("\n", " | "))
    if not (TG_TOKEN and TG_CHAT):
        return
    try:
        for i in range(0, len(text), 3900):
            tg_api("sendMessage", data={"chat_id": TG_CHAT, "text": text[i:i + 3900]})
    except Exception as e:  # noqa
        log("telegram notify failed:", type(e).__name__)


def tg_send_file(path, kind, caption=""):
    if not (TG_TOKEN and TG_CHAT):
        return False
    method, field = {"video": ("sendVideo", "video"), "doc": ("sendDocument", "document"), "audio": ("sendAudio", "audio")}[kind]
    with open(path, "rb") as f:
        data = {"chat_id": TG_CHAT, "caption": caption[:900]}
        if kind == "video":
            data["supports_streaming"] = "true"
        r = tg_api(method, data=data, files={field: f})
    ok = r.ok and r.json().get("ok")
    if not ok:
        log("telegram file send failed:", r.text[:200])
    return bool(ok)


def _srt_t(t):
    t = max(0.0, t)
    return f"{int(t // 3600):02d}:{int(t % 3600 // 60):02d}:{int(t % 60):02d},{int(round((t % 1) * 1000)) % 1000:03d}"


def write_subtitles(scenes, outdir):
    """Subtitle file (NOT burned into the video), only for an editor / for uploading as captions."""
    srt, t0, n = [], 0.0, 0
    for sc in scenes:
        wds, wt = sc["narration_hi"].split(), sc.get("wt")
        sd = sc.get("speech_dur") or sc.get("dur") or 1.0
        if not wt or len(wt) != len(wds):
            per = sd / max(1, len(wds))
            wt = [(k * per, (k + 1) * per) for k in range(len(wds))]
        k = 0
        while k < len(wds):
            e = min(len(wds), k + 7)
            for j in range(k + 3, min(len(wds), k + 9)):  # prefer to break at the end of a phrase
                if wds[j - 1].endswith(("।", ",", "?", "!", ".")):
                    e = j
                    break
            n += 1
            srt.append(f"{n}\n{_srt_t(t0 + wt[k][0])} --> {_srt_t(t0 + wt[e - 1][1])}\n{' '.join(wds[k:e])}\n")
            k = e
        t0 += sc.get("dur", 0)
    a = Path(outdir) / "subtitles.srt"
    a.write_text("\n".join(srt), encoding="utf-8")
    return a


def sanitize_yt(s, n):
    return re.sub(r"[<>]", "", s)[:n].strip()


def youtube_upload(video, thumb, meta):
    from google.oauth2.credentials import Credentials
    from googleapiclient.discovery import build
    from googleapiclient.errors import HttpError
    from googleapiclient.http import MediaFileUpload

    creds = Credentials(None, refresh_token=os.environ["YT_REFRESH_TOKEN"],
                        token_uri="https://oauth2.googleapis.com/token",
                        client_id=os.environ["YT_CLIENT_ID"], client_secret=os.environ["YT_CLIENT_SECRET"],
                        scopes=["https://www.googleapis.com/auth/youtube.upload"])
    yt = build("youtube", "v3", credentials=creds, cache_discovery=False)
    body = {"snippet": {"title": sanitize_yt(meta["title"], 95), "description": sanitize_yt(meta["description"], 4800),
                        "tags": meta["tags"][:15], "categoryId": "27", "defaultLanguage": "hi",
                        "defaultAudioLanguage": "hi"},
            "status": {"privacyStatus": "private", "selfDeclaredMadeForKids": False, "containsSyntheticMedia": True}}
    vid = None
    for attempt in range(2):
        media = MediaFileUpload(str(video), chunksize=8 * 1024 * 1024, resumable=True, mimetype="video/mp4")
        req = yt.videos().insert(part="snippet,status", body=body, media_body=media)
        try:
            resp = None
            while resp is None:
                _s, resp = req.next_chunk()
            vid = resp["id"]
            break
        except HttpError as e:
            if "containsSyntheticMedia" in str(e) and attempt == 0:
                body["status"].pop("containsSyntheticMedia", None)
                meta["warn"] = "AI-disclosure flag API se set nahi hua, Studio mein khud ON karein."
                continue
            raise
    try:
        yt.thumbnails().set(videoId=vid, media_body=MediaFileUpload(str(thumb), mimetype="image/jpeg")).execute()
    except Exception as e:  # noqa
        meta["warn"] = (meta.get("warn", "") + " Thumbnail set nahi hua (channel verify karein) - Studio mein lagayein.").strip()
        log("thumbnail set failed:", type(e).__name__)
    return vid


def facebook_upload(video, meta):
    pid, tok = os.environ.get("FB_PAGE_ID"), os.environ.get("FB_PAGE_TOKEN")
    if not (pid and tok):
        return None
    ver = os.environ.get("FB_API_VERSION", "")
    base = f"https://graph-video.facebook.com/{ver + '/' if ver else ''}{pid}/videos"
    try:
        with open(video, "rb") as f:
            r = requests.post(base, data={"access_token": tok, "title": meta["title"][:250],
                                          "description": meta["description"][:4000], "published": "false"},
                              files={"source": f}, timeout=900)
        if r.ok:
            return r.json().get("id")
        log("facebook upload failed:", r.text[:300])
    except Exception as e:  # noqa
        log("facebook upload error:", type(e).__name__)
    return None


def fmt_time(sec):
    return f"{int(sec // 60)}:{int(sec % 60):02d}"


CLIPS_MAX = [int(os.environ.get("MAX_CLIPS", "8" if TEST_SEC else "30"))]


CAST_ON = os.environ.get("CAST", "1") != "0"


CAST = {"on": False, "style": "", "chars": {}, "locs": {}, "refs": {}, "gem_dead": False, "gem_fail": 0, "gem_ok": 0}


GEMINI_IMG_MODELS = [m.strip() for m in os.environ.get("GEMINI_IMAGE_MODELS", "gemini-2.5-flash-image").split(",") if m.strip()]


CAST_REF_MAX = int(os.environ.get("CAST_REF_MAX", "4"))


CAST_REF_USE = os.environ.get("CAST_REF_USE", "1") != "0"


ANATOMY = ("anatomically correct, natural body proportions, every person has exactly one head, two arms and two legs, hands with five fingers, joints bending only the natural way, "
           "animals have their own correct anatomy (four legs, no human legs or arms), never a mix of human and animal, no extra or merged limbs, simple clear natural pose")
CAST_SUFFIX = (REAL_LOOK + ", natural real human faces, no text, no letters, no watermark, no logo, " + ANATOMY)


CAST_FRAMING = ("close-up", "medium", "wide", "over-the-shoulder", "low-angle", "detail")


def _slug(s):
    return re.sub(r"[^a-z0-9_]+", "_", str(s or "").lower()).strip("_")[:24]


def cast_build(topic, story, script):
    """One Gemini call: the visual bible of the story. Does nothing unless the story is about people (STORY_CTX) and a Gemini key exists."""
    CAST.update({"on": False, "style": "", "chars": {}, "locs": {}, "refs": {}, "gem_dead": False, "gem_fail": 0, "gem_ok": 0})
    if not (CAST_ON and GEMINI_KEY and (STORY_CTX.get("on") or STORY_STYLE)):
        log("cast: off (CAST=0, or no people in this story)")
        return CAST
    text = (story or "").strip() or " ".join(sc["narration_hi"] for sc in script["scenes"])
    prompt = f"""A true-story documentary will be illustrated with AI pictures. To keep EVERY picture consistent (same people, same village), write the VISUAL BIBLE once.
Story setting: {STORY_CTX.get('text', '')}
Story (Hindi or English):
{text[:7000]}

Return ONLY JSON:
{{"style": "ONE English line (max 30 words): the look of every picture, e.g. 'muted warm film colours, soft window light, grainy 35mm documentary, rural Uttar Pradesh 1980s'",
 "characters": [{{"id": "short_lowercase_slug", "name_en": "name as in the story, English letters", "name_hi": "the same name in Devanagari", "desc": "ONE English sentence of 25-40 words, always the same: age, build, skin tone, face shape, hair, the exact clothes with colours, one distinguishing feature. Everyday people of this culture and era."}}],
 "locations": [{{"id": "short_lowercase_slug", "desc": "20-35 English words: building material, colours, objects, light. Same words will be pasted into every picture there."}}]}}
Rules: only people who really appear or are named in the story, the main person first, at most 6 characters and 5 locations. Never write real famous people's names. No text or letters in any description."""
    try:
        out = gemini_json(prompt, 0.3)
    except Exception as e:  # noqa
        log("cast: bible failed, normal pictures are used:", str(e)[:120])
        return CAST
    chars, locs = {}, {}
    for c in (out.get("characters") or [])[:6]:
        if isinstance(c, dict) and _slug(c.get("id")) and len(str(c.get("desc") or "").split()) >= 8 and str(c["desc"]).isascii():
            chars[_slug(c["id"])] = {"name": clean_short(c.get("name_en"), 30) or _slug(c["id"]), "name_hi": clean_short(c.get("name_hi"), 30), "desc": clean_short(c["desc"], 330)}
    for l_ in (out.get("locations") or [])[:5]:
        if isinstance(l_, dict) and _slug(l_.get("id")) and len(str(l_.get("desc") or "").split()) >= 6 and str(l_["desc"]).isascii():
            locs[_slug(l_["id"])] = clean_short(l_["desc"], 260)
    style = clean_short(out.get("style"), 220)
    if not chars or not style.isascii():
        log("cast: bible unusable, normal pictures are used")
        return CAST
    CAST.update({"on": True, "style": style, "chars": chars, "locs": locs})
    log(f"cast: {len(chars)} characters, {len(locs)} locations, style: {style[:80]}")
    return CAST


def _num(v, d):
    try:
        return float(v)
    except (TypeError, ValueError):
        return d


def cast_apply(sh, r):
    """Rebuild one picture prompt from the fixed descriptions + what happens in this sentence."""
    ids = [c for c in (r.get("chars") or []) if c in CAST["chars"]][:2]
    loc = r.get("loc") if r.get("loc") in CAST["locs"] else (next(iter(CAST["locs"]), "") if not ids else "")
    act = clean_short(r.get("action_en"), 230) or clean_short(sh.get("prompt_en"), 230) or "a quiet moment of the story"
    fr = str(r.get("framing") or "medium").lower()
    fr = fr if fr in CAST_FRAMING else "medium"
    parts = [f"{fr} shot, {act}"]
    for c in ids:
        parts.append(f"{CAST['chars'][c]['name']}: {CAST['chars'][c]['desc']}")
    if loc:
        parts.append("Setting: " + CAST["locs"][loc])
    parts.append(CAST["style"])
    sh["prompt_en"] = clean_short(". ".join(p_.rstrip(". ") for p_ in parts), 1000)
    sh["query_en"] = sh["entity_en"] = sh["clip_en"] = ""
    sh["motion"] = False
    sh["ai_only"] = True
    sh["cast_ids"] = ids
    sh["cast_loc"], sh["cast_fr"] = loc, fr
    acts = {}
    for a_ in (r.get("acts") or []):
        if isinstance(a_, dict) and a_.get("id") in ids:
            acts[a_["id"]] = {"poses": [p_ for p_ in (a_.get("poses") or []) if p_ in POSE_NAMES][:3], "move": a_.get("move") if a_.get("move") in MOVES else "stay",
                              "dir": a_.get("dir") if a_.get("dir") in ("left", "right") else "",
                              "size": a_.get("size") if a_.get("size") in SIZES else "", "depth": a_.get("depth") if a_.get("depth") in DEPTHS else "mid",
                              "appear": min(0.6, max(0.0, _num(a_.get("appear"), 0.0))), "leave": min(1.0, max(0.5, _num(a_.get("leave"), 1.0)))}
    sh["cast_acts"] = acts
    sh["cast_scene"] = clean_short(r.get("scene_en"), 200)


def cast_plan(scenes, topic=""):
    """After the shots exist: tell which characters / location / action / framing each NEW picture needs, then rebuild its prompt."""
    if not CAST["on"]:
        return 0
    rows = []
    for i, sc in enumerate(scenes):
        if sc.get("type") != "photo":
            continue
        for k, sh in enumerate(sc.get("shots") or []):
            if str(sh.get("prompt_en") or "").strip() or sh.get("clip_en"):
                rows.append((i, k, sh))
    bible = "\n".join(f"{cid}: {c['name']} - {c['desc']}" for cid, c in CAST["chars"].items())
    places = "\n".join(f"{lid}: {d}" for lid, d in CAST["locs"].items())
    n = 0
    for a in range(0, len(rows), 20):
        part = rows[a:a + 20]
        listing = "\n".join(f"S{i}.{k}: {sh.get('text_hi', '')}" for i, k, sh in part)
        prompt = f"""Hindi narration sentences of a true-story documentary (topic: {topic}). For each sentence decide the ONE picture that shows what the sentence says.
CHARACTERS (use only these ids):
{bible}
LOCATIONS (use only these ids):
{places}
For each sentence return: "chars": ids of the characters visible (0-2; [] for an empty place, an object or a detail), "loc": a location id or "", "action_en": what is visible, one English sentence (max 25 words: pose, action, emotion, objects; never repeat the characters' looks, they are added automatically), "framing": one of {', '.join(CAST_FRAMING)}.
The characters will later be CUT-OUT ACTORS laid over an empty background, so also give: "scene_en": the SCENERY ONLY of this moment (place, terrain, water, objects, weather; no person and no animal in it; max 20 words, e.g. "a wide river between two grassy banks at dawn"), and "acts": for every visible character {{"id": id, "poses": 1-3 key-frame poses in the order they happen, from {', '.join(POSE_NAMES)} (an animal uses the same names: point = roaring / calling, attack = striking), "move": one of {', '.join(MOVES)} (walk_across / run_across = travels across the scene; jump_across = leaps over something such as a river, a wall or a fire; approach = comes toward the viewer; retreat = goes away; fall = collapses; lunge = strikes forward; stay = stays on the spot), "dir": "left" or "right" = the direction it travels or faces (keep it the same for the same journey in the next sentences), "size": how big it stands on the screen, one of {', '.join(SIZES)} (tiny/small = far away or small creature in a wide landscape, medium = normal, large = close, huge = a close-up that fills the screen; keep REAL proportions: a lion is smaller than a man standing next to it is tall only if the picture says so, an elephant is bigger than a man, a child is smaller than an adult), "depth": near, mid or far (how far from the camera it stands; far = smaller and higher on the ground), "appear": 0-0.6 = at which part of the sentence it comes into the picture (0 = at the start), "leave": 0.5-1 = at which part it leaves (1 = stays to the end)}}. Show exactly what the sentence says: if the lion jumps over the river, the move is jump_across.
Vary the framing from sentence to sentence. Show only what the sentence says, never invent events.
Return ONLY JSON: {{"shots":[{{"id":"S0.1","chars":[],"loc":"","action_en":"","framing":"medium","scene_en":"","acts":[{{"id":"","poses":["stand"],"move":"stay","dir":"right","size":"medium","depth":"mid","appear":0,"leave":1}}]}}]}}
{listing}"""
        try:
            out = gemini_json(prompt, 0.3)
        except Exception as e:  # noqa
            log("cast: tagging failed for a batch:", str(e)[:100])
            out = {}
        got = {str(r.get("id")): r for r in (out.get("shots") or []) if isinstance(r, dict)}
        for i, k, sh in part:
            cast_apply(sh, got.get(f"S{i}.{k}", {}))
            n += 1
    log(f"cast: {n} picture prompts rebuilt from the story bible")
    return n


def img_gemini_ref(prompt, out, ref_paths, size=(1920, 1080)):
    """Gemini image model with the reference portraits attached: the same face in a new scene. Switches itself off after repeated failures."""
    if CAST["gem_dead"] or not (GEMINI_KEY and CAST_REF_USE and ref_paths and GEMINI_IMG_MODELS):
        return False
    parts = []
    for p in ref_paths[:2]:
        im = Image.open(p).convert("RGB")
        im.thumbnail((768, 768))
        buf = io.BytesIO()
        im.save(buf, "JPEG", quality=88)
        parts.append({"inline_data": {"mime_type": "image/jpeg", "data": base64.b64encode(buf.getvalue()).decode()}})
    parts.append({"text": "The reference photos show the people of this story. Keep each person's face, hair, skin tone and build EXACTLY the same as in their reference photo. "
                          "Create a NEW 16:9 picture of this moment that looks like a real unedited smartphone photo (natural light, real skin texture, not cinematic, not illustrated): " + prompt + " No text or letters in the picture."})
    for model in GEMINI_IMG_MODELS:
        for with_ratio in (True, False):
            gc = {"responseModalities": ["IMAGE"]}
            if with_ratio:
                gc["imageConfig"] = {"aspectRatio": "16:9"}
            try:
                r = requests.post(f"{GBASE}/models/{model}:generateContent", headers={"x-goog-api-key": gkey()},
                                  json={"contents": [{"parts": parts}], "generationConfig": gc}, timeout=150)
            except requests.RequestException as e:
                note_fail("gemini-image", type(e).__name__)
                CAST["gem_fail"] += 1
                break
            if r.status_code == 400 and with_ratio:
                continue  # this model does not know imageConfig: retry without
            if not r.ok:
                note_fail("gemini-image", f"HTTP {r.status_code} {re.sub(chr(10), ' ', r.text or '')[:110]}")
                if r.status_code == 429 and rotate_key(429, r.text):
                    break  # next picture tries the backup key; this one falls back to Cloudflare
                CAST["gem_fail"] += 1
                if r.status_code in (403, 404) or CAST["gem_fail"] >= 3 and CAST["gem_ok"] == 0 or CAST["gem_fail"] >= 8:
                    CAST["gem_dead"] = True
                    log("cast: Gemini image model switched off for this run (", r.status_code, ")")
                break
            try:
                for pt in ((r.json().get("candidates") or [{}])[0].get("content", {}).get("parts", [])):
                    d_ = pt.get("inlineData") or pt.get("inline_data")
                    if d_ and d_.get("data"):
                        fit_image(base64.b64decode(d_["data"]), out, size)
                        CAST["gem_ok"] += 1
                        return True
            except Exception as e:  # noqa
                note_fail("gemini-image", "bad image: " + type(e).__name__)
            CAST["gem_fail"] += 1
            break
    return False


PHONE_LOOK = os.environ.get("PHONE_LOOK", "1") != "0"  # AI pictures get the look of a photo taken with a mobile phone (grain, a little oversharpening, JPEG softness, tiny vignette)


def phone_look(path, seed=0):
    """Make an AI picture look like a real phone snapshot: sensor noise (more in the shadows), slight phone oversharpening, tiny lens vignette, mild highlight clipping, JPEG round trip."""
    if not PHONE_LOOK:
        return
    try:
        np = _np()
        im = Image.open(path).convert("RGB")
        a = np.asarray(im, np.float32)
        r = np.random.RandomState(seed or (int(a.mean() * 1000) % 99991))
        lum = a.mean(axis=2, keepdims=True) / 255.0
        a = a + r.randn(*a.shape[:2], 1).astype(np.float32) * (3.2 + 4.5 * (1 - lum)) + r.randn(*a.shape).astype(np.float32) * 1.4
        h, w = a.shape[:2]
        yy, xx = np.mgrid[0:h, 0:w].astype(np.float32)
        d = ((xx - w / 2) / (w / 2)) ** 2 + ((yy - h / 2) / (h / 2)) ** 2
        a = a * (1.0 - 0.10 * np.clip(d - 0.35, 0, 1))[..., None]
        a = np.where(a > 235, 235 + (a - 235) * 0.55, a)
        im = Image.fromarray(np.clip(a, 0, 255).astype(np.uint8)).filter(ImageFilter.UnsharpMask(radius=1.3, percent=55, threshold=2))
        im = ImageEnhance.Color(im).enhance(0.94)
        import io
        buf = io.BytesIO()
        im.save(buf, "JPEG", quality=84)
        buf.seek(0)
        Image.open(buf).convert("RGB").save(path)
    except Exception as e:  # noqa
        log(f"  phone look skipped: {type(e).__name__}")


def gen_image_cast(prompt, out, refs=(), suffix=None, phone=None):
    """AI only (never a stock photo of a stranger): Gemini with reference portraits -> Cloudflare Flux -> local SD-Turbo."""
    size = (1920, 1080)
    full = f"{prompt}, {suffix or CAST_SUFFIX}"
    chain = []
    if refs:
        chain.append(("gemini-ref", lambda: img_gemini_ref(prompt, out, list(refs), size)))
    chain.append(("cloudflare", lambda: img_cloudflare(full, out, size, (1344, 756))))
    chain.append(("local-sd", lambda: img_local_sd(prompt + ", a real smartphone photo, natural light, real skin texture", out, size, "photo")))
    for name, fn in chain:
        try:
            if fn() and Path(out).exists():
                if (phone if phone is not None else suffix is None):
                    phone_look(out)
                return True
        except Exception as e:  # noqa
            note_fail(name, type(e).__name__)
            log(f"  cast image source {name} failed: {type(e).__name__}: {str(e)[:120]}")
    return False


def cast_refs(scenes, imgdir):
    """One reference portrait per main character (the ones that appear most), made before the story pictures."""
    if not CAST["on"]:
        return
    freq = {}
    for sc in scenes:
        for sh in sc.get("shots") or []:
            for c in sh.get("cast_ids") or []:
                freq[c] = freq.get(c, 0) + 1
    for cid in sorted(freq, key=lambda c: -freq[c])[:CAST_REF_MAX]:
        p = imgdir / f"cast_{cid}.png"
        pr = (f"front-facing head-and-shoulders portrait, neutral calm expression, plain soft background. "
              f"{CAST['chars'][cid]['name']}: {CAST['chars'][cid]['desc']}. {CAST['style']}")
        if gen_image_cast(pr, p):
            CAST["refs"][cid] = p
    CAST["order"] = [c for c in sorted(freq, key=lambda c: -freq[c])[:CAST_REF_MAX] if c in CAST["refs"]]
    log(f"cast: reference portraits made for {sorted(CAST['refs'])}")


CHAR_LAYER = os.environ.get("CHAR_LAYER", "1") != "0"  # 1 = the people of the story are CUT-OUT characters (from a green-screen character sheet) that glide in over an EMPTY background picture; 0 = people inside the pictures
CHAR_MAX = int(os.environ.get("CHAR_MAX", "3"))  # how many main characters get a character sheet
CHAR_H = float(os.environ.get("CHAR_HEIGHT") or "0.76")  # height of a character, as part of the screen height
CHAR_GLOW = float(os.environ.get("CHAR_GLOW") or "1")  # soft warm glow behind the cut-out characters (0 = none)
CHAR_PARALLAX = float(os.environ.get("CHAR_PARALLAX") or "1.3")  # the character layer moves this much faster than the background while it glides in / out
CHAR_SHEETS = max(1, min(2, int(os.environ.get("CHAR_SHEETS") or "2")))  # 2 sheets per main character = 10 poses; 1 = 5 poses
POSE_SHEETS = [  # (pose id, how it is drawn) - ONE ROW of five figures, in exactly this order from left to right; side poses face RIGHT
    [("stand", "standing calmly, facing the camera"),
     ("walk", "walking, side view, facing RIGHT, mid-stride"),
     ("run", "running fast, side view, facing RIGHT, full stride"),
     ("crouch", "crouching low, gathering to spring (or hiding), side view, facing RIGHT"),
     ("jump", "leaping through the air, side view, facing RIGHT, body stretched out, limbs bending naturally")],
    [("sit", "sitting down, facing the camera"),
     ("lie", "lying on the ground, fallen or resting, side view"),
     ("afraid", "frightened, cowering or crying, facing the camera"),
     ("point", "speaking and gesturing / pointing with one arm (an animal: calling or roaring with the mouth open), facing the camera"),
     ("attack", "attacking or fighting, striking forward, side view, facing RIGHT")],
]
POSE_NAMES = [p for sh_ in POSE_SHEETS for p, _ in sh_]
SIZES = {"tiny": 0.62, "small": 0.68, "medium": 0.76, "large": 0.84, "huge": 0.90}  # height of the character as a part of the screen height
DEPTHS = {"near": (1.0, 0.0), "mid": (0.97, -0.02), "far": (0.93, -0.04)}  # (size factor, feet higher on the screen by this part of the height)
MOVES = ("stay", "walk_across", "run_across", "jump_across", "approach", "retreat", "fall", "lunge")
POSE_FALLBACK = {"walk": ["stand"], "run": ["walk", "stand"], "crouch": ["sit", "stand"], "jump": ["run", "stand"], "sit": ["crouch", "stand"], "lie": ["sit", "crouch", "stand"],
                 "afraid": ["crouch", "stand"], "point": ["stand"], "attack": ["run", "stand"], "stand": ["walk", "point", "afraid"]}


def pose_pick(cuts, pose):
    """cuts = {pose: (png, relative height)}; the wanted pose, or the nearest one that exists."""
    for p_ in [pose] + POSE_FALLBACK.get(pose, []) + ["stand"] + list(cuts):
        if p_ in cuts:
            return p_
    return None


def sheet_prompt_suffix(sheet_no):
    order = "; ".join(f"{k + 1}) {d}" for k, (_, d) in enumerate(POSE_SHEETS[sheet_no]))
    return (f"CHARACTER SHEET on a perfectly flat, solid, pure chroma-key green (#00FF00) background filling the whole picture: the SAME character drawn FIVE times in ONE row, left to right, in exactly this order: {order}. "
            "Each figure is complete (the whole body from head to feet), about the same size, with clear empty green space between the figures so that none touches another, "
            "flat even studio light, leave a clear empty green margin above every head and below every foot (nothing touches the picture edge), no floor, no cast shadow, no props, no other objects, NO green on the character, no text, no letters, a real photograph taken on a smartphone, real skin texture, sharp, " + ANATOMY)


def chroma_cutouts(sheet, outdir, prefix, max_n=5):
    """A green-screen character sheet -> one transparent PNG per figure (left to right). The green is removed with a soft edge and the green light on the edges is taken out."""
    np = _np()
    from scipy import ndimage as ndi
    im = np.asarray(Image.open(sheet).convert("RGB"), np.float32)
    h_, w_ = im.shape[:2]
    border = np.concatenate([im[:6].reshape(-1, 3), im[-6:].reshape(-1, 3), im[:, :6].reshape(-1, 3), im[:, -6:].reshape(-1, 3)])
    bg = np.median(border, axis=0)
    if not (bg[1] > bg[0] + 40 and bg[1] > bg[2] + 40):
        log("  character sheet has no green background:", [int(v) for v in bg])
        return []
    r, g, b = im[..., 0], im[..., 1], im[..., 2]
    rel = (g - np.maximum(r, b)) / (g + 1.0)  # how green a pixel is, relative to its own brightness (dark green screen parts count too)
    alpha = np.clip((0.55 - rel) / 0.25, 0.0, 1.0)
    alpha[g < 25] = 1.0  # very dark = never the screen
    hard = ndi.binary_opening(alpha > 0.5, iterations=1)
    lab, cnt = ndi.label(hard)
    objs = ndi.find_objects(lab)
    cand = []
    for i, sl in enumerate(objs):
        area = int((lab[sl] == i + 1).sum())
        hh, ww = sl[0].stop - sl[0].start, sl[1].stop - sl[1].start
        if area > 0.006 * h_ * w_ and hh > 0.16 * h_:
            cand.append((sl[1].start, i + 1, sl))
    cand.sort()
    outs = []
    spill = np.clip((rel - 0.10) / 0.25, 0.0, 1.0)[..., None]
    g2 = np.minimum(g, np.maximum(r, b) * 1.02 + 4.0)
    clean = np.stack([r, g * (1 - spill[..., 0]) + g2 * spill[..., 0], b], axis=-1)  # no green light on the edges
    for x0_, lid, sl in cand[:max_n]:
        m = ndi.binary_dilation(lab == lid, iterations=3)
        a = alpha * m
        a = ndi.grey_erosion(a, size=(2, 2))
        a = ndi.gaussian_filter(a, 0.7)
        pad = 6
        y0, y1 = max(0, sl[0].start - pad), min(h_, sl[0].stop + pad)
        xa, xb = max(0, sl[1].start - pad), min(w_, sl[1].stop + pad)
        rgba = np.dstack([np.clip(clean[y0:y1, xa:xb], 0, 255), np.clip(a[y0:y1, xa:xb], 0, 1) * 255]).astype(np.uint8)
        p = Path(outdir) / f"{prefix}_{len(outs)}.png"
        Image.fromarray(rgba, "RGBA").save(p)
        outs.append((p, int(sl[0].stop - sl[0].start)))
    return outs


def cast_cutouts(scenes, imgdir):
    """The characters as CUT-OUTS: green-screen character sheets (two per main character = ten poses: stand, walk, run, crouch, jump, sit, lie, afraid, point, attack) -> transparent figures.
    Every picture that shows these people gets an EMPTY background (the scenery only) and the figures are laid over it as actors (shot['char_layers']): for every sentence the poses
    (key frames) and the movement (walk / run / jump across, approach, fall ...) that the story needs. If a sheet fails, that person stays inside the pictures as before."""
    CAST["cuts"] = {}
    if not (CHAR_LAYER and CAST["on"]):
        return 0
    freq = {}
    for sc in scenes:
        for sh in sc.get("shots") or []:
            for c in sh.get("cast_ids") or []:
                freq[c] = freq.get(c, 0) + 1
    for cid in sorted(freq, key=lambda c: -freq[c])[:CHAR_MAX]:
        pr = f"{CAST['chars'][cid]['name']}: {CAST['chars'][cid]['desc']}. {CAST['style']}"
        ref = [CAST["refs"][cid]] if cid in CAST["refs"] else []
        cuts = {}
        for sn in range(CHAR_SHEETS):
            sheet = imgdir / f"sheet_{cid}_{sn}.png"
            best = []
            for attempt in range(2):
                try:
                    if gen_image_cast(pr, sheet, refs=ref, suffix=sheet_prompt_suffix(sn)):
                        got = chroma_cutouts(sheet, imgdir, f"cut_{cid}_{sn}")
                        if len(got) > len(best):
                            best = got
                        if len(got) == 5:
                            break
                except Exception as e:  # noqa
                    log(f"  character sheet {cid}/{sn} failed: {type(e).__name__}: {str(e)[:100]}")
            if len(best) >= 3:  # the figures stand in the given order; with a missing or merged figure the order is only a guess, so at least 3 are needed
                mh = max(hp for _, hp in best)
                for (p, hp), (pose, _) in zip(best, POSE_SHEETS[sn]):
                    cuts[pose] = (str(p), max(0.35, min(1.0, hp / float(mh))))
        if cuts:
            CAST["cuts"][cid] = cuts
    log(f"cast: character cut-outs ready for {sorted(CAST['cuts'])} (poses: {dict((c, sorted(v)) for c, v in CAST['cuts'].items())})")
    side, bgn, n = 1, 0, 0
    wide = ("wide shot", "medium wide shot", "low-angle wide shot", "eye-level wide shot")
    for sc in scenes:
        for sh in sc.get("shots") or []:
            ids = [c for c in (sh.get("cast_ids") or []) if c in CAST["cuts"]]  # only the background is drawn; the people come on top as cut-outs
            if not ids:
                continue  # no cut-out at all (every sheet failed): the picture stays as it was
            acts = sh.get("cast_acts") or {}
            layers = []
            for j, c in enumerate(ids[:2]):
                cuts = CAST["cuts"][c]
                a_ = acts.get(c) or {}
                move = a_.get("move") if a_.get("move") in MOVES else "stay"
                poses = [p_ for p_ in (a_.get("poses") or []) if p_ in POSE_NAMES][:3] or ["stand"]
                wts = None
                if move == "jump_across":  # a leap is always: crouch, the jump, the landing
                    poses, wts = ["crouch", "jump", "crouch"], [0.2, 0.62, 0.18]
                elif move in ("walk_across",) and poses == ["stand"]:
                    poses = ["walk"]
                elif move == "run_across" and poses == ["stand"]:
                    poses = ["run"]
                elif move == "fall" and poses == ["stand"]:
                    poses = ["afraid", "lie"]
                elif move == "lunge" and poses == ["stand"]:
                    poses = ["crouch", "attack"]
                keys = []
                for p_ in poses:
                    q_ = pose_pick(cuts, p_)
                    if q_:
                        keys.append({"png": cuts[q_][0], "rel": cuts[q_][1], "pose": q_})
                if not keys:
                    continue
                d_ = a_.get("dir")
                dr = 1 if d_ == "right" else (-1 if d_ == "left" else side)
                moving = move in ("walk_across", "run_across", "jump_across", "lunge")
                slot = 0.0 if (moving and len(ids) == 1) else ((-0.7, 0.7)[j] if len(ids) > 1 else 0.55 * side)
                layers.append({"name": CAST["chars"][c]["name"], "png": keys[0]["png"], "slot": slot, "keys": keys, "kw": wts, "move": move, "dir": dr, "size": a_.get("size") or "", "depth": a_.get("depth") or "mid",
                           "appear": a_.get("appear", 0.0), "leave": a_.get("leave", 1.0)})
            if not layers:
                continue
            side = -side
            loc = sh.get("cast_loc") or next(iter(CAST["locs"]), "")
            place = CAST["locs"].get(loc, "a quiet place of the story")
            scene_ = sh.get("cast_scene") or ""
            bgn += 1
            sh["prompt_en"] = clean_short(f"{wide[bgn % len(wide)]} of an EMPTY place, nobody in it: {scene_ + '. ' if scene_ else ''}{place}. No people, no humans, no animals, no figures, no silhouettes, no faces. "
                                           f"Open free ground space in the lower middle of the picture. {CAST['style']}", 800)
            sh["cast_ids"] = []
            sh["char_layers"] = layers
            n += 1
    log(f"cast: {n} pictures are now empty places with acting character cut-outs on top")
    return n


IMG_NOTE = [""]


def emergency_picture(out, seed=0):
    """Last resort when not a single picture could be made: a dark atmospheric frame (the camera moves, the source cards and labels still tell the story)."""
    import numpy as np
    rng = np.random.RandomState(seed + 7)
    w, h = 1920, 1080
    yy, xx = np.mgrid[0:h, 0:w].astype(np.float32)
    top, bot = np.array([46, 30, 24], np.float32), np.array([8, 6, 8], np.float32)
    k = (yy / h)[..., None]
    im = top * (1 - k) + bot * k
    glow = np.exp(-(((xx - w * (0.35 + 0.3 * rng.rand())) / (w * 0.35)) ** 2 + ((yy - h * 0.45) / (h * 0.45)) ** 2))[..., None]
    im = im + glow * np.array([70, 40, 20], np.float32)
    vig = 1 - 0.55 * (((xx - w / 2) / (w / 2)) ** 2 + ((yy - h / 2) / (h / 2)) ** 2)[..., None]
    im = im * np.clip(vig, 0.25, 1) + rng.randn(h, w, 1).astype(np.float32) * 3.0
    Image.fromarray(np.clip(im, 0, 255).astype(np.uint8)).save(out)
    return out


def pick_fill(pool, uses, prev_img, same_scene):
    """A missing picture is filled with a picture of THIS video that was used least so far (never the one that was just shown), preferably from the same scene."""
    cands = [q for q in same_scene if q != prev_img] or [q for q in pool if q != prev_img] or list(pool)
    if not cands:
        return None
    q = min(cands, key=lambda c: (uses.get(str(c), 0), -pool.index(c) if c in pool else 0))
    uses[str(q)] = uses.get(str(q), 0) + 1
    return q


def make_visuals(scenes, imgdir):
    """Generate the picture / clip of every shot (one per spoken sentence). Returns (failed, requested)."""
    failed = requested = 0
    prev_img = None
    pool, uses = [], {}  # every picture made in this run (to refill missing ones)
    for i, sc in enumerate(scenes):
        scene_imgs = []
        el_ = elapsed_min()
        if el_ > 100 and not VERIFY["off"]:
            VERIFY["off"] = True
            log(f"time guard ({el_:.0f} min used): picture checks off")
        if el_ > 125 and not LOCAL_SD["dead"]:
            LOCAL_SD["dead"] = True
            log("time guard: slow local AI pictures off")
        for k, sh in enumerate(sc["shots"]):
            p = imgdir / f"{i:03d}_s{k}.png"
            if elapsed_min() > 140 and prev_img:  # out of time: keep the previous picture, finish the video
                sh["image"] = prev_img
                continue
            if sh.get("motion") and sh.get("clip_en") and (PIXABAY_KEY or PEXELS_KEY) and CLIPS_MAX[0] > 0:
                CLIPS_MAX[0] -= 1
                try:
                    cp = imgdir / f"{i:03d}_s{k}.mp4"
                    if find_clip(english_search(sh["clip_en"]), cp):
                        fp = imgdir / f"{i:03d}_s{k}_clip.png"
                        run(["ffmpeg", "-y", "-i", cp, "-vf", "select=eq(n\\,10)", "-frames:v", "1", fp])
                        if not fp.exists():
                            run(["ffmpeg", "-y", "-i", cp, "-frames:v", "1", fp])
                        sh["clip"] = str(cp)
                        sh["image"] = fp
                        prev_img = fp
                        continue
                except Exception as e:  # noqa
                    log("stock clip failed:", type(e).__name__, str(e)[:100])
            if sh.get("motion") and sh.get("clip_en") and not sh["prompt_en"].strip():
                sh["prompt_en"] = "a real smartphone photo of " + sh["clip_en"]  # no clip found: a picture of the same subject
                sh["query_en"] = sh.get("query_en") or sh["clip_en"].split()[0]
            if not sh["prompt_en"].strip() and prev_img:
                sh["image"] = prev_img  # nothing new to show: the same picture stays
                continue
            if not sh["prompt_en"].strip():
                sh["prompt_en"] = FALLBACK_SCENE
            if prev_img and CF_STATE["used"] >= MAX_IMAGES and not PIXABAY_KEY:
                prev_img = pick_fill(pool, uses, prev_img, scene_imgs) or prev_img  # free-quota saver: reuse a picture of this video (the least used one)
                sh["image"] = prev_img
                continue
            requested += 1
            CF_STATE["used"] += 1
            if gen_image(sh["prompt_en"], p, "photo", query=sh.get("query_en", ""), entity=sh.get("entity_en", ""), ai_only=bool(sh.get("ai_only")),
                         refs=[CAST["refs"][c_] for c_ in (sh.get("cast_ids") or []) if c_ in CAST["refs"]]):
                sh["image"] = p
                prev_img = p
                pool.append(p)
                scene_imgs.append(p)
            else:  # the picture could not be made (quota used up): the video is still made - a picture of this video is used again
                failed += 1
                fill = pick_fill(pool, uses, prev_img, scene_imgs)
                if fill is None and CAST["refs"]:
                    fill = list(CAST["refs"].values())[0]
                if fill is None:
                    fill = emergency_picture(p, i)
                sh["image"] = fill
                prev_img = fill
        if i % 4 == 0:
            log(f"visuals scene {i + 1}/{len(scenes)} (failed pictures so far: {failed}/{requested})")
    return failed, requested


def pipeline():
    for tool in ("ffmpeg", "ffprobe"):
        if not shutil.which(tool):
            raise RuntimeError(f"{tool} not installed")
    if not GEMINI_KEY:
        raise RuntimeError("GEMINI_API_KEY missing")
    if not (CF_ACCOUNT and CF_TOKEN) and not ALLOW_POLLI:
        raise RuntimeError("CF_ACCOUNT_ID / CF_API_TOKEN secrets missing: watermark-free images need a free Cloudflare account")
    _np()
    if WORK.exists():
        shutil.rmtree(WORK)
    WORK.mkdir(parents=True)
    done = load_json(DONE_FILE, {"videos": []})
    wpms = load_json(WPM_FILE, {})
    random.seed()

    custom = os.environ.get("CUSTOM_STORY", "").strip()
    if custom.strip().lower() in ("0", "off", "no", "none", "false"):
        custom = ""
    own_story = ""
    use_g = TTS_PROVIDER in ("auto", "gemini") and bool(GEMINI_KEY)
    wpm_key = ("gemini" if use_g else "edge") + f"@{VOICE_SPEED:.2f}"  # the measured speed belongs to one voice AND one VOICE_SPEED
    wpm = float(wpms.get(wpm_key, WPM))
    if not (WPM_MIN <= wpm <= WPM_MAX):
        log(f"saved speaking speed {wpm:.0f} words/min is outside {WPM_MIN:.0f}-{WPM_MAX:.0f}: {WPM:.0f} is used")
        wpm = WPM
    if custom:  # the owner's own topic or full story: used instead of the automatic topic
        topic_en = " ".join(custom.split())[:200]  # only a one-line TITLE is given: the bot researches and writes the whole story itself
        cat, topic_hi = "custom", topic_en
        log(f"CUSTOM_STORY is set: the story is made from your title: {topic_en}")
        if own_story:  # a full story is never cut to the short test length
            globals()["TEST_SEC"] = 0
            globals()["MAX_IMAGES"] = int(os.environ.get("MAX_IMAGES", str(max(48, FIXED_SEC // 7))))
            CLIPS_MAX[0] = int(os.environ.get("MAX_CLIPS", "30"))
    else:
        cat, topic_en, topic_hi = pick_topic_any(done)
    style = random.choice(STYLES)
    target = FIXED_SEC or random.randint(MIN_SEC, MAX_SEC)
    if own_story and not FIXED_SEC:  # no length selected: the length follows the owner's story
        target = int(min(900, max(30, len(own_story.split()) / wpm * 60)))
    log(f"TOPIC: {topic_en} | category={cat} | style={style[0]} | target={target}s | wpm={wpm:.0f} | voice speed x{VOICE_SPEED:.2f}")

    GROUND_SRC.clear()
    if own_story:
        research_story(own_story, topic_en)  # only to find real sources for the description; the story itself is never changed
        facts, sources = ("THE OWNER'S OWN STORY. Follow it faithfully: keep its facts, names, order and meaning, and only polish the wording into natural spoken Hindi "
                          "and cut it into scenes. Do not add new facts.\n"
                          + (f"LENGTH: the video must be about {target} seconds. If the story is longer than that, keep the most important events in their real order and drop minor details; "
                             f"if it is shorter, tell it slower with more of its own detail (never invent facts).\n" if FIXED_SEC else "")
                          + own_story[:12000]), []
    else:
        facts, sources = research(topic_en)
    try:
        collect_sources(topic=topic_en, story=own_story)
    except Exception as e:  # noqa
        log("collect_sources failed:", str(e)[:100])
    try:
        ensure_sources(topic_en, own_story)
    except Exception as e:  # noqa
        log("ensure_sources failed:", str(e)[:100])
    if not own_story and passages_block():
        facts = (facts or "") + "\n\n" + passages_block()
    script = own_story_script(own_story, topic_en) if (own_story and not FIXED_SEC) else write_script(topic_en, cat, style, target, facts, wpm)
    scenes = script["scenes"]
    mood = script["mood"] or MOOD_MAP.get(cat, "wonder")
    log(f"script ready: {len(scenes)} scenes, {word_count(script)} words, mood={mood}")

    tdir = WORK / "voice"
    voice = make_voice_auto(scenes, tdir)
    total = ffprobe_dur(voice)
    log(f"voice ({VOICE_USED[0]}) length {fmt_time(total)} (target {fmt_time(target)})")
    if FIXED_SEC:
        for attempt in (1, 2, 3):
            if abs(total - target) <= target * 0.06:
                break
            new_words = int(word_count(script) * target / max(total, 1) * (1.04 if total < target else 1.0))
            log(f"selected length {fmt_time(target)}, voice is {fmt_time(total)}: rescaling the script to ~{new_words} words (try {attempt})")
            try:
                script = expand_script(script, new_words, facts) if total < target else rescale_script(script, new_words)
                scenes = script["scenes"]
                shutil.rmtree(tdir, ignore_errors=True)
                voice = make_voice_auto(scenes, tdir)
                total = ffprobe_dur(voice)
                log(f"new voice length {fmt_time(total)}")
            except Exception as e:  # noqa
                log("rescale failed, continuing:", e)
                break
        log(f"final voice length {fmt_time(total)} for the selected {fmt_time(target)} ({(total - target) / target * 100:+.1f}%)")
    elif not own_story:
        lo_ok, hi_ok = ((TEST_SEC * 0.4, TEST_SEC * 2.2) if TEST_SEC else (MIN_SEC - 30, MAX_SEC + 45))
        if not (lo_ok <= total <= hi_ok):
            new_words = int(word_count(script) * target / total)
            log(f"length far off-range, rescaling script to ~{new_words} words")
            try:
                script = rescale_script(script, new_words)
                scenes = script["scenes"]
                shutil.rmtree(tdir, ignore_errors=True)
                voice = make_voice_auto(scenes, tdir)
                total = ffprobe_dur(voice)
                log(f"new voice length {fmt_time(total)}")
            except Exception as e:  # noqa
                log("rescale failed, continuing:", e)

    # picture plan: ONE picture / clip per spoken sentence, inside the story's country / culture, same people in every picture
    story_context(topic_en, own_story, script)
    try:
        snap_to_sentences(scenes, topic_en)
    except Exception as e:  # noqa
        log("snap_to_sentences failed:", type(e).__name__, str(e)[:100])
    try:
        apply_context(scenes)
    except Exception as e:  # noqa
        log("apply_context failed:", type(e).__name__, str(e)[:100])
    try:
        cast_build(topic_en, own_story, script)
        cast_plan(scenes, topic_en)
    except Exception as e:  # noqa
        CAST["on"] = False
        log("cast failed, normal pictures are used:", type(e).__name__, str(e)[:120])
    prov = "gemini" if VOICE_USED[0].startswith("gemini") else "edge"
    measured = round(word_count(script) / (total / 60), 1)
    if WPM_MIN <= measured <= WPM_MAX:  # only a normal full-length video teaches the speed
        wpms[f"{prov}@{VOICE_SPEED:.2f}"] = measured
    save_json(WPM_FILE, wpms)

    imgdir = WORK / "img"
    imgdir.mkdir()
    try:
        cast_refs(scenes, imgdir)
    except Exception as e:  # noqa
        log("cast refs failed:", type(e).__name__, str(e)[:120])
    try:
        cast_cutouts(scenes, imgdir)
    except Exception as e:  # noqa
        log("cast cut-outs failed, people stay inside the pictures:", type(e).__name__, str(e)[:120])
    failed, requested = make_visuals(scenes, imgdir)
    abort_pct = float(os.environ.get("IMAGE_ABORT_PCT") or "0")  # 0 = the video is ALWAYS made; e.g. 35 = cancel when more than 35% of the pictures are missing
    if failed:
        log(f"{failed}/{requested} pictures could not be made (quota): pictures of this video are used again. Image problems: {fail_summary()}")
        IMG_NOTE[0] = f"⚠️ {failed}/{requested} picture quota ki wajah se nayi nahi ban payi (purani pictures dobara use hui). Kal ke run mein limit reset hoti hai.\n"
    if abort_pct and failed > requested * abort_pct / 100.0:
        raise RuntimeError(f"too many pictures missing ({failed}/{requested}); not publishing junk. "
                           f"Image problems: {fail_summary()}")

    silent = build_video(scenes, WORK / "build")
    music = WORK / "music.wav"
    make_music(total, music, mood)
    outdir = WORK / "out"
    outdir.mkdir()
    final = outdir / "video.mp4"
    mux_final(silent, voice, music, final, max_mb=44 if UPLOAD_MODE == "telegram" else None)
    log(f"final video {fmt_time(ffprobe_dur(final))}, {final.stat().st_size / 1e6:.1f} MB")

    any_img = next((sh["image"] for s in scenes for sh in s["shots"] if sh.get("image")), None)
    outdir.mkdir(exist_ok=True)
    thumb, thumb_alt = outdir / "thumbnail.jpg", None
    try:  # AI thumbnail: Gemini plans it for THIS story, Cloudflare paints a clear photo of the subject, one of 4 reference styles
        made = make_thumbs_ai(script, topic_en, imgdir, outdir)
        thumb, thumb_alt = made[0][0], (made[1][0] if len(made) > 1 else None)
    except Exception as e:  # noqa
        log("AI thumbnail failed, using the classic thumbnail:", type(e).__name__, str(e)[:160])
        hero = real_thumb_image(script, topic_en, imgdir, any_img)
        text = script["thumb_text_hi"] or script["title_hi"]
        layout, accent = pick_thumb_layout(script, topic_en)
        log("thumbnail layout:", layout)
        make_thumb_clean(hero, text, thumb, layout, accent)
    hero = thumb  # (only used by the then/now thumbnail below)
    hero = real_thumb_image(script, topic_en, imgdir, any_img) if script["thumb_prompt2_en"] else hero
    text = script["thumb_text_hi"] or script["title_hi"]
    thumb2 = None
    if script["thumb_prompt2_en"]:
        other = imgdir / "thumb2.png"
        if gen_image(script["thumb_prompt2_en"], other, "thumb", query=script.get("thumb_query2_en") or ""):
            try:
                thumb2 = outdir / "thumbnail_thenow.jpg"
                make_thumb_split(hero, other, text, script["thumb_left_hi"], script["thumb_right_hi"], thumb2)
            except Exception as e:  # noqa
                log("split thumbnail failed:", e)
                thumb2 = None

    tags3 = " ".join("#" + re.sub(r"\s+", "", t) for t in script["tags"][:3])
    lines = [script["description_hi"], ""]
    if SRC_LIST:
        lines.append("📚 Sources:")
        lines += [f"• {x['title']} — {x['url']}" for x in SRC_LIST]
    elif sources:
        lines.append("📚 जानकारी के लिए खोज में देखे गए स्रोत: " + ", ".join(sources))
    if IMG_CREDITS:
        lines += ["🖼 Image credits (Wikimedia Commons / Wikipedia, open licences):"] + ["• " + c for c in IMG_CREDITS[:25]]
    lines += ["🤖 इस वीडियो में AI आवाज़ और कहीं-कहीं AI से बनी तस्वीरों का उपयोग किया गया है।", "", tags3]
    meta = {"title": script["title_hi"], "description": "\n".join(lines), "tags": script["tags"]}
    (outdir / "meta.json").write_text(json.dumps(meta, ensure_ascii=False, indent=1), encoding="utf-8")

    note = []
    if not facts:
        note.append("⚠️ Is baar facts search se verify nahi hue, public karne se pehle facts khud zaroor check karein.")
    if failed:
        note.append(f"ℹ️ {failed}/{requested} pictures nahi ban saki (unki jagah purani image lagi).")
    yt_id = None
    if UPLOAD_MODE == "youtube":
        yt_id = youtube_upload(final, thumb, meta)
        if meta.get("warn"):
            note.append("⚠️ " + meta["warn"])
    fb_id = facebook_upload(final, meta)

    head = (f"✅ Nayi video ready: {meta['title']}\nLambai: {fmt_time(total)}\nTopic: {topic_en}\n"
            f"Awaaz: {VOICE_USED[0]} (speed x{VOICE_SPEED:.2f})\nMusic mood: {mood}\n" + IMG_NOTE[0])
    if yt_id:
        head += f"YouTube (private): https://studio.youtube.com/video/{yt_id}/edit\n"
    if fb_id:
        head += "Facebook: unpublished video upload hui (Publishing Tools mein dekhein).\n"
    checklist = ("\nReview checklist:\n1) Shuru ke 15 second ka hook sach hai?\n2) Facts sahi hain?\n"
                 "3) Awaaz theek hai?\n4) Upload ke time 'Altered/synthetic content' = Yes rakhein.\n"
                 "5) Sab theek ho to Public karein.")
    notify(head + "\n".join(note) + checklist)

    if UPLOAD_MODE != "youtube":
        notify("TITLE:\n" + meta["title"] + "\n\nDESCRIPTION:\n" + meta["description"] + "\n\nTAGS:\n" + ", ".join(meta["tags"]))
        ok = tg_send_file(Path(MASTER_NOTE[0]) if MASTER_NOTE[0] else final, "video", meta["title"])
        tg_send_file(thumb, "doc", "Thumbnail 1")
        if thumb_alt:
            tg_send_file(thumb_alt, "doc", "Thumbnail 2 (alag style)")
        try:
            tg_send_file(write_subtitles(scenes, outdir), "doc", "Subtitles (SRT) - video par nahi dikhte, sirf editor ke liye")
        except Exception as e:  # noqa
            log("subtitle file failed:", type(e).__name__, str(e)[:100])
        if thumb2:
            tg_send_file(thumb2, "doc", "Thumbnail 2 (then/now)")
        if not ok:
            notify("⚠️ Video Telegram par nahi ja saki (size/limit). GitHub Actions ke 'Artifacts' se download karein.")

    done["videos"].append({"date": datetime.now(timezone.utc).isoformat(timespec="seconds"), "topic_en": topic_en,
                           "title_hi": meta["title"], "category": cat, "style": style[0],
                           "mood": mood, "seconds": round(total), "voice": VOICE_USED[0][:20], "youtube_id": yt_id,
                           "facebook_id": fb_id})
    save_json(DONE_FILE, done)
    log("DONE")


def check():
    res = []

    def t(name, fn):
        try:
            res.append((name, True, str(fn() or "ok")[:300]))
        except Exception as e:  # noqa
            res.append((name, False, f"{type(e).__name__}: {str(e)[:600]}"))

    t("ffmpeg", lambda: run(["ffmpeg", "-version"]).stdout.splitlines()[0])
    t("hindi-shaping(raqm)", lambda: "ok" if features.check("raqm") else (_ for _ in ()).throw(RuntimeError("raqm missing: Hindi letters will break")))
    t("fonts", lambda: ", ".join(Path(font_path(r)).name for r in ("sub", "head", "title")))

    def sound():
        import numpy, scipy  # noqa
        make_music(6, Path("check_music.wav"), "wonder")
        return "numpy+scipy ok, music synth ok"

    t("music", sound)
    t("gemini-text", lambda: gemini("Reply with the single word: ready", temperature=0)[0])

    def voice_check():
        p = Path("check_voice.src")
        tts_gemini("नमस्ते दोस्तों, आज हम प्रकृति की एक अद्भुत बात जानेंगे।", p, "wonder")
        d = ffprobe_dur(p)
        p.unlink(missing_ok=True)
        return f"natural Gemini voice {GEMINI_VOICE} works ({d:.1f}s)"

    def edge_check():
        p = Path("check.mp3")
        tts_one("नमस्ते दोस्तों, आज हम प्रकृति की एक अद्भुत बात जानेंगे", p, "wonder")
        return f"{p.stat().st_size} bytes"

    t("voice-gemini(natural)", voice_check)
    t("voice-edge(backup)", edge_check)

    def cf_check():
        if not (CF_ACCOUNT and CF_TOKEN):
            raise RuntimeError("CF_ACCOUNT_ID / CF_API_TOKEN secret missing")
        ok = img_cloudflare("a red apple on a table, studio photo", Path("check.png"), (1080, 1080))
        if not ok:
            raise RuntimeError("Cloudflare image failed: " + fail_summary())
        return "watermark-free images work"

    t("images(cloudflare)", cf_check)
    if PIXABAY_KEY:
        def pix_check():
            if not pixabay_photo("lion", Path("check_pix.png")):
                raise RuntimeError("Pixabay returned no photo")
            return "real photos OK"
        t("images(pixabay real photos)", pix_check)
    else:
        log("Pixabay key not set (optional): real photos disabled")
    if UPLOAD_MODE == "youtube":
        def ytc():
            from google.oauth2.credentials import Credentials
            from google.auth.transport.requests import Request
            c = Credentials(None, refresh_token=os.environ["YT_REFRESH_TOKEN"],
                            token_uri="https://oauth2.googleapis.com/token", client_id=os.environ["YT_CLIENT_ID"],
                            client_secret=os.environ["YT_CLIENT_SECRET"])
            c.refresh(Request())
            return "token ok"
        t("youtube-token", ytc)
    lines = [("✅" if ok else "❌") + f" {n}: {m}" for n, ok, m in res]
    notify("Health check v4 (" + UPLOAD_MODE + " mode)\n" + "\n".join(lines))
    for f in ("check.mp3", "check.png", "check_voice.src", "check_sfx.wav", "check_music.wav"):
        Path(f).unlink(missing_ok=True)
    must = {"ffmpeg", "hindi-shaping(raqm)", "fonts", "music", "gemini-text", "images(cloudflare)"}
    return all(ok for n, ok, _m in res if n in must)


def selftest():
    """Offline build test: fake voice (tone bursts with pauses), fake pictures. Checks voice timeline, plain video build, music and final mix."""
    os.environ["ES_MAP_AI"] = "0"
    os.environ["ES_PERSON_PORTRAIT"] = "0"
    np = _np()
    assert find_date("१९ जुलाई 1985 को सुमित्रा") == (1985, "19 JULY 1985") and find_date("सन 1947 में")[0] == 1947 and find_date("कोई साल नहीं") is None  # the year / date finder
    for sd_ in EDIT_SYSTEMS:  # every registered overlay system must plan and draw once without an error
        if sd_["builtin"]:
            continue
        cl_ = sd_["cls"]
        smp_ = getattr(cl_, "sample", None) or [(0.0, 3.0, "१९ जुलाई 1985 को सुमित्रा"), (30.0, 33.0, "सन 1991 में कुछ हुआ")]
        if sd_["name"] in ("year_slider", "name_tag"):
            smp_ = [(0.0, 3.0, "१९ जुलाई 1985 को सुमित्रा"), (30.0, 33.0, "सन 1991 में कुछ हुआ")]
        env_ = getattr(cl_, "sample_env", {})
        old_ = {k_: os.environ.get(k_) for k_ in env_}
        os.environ.update(env_)
        try:
            evs_ = cl_.plan({"sents": smp_, "dur": 60.0, "rnd": random.Random(1), "names": [{"en": "Sumitra", "hi": "सुमित्रा"}]})
        finally:
            for k_, v_ in old_.items():
                if v_ is None:
                    os.environ.pop(k_, None)
                else:
                    os.environ[k_] = v_
        if not evs_:
            assert getattr(cl_, "allow_empty", False), f"edit system {sd_['name']} planned nothing for a sentence that should trigger it"
            continue
        os.environ.update(env_)
        for ev_ in evs_[:2]:
            out_ = cl_.draw(Image.new("RGB", (W, H), (40, 30, 30)), (ev_["t0"] + ev_["t1"]) / 2, ev_)
            assert out_.size == (W, H), sd_["name"]
        for k_, v_ in old_.items():
            if v_ is None:
                os.environ.pop(k_, None)
    # the picture-replacing systems are tested above; here only the base video joins are measured
    os.environ["EDIT_SYSTEMS_OFF"] = "map_route,desk_collage,newspaper_headline,document_highlight,source_page,text_page,compare_split,dust,picture_wipe"
    t0 = WORK / "selftest"
    if t0.exists():
        shutil.rmtree(t0)
    t0.mkdir(parents=True)

    def fake_synth(text, out, tone=None):
        sents = [s for s in re.split(r"(?<=[।?!\.])\s+", text) if s.strip()]
        parts = [np.zeros(int(0.12 * SR), np.float32)]
        for s in sents:
            n = int(max(0.6, 0.30 * len(s.split())) * SR)
            tt = np.arange(n) / SR
            parts.append((0.4 * np.sin(2 * np.pi * (140 + 20 * np.sin(tt * 3)) * tt) * np.minimum(1, np.minimum(tt / 0.03, (n / SR - tt) / 0.03))).astype(np.float32))
            parts.append(np.zeros(int(0.45 * SR), np.float32))
        write_wav(out, np.concatenate(parts))

    texts = ["रात के ग्यारह बज रहे हैं। तभी बगल के कमरे से आवाज आती है। कमरे में कोई नहीं था। कोई भी नहीं।",
             "अगले दिन पुलिस गाँव पहुँची। जांच में पता चला कि दरवाज़ा अंदर से बंद था। यही सबसे बड़ा सवाल था।",
             "रिपोर्ट्स के मुताबिक उस साल चार लोग लापता हुए। आखिर उन्हें कौन ले गया? जवाब आज तक नहीं मिला।"]
    scenes = [{"narration_hi": t, "type": "photo", "shots": []} for t in texts]
    for post in (1.0, 1.25):
        voice = make_voice(scenes, t0 / f"voice_{post}", synth=fake_synth, chunk_words=14, post_tempo=post)
        total = ffprobe_dur(voice)
        ssum = sum(sc["dur"] for sc in scenes)
        assert abs(ssum - total) < 0.05, f"scene durations {ssum:.2f} do not add up to the voice {total:.2f}"
        for sc in scenes:
            assert sc["sent"][0][2] == 0 and abs(sc["sent"][-1][3] - sc["dur"]) < 0.05
            assert all(b > a for _x, _y, a, b in sc["sent"]), "a sentence slot is empty"
            assert len(sc["wt"]) == len(sc["narration_hi"].split())
        log(f"voice test x{post}: {total:.1f}s, slots " + str([len(sc['sent']) for sc in scenes]))
    # one fake picture per sentence
    cols = [(200, 60, 60), (60, 160, 90), (60, 90, 200), (210, 170, 40)]
    n = 0
    for sc in scenes:
        sc["shots"] = []
        for k, (a, b, s0, s1) in enumerate(sc["sent"]):
            p = t0 / f"img{n}.png"
            im = Image.new("RGB", (1920, 1080), cols[n % 4])
            dr = ImageDraw.Draw(im)
            for q in range(0, 1920, 120):
                dr.rectangle([q, 0, q + 40, 1080], fill=tuple(min(255, c + 40) for c in cols[n % 4]))
            dr.ellipse([600 + 80 * n, 300, 1300 + 80 * n, 800], fill=(250, 250, 250))
            im.save(p)
            sc["shots"].append({"text_hi": " ".join(sc["narration_hi"].split()[a:b]), "prompt_en": "x", "image": p})
            n += 1
    scenes[1]["shots"][2]["image"] = scenes[1]["shots"][1]["image"]  # same picture twice in a row = one longer shot
    A_, B_ = Image.open(scenes[0]["shots"][0]["image"]).convert("RGB").resize((W, H)), Image.open(scenes[0]["shots"][1]["image"]).convert("RGB").resize((W, H))
    portal_t = _find_portal(A_)
    for frame in (_frame_geom(None, (0.5, 0.5)), _frame_geom(portal_t, (0.5, 0.5)), _frame_geom(_portal_from_rect((480, 200, 800, 520)), (0.5, 0.5))):
        fw, fh = frame[2] - frame[0], frame[3] - frame[1]
        assert abs(fw * 9 - fh * 16) < 1e-3 and 0 <= frame[0] and frame[2] <= W and 0 <= frame[1] and frame[3] <= H, "the frame is not a 16:9 frame inside the picture"
        for kind in FX_KINDS:  # every zoom must start exactly on the first picture and end exactly on the next one
            f0 = np.abs(np.asarray(_transition_frame(kind, A_, B_, 0.5 / 40, {"frame": frame}), float) - np.asarray(A_, float)).mean()
            f1 = np.abs(np.asarray(_transition_frame(kind, A_, B_, 39.5 / 40, {"frame": frame}), float) - np.asarray(B_, float)).mean()
            assert f0 < 0.5 and f1 < 0.5, f"zoom {kind} does not start / end on the pictures ({f0:.2f}, {f1:.2f})"
    frame0 = _frame_geom(None, (0.5, 0.5))
    fw0 = frame0[2] - frame0[0]
    quad0 = [(frame0[0] + 4, frame0[1]), (frame0[2] - 4, frame0[1]), (frame0[2] + 6, frame0[3]), (frame0[0] - 6, frame0[3])]  # a frame stuck on a picture on a tilted surface
    f0 = np.abs(np.asarray(_transition_frame("frame_in", A_, B_, 0.5 / 40, {"frame": frame0, "quad": quad0}), float) - np.asarray(_frame_quad_card(A_, B_, quad0), float)).mean()
    f1 = np.abs(np.asarray(_transition_frame("frame_in", A_, B_, 39.5 / 40, {"frame": frame0, "quad": quad0}), float) - np.asarray(B_, float)).mean()
    g0 = np.abs(np.asarray(_transition_frame("frame_out", A_, B_, 0.5 / 40, {"frame": frame0, "quad": quad0}), float) - np.asarray(A_, float)).mean()
    g1 = np.abs(np.asarray(_transition_frame("frame_out", A_, B_, 39.5 / 40, {"frame": frame0, "quad": quad0}), float) - np.asarray(_frame_quad_card(B_, A_, quad0), float)).mean()
    assert max(f0, f1, g0, g1) < 1.5, f"a frame that belongs to a picture does not join the zoom without a jump ({f0:.2f}, {f1:.2f}, {g0:.2f}, {g1:.2f})"
    log(f"all zooms through the 16:9 frame start and end exactly on their pictures (window / door found in the test picture: {portal_t is not None})")
    globals()["VIDEO_MODE"] = "transitions"  # the flat pictures with the zoom transitions
    try:
        silent = build_video(scenes, t0 / "build")
    finally:
        globals()["VIDEO_MODE"] = "mixed"
    r = subprocess.run(["ffmpeg", "-v", "error", "-i", str(silent), "-vf", "scale=160:90,format=gray", "-f", "rawvideo", "-"], capture_output=True)
    fr = np.frombuffer(r.stdout, np.uint8).reshape(-1, 90, 160).astype(np.float32)
    dif = np.abs(np.diff(fr, axis=0)).mean(axis=(1, 2))
    log(f"frames {len(fr)}, frame-to-frame change: median {np.median(dif):.2f}, biggest {dif.max():.2f}")
    jump = max(dif[i] / max(dif[i - 1], dif[i + 1], 0.8) for i in range(1, len(dif) - 1))
    assert jump < 3.0, f"a sudden jump in the video (ratio {jump:.1f}): a transition does not join its pictures smoothly"
    log(f"smoothness: sharpest frame-to-frame jump ratio {jump:.1f} (a cut would be far above 3)")
    assert np.median(dif) > 0.0, "the pictures are completely still: the slow push-in is not working"
    sil2 = build_video_scroll(scenes, t0 / "mixed", mixed=True, pattern=["glide", "effect"])  # the 3D mode: glides and transition effects both have to be in the video
    r2 = subprocess.run(["ffmpeg", "-v", "error", "-i", str(sil2), "-vf", "scale=160:90,format=gray", "-f", "rawvideo", "-"], capture_output=True)
    f2 = np.frombuffer(r2.stdout, np.uint8).reshape(-1, 90, 160).astype(np.float32)
    d2 = np.abs(np.diff(f2, axis=0)).mean(axis=(1, 2))
    jump2 = max(d2[i] / max(d2[i - 1], d2[i + 1], 0.8) for i in range(1, len(d2) - 1))
    assert abs(ffprobe_dur(sil2) - total) < 0.1, "3D video has the wrong length"
    assert jump2 < 3.0, f"3D mode: a sudden jump (ratio {jump2:.1f})"
    assert (d2 < 0.02).sum() == 0, "3D mode: the picture stands completely still somewhere"
    log(f"3D mode OK (glides and transition effects): {ffprobe_dur(sil2):.1f}s, sharpest jump ratio {jump2:.1f}, never still")
    music = t0 / "music.wav"
    make_music(total, music, "mystery")
    final = t0 / "video.mp4"
    mux_final(silent, voice, music, final)
    vd, ad = ffprobe_dur(silent), total
    assert abs(vd - ad) < 0.1, f"video {vd:.2f}s and voice {ad:.2f}s differ"
    log(f"SELFTEST OK: {final} {ffprobe_dur(final):.1f}s (voice {total:.1f}s, video {vd:.1f}s) {final.stat().st_size / 1e6:.2f}MB, {n} sentence pictures")


def _ctx_text(story, script):
    """The text the story-context question is asked about: the owner's story, or the narration of the script."""
    if story:
        return str(story)
    if isinstance(script, dict):
        return " ".join(str(sc.get("narration_hi", "")) for sc in (script.get("scenes") or []))
    return str(script or "")


def _edge_rate():
    """Edge TTS has a real speed setting: VOICE_SPEED 1.12 -> '+12%'. Nothing else about the voice is touched."""
    return f"{int(round((VOICE_SPEED - 1.0) * 100)):+d}%"


def align_cuts(sil, weights, total):
    """One piece of narration was spoken in ONE go. Among the real pauses (silences) of that audio, find the ones that sit between the sentences.
    weights = text length of every sentence; returns the middle of the pause between sentence k and k+1 (k = 0..n-2).
    If there are not enough pauses, the cuts are placed in proportion to the text length."""
    n = len(weights)
    if n <= 1:
        return []
    tw = float(sum(weights))
    exp = [total * w / tw for w in weights]

    def proportional():
        acc, out = 0.0, []
        for k in range(n - 1):
            acc += exp[k]
            out.append(acc)
        return out

    M = len(sil)
    if M < n - 1:
        return proportional()
    INF = 1e9
    dp = [[INF] * M for _ in range(n - 1)]
    bk = [[-1] * M for _ in range(n - 1)]
    mid = [(a + b) / 2 for a, b in sil]
    for j in range(M):
        dp[0][j] = abs(mid[j] - exp[0]) / (exp[0] + 0.8) - 0.4 * min(sil[j][1] - sil[j][0], 0.8)
    for k in range(1, n - 1):
        for j in range(M):
            bestc, bestp = INF, -1
            for jp in range(j):
                if dp[k - 1][jp] >= INF:
                    continue
                c = dp[k - 1][jp] + abs((mid[j] - mid[jp]) - exp[k]) / (exp[k] + 0.8)
                if c < bestc:
                    bestc, bestp = c, jp
            if bestp >= 0:
                dp[k][j] = bestc - 0.4 * min(sil[j][1] - sil[j][0], 0.8)
                bk[k][j] = bestp
    best, bj = INF, -1
    for j in range(M):
        if dp[n - 2][j] < INF:
            c = dp[n - 2][j] + abs((total - mid[j]) - exp[n - 1]) / (exp[n - 1] + 0.8)
            if c < best:
                best, bj = c, j
    if bj < 0:
        return proportional()
    pick = [bj]
    for k in range(n - 2, 0, -1):
        pick.append(bk[k][pick[-1]])
    pick.reverse()
    return [mid[j] for j in pick]


def _voice_chunks(sents, chunk_words):
    """Groups of WHOLE sentences (never a sentence cut in two) of about chunk_words words."""
    chunks, cur, n = [], [], 0
    for k, st in enumerate(sents):
        w = len(st[3].split())
        if cur and n + w > chunk_words:
            chunks.append(cur)
            cur, n = [], 0
        cur.append(k)
        n += w
    if cur:
        chunks.append(cur)
    return chunks


def _shot_slots(sc):
    """[(shot, start, end)] inside the scene: one shot per spoken sentence, exactly in that sentence's time slot."""
    shots = list(sc.get("shots") or [])
    sent = sc.get("sent") or []
    dur = sc["dur"]
    if shots and len(shots) == len(sent):
        return [(sh, s0, s1) for sh, (_a, _b, s0, s1) in zip(shots, sent)]
    nw = max(1, len(sc["narration_hi"].split()))
    wt = sc.get("wt")
    starts, acc = [], 0
    for sh in shots:
        starts.append(acc)
        acc += max(1, len(str(sh.get("text_hi") or "").split()))
    out = []
    for k, sh in enumerate(shots):
        w0 = min(nw - 1, int(round(starts[k] * nw / max(1, acc))))
        t0 = 0.0 if k == 0 else (wt[w0][0] if wt and w0 < len(wt) else dur * w0 / nw)
        out.append([sh, t0, dur])
    for k in range(len(out) - 1):
        out[k][2] = out[k + 1][1]
    return [tuple(x) for x in out]


def _voice_gain_db(voice):
    """ONE constant gain (in dB) that brings the voice to a normal YouTube level (-16 LUFS), never so loud that it clips. Only measured here: the voice itself is not
    processed in any way (no compressor, no limiter, no equaliser), it is just played a little louder or quieter as a whole."""
    if os.environ.get("VOICE_LEVEL", "on").strip().lower() in ("off", "0", "no"):
        return 0.0
    r = subprocess.run(["ffmpeg", "-hide_banner", "-nostats", "-i", str(voice), "-af", "loudnorm=I=-16:TP=-1.5:LRA=11:print_format=json", "-f", "null", "-"],
                       capture_output=True, text=True)
    m = re.search(r'\{[^{}]*"input_i"[^{}]*\}', r.stderr, re.S)
    try:
        j = json.loads(m.group(0))
        li, tp = float(j["input_i"]), float(j["input_tp"])
        if not (math.isfinite(li) and math.isfinite(tp)):
            return 0.0
        return round(min(max(-16.0 - li, -6.0), 12.0, -1.5 - tp), 2)
    except Exception:  # noqa
        return 0.0


TRANSITION_SEC = float(os.environ.get("TRANSITION_SEC") or "2.0")  # length of the transition from one picture into the next (0 = hard cut)


_COLOR = ["-colorspace", "bt709", "-color_primaries", "bt709", "-color_trc", "bt709", "-color_range", "tv"]


_FIT = {}


SLOW_PUSH = max(0.0, float(os.environ.get("SLOW_PUSH") or "0.035"))  # very slow camera push-in on every picture, it never stops while the transitions happen (0 = off)


def _smooth(x, a, b):
    t = min(1.0, max(0.0, (x - a) / (b - a)))
    return t * t * (3 - 2 * t)


def _clip_frames(path, start, n):
    np = _np()
    d = ffprobe_dur(path) or 1.0
    ss = start % d if d > 0.6 else 0.0
    vf = f"fps={FPS},scale={W}:{H}:force_original_aspect_ratio=increase:in_color_matrix=auto,crop={W}:{H},setsar=1,format=rgb24"
    r = subprocess.run(["ffmpeg", "-v", "error", "-stream_loop", "-1", "-ss", f"{ss:.3f}", "-i", str(path), "-an", "-vf", vf,
                        "-frames:v", str(n), "-f", "rawvideo", "-pix_fmt", "rgb24", "-"], capture_output=True)
    k = len(r.stdout) // (W * H * 3)
    if k == 0:
        raise RuntimeError("clip frames could not be read")
    arr = np.frombuffer(r.stdout[:k * W * H * 3], np.uint8).reshape(k, H, W, 3)
    fr = [Image.fromarray(a) for a in arr]
    while len(fr) < n:
        fr.append(fr[-1])
    return fr[:n]


def _to_img(a):
    np = _np()
    return Image.fromarray(np.clip(a + 0.5, 0, 255).astype(np.uint8))


def _focus_spot(im):
    """The spot of picture A the next picture comes out of: the middle of A's main subject (kept away from the very edges)."""
    try:
        fx, fy = subject_center(im)
    except Exception:  # noqa
        fx, fy = 0.5, 0.5
    return min(0.7, max(0.3, fx)), min(0.68, max(0.32, fy))


def _smooth01(x):
    x = min(1.0, max(0.0, x))
    return x * x * (3 - 2 * x)


def _smoother01(x):
    x = min(1.0, max(0.0, x))
    return x * x * x * (x * (x * 6 - 15) + 10)


def _zoomview(im, Z, F):
    """The picture zoomed in Z times around the point F (F stays where it is on the screen)."""
    fx, fy = F
    return im.resize((W, H), Image.BICUBIC, box=(fx - fx / Z, fy - fy / Z, fx + (W - fx) / Z, fy + (H - fy) / Z))


def _gain(im, ratio, t):
    """Moves the average colour / brightness of a picture towards the other picture (t = 1 fully matched, 0 = untouched), so there is never a brightness or colour step where the two meet."""
    if ratio is None or t <= 0.003:
        return im
    np = _np()
    g = np.power(np.asarray(ratio, np.float32), t)
    return _to_img(np.asarray(im, np.float32) * g)


def _prep_still(path, tdir):
    """Every still is cropped to 16:9 ONCE (at 1920x1080, so a slow push-in stays sharp) and its main subject spot is found; returns (file, spot)."""
    key = str(path)
    if key not in _FIT:
        out = tdir / f"fit_{len(_FIT):04d}.png"
        im = ImageOps.fit(Image.open(path).convert("RGB"), (1920, 1080), Image.LANCZOS)
        im.save(out)
        _FIT[key] = (str(out), _focus_spot(im.resize((480, 270), Image.BILINEAR)))
    return _FIT[key]


def _push_z(tau, mode="push"):
    """Zoom of the very slow camera move tau seconds after the shot began: a push-in (the picture slowly gets closer) or a pull-out (it slowly gets further away).
    It slows down smoothly and never stops."""
    if SLOW_PUSH <= 0:
        return 1.0
    x = math.exp(-SLOW_PUSH * tau / 0.30)
    return 1.0 + 0.30 * (x if mode == "pull" else 1.0 - x)


def _still_frame(src, F, tau, mode="push"):
    """Frame of a still picture tau seconds after its shot began: a very slow push-in towards its main subject that is never at rest, so the camera
    is already moving when a transition starts and keeps moving when it ends."""
    z = _push_z(tau, mode)
    sw, sh = src.size
    fx, fy = F[0] * sw, F[1] * sh
    return src.resize((W, H), Image.BICUBIC, box=(fx - fx / z, fy - fy / z, fx + (sw - fx) / z, fy + (sh - fy) / z))


def _pipe_encode(out, frames):
    cmd = ["ffmpeg", "-y", "-v", "error", "-f", "rawvideo", "-pix_fmt", "rgb24", "-s", f"{W}x{H}", "-r", str(FPS), "-i", "-",
           "-vf", "scale=out_color_matrix=bt709:out_range=tv,format=yuv420p", "-c:v", "libx264", "-preset", "veryfast", "-crf", "18",
           "-r", str(FPS), "-pix_fmt", "yuv420p", "-video_track_timescale", "90000"] + _COLOR + [str(out)]
    proc = subprocess.Popen(cmd, stdin=subprocess.PIPE)
    try:
        for fr in frames:
            proc.stdin.write(fr.tobytes())
        proc.stdin.close()
    except Exception:
        proc.kill()
        raise
    if proc.wait() != 0:
        raise RuntimeError("video part encode failed")


def _frames_of(src, n):
    """Frame i (0..n-1) of a shot source, continuing the shot's own motion."""
    if src[0] == "still":
        im = Image.open(src[1]).convert("RGB")
        F, tau0, mode = src[2], src[3], src[4]
        return lambda i: _still_frame(im, F, tau0 + i / FPS, mode)
    fr = _clip_frames(src[1], src[2], n)
    return lambda i: fr[i]


def _find_portal(im):
    """Looks in picture A for a natural OPENING: a compact bright or dark patch with clear edges (a window, a doorway, a gap of sky, a lamp, a screen, a dark hollow).
    Returns its box and centre in pixels ({"rect": (x0, y0, x1, y1), "c": (cx, cy)}), None if there is none."""
    np = _np()
    try:
        from scipy import ndimage as ndi
    except Exception:  # noqa
        return None
    sw, sh = 192, 108
    g = ndi.gaussian_filter(np.asarray(im.convert("L").resize((sw, sh), Image.BILINEAR), np.float32), 1.0)
    mean = float(g.mean())
    best = None
    for pol in (1, -1):
        m = (g > np.percentile(g, 88)) if pol > 0 else (g < np.percentile(g, 12))
        m &= np.abs(g - mean) > 22
        m = ndi.binary_fill_holes(ndi.binary_closing(m, iterations=2))
        lab, n = ndi.label(m)
        for idx, sl in enumerate(ndi.find_objects(lab), 1):
            reg = lab == idx
            frac = float(reg.sum()) / (sw * sh)
            y0, y1, x0, x1 = sl[0].start, sl[0].stop, sl[1].start, sl[1].stop
            if not (0.012 <= frac <= 0.20) or x0 < 3 or y0 < 3 or x1 > sw - 3 or y1 > sh - 3:
                continue
            fill = float(reg.sum()) / ((y1 - y0) * (x1 - x0))
            ring = ndi.binary_dilation(reg, iterations=3) & ~reg
            if fill < 0.45 or not ring.any():
                continue
            contrast = abs(float(g[reg].mean()) - float(g[ring].mean()))
            cy, cx = ndi.center_of_mass(reg)
            if contrast < 18 or not (0.14 < cx / sw < 0.86 and 0.14 < cy / sh < 0.86):
                continue
            score = contrast * math.sqrt(frac) * fill * (1.0 - 0.6 * math.hypot(cx / sw - 0.5, cy / sh - 0.5))
            if best is None or score > best[0]:
                best = (score, (x0, y0, x1, y1), (cx, cy))
    if best is None:
        return None
    _s, (x0, y0, x1, y1), (cx, cy) = best
    kx, ky = W / sw, H / sh
    return {"rect": (x0 * kx, y0 * ky, x1 * kx, y1 * ky), "c": (cx * kx, cy * ky)}


def _portal_from_rect(rect):
    """An opening that is just a box (a window or a door somebody pointed out), in the form _find_portal gives."""
    x0, y0, x1, y1 = rect
    return {"rect": (x0, y0, x1, y1), "c": ((x0 + x1) / 2, (y0 + y1) / 2)}


FX_KINDS = ["frame_in", "frame_out"]


FRAME_SIZE = min(1.0, max(0.15, float(os.environ.get("FRAME_SIZE") or "0.3")))  # size of the 16:9 frame the camera zooms through: 1.0 = the old (big) size, 0.3 = small


def _frame_geom(portal, focus):
    """Where the 16:9 frame is put on a picture: over its window / door if it has one, otherwise at its main subject. The frame is small (FRAME_SIZE). Returns the frame's box."""
    S = FRAME_SIZE
    if portal is not None:
        x0, y0, x1, y1 = portal["rect"]
        cx, cy = portal["c"]
        fw = max((x1 - x0) * 0.8 * S / 0.5, (y1 - y0) * 0.8 * S / 0.5 * 16 / 9, 0.22 * W * S)
    else:
        cx, cy = focus[0] * W, focus[1] * H
        fw = 0.26 * W * S
    fw = min(fw, 0.5 * W * S)
    fh = fw * 9 / 16
    fx0 = min(max(cx - fw / 2, 0.03 * W), W - fw - 0.03 * W)
    fy0 = min(max(cy - fh / 2, 0.04 * H), H - fh - 0.04 * H)
    return (fx0, fy0, fx0 + fw, fy0 + fh)


def _persp_coeffs(dst, src):
    """Coefficients that let PIL warp the picture `src` (4 corners) onto the quadrilateral `dst` with true perspective."""
    np = _np()
    M, v = [], []
    for (x, y), (u, w_) in zip(dst, src):
        M.append([x, y, 1, 0, 0, 0, -u * x, -u * y])
        v.append(u)
        M.append([0, 0, 0, x, y, 1, -w_ * x, -w_ * y])
        v.append(w_)
    return tuple(np.linalg.solve(np.array(M, float), np.array(v, float)))


def _frame_quad_card(base, inner, quad, alpha=1.0):
    """The frame: the whole picture `inner` (a full screen picture) warped into the four-cornered shape `quad` (top-left, top-right, bottom-right, bottom-left, in screen
    pixels, with the perspective the surface gives it), with a dark border around it, drawn over `base`. When the quad has grown to the whole screen the border is outside it."""
    layer = base.copy()
    cx, cy = sum(q[0] for q in quad) / 4, sum(q[1] for q in quad) / 4
    ImageDraw.Draw(layer).polygon([(cx + (x - cx) * 1.07, cy + (y - cy) * 1.07) for x, y in quad], fill=(26, 24, 22))  # the border: the shape a little bigger
    co = _persp_coeffs(quad, [(0, 0), (W, 0), (W, H), (0, H)])
    warped = inner.transform((W, H), Image.PERSPECTIVE, co, Image.BICUBIC)
    mask = Image.new("L", (W, H), 255).transform((W, H), Image.PERSPECTIVE, co, Image.BICUBIC)
    layer.paste(warped, (0, 0), mask)
    return layer if alpha >= 0.999 else Image.blend(base, layer, max(0.0, alpha))


_POST = {}


def _wood_post(w, h, seed):
    """A blurred dark wooden post / pillar standing in front of the camera (vertical fibres, light in the middle, dark edges, soft shadow around)."""
    key = (w, h, seed)
    if key in _POST:
        return _POST[key]
    np = _np()
    r = np.random.RandomState(seed)
    pad = int(w * 0.5)
    ww = w + 2 * pad
    xs = np.linspace(-1, 1, w)[None, :]
    fib = r.rand(1, w) * 0.5
    fib = np.repeat(fib, h, axis=0)
    wob = np.cumsum(r.randn(h, 1) * 0.02, axis=0)
    base = 0.55 + 0.35 * (1 - xs ** 2) + 0.18 * (fib - 0.25) + 0.08 * np.sin(np.arange(h)[:, None] / 40.0 + wob)
    col = np.stack([base * 118, base * 98, base * 76], axis=-1)
    col = col * (0.85 + 0.3 * r.rand(h, w, 1) * 0.5 + 0.1 * np.sin(np.arange(w)[None, :, None] * 0.9))
    edge = np.clip((1 - np.abs(xs)) / 0.18, 0, 1)[..., None]
    col = col * (0.35 + 0.65 * edge)
    rgb = Image.fromarray(np.clip(col, 0, 255).astype("uint8"))
    lay = Image.new("RGBA", (ww, h), (0, 0, 0, 0))
    sh = Image.new("L", (ww, h), 0)
    ImageDraw.Draw(sh).rectangle((pad - int(w * 0.1), 0, pad + w + int(w * 0.1), h), fill=200)
    sh = sh.filter(ImageFilter.GaussianBlur(w * 0.25))
    lay.paste((0, 0, 0, 255), (0, 0), sh)
    m = Image.new("L", (w, h), 255)
    ImageDraw.Draw(m).rectangle((0, 0, 2, h), fill=170)
    lay.paste(rgb.filter(ImageFilter.GaussianBlur(4.0)).convert("RGBA"), (pad, 0), m.filter(ImageFilter.GaussianBlur(1.5)))
    _POST[key] = (lay, pad)
    return _POST[key]


def _post_wipe(A, B, p, dirn=1, seed=3):
    """The wipe of the reference video: a blurred wooden post in the foreground crosses the screen; on its trailing side the next picture is already there,
    on its leading side the old one is still seen. dirn 1 = left -> right, -1 = right -> left."""
    ww_, hh_ = A.size
    e = p * p * (3 - 2 * p)
    pw = int(ww_ * 0.15)
    xc = (-pw * 0.5 + (ww_ + pw) * e) if dirn > 0 else (ww_ + pw * 0.5 - (ww_ + pw) * e)
    cut = int(round(xc))
    out = A.copy()
    if dirn > 0:
        if cut > 0:
            out.paste(B.crop((0, 0, min(cut, ww_), hh_)), (0, 0))
    else:
        if cut < ww_:
            out.paste(B.crop((max(cut, 0), 0, ww_, hh_)), (max(cut, 0), 0))
    if 0.0 < p < 1.0:
        lay, pad = _wood_post(pw, hh_, seed)
        top = Image.new("RGBA", out.size, (0, 0, 0, 0))
        top.paste(lay, (int(xc - pw / 2 - pad), 0))
        out = Image.alpha_composite(out.convert("RGBA"), top).convert("RGB")
    return out


def _curl_wipe(A, B, p, dirn=1, seed=3):
    """Page curl: the old picture is a sheet of paper whose bottom corner is peeled up and over; its lighter back shows, the next picture lies under it."""
    np = _np()
    a_, b_ = np.asarray(A, np.float32), np.asarray(B, np.float32)
    hh, ww = a_.shape[:2]
    e = p * p * (3 - 2 * p)
    nx, ny = (0.80, 0.60) if dirn > 0 else (-0.80, 0.60)
    yy, xx = np.mgrid[0:hh, 0:ww].astype(np.float32)
    proj = xx * nx + yy * ny
    cs = [0 * nx + 0 * ny, ww * nx, hh * ny, ww * nx + hh * ny] if dirn > 0 else [0, ww * nx, hh * ny, ww * nx + hh * ny]
    lo, hi = min(cs), max(cs)
    s_ = hi - (hi - lo) * 1.55 * e + 0.0   # fold position travels from the corner past the opposite one
    d = proj - s_                           # > 0 : peeled side
    out = a_.copy()
    peel = d > 0
    px_, py_ = xx - 2 * d * nx, yy - 2 * d * ny
    inb = peel & (px_ >= 0) & (px_ < ww - 1) & (py_ >= 0) & (py_ < hh - 1)
    out[peel] = b_[peel]
    ix, iy = np.clip(px_, 0, ww - 1).astype(np.int32), np.clip(py_, 0, hh - 1).astype(np.int32)
    back = a_[iy, ix] * 0.55 + 255.0 * 0.45
    shade = np.clip(1.0 - np.exp(-d / 40.0), 0, 1)[..., None]      # darker right at the fold, lighter further away
    back = back * (0.72 + 0.28 * shade)
    out = np.where(inb[..., None], back, out)
    sh = np.clip(1.0 - (d - 0) / 1.0, 0, 1) * 0  # placeholder keeps shapes simple
    # soft shadow of the flap on the picture underneath (beyond the flap's far edge) and on the sheet before the fold
    dd = np.where(peel & ~inb, 1.0, 0.0)
    near = np.clip(1.0 - np.abs(d) / 38.0, 0, 1)[..., None] * (1 - inb[..., None]) * 0.35
    out = out * (1.0 - near)
    return Image.fromarray(np.clip(out, 0, 255).astype(np.uint8))


_PAPERS = {}


def _paper_wipe(A, B, p, dirn=1, seed=3):
    """A big grey torn sheet of paper sweeps across the screen (reference: the grey torn paper that carries the source); under it the picture is changed."""
    ww_, hh_ = A.size
    sw = int(ww_ * 0.62)
    key = (sw, hh_, seed)
    if key not in _PAPERS:
        sheet = _torn(sw, hh_ + 60, (150, 150, 152), seed, 14, grad=((176, 176, 178), (128, 128, 131)))
        _PAPERS[key] = _shadow(sheet, off=(8, 6), blur=14, alpha=150)
    lay = _PAPERS[key]
    e = p * p * (3 - 2 * p)
    xc = (-lay.width / 2 + (ww_ + lay.width) * e) if dirn > 0 else (ww_ + lay.width / 2 - (ww_ + lay.width) * e)
    out = B if p >= 0.5 else A   # the swap happens when the sheet is in the middle of the screen
    if p < 0.5 and False:
        pass
    out = out.convert("RGBA")
    top = Image.new("RGBA", out.size, (0, 0, 0, 0))
    top.paste(lay, (int(xc - lay.width / 2), -30))
    return Image.alpha_composite(out, top).convert("RGB")


def _wipe_frame(A, B, p, dirn=1, seed=3, style="post"):
    if style == "curl":
        return _curl_wipe(A, B, p, dirn, seed)
    if style == "paper":
        return _paper_wipe(A, B, p, dirn, seed)
    return _post_wipe(A, B, p, dirn, seed)


def _transition_frame(kind, A, B, p, aux):
    """One frame (p = 0..1) of the zoom through the 16:9 frame. ONE zoom drives the outer picture and the picture in the frame, so they always zoom at the same speed.
    The frame (aux["frame"]) is on picture A for frame_in and on picture B for frame_out. If the frame already belongs to the rolling picture (aux["quad"]: the four corners it
    has on the screen, in the perspective of the surface), it starts and ends in exactly that shape and turns into the plain 16:9 rectangle while it fills the screen."""
    x0, y0, x1, y1 = aux["frame"]
    if "Fp" in aux:  # the outer picture has been moving slowly meanwhile: the frame moved with it
        k, Fp = aux.get("k", 1.0), aux["Fp"]
        x0, y0, x1, y1 = [Fp[j % 2] + (v - Fp[j % 2]) * k for j, v in enumerate((x0, y0, x1, y1))]
    fw = x1 - x0
    fh = fw * 9 / 16
    x0, y0 = min(max(x0, 0.0), W - fw), min(max(y0, 0.0), H - fh)
    Zm = W / fw                                            # the zoom that makes the frame fill the screen
    fpx, fpy = x0 / (1 - 1 / Zm), y0 / (1 - 1 / Zm)        # the point that stays where it is while the camera zooms: the frame ends exactly on the screen
    quad = aux.get("quad")
    if kind == "frame_in":
        q = min(1.0, p)
        Z = Zm ** (q * q * q * (q * (q * 6 - 15) + 10))   # very soft start and stop; the zoom is exponential, so in between its speed looks constant
        if Z >= Zm * 0.999:
            return B
        outer, inner = A, _gain(B, aux.get("ratio"), 1 - _smooth01(p / 0.45))
        wgt = _smooth01(p / 0.5) if quad else 0.0
        alpha = 1.0 if quad else _smooth01(p / 0.18) ** 2
    else:
        q = min(1.0, p)
        Z = Zm ** (1 - q * q * q * (q * (q * 6 - 15) + 10))
        if Z >= Zm * 0.999:
            return A
        outer, inner = B, A
        wgt = 1.0 - _smooth01(max(0.0, (p - 0.25) / 0.75)) if quad else 1.0
        alpha = 1.0 if quad else 1.0 - _smooth01((p - 0.80) / 0.20)
    bg = _zoomview(outer, Z, (fpx, fpy))
    rect = [(x0, y0), (x0 + fw, y0), (x0 + fw, y0 + fh), (x0, y0 + fh)]
    qd = quad if quad else rect
    corners = [(fpx + (qd[i][0] + (rect[i][0] - qd[i][0]) * wgt - fpx) * Z, fpy + (qd[i][1] + (rect[i][1] - qd[i][1]) * wgt - fpy) * Z) for i in range(4)]
    return _frame_quad_card(bg, inner, corners, alpha)


def _effect_setup(kind, a0, b0, rng, focus0=None, portal0=None):
    """Everything one zoom needs: where the 16:9 frame is put (on a window / door of the picture it is on, or at its main subject) and the colours of the two pictures.
    portal0 = an opening that is already known. Returns (kind, aux)."""
    outer = a0 if kind == "frame_in" else b0  # the picture the frame is put on
    portal = portal0 if portal0 is not None else _find_portal(outer)
    focus = focus0 if focus0 is not None else _focus_spot(outer)
    np = _np()
    ma, mb = np.asarray(a0, np.float32).reshape(-1, 3).mean(axis=0), np.asarray(b0, np.float32).reshape(-1, 3).mean(axis=0)
    return kind, {"ratio": np.clip((ma + 8.0) / (mb + 8.0), 0.6, 1.6), "frame": _frame_geom(portal, focus)}


def _render_transition(job):
    A, B, n, out, kind = job["A"], job["B"], job["n"], job["out"], job["kind"]
    ga, gb = _frames_of(A, n), _frames_of(B, n)
    a0, b0 = ga(0), gb(0)
    outer = A if kind == "frame_in" else B
    kind, aux = _effect_setup(kind, a0, b0, random.Random(job["seed"]), outer[2] if outer[0] == "still" else None)
    if outer[0] == "still":
        aux["Fp"] = (outer[2][0] * W, outer[2][1] * H)
        z0 = _push_z(outer[3], outer[4])

    def aux_i(i):
        if outer[0] == "still":
            return dict(aux, k=_push_z(outer[3] + i / FPS, outer[4]) / z0)  # the picture keeps moving during the transition, the frame moves with it
        return aux
    _pipe_encode(out, (_transition_frame(kind, ga(i), gb(i), (i + 0.5) / n, aux_i(i)) for i in range(n)))


def _encode_segment(seg, n, out):
    """The still / clip part of a shot between its two transitions."""
    if not seg["clip"]:
        im = Image.open(seg["img"]).convert("RGB")
        F, tau0 = seg["focus"], seg["clip_off"]
        _pipe_encode(out, (_still_frame(im, F, tau0 + i / FPS, seg["mode"]) for i in range(n)))
        return
    tail = ["-frames:v", str(n), "-c:v", "libx264", "-preset", "veryfast", "-crf", "18", "-r", str(FPS), "-pix_fmt", "yuv420p",
            "-video_track_timescale", "90000"] + _COLOR + [str(out)]
    cm = "scale=out_color_matrix=bt709:out_range=tv"
    d = ffprobe_dur(seg["clip"]) or 1.0
    ss = seg["clip_off"] % d if d > 0.6 else 0.0
    vf = f"fps={FPS},scale={W}:{H}:force_original_aspect_ratio=increase:in_color_matrix=auto,crop={W}:{H},setsar=1,{cm},format=yuv420p"
    run(["ffmpeg", "-y", "-v", "error", "-stream_loop", "-1", "-ss", f"{ss:.3f}", "-i", seg["clip"], "-an", "-vf", vf] + tail)


VIDEO_MODE = (os.environ.get("VIDEO_MODE") or "mixed").strip().lower()  # mixed = a continuous 3D glide over the pictures; where a picture shows a window or a door the camera zooms into it and later zooms out again | scroll = only the 3D glide | transitions = flat pictures with the zoom transitions only


OPENING_AI = (os.environ.get("OPENING_AI") or "on").strip().lower() not in ("off", "0", "no")  # let Gemini confirm that a picture really shows a window or a door (off = the picture analysis alone decides)


ZOOM_GAP = 2  # after the camera has come out again there are at least this many normal glides before it zooms into the next window or door


SCROLL_SEC = float(os.environ.get("SCROLL_SEC") or "1.8")  # how long the scroll from one picture to the next takes (seconds)


SCROLL_TILT = min(80.0, max(25.0, float(os.environ.get("SCROLL_TILT") or "58")))  # the pictures lie on a surface tilted back by this angle (degrees below the horizontal; smaller = stronger 3D)


SCROLL_CURVE = max(0.0, float(os.environ.get("SCROLL_CURVE") or "6000"))  # radius (pixels) of the gentle curve of that surface into the distance; 0 = flat


_PH = int(round(H * 1.08))


_PW = int(round(_PH * 16 / 9))


def _calib_ratio():
    """How much taller than a normal picture the panel on the surface must be so that things look UNSTRETCHED where the camera looks (the middle of the screen): the real
    horizontal / vertical scale of the surface there, found from the same geometry the picture is drawn with (tilt, perspective and curve), not from the tilt angle alone."""
    th, f = math.radians(SCROLL_TILT), 1.25 * W
    hc = f * math.sin(th)

    def world(x, y):
        dx, dy = (x - W / 2) / f, (y - H / 2) / f
        Dx, Dy, Dz = dx, math.cos(th) - dy * math.sin(th), -math.sin(th) - dy * math.cos(th)
        t = 2 * hc / (-Dz + math.sqrt(max(Dz * Dz - 4 * ((Dx * Dx + Dy * Dy) / (2 * SCROLL_CURVE)) * hc, 0.0))) if SCROLL_CURVE > 0 else -hc / Dz
        return t * Dx, -t * Dy
    e = 1.0
    du = abs(world(W / 2 + e, H / 2)[0] - world(W / 2 - e, H / 2)[0])
    dv = abs(world(W / 2, H / 2 + e)[1] - world(W / 2, H / 2 - e)[1])
    return (dv / du) if du > 0 and dv > 0 else 1.0 / math.sin(math.radians(SCROLL_TILT))


_PHS = int(round(_PH * _calib_ratio()))  # a picture is a little taller on the surface, because the tilt squeezes it back to its true shape on the screen


_GAP = int(round(0.12 * _PW))  # the narrow stretch between two neighbouring pictures where they melt into each other


_RAYS = {}


def _scroll_panel(path):
    return ImageOps.fit(Image.open(path).convert("RGB"), (_PW, _PH), Image.LANCZOS).resize((_PW, _PHS), Image.LANCZOS)


def _ray_grid():
    """Where on the surface every point of the screen looks. The camera hangs above the surface, looking forward and down (SCROLL_TILT); the surface bends away gently
    (a big sphere, SCROLL_CURVE) like the earth in a map flight. Computed once, it is the same for every frame."""
    if "g" not in _RAYS:
        np = _np()
        th, f = math.radians(SCROLL_TILT), 1.25 * W
        hc = f * math.sin(th)
        xs, ys = np.linspace(0, W, 41), np.linspace(0, H, 25)
        dx, dy = (xs[None, :] - W / 2) / f, (ys[:, None] - H / 2) / f
        Dx, Dy, Dz = dx + 0 * dy, math.cos(th) - dy * math.sin(th), -math.sin(th) - dy * math.cos(th)
        if SCROLL_CURVE > 0:
            a = (Dx ** 2 + Dy ** 2) / (2 * SCROLL_CURVE)
            t = 2 * hc / (-Dz + np.sqrt(np.maximum(Dz * Dz - 4 * a * hc, 0)))
        else:
            t = -hc / Dz
        X, Y = t * Dx, t * Dy  # (sideways, forward) from the point below the camera
        _RAYS["g"] = (xs, ys, X, Y, float(Y[12, 20]))
    return _RAYS["g"]


SCROLL_SHADE = float(os.environ.get("SCROLL_SHADE") or "1")  # 1 = shading + colour matching where pictures meet and a soft depth shade into the distance; 0 = off
_SHADE = {}


def _edge_shade():
    """A soft shadow along the edges of a picture (strongest at the very edge), so every join between two pictures has a little depth, like pictures lying on one sheet."""
    if "e" not in _SHADE:
        np = _np()
        yy, xx = np.mgrid[0:_PHS, 0:_PW].astype(np.float32)
        d = np.minimum(np.minimum(xx, _PW - 1 - xx), np.minimum(yy, _PHS - 1 - yy))
        _SHADE["e"] = (1.0 - 0.22 * np.exp(-d / (0.035 * _PW)))[..., None]
    return _SHADE["e"]


def _graded_panel(path, gain):
    """The picture as a panel of the world: its colour moved a part of the way towards the colour of the pictures around it (gain), and a soft shadow on its edges."""
    np = _np()
    a = np.asarray(_scroll_panel(path), np.float32)
    if SCROLL_SHADE > 0:
        a = a * gain[None, None, :]
    return _to_img(a)


def _world_canvas(k, imgs, pos, pitch=None):
    """The part of the world around picture k as ONE texture: the pictures k-1 .. k+2 where they really lie, a narrow melting stretch between them. Every EMPTY place around
    them is filled with ANOTHER picture of the video (never a mirror image of the same picture), so wherever the camera looks there is a connected, different picture."""
    np = _np()
    n = len(imgs)
    pitch = pitch or (_PW + _GAP, _PHS + _GAP)
    idx = [i for i in range(k - 1, k + 3) if 0 <= i < n]
    idx += [i for i in range(n) if i not in idx and abs(pos[i][0] - pos[k][0]) <= 1.6 * (_PW + _GAP) and abs(pos[i][1] - pos[k][1]) <= 1.6 * (_PHS + _GAP)]  # pictures that lie next to it (also by their place, not only by their turn) join the sheet
    items = [(pos[i], imgs[i]) for i in idx]
    taken = {(int(round(p_[0] / pitch[0])), int(round(p_[1] / pitch[1]))): i for i, p_ in enumerate(pos)}  # cells that hold a picture of the story
    ring = {}
    for i in idx:  # empty cells around the pictures that are in the canvas
        c0 = (int(round(pos[i][0] / pitch[0])), int(round(pos[i][1] / pitch[1])))
        for dx_ in (-1, 0, 1):
            for dy_ in (-1, 0, 1):
                c = (c0[0] + dx_, c0[1] + dy_)
                if c not in taken and c not in ring:
                    ring[c] = None
    pool = list(dict.fromkeys(imgs))
    for c in sorted(ring):
        rr = random.Random(c[0] * 7919 + c[1] * 104729 + 17)
        near = {imgs[taken[(c[0] + a_, c[1] + b_)]] for a_ in (-1, 0, 1) for b_ in (-1, 0, 1) if (c[0] + a_, c[1] + b_) in taken}
        near |= {ring[(c[0] + a_, c[1] + b_)] for a_ in (-1, 0, 1) for b_ in (-1, 0, 1) if ring.get((c[0] + a_, c[1] + b_))}
        cand = [p_ for p_ in pool if p_ not in near] or [p_ for p_ in pool if p_ != imgs[k]] or pool
        ring[c] = rr.choice(cand)
        items.append(((c[0] * pitch[0], c[1] * pitch[1]), ring[c]))
    mx, my = int(0.5 * _PW), int(0.7 * _PHS)
    x0 = min(p_[0] for p_, _i in items) - _PW / 2 - mx
    y0 = min(p_[1] for p_, _i in items) - _PHS / 2 - my
    CW = int(max(p_[0] for p_, _i in items) + _PW / 2 + mx - x0)
    CH = int(max(p_[1] for p_, _i in items) + _PHS / 2 + my - y0)
    q = 4
    lw, lh = CW // q + 2, CH // q + 2
    gx, gy = (np.arange(lw, dtype=np.float32) * q + x0)[None, :], (np.arange(lh, dtype=np.float32) * q + y0)[:, None]
    acc, wsum = np.zeros((lh, lw, 3), np.float32), np.zeros((lh, lw, 1), np.float32)
    delta = 0.12 * _PW
    panels, gains = {}, {}
    uniq = list(dict.fromkeys(im_ for _p, im_ in items))
    means = {u_: np.asarray(_scroll_panel(u_).resize((32, 18), Image.BILINEAR), np.float32).reshape(-1, 3).mean(axis=0) for u_ in uniq}
    gmean = sum(means.values()) / len(means)  # the common colour / brightness of all the pictures that meet here
    for u_ in uniq:
        gains[u_] = np.clip((gmean + 8.0) / (means[u_] + 8.0), 0.75, 1.35) ** 0.3  # a gentle move towards it: the picture keeps its own look, the wide blend at the joins does the rest
    for p_, im_ in items:
        if im_ not in panels:
            panels[im_] = _graded_panel(im_, gains[im_])
        px0, py0 = p_[0] - _PW / 2, p_[1] - _PHS / 2
        dist = np.hypot(np.maximum(np.maximum(px0 - gx, gx - (px0 + _PW)), 0), np.maximum(np.maximum(py0 - gy, gy - (py0 + _PHS)), 0))
        w = (1.0 / (1.0 + (dist / delta) ** 4))[..., None]  # 1 inside its picture, quickly 0 away from it
        small = np.asarray(panels[im_].resize((_PW // q, _PHS // q), Image.BILINEAR), np.float32)
        sh, sw = small.shape[:2]

        def refl(v, L):  # (only far outside everything: mirror the coordinate at the edges)
            v = np.mod(v, 2 * L)
            return np.where(v >= L, 2 * L - 1 - v, v)
        ix = refl(np.floor((gx - px0) / q).astype(np.int64), sw)
        iy = refl(np.floor((gy - py0) / q).astype(np.int64), sh)
        acc += w * small[iy, ix]
        wsum += w
    canvas = _to_img(acc / wsum).resize((lw * q, lh * q), Image.BICUBIC).crop((0, 0, CW, CH))
    def soft_mask(fe):
        ramp = np.minimum(1.0, (np.arange(_PW) + 1.0) / fe)
        ramp = np.minimum(ramp, ramp[::-1])
        rampv = np.minimum(1.0, (np.arange(_PHS) + 1.0) / (fe * _PHS / _PW))
        rampv = np.minimum(rampv, rampv[::-1])
        r1, r2 = ramp * ramp * (3 - 2 * ramp), rampv * rampv * (3 - 2 * rampv)  # smoothstep: no visible start or end of the blend
        return Image.fromarray((np.outer(r2, r1) * 255).astype(np.uint8), "L")
    if "m_lo" not in _SHADE:
        _SHADE["m_lo"], _SHADE["m_hi"] = soft_mask(0.30 * _PW), soft_mask(0.12 * _PW)
    for p_, im_ in items:  # band 1: the smooth light and colour of every picture grows over a very wide stretch into its neighbours (nobody can see where it starts)
        low = panels[im_].resize((_PW // 12, _PHS // 12), Image.BILINEAR).resize((_PW, _PHS), Image.BICUBIC)
        canvas.paste(low, (int(round(p_[0] - _PW / 2 - x0)), int(round(p_[1] - _PHS / 2 - y0))), _SHADE["m_lo"])
    for p_, im_ in items:  # band 2: the detail of every picture grows over a wide stretch
        canvas.paste(panels[im_], (int(round(p_[0] - _PW / 2 - x0)), int(round(p_[1] - _PHS / 2 - y0))), _SHADE["m_hi"])
    return canvas, x0, y0


def _screen_to_world(x, y, ux, uy):
    """The point of the world (texture) that the camera, looking at (ux, uy), sees at the screen point (x, y). Exactly the geometry the picture is drawn with."""
    th, f = math.radians(SCROLL_TILT), 1.25 * W
    hc = f * math.sin(th)
    dx, dy = (x - W / 2) / f, (y - H / 2) / f
    Dx, Dy, Dz = dx, math.cos(th) - dy * math.sin(th), -math.sin(th) - dy * math.cos(th)
    if SCROLL_CURVE > 0:
        t = 2 * hc / (-Dz + math.sqrt(max(Dz * Dz - 4 * ((Dx * Dx + Dy * Dy) / (2 * SCROLL_CURVE)) * hc, 0.0)))
    else:
        t = -hc / Dz
    return ux + t * Dx, uy + _ray_grid()[4] - t * Dy


def _world_to_screen(U, V, ux, uy):
    """Where on the screen the camera, looking at (ux, uy), sees the world point (U, V); None if it is behind the camera. This is what keeps a frame stuck on a picture."""
    th, f = math.radians(SCROLL_TILT), 1.25 * W
    hc = f * math.sin(th)
    X, Y = U - ux, (uy + _ray_grid()[4]) - V
    Z = -(X * X + Y * Y) / (2 * SCROLL_CURVE) if SCROLL_CURVE > 0 else 0.0
    zf = Y * math.cos(th) - (Z - hc) * math.sin(th)
    yd = -Y * math.sin(th) - (Z - hc) * math.cos(th)
    if zf <= 1e-3:
        return None
    return W / 2 + f * X / zf, H / 2 + f * yd / zf


def _world_frame(canvas, x0, y0, ux, uy):
    """The view of the world from the camera, whose centre of the screen looks at the world point (ux, uy): the picture lies on a tilted, gently curved surface."""
    xs, ys, X, Y, yc = _ray_grid()
    CW, CH = canvas.size
    u = np_clip(ux + X - x0, 1, CW - 2)
    v = np_clip(uy + yc - Y - y0, 1, CH - 2)
    mesh = []
    for j in range(len(ys) - 1):
        for i in range(len(xs) - 1):
            mesh.append(((int(round(xs[i])), int(round(ys[j])), int(round(xs[i + 1])), int(round(ys[j + 1]))),
                         (u[j, i], v[j, i], u[j + 1, i], v[j + 1, i], u[j + 1, i + 1], v[j + 1, i + 1], u[j, i + 1], v[j, i + 1])))
    out = canvas.transform((W, H), Image.MESH, mesh, Image.BICUBIC)
    if SCROLL_SHADE > 0:  # the far part of the surface (top of the screen) gets softly darker, like distance haze: it gives depth and calms the joins far away
        if "h" not in _SHADE:
            yv = (np_clip(1.0 - np_clip(_np().arange(H, dtype=_np().float32) / (0.42 * H), 0, 1), 0, 1)) ** 2
            _SHADE["h"] = (1.0 - 0.38 * SCROLL_SHADE * yv)[:, None, None]
        out = _to_img(_np().asarray(out, _np().float32) * _SHADE["h"])
    return out


def _flat_frame(canvas, x0, y0, ux, uy):
    """The FLAT view (no 3D): the picture the camera is over fills the screen as a plain 16:9 picture; the camera looks straight down at the same world and moves over it the same way."""
    hw, hh = 0.42 * _PW, 0.42 * _PHS
    CW, CH = canvas.size
    bx0, by0 = min(max(ux - x0 - hw, 0.0), CW - 2 * hw), min(max(uy - y0 - hh, 0.0), CH - 2 * hh)
    return canvas.resize((W, H), Image.BICUBIC, box=(bx0, by0, bx0 + 2 * hw, by0 + 2 * hh))


_SPR_MAX = 70


def _unit(x, y):
    d = math.hypot(x, y)
    return (x / d, y / d) if d > 1e-6 else (1.0, 0.0)


def _char_sprite(cache, png, hq):
    """A character as a sprite of height hq: the cut-out with a soft warm glow behind it and a small contact shadow under its feet. Returns (sprite, feet x, feet y inside the sprite)."""
    key = (png, hq)
    if key in cache:
        return cache[key]
    np = _np()
    base = _SHADE.setdefault("chars", {})
    if png not in base:
        base[png] = Image.open(png).convert("RGBA")
    im = base[png]
    w = max(2, int(round(im.width * hq / im.height)))
    im = im.resize((w, hq), Image.LANCZOS)
    pad = int(0.16 * hq)
    cw, ch = w + 2 * pad, hq + 2 * pad
    spr = Image.new("RGBA", (cw, ch), (0, 0, 0, 0))
    al = im.split()[3]
    sh = Image.new("L", (cw, ch), 0)  # contact shadow
    ImageDraw.Draw(sh).ellipse([pad + w * 0.1, pad + hq - 0.035 * hq, pad + w * 0.9, pad + hq + 0.035 * hq], fill=110)
    sh = sh.filter(ImageFilter.GaussianBlur(0.02 * hq + 1))
    spr.paste(Image.new("RGBA", (cw, ch), (0, 0, 0, 255)), (0, 0), sh)
    if CHAR_GLOW > 0:
        ga = Image.new("L", (cw, ch), 0)
        ga.paste(al, (pad, pad))
        ga = ga.filter(ImageFilter.MaxFilter(5)).filter(ImageFilter.GaussianBlur(0.045 * hq))
        ga = ga.point(lambda v: int(min(255, v * 0.95 * min(1.0, CHAR_GLOW))))
        spr.paste(Image.new("RGBA", (cw, ch), (255, 150, 40, 255)), (0, 0), ga)
        ol = Image.new("L", (cw, ch), 0)  # the thin bright yellow outline round the cut-out, as in the reference
        ol.paste(al, (pad, pad))
        r_ = max(1, int(round(hq / 360)))
        ring = ImageChops.subtract(ol.filter(ImageFilter.MaxFilter(2 * r_ + 1)), ol.filter(ImageFilter.MinFilter(3)))
        ring = ring.filter(ImageFilter.GaussianBlur(0.6))
        spr.paste(Image.new("RGBA", (cw, ch), (255, 214, 70, 255)), (0, 0), ring.point(lambda v: int(min(255, v * 1.6))))
    spr.alpha_composite(im, (pad, pad))
    if len(cache) >= _SPR_MAX:
        cache.pop(next(iter(cache)))
    cache[key] = (spr, cw / 2.0, pad + hq)
    return cache[key]


def np_clip(a, lo, hi):
    return _np().clip(a, lo, hi)


def _opening_check(frame):
    """Does this picture (as the camera sees it) show a WINDOW or a DOOR, an opening the camera can zoom into? Returns it in the form the zoom needs, or None.
    The picture analysis finds bright or dark patches with clear edges; only where it finds one, Gemini is asked (one small picture) whether it is really a window or a
    door and where it is. If Gemini cannot answer, the patch is trusted only when it is shaped like a window or a door."""
    local = _find_portal(frame)
    if local is None:
        return None
    if OPENING_AI and GEMINI_KEY:
        try:
            buf = io.BytesIO()
            frame.resize((640, 360)).save(buf, "JPEG", quality=85)
            txt, _g = gemini("Look at this picture. Is there a clearly visible WINDOW or DOOR (a doorway, a gate, an archway: an opening one could look or walk through) in it? "
                             "If yes, give the box of the one most prominent such opening as fractions of the picture (0 to 1). "
                             'Answer ONLY JSON: {"found": true, "x0": 0.1, "y0": 0.2, "x1": 0.4, "y1": 0.8} or {"found": false}.',
                             json_mode=True, temperature=0.0, image=base64.b64encode(buf.getvalue()).decode(), optional=True)
            j = parse_json(txt)
            if isinstance(j, dict):
                if not j.get("found"):
                    return None
                x0, y0, x1, y1 = [float(j[k]) for k in ("x0", "y0", "x1", "y1")]
                if 0 <= x0 < x1 <= 1 and 0 <= y0 < y1 <= 1 and (x1 - x0) >= 0.05 and (y1 - y0) >= 0.06 and (x1 - x0) * (y1 - y0) <= 0.5:
                    return _portal_from_rect((x0 * W, y0 * H, x1 * W, y1 * H))
        except Exception as e:  # noqa
            log("window / door check skipped:", type(e).__name__, str(e)[:80])
    x0, y0, x1, y1 = local["rect"]
    w, h = x1 - x0, y1 - y0
    return local if (0.6 <= h / max(w, 1) <= 3.0 and w >= 0.07 * W) else None


# ======================================================================================================================================================
# EDIT SYSTEMS REGISTRY  -  every editing effect of the video is ONE "edit system": it has a NAME, an ORDER (which layer it lives on), a WHEN rule (when it shows) and an env switch.
#
# FOR A FUTURE CHAT  ("add the <something> system of this reference video to the bot"):
#   1. Look at the reference video (ffmpeg: contact sheets every few seconds, then dense frames, 4-5 fps, around the moments where the effect appears). Describe what happens
#      frame by frame (what appears, where, how it animates in, how long it stays, how it leaves).
#   2. Decide the system's NAME (snake_case), its ORDER / LAYER (table below) and its WHEN rule = what in the SCRIPT or the TIMELINE makes it show (a year / date in the sentence,
#      a quoted source, a number, a place name, every N seconds, first / last seconds ...). Write the WHEN rule in plain words in the decorator, so the catalog tells it.
#   3. Write a class with two static methods and decorate it with @edit_system(...):
#          plan(ctx)         -> list of events  [{"t0": s, "t1": s, ...}]  decided ONCE from the script (ctx["sents"] = [(t0, t1, text), ...], ctx["dur"], ctx["rnd"]).
#          draw(fr, t, ev)   -> the PIL frame with the effect on it (ev = the event that is active at time t)
#      Nothing else has to be touched: build_video_scroll already calls es_plan() once and es_apply() for every frame, in ORDER.
#   4. Add the env switch to daily.yml (ES_<NAME>: ${{ vars.ES_<NAME> || '1' }}), add a line to EDIT_SYSTEMS.md, make sure `python3 bot.py --selftest` still passes (the selftest
#      draws every registered system once) and make a preview mp4.
#   5. `python3 bot.py --systems` prints the catalog: name, layer, order, switch, WHEN rule, source reference. Keep it truthful.
# LAYERS (ORDER numbers): 10 picture motion (flat scroll)  |  20 characters  |  30 camera / transitions  |  40 colour & light  |  50 information overlays (year slider, date ...)  |
#                         60 text call-outs (source cards, labels, speech bubbles)  |  70 branding (subscribe, handles).  Lower numbers are drawn first, higher ones on top.
# SWITCH OFF: env ES_<NAME>=0 (one system)  or  EDIT_SYSTEMS_OFF=name1,name2  or  EDIT_SYSTEMS=0 (all overlay systems).
# ======================================================================================================================================================
EDIT_SYSTEMS = []
EDIT_SYSTEMS_ON = (os.environ.get("EDIT_SYSTEMS") or "1") not in ("0", "off", "false", "no")


def edit_system(name, order, layer, when, desc, source="", builtin=False):
    def deco(cls):
        EDIT_SYSTEMS.append({"name": name, "order": order, "layer": layer, "when": when, "desc": desc, "source": source, "builtin": builtin, "cls": cls,
                             "env": "ES_" + name.upper()})
        return cls
    return deco


def es_enabled(sysd):
    off = {x.strip() for x in (os.environ.get("EDIT_SYSTEMS_OFF") or "").split(",") if x.strip()}
    if sysd["name"] in off or (os.environ.get(sysd["env"]) or "1") in ("0", "off", "false", "no"):
        return False
    return EDIT_SYSTEMS_ON or sysd["builtin"]


def es_plan(ctx):
    """Plans every enabled overlay system once, from the script: [(system, events)] in ORDER."""
    out = []
    for sd in sorted(EDIT_SYSTEMS, key=lambda x: x["order"]):
        if sd["builtin"] or sd["cls"] is None or not es_enabled(sd):
            continue
        try:
            ev = sd["cls"].plan(ctx) or []
        except Exception as e:  # noqa  (an overlay must never stop the video)
            log(f"edit system {sd['name']}: plan failed ({type(e).__name__}: {str(e)[:100]}), skipped")
            ev = []
        if ev:
            log(f"edit system {sd['name']}: {len(ev)} events at " + ", ".join(f"{e['t0']:.0f}s" for e in ev[:12]))
        out.append((sd, ev))
    try:
        out = es_director(out, ctx)
    except Exception as e:  # noqa
        log(f"director failed ({type(e).__name__}: {str(e)[:100]}), all overlays kept")
    return out


def es_apply(plans, fr, t):
    for sd, evs in plans:
        for ev in evs:
            if ev["t0"] <= t <= ev["t1"]:
                try:
                    fr = sd["cls"].draw(fr, t, ev)
                except Exception:  # noqa
                    pass
                break
    return fr


def es_catalog():
    rows = ["EDIT SYSTEMS (order: lower = drawn first)", ""]
    for sd in sorted(EDIT_SYSTEMS, key=lambda x: x["order"]):
        rows.append(f"[{sd['order']:>3}] {sd['name']:<16} layer={sd['layer']:<10} switch={sd['env']:<18} {'built-in' if sd['builtin'] else ('ON' if es_enabled(sd) else 'OFF')}")
        rows.append(f"       what : {sd['desc']}")
        rows.append(f"       when : {sd['when']}")
        if sd["source"]:
            rows.append(f"       from : {sd['source']}")
    return "\n".join(rows)


@edit_system("flat_scroll", 10, "motion", "every change of picture (always)",
             "All pictures lie on ONE flat sheet; the camera glides over it from every side and corner (flat, no 3D, no frame zoom).", "the owner's own request", builtin=True)
class _FlatScroll:
    cls = None


@edit_system("characters", 20, "characters", "in every sentence whose picture shows a main character that has cut-outs (planned by Gemini: poses, move, size, depth, appear / leave)",
             "Green-screen character sheets -> cut-out actors that slide in with the background glide, change pose (key frames) and walk / run / jump across the empty background.",
             "reference video c43090fe, 4-27 s, 54 s", builtin=True)
class _Characters:
    cls = None


@edit_system("picture_wipe", 12, "motion", "every ES_PICTURE_WIPE_EVERY-th change of picture (about every 4th, a little different each time): instead of the glide, a foreground wooden post sweeps across and uncovers the next picture",
             "The wipe of the reference video: a blurred dark wooden post (foreground) crosses the screen, left->right or right->left; the next picture is already there behind it, the old one still ahead of it; both pictures keep drifting.",
             "reference video c43090fe (picture change by a diagonal wipe)", builtin=True)
class _PictureWipe:
    cls = None


_MONTHS = {"january": "JANUARY", "february": "FEBRUARY", "march": "MARCH", "april": "APRIL", "may": "MAY", "june": "JUNE", "july": "JULY", "august": "AUGUST",
           "september": "SEPTEMBER", "october": "OCTOBER", "november": "NOVEMBER", "december": "DECEMBER",
           "जनवरी": "JANUARY", "फरवरी": "FEBRUARY", "फ़रवरी": "FEBRUARY", "मार्च": "MARCH", "अप्रैल": "APRIL", "मई": "MAY", "जून": "JUNE", "जुलाई": "JULY", "अगस्त": "AUGUST",
           "सितंबर": "SEPTEMBER", "सितम्बर": "SEPTEMBER", "अक्टूबर": "OCTOBER", "अक्तूबर": "OCTOBER", "नवंबर": "NOVEMBER", "नवम्बर": "NOVEMBER", "दिसंबर": "DECEMBER", "दिसम्बर": "DECEMBER"}
_DEV = str.maketrans("०१२३४५६७८९", "0123456789")


def find_date(text):
    """(year, label) of the first year in a sentence, with day and month if they stand next to it ('19 जुलाई 1985' -> (1985, '19 JULY 1985')); None if no year."""
    tx = str(text or "").translate(_DEV)
    m = re.search(r"(?<!\d)(1[5-9]\d\d|20[0-4]\d)(?!\d)", tx)
    if not m:
        return None
    yr = int(m.group(1))
    near = tx[max(0, m.start() - 28):m.end() + 14]
    mon = None
    for k_, v_ in _MONTHS.items():
        if re.search(r"(?<![A-Za-zऀ-ॿ])" + re.escape(k_) + r"(?![A-Za-zऀ-ॿ])", near, re.I):
            mon = (k_, v_)
            break
    if not mon:
        return yr, str(yr)
    dm = re.search(r"(?<!\d)(\d{1,2})(?:\s*(?:वीं|वी|st|nd|rd|th))?\s*" + re.escape(mon[0]), near, re.I)
    return yr, (f"{int(dm.group(1))} " if dm and 1 <= int(dm.group(1)) <= 31 else "") + f"{mon[1]} {yr}"


@edit_system("year_slider", 50, "overlay",
             "when a spoken sentence contains a YEAR (1500-2049), with its day and month if said: shown for ~4-6 s from the start of that sentence; at least ES_YEAR_GAP s (default 12) after the last one; at most ES_YEAR_MAX (default 8) per video; only when the year changes or a new date is said",
             "A dark strip at the bottom; a white line draws itself from the left; decade ticks (1970s 1980s 1990s ...) fade in and the scale SCROLLS until a white dot stops on the exact year; a label (19 JULY 1985) pops up over the dot on a stem; everything fades out.",
             "reference video c43090fe, ~362 s ('19 JULY 1985') and ~390 s")
class _YearSlider:
    _font = {}
    _grad = {}

    @staticmethod
    def plan(ctx):
        gap, mx = float(os.environ.get("ES_YEAR_GAP") or 12), int(os.environ.get("ES_YEAR_MAX") or 8)
        evs, last_y, last_t, last_lab = [], None, -1e9, None
        sents = ctx["sents"]
        for k, sent_ in enumerate(sents):
            t0, t1, text = sent_[0], sent_[1], sent_[2]
            d = find_date(text)
            if not d or len(evs) >= mx:
                continue
            yr, lab = d
            if t0 - last_t < gap or (last_lab == lab):
                continue
            if last_y == yr and len(lab) <= 4:
                continue
            start = t0 + 0.15
            dur = min(6.0, max(4.2, (t1 - t0) + 1.0))
            end = min(start + dur, ctx["dur"] - 0.2)
            if end - start < 3.0 or not _free(ctx, start, end, "bottom"):
                continue
            _take(ctx, start, end, "bottom")
            evs.append({"t0": start, "t1": end, "year": yr, "label": lab, "from": last_y if last_y is not None else yr - 42})
            last_y, last_t, last_lab = yr, end, lab
        return evs

    @classmethod
    def _f(cls, size):
        if size not in cls._font:
            cls._font[size] = load_font(size, "sub")
        return cls._font[size]

    @staticmethod
    def draw(fr, t, ev):
        np = _np()
        u, D = t - ev["t0"], ev["t1"] - ev["t0"]
        e = _smooth01
        fa = e(u / 0.35) * (1.0 - e((u - (D - 0.5)) / 0.5))
        if fa <= 0.01:
            return fr
        hs = int(0.30 * H)
        key = (W, hs)
        if key not in _YearSlider._grad:
            g = (np.linspace(0, 1, hs, dtype=np.float32) ** 1.6) * 0.86
            _YearSlider._grad[key] = g
        g = _YearSlider._grad[key] * fa
        ov = Image.new("RGBA", (W, hs), (0, 0, 0, 0))
        ov.putalpha(Image.fromarray((g * 255).astype(np.uint8)[:, None].repeat(W, axis=1), "L"))
        dr = ImageDraw.Draw(ov)
        yl = int(hs * 0.74)  # the line
        x0, x1 = int(0.09 * W), int(0.91 * W)
        lp = e(u / 0.55)
        xe = int(x0 + (x1 - x0) * lp)
        a255 = int(255 * fa)
        dr.line([(x0, yl), (xe, yl)], fill=(255, 255, 255, int(a255 * 0.95)), width=max(2, W // 640))
        # the scale scrolls from the old year to the new one
        sp = e((u - 0.35) / 1.35)
        cy = ev["from"] + (ev["year"] - ev["from"]) * sp
        ppy = 0.0162 * W  # pixels per year
        ta = e((u - 0.2) / 0.4)
        f_tick = _YearSlider._f(max(12, int(H * 0.022)))
        dec0 = int(cy // 10) * 10 - 40
        for dec in range(dec0, dec0 + 90, 10):
            x = W / 2 + (dec - cy) * ppy
            if x < x0 or x > x1 or x > xe:
                continue
            edge = min(1.0, (x - x0) / (0.07 * W), (x1 - x) / (0.07 * W))
            al = int(a255 * ta * max(0.0, edge) * 0.9)
            if al <= 2:
                continue
            tk = int(H * 0.018)
            dr.line([(x, yl - tk), (x, yl + 1)], fill=(255, 255, 255, al), width=max(2, W // 700))
            lab = f"{dec}s"
            tw = dr.textlength(lab, font=f_tick)
            dr.text((x - tw / 2, yl - tk - int(H * 0.034)), lab, font=f_tick, fill=(255, 255, 255, al))
        # the dot and the label
        cx = W // 2
        dp = e((u - 1.55) / 0.25)
        if dp > 0.01:
            r = int(max(3, W * 0.0065) * (0.4 + 0.6 * dp) * (1.0 + 0.35 * math.sin(math.pi * min(1.0, max(0.0, (u - 1.55) / 0.5)))))
            dr.ellipse([cx - r, yl - r, cx + r, yl + r], fill=(255, 255, 255, int(a255 * dp)))
        lp2 = e((u - 1.75) / 0.3)
        if lp2 > 0.01:
            f_lab = _YearSlider._f(max(16, int(H * 0.046)))
            tw = dr.textlength(ev["label"], font=f_lab)
            padx, pady = int(H * 0.022), int(H * 0.010)
            th = int(H * 0.046)
            sc = 0.7 + 0.3 * lp2
            bw, bh = (tw + 2 * padx) * sc, (th + 2 * pady) * sc
            by1 = yl - int(H * 0.06)
            by0 = by1 - bh
            al = int(a255 * lp2)
            dr.line([(cx, by1), (cx, yl - 2)], fill=(255, 255, 255, int(al * 0.9)), width=max(2, W // 640))
            dr.rounded_rectangle([cx - bw / 2, by0, cx + bw / 2, by1], radius=int(H * 0.008), fill=(110, 10, 22, int(al * 0.92)), outline=(255, 255, 255, int(al * 0.35)))
            f2 = _YearSlider._f(max(12, int(H * 0.046 * sc)))
            tw2 = dr.textlength(ev["label"], font=f2)
            dr.text((cx - tw2 / 2, by0 + pady * sc * 0.9), ev["label"], font=f2, fill=(255, 255, 255, al))
        fr = fr.convert("RGB")
        fr.paste(ov, (0, H - hs), ov)
        return fr


def _name_hits(text, names):
    """[(name dict, word position 0..1)] for every cast name that is spoken in this sentence (Devanagari or Latin spelling, full name or first name)."""
    tx = str(text or "")
    words = tx.split()
    out = []
    for nm in names:
        cands = [x for x in {nm.get("hi") or "", (nm.get("hi") or "").split(" ")[0], nm.get("en") or "", (nm.get("en") or "").split(" ")[0]} if len(x) >= 3]
        best = None
        for cd in sorted(cands, key=len, reverse=True):
            m = re.search(r"(?<![A-Za-zऀ-ॿ])" + re.escape(cd) + r"(?![A-Za-zऀ-ॿ])", tx, re.I)
            if m:
                best = m.start()
                break
        if best is not None:
            out.append((nm, len(tx[:best].split()) / max(1.0, float(len(words)))))
    return out


@edit_system("name_tag", 60, "callout",
             "when a spoken sentence says the NAME of a story character (the cast list: Devanagari or Latin spelling, full or first name): the first time ever, and again when the name comes back after ES_NAME_AGAIN s (default 45); shown ~3.4 s from the moment the name is said; at least 2.5 s after the last tag; at most ES_NAME_MAX (default 12) per video",
             "The name in big bold white capital letters with an orange edge and shadow, on two lines (first name / surname), type-on reveal from left to right while it slides in a little; placed beside the character (on the side where the character is not) at face height, or low on the left when no character cut-out is on the picture; then it fades out.",
             "reference video c43090fe, ~63-68 s ('JAGDISH SINGH', 'SUMITRA'); ~189 s ('Dr. Stevenson' badge)")
class _NameTag:
    _font = {}

    @staticmethod
    def plan(ctx):
        names = ctx.get("names") or []
        if not names:
            return []
        again, mx, sec = float(os.environ.get("ES_NAME_AGAIN") or 45), int(os.environ.get("ES_NAME_MAX") or 12), float(os.environ.get("ES_NAME_SEC") or 3.4)
        evs, last_seen, last_end = [], {}, -1e9
        for sent in ctx["sents"]:
            t0, t1, text = sent[0], sent[1], sent[2]
            slots = sent[3] if len(sent) > 3 else {}
            for nm, frac in _name_hits(text, names):
                key = nm.get("en") or nm.get("hi")
                ts = t0 + frac * (t1 - t0) - 0.1
                ts = max(ts, last_end + 2.5, t0)
                if len(evs) >= mx or (key in last_seen and ts - last_seen[key] < again) or ts + 2.0 > ctx["dur"]:
                    continue
                if ts > t1 + 0.8:  # it would come far too late for this sentence
                    continue
                if not _free(ctx, ts, min(ts + sec, ctx["dur"]), "top"):
                    continue
                _take(ctx, ts, min(ts + sec, ctx["dur"]), "top")
                en = (nm.get("en") or "").strip().upper()
                if not en:
                    continue
                parts = en.split()
                lines = [parts[0], " ".join(parts[1:])] if len(parts) > 1 else [en]
                evs.append({"t0": ts, "t1": min(ts + sec, ctx["dur"] - 0.1), "lines": lines, "slot": slots.get(nm.get("en"))})
                last_seen[key], last_end = ts, min(ts + sec, ctx["dur"])
        return evs

    @classmethod
    def _f(cls, size):
        if size not in cls._font:
            cls._font[size] = load_font(size, "sub")
        return cls._font[size]

    @staticmethod
    def draw(fr, t, ev):
        u, D = t - ev["t0"], ev["t1"] - ev["t0"]
        e = _smooth01
        rv, ao = e(u / 0.55), 1.0 - e((u - (D - 0.4)) / 0.4)
        if rv <= 0.01 or ao <= 0.01:
            return fr
        size = max(20, int(0.15 * H))  # tall, heavy and narrow like the reference (any font is squeezed to a condensed look)
        f = _NameTag._f(size)
        sw = max(2, size // 20)
        lines = ev["lines"]
        tmp = Image.new("L", (4, 4))
        td = ImageDraw.Draw(tmp)
        lws = [td.textlength(x_, font=f) for x_ in lines]
        tw = int(max(lws)) + 2 * sw + 8
        lh = int(size * 0.98)
        th = lh * len(lines) + 2 * sw + 14
        lay = Image.new("RGBA", (tw + 16, th + 16), (0, 0, 0, 0))
        d = ImageDraw.Draw(lay)
        for k_, ln in enumerate(lines):
            xy = (sw + 6 + (max(lws) - lws[k_]) / 2.0, sw + 4 + k_ * lh)  # the lines are centred on each other
            d.text((xy[0] + 6, xy[1] + 7), ln, font=f, fill=(0, 0, 0, 190), stroke_width=sw + 1, stroke_fill=(0, 0, 0, 190))  # hard shadow
            d.text(xy, ln, font=f, fill=(255, 255, 255, 255), stroke_width=sw, stroke_fill=(238, 118, 40, 255))  # white letters, orange edge
        glow = lay.filter(ImageFilter.GaussianBlur(sw * 2.2))
        glow = Image.merge("RGBA", (glow.split()[0].point(lambda v: 255), glow.split()[0].point(lambda v: 120), glow.split()[0].point(lambda v: 30), glow.split()[3].point(lambda v: int(v * 0.55))))
        lay = Image.alpha_composite(glow, lay)
        lay = lay.resize((int(lay.width * 0.80), lay.height), Image.LANCZOS)  # condensed
        lw_ = lay.width
        cw = max(1, int(lw_ * rv))  # type-on: the letters appear from the left to the right
        lay = lay.crop((0, 0, cw, lay.height))
        slot = ev.get("slot")
        if slot is None:  # no character on the picture: low on the left
            x, y = int(0.07 * W), int(0.56 * H)
        elif slot > 0:  # the character is on the right: the name stands on the left of it
            x, y = int(0.07 * W), int(0.26 * H)
        else:
            x, y = int(W - 0.07 * W - lw_), int(0.26 * H)
        x += int((1.0 - rv) * 0.05 * W * (1 if (slot or 0) <= 0 else -1))
        if ao < 0.999:
            lay.putalpha(lay.split()[3].point(lambda v, a=ao: int(v * a)))
        fr = fr.convert("RGB")
        fr.paste(lay, (x, y), lay)
        return fr


# ======================================================================================================================================================
# THE 14 MORE EDIT SYSTEMS (from the reference video c43090fe).  All are triggered by words in the narration; all have an ES_<NAME> switch.
# Shared rules: two overlays never use the same screen REGION at the same time (ctx["busy"]); "full" = whole screen (blocks everything).
# ======================================================================================================================================================
import unicodedata as _ud

_ESF = {}


def _esf(size):
    k = max(8, int(size))
    if k not in _ESF:
        _ESF[k] = load_font(k, "sub")
    return _ESF[k]


def _rx(p):
    return re.compile(_ud.normalize("NFD", p), re.I)


def _has(rx, text):
    return rx.search(_ud.normalize("NFD", str(text or "")))


def _envf(name, suffix, default):
    try:
        return float(os.environ.get(f"ES_{name.upper()}_{suffix}") or default)
    except ValueError:
        return float(default)


def _free(ctx, t0, t1, region):
    for a, b, r in ctx.setdefault("busy", []):
        if t0 < b + 0.3 and t1 > a - 0.3 and (region == "full" or r == "full" or r == region):
            return False
    return True


def _take(ctx, t0, t1, region):
    ctx.setdefault("busy", []).append((t0, t1, region))


def _wrap(text, font, maxw):
    tmp = ImageDraw.Draw(Image.new("L", (4, 4)))
    lines, cur = [], ""
    for w_ in str(text).split():
        tr = (cur + " " + w_).strip()
        if not cur or tmp.textlength(tr, font=font) <= maxw:
            cur = tr
        else:
            lines.append(cur)
            cur = w_
    if cur:
        lines.append(cur)
    return lines


def _paper(w, h, seed=1, tone=(244, 238, 222), torn=True):
    rnd = random.Random(seed)
    im = Image.new("RGBA", (w, h), tone + (255,))
    d = ImageDraw.Draw(im)
    for _ in range(w * h // 700):
        c = rnd.randint(-16, 5)
        d.point((rnd.randrange(w), rnd.randrange(h)), (tone[0] + c, tone[1] + c, tone[2] + c, 255))
    if torn:
        m = Image.new("L", (w, h), 255)
        md = ImageDraw.Draw(m)
        for x in range(0, w, 6):
            md.rectangle((x, 0, x + 6, rnd.randint(0, 5)), fill=0)
            md.rectangle((x, h - rnd.randint(0, 5), x + 6, h), fill=0)
        for y in range(0, h, 6):
            md.rectangle((0, y, rnd.randint(0, 5), y + 6), fill=0)
            md.rectangle((w - rnd.randint(0, 5), y, w, y + 6), fill=0)
        im.putalpha(m)
    return im


def _shadow(lay, off=(8, 10), blur=10, alpha=150):
    """The layer with a soft drop shadow; the result is padded by 30 px on every side."""
    sh = Image.new("RGBA", (lay.width + 60, lay.height + 60), (0, 0, 0, 0))
    blk = Image.new("RGBA", lay.size, (0, 0, 0, 255))
    blk.putalpha(lay.split()[3].point(lambda v: int(v * alpha / 255)))
    sh.paste(blk, (30 + off[0], 30 + off[1]))
    sh = sh.filter(ImageFilter.GaussianBlur(blur))
    sh.alpha_composite(lay, (30, 30))
    return sh


def _put(fr, lay, x, y, a=1.0):
    fr = fr.convert("RGB")
    if a <= 0.01:
        return fr
    if a < 0.999:
        lay = lay.copy()
        lay.putalpha(lay.split()[3].point(lambda v: int(v * a)))
    fr.paste(lay, (int(x), int(y)), lay)
    return fr


def _back(x):
    x = min(1.0, max(0.0, x))
    c1 = 1.70158
    return 1 + (c1 + 1) * (x - 1) ** 3 + c1 * (x - 1) ** 2


def _inout(u, D, fin=0.45, fout=0.4):
    return _smooth01(u / fin) * (1.0 - _smooth01((u - (D - fout)) / fout))


def _plan_hits(name, ctx, region, match, dur, gap, mx, first=0.0, order_pre=0.1):
    """The common trigger loop: match(text) -> payload dict or None; one event per hit with a gap, a maximum and a free screen region."""
    gap, mx, dur = _envf(name, "GAP", gap), int(_envf(name, "MAX", mx)), _envf(name, "SEC", dur)
    evs, last = [], -1e9
    for si, sent in enumerate(ctx["sents"]):
        t0, t1, text = sent[0], sent[1], sent[2]
        slots = sent[3] if len(sent) > 3 else {}
        if len(evs) >= mx or t0 < first or t0 - last < gap:
            continue
        pl = match(text)
        if pl is None:
            continue
        ts = t0 + order_pre
        te = min(ts + dur, ctx["dur"] - 0.1)
        if te - ts < min(2.0, dur) or not _free(ctx, ts, te, region):
            continue
        ev = {"t0": ts, "t1": te, "slot": next(iter(slots.values()), None) if slots else None, "text": str(text),
              "after": " ".join(str(x[2]) for x in ctx["sents"][si + 1:si + 4]), "why": "«" + _clip(text, 46) + "»"}
        ev.update(pl)
        evs.append(ev)
        _take(ctx, ts, te, region)
        last = te
    return evs


def _clip(text, n):
    s = " ".join(str(text).split())
    return s if len(s) <= n else s[:n].rsplit(" ", 1)[0] + "…"


# ---------------------------------------------------------------- 1 source_card
_SRC_KINDS = [("NEWSPAPER", _rx(r"अखबार|अख़बार|समाचार|newspaper")), ("BOOK", _rx(r"किताब|पुस्तक|\bbook")), ("PODCAST", _rx(r"पॉडकास्ट|podcast")),
              ("RESEARCH", _rx(r"रिसर्च|शोध|research")), ("REPORT", _rx(r"रिपोर्ट|के अनुसार|report|according to"))]
_SRC_TITLE = {"NEWSPAPER": "Newspaper", "BOOK": "Book", "PODCAST": "Podcast", "RESEARCH": "Research Paper", "REPORT": "Report"}


def _torn(w, h, tone, seed=1, amp=6, grad=None):
    """A torn paper piece (rough edge on all four sides); grad = (top colour, bottom colour) for a vertical gradient."""
    rnd = random.Random(seed)
    im = Image.new("RGBA", (w, h), tone + (255,))
    if grad:
        d = ImageDraw.Draw(im)
        for y in range(h):
            k = y / max(1, h - 1)
            d.line((0, y, w, y), fill=tuple(int(grad[0][i] + (grad[1][i] - grad[0][i]) * k) for i in range(3)) + (255,))
    m = Image.new("L", (w, h), 255)
    md = ImageDraw.Draw(m)
    for x in range(0, w, 5):
        md.rectangle((x, 0, x + 5, rnd.randint(0, amp)), fill=0)
        md.rectangle((x, h - rnd.randint(0, amp), x + 5, h), fill=0)
    for y in range(0, h, 5):
        md.rectangle((0, y, rnd.randint(0, amp), y + 5), fill=0)
        md.rectangle((w - rnd.randint(0, amp), y, w, y + 5), fill=0)
    im.putalpha(m)
    return im


@edit_system("source_card", 60, "callout",
             "when a spoken sentence names a SOURCE (report / रिपोर्ट, के अनुसार, newspaper / अखबार, book / किताब, podcast, research / शोध); ~5.5 s from the start of that sentence; at least ES_SOURCE_CARD_GAP s (20) apart; at most ES_SOURCE_CARD_MAX (6)",
             "Two torn paper pieces slide in at the bottom-left: a grey strip 'Source: <kind>' on top and a white piece below with a bold first line and the sentence as an excerpt; red underlines are drawn under two phrases.",
             "reference video c43090fe, 6-12 s (grey torn strip + white torn piece with red underlines), 44-48 s, 280 s")
class _SourceCard:
    sample = [(2.0, 5.0, "इस रिपोर्ट के अनुसार गाँव में तीन लोग रात को गायब हुए थे")]

    @staticmethod
    def plan(ctx):
        def m(text):
            for kind, rx in _SRC_KINDS:
                if _has(rx, text):
                    return {"kind": kind, "text": _clip(text, 150)}
        evs = _plan_hits("source_card", ctx, "bottom", m, 5.5, 20, 6)
        for i, e in enumerate(evs):
            e["var"] = i % 7  # 0 two torn pieces bottom-left, 1 tilted note top-right with yellow highlighter, 2 orange label + white text on a dark fade, 3 blue box, 4 tall tilted note on the right, 5 cream torn strip along the bottom, 6 orange bar on the left
        return evs

    @staticmethod
    def draw(fr, t, ev):
        u, D = t - ev["t0"], ev["t1"] - ev["t0"]
        if ev.get("var") == 1:
            return _SourceCard._note(fr, u, D, ev)
        if ev.get("var") == 2:
            return _SourceCard._orange(fr, u, D, ev)
        if ev.get("var") == 3:
            return _blue_box(fr, u, D, ev)
        if ev.get("var") == 4:
            return _SourceCard._tall(fr, u, D, ev)
        if ev.get("var") == 5:
            return _SourceCard._cream(fr, u, D, ev)
        if ev.get("var") == 6:
            return _SourceCard._bar(fr, u, D, ev)
        if "_c" not in ev:
            cw = int(0.54 * W)
            fb, fs = _esf(0.036 * H), _esf(0.031 * H)
            words = ev["text"].split()
            head = " ".join(words[:7])
            body = " ".join(words[7:]) or ev["text"]
            sh1 = int(0.092 * H)
            top = _torn(int(cw * 0.86), sh1, (190, 198, 206), seed=int(ev["t0"]) % 50, amp=4, grad=((170, 180, 190), (222, 226, 230)))
            d = ImageDraw.Draw(top)
            d.text((cw * 0.045, sh1 / 2), "Source: " + _SRC_TITLE.get(ev["kind"], "Report"), font=fb, fill=(25, 25, 28, 255), anchor="lm")
            lines = _wrap(body, fs, cw * 0.91)[:3]
            lh = int(0.044 * H)
            sh2 = int(0.066 * H + lh * (len(lines)) + 0.014 * H)
            pg = _torn(cw, sh2, (250, 249, 246), seed=int(ev["t0"]) % 50 + 3, amp=6)
            d = ImageDraw.Draw(pg)
            d.text((cw * 0.045, 0.033 * H), head, font=_esf(0.033 * H), fill=(20, 20, 20, 255), anchor="lm")
            ys, rects = 0.066 * H, []
            for ln in lines:
                d.text((cw * 0.045, ys), ln, font=fs, fill=(55, 55, 58, 255))
                rects.append((cw * 0.045, ys + lh * 0.86, cw * 0.045 + d.textlength(ln, font=fs), ys + lh * 0.86))
                ys += lh
            ev["_c"] = (top, pg, rects, cw)
        top, pg, rects, cw = ev["_c"]
        pg2 = pg.copy()
        d = ImageDraw.Draw(pg2)
        tot = sum(r[2] - r[0] for r in rects[:2])
        hp = _smooth01((u - 1.0) / 1.6) * tot
        for r in rects[:2]:
            wd = r[2] - r[0]
            tk = max(0.0, min(wd, hp))
            hp -= wd
            if tk > 0:
                d.line((r[0], r[1], r[0] + tk, r[1]), fill=(205, 30, 36, 255), width=3)
        lay = Image.new("RGBA", (cw + 20, top.height + pg2.height + 8), (0, 0, 0, 0))
        lay.alpha_composite(top, (int(cw * 0.02), 0))
        lay.alpha_composite(pg2, (10, top.height - 2))
        lay = _shadow(lay.rotate(0.6, resample=Image.BICUBIC, expand=True), off=(5, 7), blur=8, alpha=130)
        e_in, e_out = _smooth01(u / 0.5), _smooth01((u - (D - 0.45)) / 0.45)
        x = -lay.width + (0.012 * W + lay.width) * e_in - e_out * (lay.width + 40)
        return _put(fr, lay, x, H - lay.height - 0.03 * H)

    @staticmethod
    def _note(fr, u, D, ev):
        if "_n" not in ev:
            nw, nh = int(0.27 * W), int(0.40 * H)
            pg = _torn(nw, nh, (248, 247, 243), seed=int(ev["t0"]) % 40, amp=6)
            d = ImageDraw.Draw(pg)
            d.text((nw * 0.07, nh * 0.07), "Source: " + _SRC_TITLE.get(ev["kind"], "Report"), font=_esf(0.034 * H), fill=(20, 20, 20, 255))
            d.text((nw * 0.07, nh * 0.07 + 0.045 * H), " ".join(ev["text"].split()[:6]).upper(), font=_esf(0.027 * H), fill=(20, 20, 20, 255))
            f, ys, rects = _esf(0.025 * H), nh * 0.07 + 0.105 * H, []
            for ln in _wrap(ev["text"], f, nw * 0.86)[:7]:
                d.text((nw * 0.07, ys), ln, font=f, fill=(60, 60, 64, 255))
                rects.append((nw * 0.07, ys, nw * 0.07 + d.textlength(ln, font=f), ys + 0.032 * H))
                ys += 0.034 * H
            ev["_n"] = (pg, rects)
        pg, rects = ev["_n"]
        lay = pg.copy()
        hl = Image.new("RGBA", lay.size, (0, 0, 0, 0))
        hd = ImageDraw.Draw(hl)
        hp = _smooth01((u - 0.8) / 2.0) * sum(r[2] - r[0] for r in rects[1:4])
        for r in rects[1:4]:
            tk = max(0.0, min(r[2] - r[0], hp))
            hp -= r[2] - r[0]
            if tk > 0:
                hd.rectangle((r[0], r[1], r[0] + tk, r[3]), fill=(255, 222, 40, 150))
        lay.alpha_composite(hl)
        lay = _shadow(lay.rotate(-4.0, resample=Image.BICUBIC, expand=True), off=(6, 9), blur=9, alpha=140)
        e_in, e_out = _smooth01(u / 0.5), _smooth01((u - (D - 0.45)) / 0.45)
        x = W + 10 - (lay.width + 0.03 * W + 10) * e_in + e_out * (lay.width + 60)
        return _put(fr, lay, x, 0.06 * H)

    @staticmethod
    def _tall(fr, u, D, ev):
        if "_t" not in ev:
            nw, nh = int(0.30 * W), int(0.86 * H)
            pg = _torn(nw, nh, (249, 248, 245), seed=int(ev["t0"]) % 40 + 5, amp=7)
            d = ImageDraw.Draw(pg)
            f0, f1, f2 = _esf(0.034 * H), _esf(0.036 * H), _esf(0.0285 * H)
            d.text((nw * 0.5, nh * 0.06), "Source: " + _SRC_TITLE.get(ev["kind"], "Report"), font=f0, fill=(25, 25, 27, 255), anchor="mt")
            y, rects = nh * 0.06 + 0.055 * H, []
            for ln in _wrap(" ".join(ev["text"].split()[:7]), f1, nw * 0.88)[:3]:
                d.text((nw * 0.06, y), ln, font=f1, fill=(15, 15, 17, 255))
                y += 0.047 * H
            for ln in _wrap(" ".join(ev["text"].split()[7:]) + " " + (ev.get("after") or "") or ev["text"], f2, nw * 0.88)[:14]:
                d.text((nw * 0.06, y), ln, font=f2, fill=(30, 30, 32, 255))
                rects.append((nw * 0.06, y + 0.034 * H, nw * 0.06 + d.textlength(ln, font=f2), y + 0.034 * H))
                y += 0.038 * H
            ev["_t"] = (pg, rects)
        pg, rects = ev["_t"]
        lay = pg.copy()
        d = ImageDraw.Draw(lay)
        hp = _smooth01((u - 0.9) / 1.8) * sum(r[2] - r[0] for r in rects[:3])
        for r in rects[:3]:
            tk = max(0.0, min(r[2] - r[0], hp))
            hp -= r[2] - r[0]
            if tk > 0:
                d.line((r[0], r[1], r[0] + tk, r[1]), fill=(205, 30, 36, 255), width=3)
        lay = _shadow(lay.rotate(-3.0, resample=Image.BICUBIC, expand=True), off=(6, 9), blur=9, alpha=140)
        e_in, e_out = _smooth01(u / 0.5), _smooth01((u - (D - 0.45)) / 0.45)
        x = W + 10 - (lay.width - 0.02 * W + 10) * e_in + e_out * (lay.width + 60)
        return _put(fr, lay, x, 0.10 * H)

    @staticmethod
    def _cream(fr, u, D, ev):
        if "_k" not in ev:
            cw, ch = int(0.88 * W), int(0.27 * H)
            pg = _torn(cw, ch, (250, 244, 238), seed=int(ev["t0"]) % 40 + 9, amp=7)
            d = ImageDraw.Draw(pg)
            fb, fs = _sf(0.030 * H, ev["text"]), _sf(0.0265 * H, ev["text"], False)
            d.text((cw * 0.03, ch * 0.13), "SOURCE: " + _SRC_TITLE.get(ev["kind"], "Report").upper(), font=fb, fill=(25, 25, 27, 255), anchor="lm")
            d.text((cw * 0.03, ch * 0.30), " ".join(ev["text"].split()[:7]).upper(), font=_sf(0.028 * H, ev["text"]), fill=(30, 30, 32, 255), anchor="lm")
            y, rects = ch * 0.43, []
            for ln in _wrap(" ".join(ev["text"].split()[7:]) or ev["text"], fs, cw * 0.93)[:3]:
                d.text((cw * 0.03, y), ln, font=fs, fill=(40, 40, 42, 255))
                rects.append((cw * 0.03, y, cw * 0.03 + d.textlength(ln, font=fs), y + 0.034 * H))
                y += 0.037 * H
            ev["_k"] = (pg, rects)
        pg, rects = ev["_k"]
        lay = pg.copy()
        hl = Image.new("RGBA", lay.size, (0, 0, 0, 0))
        hd = ImageDraw.Draw(hl)
        hp = _smooth01((u - 0.9) / 1.8) * sum(r[2] - r[0] for r in rects[:2])
        for r in rects[:2]:
            tk = max(0.0, min(r[2] - r[0], hp))
            hp -= r[2] - r[0]
            if tk > 0:
                hd.rectangle((r[0] - 4, r[1], r[0] + tk, r[3]), fill=(232, 150, 130, 120))
        lay.alpha_composite(hl)
        lay = _shadow(lay, off=(4, 7), blur=8, alpha=130)
        e_in, e_out = _smooth01(u / 0.5), _smooth01((u - (D - 0.45)) / 0.45)
        y = H + 10 - (lay.height + 10 - 0.02 * H) * e_in + e_out * (lay.height + 40)
        return _put(fr, lay, 0.04 * W, y)

    @staticmethod
    def _bar(fr, u, D, ev):
        np = _np()
        a = _smooth01(u / 0.45) * (1 - _smooth01((u - (D - 0.4)) / 0.4))
        if a <= 0.01:
            return fr
        fr = fr.convert("RGB")
        ph = int(0.38 * H)
        g = (np.linspace(0, 1, ph, dtype=np.float32) ** 1.3 * 0.7 * a)[:, None, None]
        arr = np.asarray(fr, dtype=np.float32).copy()
        arr[H - ph:] *= (1 - g)
        fr = Image.fromarray(arr.astype("uint8"))
        if "_b" not in ev:
            lw_, lh_ = int(0.56 * W), int(0.30 * H)
            lay = Image.new("RGBA", (lw_, lh_), (0, 0, 0, 0))
            d = ImageDraw.Draw(lay)
            d.rectangle((0, 0, 5, lh_), fill=(240, 160, 20, 255))
            lab = "Source: " + _SRC_TITLE.get(ev["kind"], "Report")
            f0 = _esf(0.026 * H)
            d.rectangle((16, 0, 16 + d.textlength(lab, font=f0) + 18, 0.040 * H), fill=(240, 160, 20, 255))
            d.text((25, 0.020 * H), lab, font=f0, fill=(25, 16, 4, 255), anchor="lm")
            d.text((16, 0.062 * H), " ".join(ev["text"].split()[:7]).upper(), font=_esf(0.031 * H), fill=(245, 170, 25, 255))
            f, ys = _esf(0.0265 * H), 0.108 * H
            for ln in _wrap(" ".join(ev["text"].split()[7:]) or ev["text"], f, 0.53 * W)[:4]:
                d.text((16, ys), ln, font=f, fill=(245, 245, 245, 255))
                ys += 0.037 * H
            ev["_b"] = lay
        e_in = _smooth01(u / 0.5)
        return _put(fr, ev["_b"], 0.035 * W - (1 - e_in) * 0.1 * W, H - 0.33 * H, a)

    @staticmethod
    def _orange(fr, u, D, ev):
        np = _np()
        a = _smooth01(u / 0.45) * (1 - _smooth01((u - (D - 0.4)) / 0.4))
        if a <= 0.01:
            return fr
        fr = fr.convert("RGB")
        ph = int(0.34 * H)
        g = (np.linspace(0, 1, ph, dtype=np.float32) ** 1.4 * 0.75 * a)[:, None, None]
        arr = np.asarray(fr, dtype=np.float32).copy()
        arr[H - ph:] *= (1 - g)
        fr = Image.fromarray(arr.astype("uint8"))
        if "_o" not in ev:
            lay = Image.new("RGBA", (int(0.62 * W), int(0.27 * H)), (0, 0, 0, 0))
            d = ImageDraw.Draw(lay)
            lab = "SOURCE: " + _SRC_TITLE.get(ev["kind"], "Report").upper()
            f0 = _esf(0.026 * H)
            d.rectangle((0, 0, d.textlength(lab, font=f0) + 20, 0.040 * H), fill=(240, 150, 20, 255))
            d.text((10, 0.020 * H), lab, font=f0, fill=(20, 14, 6, 255), anchor="lm")
            d.text((0, 0.058 * H), " ".join(ev["text"].split()[:7]).upper(), font=_esf(0.030 * H), fill=(255, 255, 255, 255))
            f, ys = _esf(0.0275 * H), 0.105 * H
            for ln in _wrap(ev["text"], f, 0.60 * W)[:3]:
                d.text((0, ys), ln, font=f, fill=(235, 235, 235, 255))
                ys += 0.038 * H
            ev["_o"] = lay
        return _put(fr, ev["_o"], 0.04 * W, H - 0.30 * H, a)


# ---------------------------------------------------------------- 2 document_highlight
def _serif(size, bold=True):
    k = ("serif", int(size), bold)
    if k not in _ESF:
        for p in ("/usr/share/fonts/truetype/liberation/LiberationSerif-Bold.ttf" if bold else "/usr/share/fonts/truetype/liberation/LiberationSerif-Regular.ttf",
                  "/usr/share/fonts/truetype/dejavu/DejaVuSerif-Bold.ttf" if bold else "/usr/share/fonts/truetype/dejavu/DejaVuSerif.ttf"):
            if Path(p).exists():
                _ESF[k] = ImageFont.truetype(p, int(size))
                break
        else:
            _ESF[k] = _esf(size)
    return _ESF[k]


def _sf(size, text, bold=True):
    """Serif font for Latin text; the normal font (it has Devanagari) for Hindi text, because the serif font has no Devanagari letters."""
    return _serif(size, bold) if str(text).isascii() else _esf(size)


def _blur_dark(fr, k=0.45, r=14):
    return Image.blend(fr.convert("RGB").filter(ImageFilter.GaussianBlur(r)), Image.new("RGB", (W, H), (0, 0, 0)), k)


@edit_system("document_highlight", 60, "callout",
             "when a spoken sentence names a DOCUMENT (दस्तावेज़, फाइल, रिकॉर्ड, चिट्ठी, पत्र, FIR, certificate, letter, file, record); ~5.5 s; at least ES_DOCUMENT_HIGHLIGHT_GAP s (25) apart; at most ES_DOCUMENT_HIGHLIGHT_MAX (4)",
             "The whole picture is replaced by a close-up of a printed page (tilted a little, heading in big bold letters, the narration as the body text); a yellow highlighter sweeps over the first lines word by word and a red circle / underline is drawn; the page slides away.",
             "reference video c43090fe, 72-76 s and 478-486 s (page close-up with yellow highlighter)")
class _DocHighlight:
    sample = [(4.0, 8.0, "पुलिस को एक पुराना दस्तावेज़ और चिट्ठी मिली")]
    RX = _rx(r"दस्तावेज|दस्तावेज़|फाइल|फ़ाइल|रिकॉर्ड|चिट्ठी|पत्र\b|एफआईआर|प्रमाण ?पत्र|\bFIR\b|document|certificate|letter|\bfile\b|record")

    @staticmethod
    def plan(ctx):
        return _plan_hits("document_highlight", ctx, "full", lambda tx: {} if _has(_DocHighlight.RX, tx) else None, 5.5, 25, 4, first=3.0)

    @staticmethod
    def draw(fr, t, ev):
        u, D = t - ev["t0"], ev["t1"] - ev["t0"]
        if "_c" not in ev:
            pw, ph = int(1.02 * W), int(1.45 * H)
            pg = _paper(pw, ph, seed=int(ev["t0"]) % 40, tone=(246, 244, 238), torn=False)
            tl = Image.new("RGBA", (pw, ph), (0, 0, 0, 0))
            d = ImageDraw.Draw(tl)
            fh, fb = _serif(0.080 * H), _esf(0.054 * H)
            words = ev["text"].split()
            d.text((pw * 0.08, ph * 0.04), " ".join(words[:4]).upper(), font=_sf(0.080 * H, " ".join(words[:4])), fill=(20, 20, 20, 255))
            d.text((pw * 0.08, ph * 0.04 + 0.105 * H), "REPORT - " + " ".join(words[4:7]), font=_sf(0.048 * H, " ".join(words[4:7])), fill=(40, 40, 40, 255))
            body = ev["text"] + " " + (ev.get("after") or "")
            ys, lines, hl = ph * 0.04 + 0.23 * H, _wrap(body, fb, pw * 0.80), []
            lh = int(0.080 * H)
            for ln in lines[:9]:
                d.text((pw * 0.08, ys), ln, font=fb, fill=(28, 28, 30, 255))
                hl.append((pw * 0.08, ys + 0.004 * H, pw * 0.08 + d.textlength(ln, font=fb), ys + 0.075 * H))
                ys += lh
            ev["_c"] = (pg, hl, tl)
        pg, hl, tl = ev["_c"]
        a_in, a_out = _smooth01(u / 0.6), _smooth01((u - (D - 0.5)) / 0.5)
        lay = pg.copy()
        d = ImageDraw.Draw(lay, "RGBA")
        n_hl = min(3, len(hl))
        tot = sum(r[2] - r[0] for r in hl[:n_hl])
        hp = _smooth01((u - 0.9) / 2.2) * tot
        for r in hl[:n_hl]:
            wd = r[2] - r[0]
            tk = max(0.0, min(wd, hp))
            hp -= wd
            if tk > 0:
                d.rectangle((r[0] - 6, r[1], r[0] + tk, r[3]), fill=(252, 232, 20, 255))
        lay.alpha_composite(tl)
        d = ImageDraw.Draw(lay, "RGBA")
        if len(hl) > 4 and u > 3.2:
            r = hl[4]
            pr = _smooth01((u - 3.2) / 0.7)
            d.line((r[0], r[3], r[0] + (r[2] - r[0]) * pr, r[3]), fill=(205, 25, 32, 255), width=5)
        sc = 1.0 + 0.05 * (u / D)
        ang = -3.0 + 2.0 * (1 - a_in)
        lay = lay.rotate(ang, resample=Image.BICUBIC, expand=True)
        lay = lay.resize((int(lay.width * sc), int(lay.height * sc)), Image.BILINEAR)
        base = _blur_dark(fr, 0.7 * a_in * (1 - a_out))
        y = -0.03 * H - lay.height * 0.045 + (1 - a_in) * H * 0.9 + a_out * H * 0.9
        return _put(base, _shadow(lay, off=(10, 14), blur=18, alpha=170), W / 2 - lay.width / 2, y)


# ---------------------------------------------------------------- 3 desk_collage
_DESKC = {}


def _desk():
    if "d" not in _DESKC:
        np = _np()
        rnd = random.Random(5)
        im = Image.new("RGB", (W, H))
        d = ImageDraw.Draw(im)
        for y in range(H):
            k = y / H
            d.line((0, y, W, y), fill=(int(88 - 30 * k), int(56 - 22 * k), int(34 - 14 * k)))
        for _ in range(520):
            y, x0 = rnd.randrange(H), rnd.randrange(W)
            c = rnd.randint(-26, 16)
            d.line((x0, y, x0 + rnd.randint(80, 560), y + rnd.randint(-3, 3)), fill=(72 + c, 46 + c, 28 + c), width=1)
        for x in range(160, W, 330):  # board gaps
            d.line((0, int(x * 0.55), W, int(x * 0.55) + 4), fill=(24, 14, 8), width=3)
        im = im.filter(ImageFilter.GaussianBlur(0.8))
        yy, xx = np.mgrid[0:H, 0:W]
        v = 1.0 - 0.62 * (((xx - W / 2) / (W / 2)) ** 2 + ((yy - H / 2) / (H / 2)) ** 2) / 2
        im = Image.fromarray((np.asarray(im, dtype=np.float32) * v[..., None]).clip(0, 255).astype("uint8"))
        _DESKC["d"] = im
    return _DESKC["d"]


@edit_system("desk_collage", 30, "camera",
             "when a spoken sentence names a PHOTO / EVIDENCE (फोटो, तस्वीर, सबूत, सुराग, नक्शा, photo, picture, evidence, clue, map); ~5 s; at least ES_DESK_COLLAGE_GAP s (45) apart; at most ES_DESK_COLLAGE_MAX (3)",
             "The picture is replaced by a dark wooden desk seen from above: a big white document page with small text and red underlines, two torn-edge photos (cut from the current picture) lying crooked at the corner; they slide in, the page's corner curls over at the end.",
             "reference video c43090fe, 190-200 s (dark wood desk, document page, photos)")
class _DeskCollage:
    sample = [(9.0, 12.0, "पुलिस को घटनास्थल से एक पुरानी फोटो और कुछ सबूत मिले")]
    RX = _rx(r"फोटो|तस्वीर|सबूत|सुराग|नक्शा|नक़्शा|photo|picture|evidence|clue|\bmap\b")

    @staticmethod
    def plan(ctx):
        return _plan_hits("desk_collage", ctx, "full", lambda tx: {} if _has(_DeskCollage.RX, tx) else None, 5.0, 45, 3, first=8.0)

    @staticmethod
    def draw(fr, t, ev):
        u, D = t - ev["t0"], ev["t1"] - ev["t0"]
        a = _smooth01(u / 0.45) * (1 - _smooth01((u - (D - 0.45)) / 0.45))
        if a <= 0.004:
            return fr
        fr = fr.convert("RGB")
        if "_c" not in ev:
            pw, ph = int(0.46 * W), int(1.02 * H)
            pg = _paper(pw, ph, seed=9, tone=(250, 250, 248), torn=False)
            d = ImageDraw.Draw(pg)
            d.text((pw / 2, ph * 0.07), " ".join(ev["text"].split()[:5]).upper(), font=_serif(0.030 * H), fill=(20, 20, 20, 255), anchor="mm")
            d.text((pw / 2, ph * 0.105), "(" + " ".join(ev["text"].split()[5:9]) + ")", font=_esf(0.017 * H), fill=(90, 90, 90, 255), anchor="mm")
            f = _esf(0.0185 * H)
            ys, lines = ph * 0.15, _wrap(ev["text"] + " " + (ev.get("after") or "") + " " + ev["text"], f, pw * 0.82)
            for i, ln in enumerate(lines[:30]):
                d.text((pw * 0.09, ys), ln, font=f, fill=(55, 55, 58, 255))
                if i in (3, 4, 11):
                    d.line((pw * 0.09, ys + 0.021 * H, pw * 0.09 + d.textlength(ln, font=f), ys + 0.021 * H), fill=(205, 30, 36, 255), width=2)
                ys += 0.0262 * H
            ev["_c"] = _shadow(pg.rotate(-4, resample=Image.BICUBIC, expand=True), off=(10, 14), blur=16, alpha=170)
        ev.setdefault("_ph", {})
        base = Image.blend(fr, _desk(), min(1.0, a * 1.4))
        base = _put(base, ev["_c"], W * 0.27 + (1 - a) * W * 0.4, -H * 0.05)
        for k, (cx, cy, ang) in enumerate(((0.12, 0.30, -9), (0.15, 0.74, 7))):
            key = f"_p{k}"
            if key not in ev:
                pw2, ph2 = int(0.20 * W), int(0.20 * W * 0.75)
                pic = fr.resize((pw2, ph2), Image.BILINEAR) if k == 0 else ImageOps.mirror(fr).resize((pw2, ph2), Image.BILINEAR)
                pic = pic.convert("RGBA") if k == 0 else ImageEnhance.Color(pic).enhance(0.5).convert("RGBA")
                bd = 12
                card = _torn(pw2 + 2 * bd, ph2 + 2 * bd, (244, 242, 236), seed=k + 3, amp=5)
                card.paste(pic, (bd, bd))
                ev[key] = _shadow(card.rotate(ang, resample=Image.BICUBIC, expand=True), off=(6, 9), blur=9, alpha=170)
            lay = ev[key]
            sl = _smooth01((u - 0.25 - 0.25 * k) / 0.6)
            base = _put(base, lay, W * cx - lay.width / 2 - (1 - sl) * W * 0.5, H * cy - lay.height / 2)
        if u > D - 1.6:  # the page corner curls over
            pr = _smooth01((u - (D - 1.6)) / 1.0)
            cw_, ch_ = int(0.20 * W * pr) + 2, int(0.34 * H * pr) + 2
            x0, y0 = int(W * 0.27 + 0.46 * W * 0.92), 0
            curl = Image.new("RGBA", (cw_, ch_), (0, 0, 0, 0))
            cd = ImageDraw.Draw(curl)
            for yy in range(ch_):
                g = int(250 - 60 * yy / ch_)
                cd.line((0, yy, cw_, yy), fill=(g, g, g - 2, 235))
            base = _put(base, _shadow(curl, off=(-6, 8), blur=8, alpha=120), x0 - cw_, y0 + int(0.62 * H) - 30)
        return base


# ---------------------------------------------------------------- 4 newspaper_headline
@edit_system("newspaper_headline", 30, "camera",
             "when a spoken sentence names a NEWSPAPER / NEWS (अखबार, समाचार, खबर, सुर्खी, headline, newspaper, news); ~4.6 s; at least ES_NEWSPAPER_HEADLINE_GAP s (40) apart; at most ES_NEWSPAPER_HEADLINE_MAX (3)",
             "Over a dark blurred copy of the picture a cream newspaper page rises in, slightly turned: serif masthead, a big headline made from the first words of the sentence, a sepia photo cut from the picture and text columns; a red torn ribbon label sits on its lower corner.",
             "reference video c43090fe, 16-24 s and 36 s (newspaper 'A woman took rebirth in India' with red ribbon labels)")
class _Newspaper:
    sample = [(9.0, 12.0, "अगले दिन अखबार में खबर छपी कि गाँव में अजीब घटना हुई")]
    RX = _rx(r"अखबार|अख़बार|समाचार|खबर|ख़बर|सुर्खी|सुर्ख़ी|headline|newspaper|\bnews\b")

    @staticmethod
    def plan(ctx):
        def m(tx):
            if _has(_Newspaper.RX, tx):
                return {"head": _clip(" ".join(str(tx).split()[:8]), 60)}
        return _plan_hits("newspaper_headline", ctx, "full", m, 4.6, 40, 3, first=8.0)

    @staticmethod
    def draw(fr, t, ev):
        u, D = t - ev["t0"], ev["t1"] - ev["t0"]
        fr = fr.convert("RGB")
        a_in, a_out = _smooth01(u / 0.7), _smooth01((u - (D - 0.5)) / 0.5)
        if "_c" not in ev:
            sw, sh = int(0.62 * W), int(1.02 * H)
            pg = _paper(sw, sh, seed=3, tone=(236, 224, 196), torn=False)
            d = ImageDraw.Draw(pg)
            d.text((sw * 0.06, sh * 0.045), "The Daily News", font=_serif(sh * 0.040), fill=(25, 25, 25, 255))
            d.line((sw * 0.05, sh * 0.085, sw * 0.95, sh * 0.085), fill=(45, 40, 30, 255), width=2)
            y = sh * 0.10
            fh = _esf(sh * 0.062)
            for ln in _wrap(ev["head"], fh, sw * 0.86)[:3]:
                d.text((sw / 2, y), ln, font=fh, fill=(12, 12, 12, 255), anchor="ma")
                y += sh * 0.072
            bx = (int(sw * 0.14), int(y + sh * 0.015), int(sw * 0.74), int(y + sh * 0.30))
            rnd = random.Random(8)
            for c in range(2):
                x0 = sw * (0.06 + c * 0.45)
                yy = bx[3] + sh * 0.03
                for _ in range(max(0, int((sh - yy) / (sh * 0.022)) - 2)):
                    d.line((x0, yy, x0 + sw * 0.40 * rnd.uniform(0.82, 1), yy), fill=(105, 98, 86, 255), width=2)
                    yy += sh * 0.021
            for j in range(9):
                d.line((sw * 0.77, bx[1] + j * sh * 0.026, sw * 0.95, bx[1] + j * sh * 0.026), fill=(105, 98, 86, 255), width=2)
            ev["_c"] = (pg, bx)
        pg, bx = ev["_c"]
        lay = pg.copy()
        ph = ImageOps.colorize(ImageOps.grayscale(fr).resize((bx[2] - bx[0], bx[3] - bx[1]), Image.BILINEAR), (20, 14, 8), (236, 222, 190)).convert("RGBA")
        lay.paste(ph, (bx[0], bx[1]))
        lay = lay.rotate(-3.5 + (1 - a_in) * 4, resample=Image.BICUBIC, expand=True)
        rb = Image.new("RGBA", (int(0.24 * W), int(0.07 * H)), (0, 0, 0, 0))
        rd = ImageDraw.Draw(rb)
        rr = random.Random(2)
        rd.polygon([(rr.randint(0, 10), 8)] + [(x, rr.randint(0, 12)) for x in range(20, rb.width - 10, 22)] + [(rb.width - rr.randint(0, 10), 10), (rb.width - 4, rb.height - 12)] +
                   [(x, rb.height - rr.randint(0, 12)) for x in range(rb.width - 20, 10, -22)] + [(4, rb.height - 10)], fill=(205, 28, 34, 255))
        rd.text((rb.width / 2, rb.height / 2), "DAILY NEWS", font=_esf(0.032 * H), fill=(255, 255, 255, 255), anchor="mm")
        lay.alpha_composite(rb, (int(lay.width * 0.03), int(lay.height * 0.60)))
        lay = _shadow(lay, off=(10, 14), blur=16, alpha=170)
        base = _blur_dark(fr, 0.55 * a_in * (1 - a_out), 16)
        y = H * 0.5 - lay.height / 2 + (1 - a_in) * H * 0.8 + a_out * H * 0.8 - 0.01 * H * math.sin(u * 2.0)
        return _put(base, lay, W * 0.5 - lay.width / 2 + 0.04 * W, y)


# ---------------------------------------------------------------- 5 map_route
_MAPC = {}


def _homog(src, dst):
    """8 coefficients of the perspective map that sends the 4 points src to the 4 points dst."""
    np = _np()
    A, B = [], []
    for (x, y), (u, v) in zip(src, dst):
        A.append([x, y, 1, 0, 0, 0, -u * x, -u * y])
        A.append([0, 0, 0, x, y, 1, -v * x, -v * y])
        B += [u, v]
    return [float(c) for c in np.linalg.solve(np.array(A, float), np.array(B, float))]


def _hpt(c, x, y):
    k = c[6] * x + c[7] * y + 1.0
    return (c[0] * x + c[1] * y + c[2]) / k, (c[3] * x + c[4] * y + c[5]) / k


def _sat_procedural(w, h, seed):
    """A satellite-looking picture without any network: patchwork of crop fields with furrows, a river, roads, village clusters, trees and grain."""
    np = _np()
    rnd = random.Random(seed)
    im = Image.new("RGB", (w, h), (74, 86, 44))
    d = ImageDraw.Draw(im)
    pal = [(86, 112, 48), (116, 132, 60), (156, 142, 82), (130, 98, 62), (66, 98, 44), (168, 154, 98), (96, 124, 56), (140, 112, 70), (104, 90, 54)]
    y = 0
    while y < h:
        rh = rnd.randint(46, 120)
        x = 0
        while x < w:
            rw = rnd.randint(60, 190)
            c = rnd.choice(pal)
            j = rnd.randint(-12, 12)
            c = tuple(max(0, min(255, v + j)) for v in c)
            d.rectangle((x, y, x + rw, y + rh), fill=c)
            dark = tuple(max(0, v - 14) for v in c)
            if rnd.random() < 0.5:
                for k in range(0, rw, 7):
                    d.line((x + k, y, x + k, y + rh), fill=dark)
            else:
                for k in range(0, rh, 7):
                    d.line((x, y + k, x + rw, y + k), fill=dark)
            x += rw
        y += rh
    px, py, pts = -20, int(h * rnd.uniform(0.25, 0.7)), []  # river
    while px < w + 40:
        px += rnd.randint(18, 40)
        py += rnd.randint(-26, 26)
        pts.append((px, py))
    d.line(pts, fill=(150, 142, 108), width=44)
    d.line(pts, fill=(78, 104, 112), width=28)
    for _ in range(5):  # roads
        x0, y0 = rnd.randint(0, w), rnd.randint(0, h)
        q = [(x0, y0)]
        for _k in range(rnd.randint(6, 12)):
            x0 += rnd.randint(-120, 160)
            y0 += rnd.randint(-90, 90)
            q.append((x0, y0))
        d.line(q, fill=(176, 160, 126), width=4)
    for _ in range(9):  # villages: small clusters of house roofs + trees
        vx, vy = rnd.randint(60, w - 60), rnd.randint(60, h - 60)
        for _k in range(rnd.randint(25, 60)):
            hx, hy = vx + rnd.randint(-46, 46), vy + rnd.randint(-34, 34)
            tone = rnd.choice(((132, 108, 90), (150, 130, 108), (110, 96, 84), (168, 152, 130)))
            d.rectangle((hx, hy, hx + rnd.randint(4, 9), hy + rnd.randint(4, 7)), fill=tone)
        for _k in range(rnd.randint(10, 22)):
            hx, hy = vx + rnd.randint(-60, 60), vy + rnd.randint(-46, 46)
            r_ = rnd.randint(3, 6)
            d.ellipse((hx - r_, hy - r_, hx + r_, hy + r_), fill=(40, 72, 34))
    im = im.filter(ImageFilter.GaussianBlur(0.9))
    arr = np.asarray(im, dtype=np.float32)
    nz = np.random.RandomState(seed).normal(0, 7, (h, w, 1)).astype(np.float32)
    return Image.fromarray((arr + nz).clip(0, 255).astype("uint8"))


def _map_world(ev):
    """The map seen from above: a real-looking satellite picture, the area the narration is about in full colour, everything else dark and grey."""
    np = _np()
    SW, SH = int(1.30 * W), int(1.30 * H)
    base = None
    if ev.get("img") and Path(ev["img"]).exists():
        try:
            base = Image.open(ev["img"]).convert("RGB").resize((SW, SH), Image.LANCZOS)
        except Exception:  # noqa
            base = None
    if base is None:
        base = _sat_procedural(SW, SH, int(ev["t0"] * 7) % 997)
    rnd = random.Random(int(ev["t0"] * 3))
    cx, cy, R, ph1, ph2 = 0.60 * SW, 0.44 * SH, 0.26 * SW, rnd.random() * 6.28, rnd.random() * 6.28
    poly = [(cx + R * (1 + 0.20 * math.sin(3 * a + ph1) + 0.10 * math.sin(5 * a + ph2)) * math.cos(a), cy + R * 0.78 * (1 + 0.20 * math.sin(3 * a + ph1) + 0.10 * math.sin(5 * a + ph2)) * math.sin(a))
            for a in [i * 2 * math.pi / 90 for i in range(90)]]
    mk = Image.new("L", (SW, SH), 0)
    ImageDraw.Draw(mk).polygon(poly, fill=255)
    mk = mk.filter(ImageFilter.GaussianBlur(5))
    vivid = ImageEnhance.Color(base).enhance(1.35)
    vivid = ImageEnhance.Brightness(vivid).enhance(1.06)
    dull = ImageEnhance.Brightness(ImageEnhance.Color(base).enhance(0.30)).enhance(0.45)
    world = Image.composite(vivid, dull, mk).convert("RGBA")
    d = ImageDraw.Draw(world)
    d.line(poly + [poly[0]], fill=(245, 245, 240, 255), width=4)
    for k in range(2):  # faint neighbouring borders
        x, y, q = -20, int(SH * (0.18 + 0.62 * k)), []
        while x < SW + 40:
            x += rnd.randint(16, 36)
            y += rnd.randint(-18, 18)
            q.append((x, y))
        d.line(q, fill=(225, 225, 215, 150), width=2)
    big = (ev.get("place") or "").upper()
    if big:
        fb = _esf(0.15 * H)
        bx, by = 0.30 * SW, 0.60 * SH
        for k in range(16, 0, -2):  # 3-D letters: stacked dark copies below the white face
            d.text((bx + k * 0.8, by + k * 1.2), big, font=fb, fill=(28, 34, 22, 255))
        d.text((bx, by), big, font=fb, fill=(248, 248, 242, 255))
    return world, (cx, cy)


@edit_system("map_route", 30, "camera",
             "when a spoken sentence gives a DISTANCE (120 km / किमी) or a PLACE (<name> गाँव / शहर / जिला / village / city); ~5.4 s; at least ES_MAP_ROUTE_GAP s (30) apart; at most ES_MAP_ROUTE_MAX (3)",
             "The picture is replaced by a satellite view seen a little from the side (3-D tilt, slow drift): the area the narration is about is in full colour inside a white border, everything else is dark and grey; the place name stands on it in big white 3-D letters, a round portrait ring on a red pin with a yellow 'Name Village' tag and a white curved arrow with '<N> km away'. On the server the satellite picture is AI-made (ES_MAP_AI=0 uses the built-in field/river/village drawing).",
             "reference video c43090fe, 44-52 s and 90 s (satellite map, MAINPURI / ETAWAH, 'Angad ka Nagla' Village tag, curved arrow, 15 km away)")
class _MapRoute:
    sample = [(5.0, 9.0, "वह सुमित्रा के गाँव से करीब 120 किमी दूर रहता था")]
    KM = _rx(r"(\d+(?:[.,]\d+)?)\s*(?:किमी|किलोमीटर|कि\.मी|km|kilometres?|kilometers?)")
    PL = _rx(r"([ऀ-ॿA-Za-z]{3,}(?:\s[ऀ-ॿA-Za-z]{3,})?)\s+(?:गाँव|गांव|शहर|जिले|जिला|कस्बे|village|city|district)")

    @staticmethod
    def plan(ctx):
        def m(tx):
            k = _has(_MapRoute.KM, tx)
            pl = _has(_MapRoute.PL, tx)
            if k or pl:
                return {"km": (k.group(1).replace(",", ".") + " km away") if k else None, "place": _ud.normalize("NFC", pl.group(1)) if pl else None}
        evs = _plan_hits("map_route", ctx, "full", m, 5.4, 30, 3, first=4.0)
        for i, e in enumerate(evs):
            e["why"] = ("distance " if e.get("km") else "place ") + "«" + _clip(e["text"], 40) + "»"
            if (os.environ.get("ES_MAP_AI") or "1") not in ("0", "off", "false", "no"):
                try:
                    out = WORK / f"es_map_{i}.png"
                    pr = (f"aerial top-down satellite photograph of {(e.get('place') or 'a rural area') + ' ' if e.get('place') else ''}rural Uttar Pradesh India, patchwork of farmland fields, "
                          "a winding river, roads, clusters of mud-brick village houses and trees, realistic Google Earth satellite imagery, no text, no labels, no lines, no borders")
                    if gen_image_cast(pr, out, (), suffix="satellite imagery, top-down, natural colours, sharp detail"):
                        e["img"] = str(out)
                        log(f"map_route: satellite picture {i + 1} made by AI")
                except Exception as ex:  # noqa
                    log(f"map_route: AI satellite picture failed ({type(ex).__name__}), built-in drawing used")
        return evs

    @staticmethod
    def draw(fr, t, ev):
        u, D = t - ev["t0"], ev["t1"] - ev["t0"]
        fr = fr.convert("RGB")
        a = _smooth01(u / 0.4) * (1 - _smooth01((u - (D - 0.4)) / 0.4))
        if a <= 0.004:
            return fr
        if "_w" not in ev:
            ev["_w"] = _map_world(ev)
        world, (cx, cy) = ev["_w"]
        SW, SH = world.size
        sc = (1.0 + 0.07 * (u / D)) * (1.0 + 0.55 * (1 - _smooth01(u / 1.0)))  # zooms in from close while it glitches open
        dx = 0.02 * W * math.sin(u * 0.6)
        quad = [(W / 2 + (-0.65 * W) * sc + dx, 0.0), (W / 2 + (0.65 * W) * sc + dx, 0.0), (W / 2 + 0.95 * W * sc + dx, H * 1.0), (W / 2 - 0.95 * W * sc + dx, H * 1.0)]
        src = [(0, 0), (SW, 0), (SW, SH), (0, SH)]
        co = _homog(quad, src)   # output pixel -> source pixel (what Image.transform wants)
        cf = _homog(src, quad)   # source pixel -> output pixel (where things on the map end up)
        view = world.transform((W, H), Image.PERSPECTIVE, tuple(co), Image.BICUBIC, fillcolor=(12, 14, 10, 255)).convert("RGB")
        px, py = _hpt(cf, cx, cy)
        py = min(max(py, 0.22 * H), 0.62 * H)
        px = min(max(px, 0.15 * W), 0.88 * W)
        lay = Image.new("RGBA", (W, H), (0, 0, 0, 0))
        d = ImageDraw.Draw(lay)
        sx, sy = px - 0.07 * W, H * 1.03
        ctrl = (px - 0.24 * W, py + 0.30 * H)
        n = 60
        pts = [((1 - s) ** 2 * sx + 2 * (1 - s) * s * ctrl[0] + s * s * px, (1 - s) ** 2 * sy + 2 * (1 - s) * s * ctrl[1] + s * s * (py + 0.01 * H)) for s in [i / n for i in range(n + 1)]]
        pr = _smooth01((u - 0.7) / 1.6)
        m_ = int(n * pr)
        if m_ > 1:
            d.line(pts[:m_ + 1], fill=(255, 255, 255, 255), width=6)
            (x0, y0), (x1, y1) = pts[max(0, m_ - 3)], pts[m_]
            ang = math.atan2(y1 - y0, x1 - x0)
            d.polygon([(x1 + 22 * math.cos(ang), y1 + 22 * math.sin(ang)), (x1 + 14 * math.cos(ang + 2.4), y1 + 14 * math.sin(ang + 2.4)), (x1 + 14 * math.cos(ang - 2.4), y1 + 14 * math.sin(ang - 2.4))], fill=(255, 255, 255, 255))
        if pr > 0.97:
            if "_ph" not in ev:
                ring = int(0.16 * H)
                face = fr.crop((int(W * 0.30), int(H * 0.05), int(W * 0.70), int(H * 0.70))).resize((ring, ring), Image.BILINEAR)
                av = Image.new("RGBA", (ring + 14, ring + 14), (0, 0, 0, 0))
                ImageDraw.Draw(av).ellipse((0, 0, ring + 13, ring + 13), fill=(240, 176, 128, 255))
                mk = Image.new("L", (ring, ring), 0)
                ImageDraw.Draw(mk).ellipse((0, 0, ring - 1, ring - 1), fill=255)
                av.paste(face, (7, 7), mk)
                ev["_ph"] = av
            ph_ = ev["_ph"]
            lay.alpha_composite(ph_, (int(px - ph_.width / 2), int(py - ph_.height - 0.07 * H)))
            d.ellipse((px - 7, py - 7, px + 7, py + 7), fill=(210, 30, 30, 255))
            tag = (ev["place"] + " Village") if ev.get("place") else "Destination"
            f = _esf(0.030 * H)
            tw = d.textlength('"' + tag + '"', font=f)
            d.rectangle((px - tw / 2 - 12, py - 0.048 * H, px + tw / 2 + 12, py - 0.008 * H), fill=(250, 214, 20, 255))
            d.text((px, py - 0.028 * H), '"' + tag + '"', font=f, fill=(20, 20, 20, 255), anchor="mm")
        if ev.get("km") and pr > 0.4:
            mx, my = pts[len(pts) // 2]
            d.text((mx + 0.015 * W, my - 0.02 * H), ev["km"], font=_esf(0.050 * H), fill=(255, 255, 255, 255), stroke_width=2, stroke_fill=(0, 0, 0, 255))
        view = Image.alpha_composite(view.convert("RGBA"), lay).convert("RGB")
        if u < 0.55 or u > D - 0.3:  # glitch: sliced rows shifted sideways + colour split, as in the reference when the map opens / closes
            np = _np()
            arr = np.asarray(view).copy()
            rr = random.Random(int(t * 30))
            amt = 1.0 - min(u / 0.55, 1.0) if u < 0.55 else min(1.0, (u - (D - 0.3)) / 0.3)
            for _ in range(int(4 + 12 * amt)):
                y0 = rr.randrange(0, H - 12)
                hh = rr.randint(6, int(0.12 * H))
                arr[y0:y0 + hh] = np.roll(arr[y0:y0 + hh], rr.randint(-int(0.12 * W * amt) - 4, int(0.12 * W * amt) + 4), axis=1)
            sh = int(10 * amt) + 2
            arr[..., 0] = np.roll(arr[..., 0], sh, axis=1)
            arr[..., 2] = np.roll(arr[..., 2], -sh, axis=1)
            view = Image.fromarray(arr)
        return Image.blend(fr, view, a)


# ---------------------------------------------------------------- 6 person_badge
@edit_system("person_badge", 50, "overlay",
             "when a spoken sentence has a TITLE + NAME of someone who is not a main character (डॉक्टर / डॉ. / प्रोफेसर / इंस्पेक्टर / वकील + name, Dr. / Professor / Inspector / Officer + name); ~4 s; at least ES_PERSON_BADGE_GAP s (15); at most ES_PERSON_BADGE_MAX (5)",
             "At the bottom-right a portrait panel (soft head-and-shoulders on a dark blue-grey ground) with a blue rounded label over its lower edge carrying the title and name in big white letters; slides up and fades.",
             "reference video c43090fe, 190-200 s ('Dr. Stevenson' blue label on a portrait)")
class _PersonBadge:
    sample = [(2.0, 5.0, "डॉक्टर अनिल वर्मा ने बच्चे की जाँच की")]
    RX = _rx(r"(डॉ\.?|डॉक्टर|प्रोफेसर|इंस्पेक्टर|दरोगा|वकील|Dr\.?|Professor|Inspector|Officer|Detective)\s+([ऀ-ॿA-Za-z]{2,}(?:\s[ऀ-ॿA-Za-z]{2,})?)")

    @staticmethod
    def plan(ctx):
        names = [x for nm in (ctx.get("names") or []) for x in (nm.get("hi"), nm.get("en")) if x]

        def m(tx):
            mm = _has(_PersonBadge.RX, tx)
            if not mm:
                return None
            nm = " ".join(_ud.normalize("NFC", mm.group(2)).split()[:2])
            if any(nm.split()[0].lower() == (c or "").split(" ")[0].lower() for c in names):
                return None
            return {"title": _ud.normalize("NFC", mm.group(1)), "who": nm}
        evs = _plan_hits("person_badge", ctx, "bottom", m, 4.0, 15, 5)
        role = {"डॉ": "doctor", "डॉक्टर": "doctor", "dr": "doctor", "प्रोफेसर": "professor", "professor": "professor", "इंस्पेक्टर": "police inspector", "inspector": "police inspector",
                "दरोगा": "police inspector", "officer": "police officer", "detective": "detective", "वकील": "lawyer"}
        for i, e in enumerate(evs):  # a real portrait of the person (made by AI), like the reference; the drawn silhouette stays as fallback
            if (os.environ.get("ES_PERSON_PORTRAIT") or "1") in ("0", "off", "false", "no"):
                break
            try:
                out = WORK / f"es_person_{i}.png"
                r_ = role.get(e["title"].lower().strip("."), "") or "respected local person"
                pr = (f"realistic head-and-shoulders portrait photograph of an Indian {r_} named {e['who']}, middle-aged, looking at the camera, natural skin, "
                      "plain dark blurred background, centred face, no text, no letters")
                if gen_image_cast(pr, out, (), suffix="portrait photo taken on a smartphone, natural light, real skin texture", phone=True):
                    e["img"] = str(out)
                    log(f"person_badge: portrait of {e['who']} made by AI")
            except Exception as ex:  # noqa
                log(f"person_badge: AI portrait failed ({type(ex).__name__}), drawn silhouette used")
        return evs

    @staticmethod
    def draw(fr, t, ev):
        u, D = t - ev["t0"], ev["t1"] - ev["t0"]
        if "_c" not in ev:
            pw, ph = int(0.165 * W), int(0.34 * H)
            lay = Image.new("RGBA", (pw, ph), (0, 0, 0, 0))
            d = ImageDraw.Draw(lay)
            for y in range(ph):
                k = y / ph
                d.line((0, y, pw, y), fill=(int(70 - 30 * k), int(86 - 30 * k), int(110 - 36 * k), 255))
            d.ellipse((pw * 0.30, ph * 0.10, pw * 0.70, ph * 0.46), fill=(176, 160, 150, 255))
            d.ellipse((pw * 0.10, ph * 0.44, pw * 0.90, ph * 1.20), fill=(48, 52, 62, 255))
            d.polygon([(pw * 0.44, ph * 0.46), (pw * 0.56, ph * 0.46), (pw * 0.52, ph * 0.70), (pw * 0.48, ph * 0.70)], fill=(210, 210, 210, 255))
            lay = lay.filter(ImageFilter.GaussianBlur(1.2))
            if ev.get("img"):
                try:
                    pim = Image.open(ev["img"]).convert("RGB")
                    sc = max(pw / pim.width, ph / pim.height)
                    pim = pim.resize((int(pim.width * sc) + 1, int(pim.height * sc) + 1), Image.LANCZOS)
                    pim = pim.crop(((pim.width - pw) // 2, 0, (pim.width - pw) // 2 + pw, ph))
                    lay = ImageEnhance.Color(pim).enhance(0.85).convert("RGBA")
                except Exception:  # noqa
                    pass
            mk = Image.new("L", (pw, ph), 0)
            ImageDraw.Draw(mk).rounded_rectangle((0, 0, pw - 1, ph - 1), 16, fill=255)
            lay.putalpha(mk)
            nm = (ev["title"] + (" " if not ev["title"].endswith(".") and ev["title"].lower() in ("dr", "डॉ") else " ") + ev["who"]).replace("Dr ", "Dr. ")
            f = _esf(0.05 * H)
            tmp = ImageDraw.Draw(Image.new("L", (4, 4)))
            lw = int(tmp.textlength(nm, font=f)) + 36
            lh = int(0.075 * H)
            lab = Image.new("RGBA", (lw, lh), (0, 0, 0, 0))
            ld = ImageDraw.Draw(lab)
            for y in range(lh):
                k = y / lh
                ld.line((0, y, lw, y), fill=(int(28 - 10 * k), int(92 - 30 * k), int(210 - 60 * k), 255))
            lm = Image.new("L", (lw, lh), 0)
            ImageDraw.Draw(lm).rounded_rectangle((0, 0, lw - 1, lh - 1), 8, fill=255)
            lab.putalpha(lm)
            ld = ImageDraw.Draw(lab)
            ld.text((lw / 2, lh / 2), nm, font=f, fill=(255, 255, 255, 255), anchor="mm")
            tot = Image.new("RGBA", (max(pw, lw) + 10, ph + lh // 2), (0, 0, 0, 0))
            tot.alpha_composite(lay, (tot.width - pw - 5, 0))
            tot.alpha_composite(lab, (tot.width - lw - 5, ph - lh // 2))
            ev["_c"] = _shadow(tot, off=(4, 6), blur=7, alpha=130)
        lay = ev["_c"]
        e_in, e_out = _smooth01(u / 0.5), _smooth01((u - (D - 0.4)) / 0.4)
        y = H - lay.height - 0.01 * H + (1 - e_in) * lay.height * 0.9 + e_out * lay.height
        return _put(fr, lay, W - lay.width - 0.012 * W, y, 1 - e_out * 0.5)


_DX_RX = _rx(r"पिछले\s*जन्म|पूर्व\s*जन्म|पुनर्जन्म|दोबारा\s*जन्म|आत्मा|रूह|भूत|प्रेत|साया|किसी\s*और|दूसरी\s*औरत|दूसरा\s*इंसान|बदल\s*गई|बदल\s*गया|past\s*life|reincarnat|rebirth|possess|\bsoul\b|spirit|ghost")


@edit_system("double_exposure", 56, "callout",
             "when a spoken sentence is about a PAST LIFE / rebirth / possession / a soul or spirit / someone turning into someone else (पिछले जन्म, पुनर्जन्म, आत्मा, रूह, साया, किसी और, बदल गई ...); ~3.6 s from the start of that sentence; at least ES_DOUBLE_EXPOSURE_GAP s (45) apart; at most ES_DOUBLE_EXPOSURE_MAX (3)",
             "The picture gets a second, ghostly face: a larger mirrored copy of the same picture fades in on top (screen blend, cold teal tint, soft oval window), drifts slowly, then fades away - the two-faces look of the reference.",
             "reference video c43090fe, ~150 s (two faces in one frame: the woman and her other self)")
class _DoubleExposure:
    sample = [(4.0, 8.0, "लोग कहते थे कि उसके अंदर किसी और की आत्मा आ गई है")]

    @staticmethod
    def plan(ctx):
        evs = _plan_hits("double_exposure", ctx, "full", lambda tx: {} if _has(_DX_RX, tx) else None, 3.6, 45, 3, first=3.0)
        for e in evs:
            e["why"] = "past life / soul «" + _clip(e["text"], 36) + "»"
        return evs

    @staticmethod
    def draw(fr, t, ev):
        u, D = t - ev["t0"], ev["t1"] - ev["t0"]
        a = _smooth01(u / 0.8) * (1 - _smooth01((u - (D - 0.8)) / 0.8))
        if a <= 0.004:
            return fr
        np = _np()
        fr = fr.convert("RGB")
        left = (ev.get("slot") or 0) > 0
        g = fr.transpose(Image.FLIP_LEFT_RIGHT)
        z = 1.22 + 0.04 * (u / D)
        gw, gh = int(W * z), int(H * z)
        g = g.resize((gw, gh), Image.BILINEAR)
        ox = int((-0.10 if left else -0.12) * W - 0.02 * W * (u / D))
        g = g.crop((max(0, -ox) + int(0.0 * W), int(0.04 * H), max(0, -ox) + int(0.0 * W) + W, int(0.04 * H) + H)) if False else g.crop((int(0.10 * W), int(0.06 * H), int(0.10 * W) + W, int(0.06 * H) + H))
        g = ImageEnhance.Color(g).enhance(0.35).filter(ImageFilter.GaussianBlur(2.0))
        if "_m" not in ev:
            yy, xx = np.mgrid[0:H, 0:W].astype(np.float32)
            cx = (0.28 if left else 0.72) * W
            m = np.clip(1.0 - (((xx - cx) / (0.30 * W)) ** 2 + ((yy - 0.45 * H) / (0.52 * H)) ** 2), 0, 1) ** 0.8
            ev["_m"] = m
        m = ev["_m"][..., None] * a
        base_ = np.asarray(fr, np.float32)
        gh_ = np.asarray(g, np.float32) * np.array([0.78, 1.0, 1.05], np.float32)   # cold teal ghost
        scr = 255.0 - (255.0 - base_) * (255.0 - gh_ * 0.9) / 255.0                 # screen blend
        out = base_ * (1 - m * 0.75) + scr * (m * 0.75)
        out = out * (1.0 - 0.18 * a) + np.array([0, 18, 22], np.float32) * 0.18 * a
        return Image.fromarray(np.clip(out, 0, 255).astype(np.uint8))


# ---------------------------------------------------------------- 7 speech_bubble
_QB_RX = _rx(r"मर\s*(?:जा|ज़ा)|मर\s*जाऊँ|मरूँ|मरुँ|मर गय|मौत|मरने|नहीं\s*बच|\d+\s*(?:दिन|घंटे|महीने|साल)|तीन\s*दिन|\bdie\b|\bdeath\b|\bdays?\b|\bkill")


@edit_system("quote_big", 58, "callout",
             "when a spoken sentence holds a short quoted line (in quotes, or after कहा/बोली) that is DRAMATIC (death / मर जाऊँगी / मौत / a count of days, months, years); ~3.6 s from the start of that sentence; at least ES_QUOTE_BIG_GAP s (14) apart; at most ES_QUOTE_BIG_MAX (4)",
             "The quoted line in huge bold white capitals on the side of the picture where the character is not, with a black shadow; numbers and time words (3 DAYS / 3 दिन) in orange; slides in from the edge and fades out. (Other short quotes go to speech_bubble.)",
             "reference video c43090fe, ~224 s ('I'LL DIE AFTER 3 DAYS', 'YOU SAID YOU'LL DIE IN 3 ...')")
class _QuoteBig:
    sample = [(2.0, 5.5, "उसने कहा “मैं तीन दिन में मर जाऊँगी”")]
    NUM = _rx(r"\d+|दिन|घंटे|महीने|साल|days?|hours?|months?|years?|तीन|दो|चार|पाँच|पांच")

    @staticmethod
    def plan(ctx):
        def m(tx):
            q = _SpeechBubble.Q.search(str(tx))
            if q:
                s_ = q.group(1)
            else:
                a = _has(_SpeechBubble.A, tx)
                s_ = a.group(1) if a else None
            if s_ and 2 <= len(s_.split()) <= 9 and _has(_QB_RX, s_):
                return {"quote": _ud.normalize("NFC", s_).strip(" ,.।!?")}
        evs = _plan_hits("quote_big", ctx, "mid", m, 3.6, 14, 4)
        for e in evs:
            e["why"] = "dramatic quote «" + _clip(e["quote"], 36) + "»"
        return evs

    @staticmethod
    def draw(fr, t, ev):
        u, D = t - ev["t0"], ev["t1"] - ev["t0"]
        a = _smooth01(u / 0.35) * (1 - _smooth01((u - (D - 0.35)) / 0.35))
        if a <= 0.004:
            return fr
        left = (ev.get("slot") or 0) > 0   # the character stands on the right -> the text is on the left
        if "_c" not in ev:
            f = _esf(0.092 * H)
            q = ev["quote"].upper() if ev["quote"].isascii() else ev["quote"]
            lines = _wrap(q, f, 0.36 * W)[:4]
            tmp = ImageDraw.Draw(Image.new("L", (4, 4)))
            lh = int(0.105 * H)
            tw = int(max(tmp.textlength(x_, font=f) for x_ in lines)) + 40
            lay = Image.new("RGBA", (tw, lh * len(lines) + 30), (0, 0, 0, 0))
            d = ImageDraw.Draw(lay)
            for i, ln in enumerate(lines):
                x = 12 if left else tw - 12
                an = "lm" if left else "rm"
                words = ln.split(" ")
                # draw word by word so that numbers / time words can be orange
                widths = [tmp.textlength(w_ + " ", font=f) for w_ in words]
                x0 = 12 if left else tw - 12 - sum(widths) + tmp.textlength(" ", font=f)
                cx = x0
                for w_, wd in zip(words, widths):
                    col = (255, 150, 40, 255) if _has(_QuoteBig.NUM, w_) else (255, 255, 255, 255)
                    d.text((cx + 4, 15 + i * lh + lh / 2 + 5), w_, font=f, fill=(0, 0, 0, 200), anchor="lm", stroke_width=3, stroke_fill=(0, 0, 0, 200))
                    d.text((cx, 15 + i * lh + lh / 2), w_, font=f, fill=col, anchor="lm", stroke_width=2, stroke_fill=(20, 20, 20, 255))
                    cx += wd
            ev["_c"] = (_shadow(lay, off=(0, 0), blur=10, alpha=120), lay.width)
        lay, lw_ = ev["_c"]
        x_end = int(0.04 * W) - 30 if left else int(W - 0.04 * W - lw_) - 30
        slide = int((1 - _smooth01(u / 0.5)) * (-0.06 * W if left else 0.06 * W))
        y = int(0.30 * H) - 30
        if a < 1.0:
            lay = lay.copy()
            lay.putalpha(lay.split()[3].point(lambda v: int(v * a)))
        out = fr.convert("RGBA")
        out.alpha_composite(lay, (max(0, x_end + slide), max(0, y)))
        return out.convert("RGB")


@edit_system("speech_bubble", 60, "callout",
             "when a spoken sentence has a SHORT QUOTE (inside “ ” / \" \" or after कहा / बोला, up to 7 words); ~3.2 s; at least ES_SPEECH_BUBBLE_GAP s (10); at most ES_SPEECH_BUBBLE_MAX (8)",
             "A small cream comic bubble with a thin black outline and a little tail, bold black words in it, pops in near the top of the picture on the side where the character stands (with a small overshoot) and pops out.",
             "reference video c43090fe, 310-320 s ('WHAT HAPPENED TO YOU?', 'I DON'T REMEMBER ANYTHING.'), 470-500 s")
class _SpeechBubble:
    sample = [(2.0, 5.0, "उसने डरते हुए कहा “मुझे यहाँ से जाना है”")]
    Q = re.compile(r"[“\"‘']([^”\"’']{3,60})[”\"’']")
    A = _rx(r"(?:कहा|बोला|बोली|चिल्लाया|चिल्लाई)[:,]?\s+(.{4,50})")

    @staticmethod
    def plan(ctx):
        def m(tx):
            q = _SpeechBubble.Q.search(str(tx))
            if q:
                s = q.group(1)
            else:
                a = _has(_SpeechBubble.A, tx)
                s = a.group(1) if a else None
            if s and 1 <= len(s.split()) <= 7 and not _has(_QB_RX, s):  # dramatic lines go to quote_big
                return {"quote": _ud.normalize("NFC", s).strip(" ,.।!?")}
        evs = _plan_hits("speech_bubble", ctx, "top", m, 3.2, 10, 8)
        for i, e in enumerate(evs):
            e["big"] = (i % 2 == 1)  # every second bubble: the bigger hand-drawn one of the reference
        return evs

    @staticmethod
    def draw(fr, t, ev):
        u, D = t - ev["t0"], ev["t1"] - ev["t0"]
        right = (ev.get("slot") or 0) > 0
        if "_c" not in ev:
            big = bool(ev.get("big"))
            f = _esf((0.064 if big else 0.034) * H)
            lines = _wrap(ev["quote"], f, (0.26 if big else 0.17) * W)
            tmp = ImageDraw.Draw(Image.new("L", (4, 4)))
            tw = int(max(tmp.textlength(x, font=f) for x in lines))
            lh = int((0.078 if big else 0.042) * H)
            bw, bh = tw + 34, lh * len(lines) + 22
            lay = Image.new("RGBA", (bw + 20, bh + 40), (0, 0, 0, 0))
            d = ImageDraw.Draw(lay)
            fill, ol = (255, 252, 240, 255), (20, 20, 20, 255)
            d.rounded_rectangle((8, 6, 8 + bw, 6 + bh), 30 if big else 22, fill=fill, outline=ol, width=5 if big else 3)
            if big:  # the outline is hand-drawn: it is broken in two places
                d.rectangle((8 + bw * 0.10, 2, 8 + bw * 0.30, 8), fill=(0, 0, 0, 0))
                d.rectangle((8 + bw * 0.74, 6 + bh - 3, 8 + bw * 0.92, 6 + bh + 4), fill=(0, 0, 0, 0))
            tx = 8 + bw * (0.30 if right else 0.70)
            d.polygon([(tx - 11, 6 + bh - 2), (tx + 11, 6 + bh - 2), (tx + (-10 if right else 10), 6 + bh + 26)], fill=fill, outline=ol)
            d.rectangle((tx - 9, 6 + bh - 4, tx + 9, 6 + bh), fill=fill)
            for i, ln in enumerate(lines):
                d.text((8 + bw / 2, 6 + 11 + i * lh + lh / 2), ln, font=f, fill=(15, 15, 15, 255), anchor="mm")
            ev["_c"] = _shadow(lay, off=(3, 5), blur=5, alpha=100)
        lay = ev["_c"]
        sc = _back(u / 0.3) * (1 - _smooth01((u - (D - 0.25)) / 0.25))
        if sc <= 0.03:
            return fr
        lay2 = lay.resize((max(4, int(lay.width * sc)), max(4, int(lay.height * sc))), Image.BILINEAR)
        ax, ay = (0.60 * W if right else 0.40 * W), 0.20 * H
        return _put(fr, lay2, ax - lay2.width / 2, ay - lay2.height)


# ---------------------------------------------------------------- 8 impact_text
@edit_system("impact_text", 60, "callout",
             "when a spoken sentence ends with '!' or has a shock word (मौत, खून, चीख, लाश, भूत, आत्मा, हत्या, death, kill ...); ~2.6 s; at least ES_IMPACT_TEXT_GAP s (40) apart; at most ES_IMPACT_TEXT_MAX (5)",
             "On the right a rough black brush-stroke band with the key words on two lines in heavy condensed white letters (first letter of a line bigger, small words smaller) with a slight red offset; slams in with a quick scale and glitch, then fades.",
             "reference video c43090fe, 366-374 s ('I'LL D*E After 3 DAYS'), 380-395 s ('Do you remember what you said?')")
class _ImpactText:
    sample = [(2.0, 4.5, "तभी कमरे में एक तेज़ चीख गूँज उठी!")]
    RX = _rx(r"(मौत|खून|चीख|लाश|भूत|आत्मा|हत्या|कत्ल|क़त्ल|मर गया|मर गई|death|dead|kill|corpse|scream)")

    @staticmethod
    def plan(ctx):
        def m(tx):
            s = str(tx).strip()
            mm = _has(_ImpactText.RX, s)
            if not mm and not s.rstrip().endswith("!"):
                return None
            if mm:
                ws = _ud.normalize("NFC", _ud.normalize("NFD", s)[mm.start():]).split()[:3]
            else:
                ws = s.rstrip("!").split()[-4:]
            tx2 = " ".join(ws).strip(" ,.।!?“”\"'")
            return {"big": tx2} if 0 < len(tx2) <= 28 else None
        return _plan_hits("impact_text", ctx, "mid", m, 2.6, 40, 5, order_pre=0.3)

    @staticmethod
    def draw(fr, t, ev):
        u, D = t - ev["t0"], ev["t1"] - ev["t0"]
        if "_c" not in ev:
            ws = ev["big"].split()
            half = (len(ws) + 1) // 2
            rows = [" ".join(ws[:half]), " ".join(ws[half:])] if len(ws) > 1 else [ev["big"]]
            fsz = int(0.115 * H)
            f = _esf(fsz)
            tmp = ImageDraw.Draw(Image.new("L", (4, 4)))
            cw = int(max(tmp.textlength(r_, font=f) for r_ in rows) * 0.80) + 40
            ch = int(fsz * 1.18) * len(rows) + 30
            txt = Image.new("RGBA", (int(cw / 0.80) + 20, ch), (0, 0, 0, 0))
            d = ImageDraw.Draw(txt)
            for i, r_ in enumerate(rows):
                d.text((14, 6 + i * int(fsz * 1.18)), r_, font=f, fill=(190, 20, 24, 255))
                d.text((10, 3 + i * int(fsz * 1.18)), r_, font=f, fill=(255, 255, 255, 255), stroke_width=1, stroke_fill=(255, 255, 255, 255))
            txt = txt.resize((cw, ch), Image.LANCZOS)  # condensed
            bw, bh = cw + 70, ch + 40
            bar = Image.new("RGBA", (bw, bh), (0, 0, 0, 0))
            bd = ImageDraw.Draw(bar)
            rr = random.Random(int(ev["t0"] * 5))
            for x in range(0, bw, 6):
                top, bot = rr.randint(0, 14), bh - rr.randint(0, 14)
                bd.rectangle((x, top, x + 6, bot), fill=(6, 6, 6, 240))
            for _ in range(60):
                x, y = rr.randrange(bw), rr.choice((rr.randint(0, 16), bh - rr.randint(0, 16)))
                bd.ellipse((x, y, x + rr.randint(3, 9), y + rr.randint(3, 9)), fill=(6, 6, 6, 235))
            bar.alpha_composite(txt, (35, 20))
            ev["_c"] = bar
        lay = ev["_c"]
        a = min(1.0, u / 0.12) * (1 - _smooth01((u - (D - 0.4)) / 0.4))
        sc = 1.0 + 0.45 * max(0.0, 1 - u / 0.2)
        rr = random.Random(int(t * 30) * 31 + 7)
        jx, jy = (rr.randint(-5, 5), rr.randint(-3, 3)) if u < 0.6 else (0, 0)
        lay2 = lay.resize((int(lay.width * sc), int(lay.height * sc)), Image.BILINEAR) if sc > 1.01 else lay
        x, y = W * 0.99 - lay2.width + jx + (1 - min(1.0, u / 0.15)) * 60, H * 0.30 + jy
        if u < 0.5 and rr.random() < 0.3:
            gh = Image.new("RGBA", lay2.size, (255, 40, 40, 255))
            gh.putalpha(lay2.split()[3].point(lambda v: int(v * 0.45)))
            fr = _put(fr, gh, x + rr.randint(8, 16), y + rr.randint(-5, 5), a)
        return _put(fr, lay2, x, y, a)


# ---------------------------------------------------------------- 9 caption_strip
@edit_system("caption_strip", 60, "callout",
             "when a spoken sentence has a LONG QUOTE (more than 8 words inside quotes) or says what something WROTE (लिखा है / लिखा था / written); ~5.8 s; at least ES_CAPTION_STRIP_GAP s (25); at most ES_CAPTION_STRIP_MAX (4)",
             "No box: the bottom of the picture darkens and, at the bottom-left, 'SOURCE: <KIND>' (grey + bold white), a thin line with a blue progress bar that grows, a bold caps title line and the quoted text in white with a blue highlight that runs over the words.",
             "reference video c43090fe, 148-152 s and 500-520 s ('SOURCE: PODSCRIPTS.CO' + blue-highlighted excerpt)")
class _CaptionStrip:
    sample = [(2.0, 6.0, "डायरी में लिखा था “मैं हर रात उस खिड़की के पास किसी की परछाई देखती हूँ जो मुझे बुलाती है”")]
    Q = re.compile(r"[“\"]([^”\"]{20,160})[”\"]")
    L = _rx(r"लिखा (?:है|था|गया)|written")

    @staticmethod
    def plan(ctx):
        def m(tx):
            q = _CaptionStrip.Q.search(str(tx))
            if q and len(q.group(1).split()) > 8:
                return {"cap": _clip(q.group(1), 120), "src": "QUOTE", "title": " ".join(str(tx).split()[:5])}
            if _has(_CaptionStrip.L, tx):
                return {"cap": _clip(tx, 120), "src": "WRITTEN", "title": " ".join(str(tx).split()[:5])}
        return _plan_hits("caption_strip", ctx, "bottom", m, 5.8, 25, 4)

    @staticmethod
    def draw(fr, t, ev):
        np = _np()
        u, D = t - ev["t0"], ev["t1"] - ev["t0"]
        a = _smooth01(u / 0.4) * (1 - _smooth01((u - (D - 0.4)) / 0.4))
        if a <= 0.01:
            return fr
        if "_c" not in ev:
            f = _esf(0.037 * H)
            lines = _wrap(ev["cap"], f, 0.80 * W)[:2]
            tmp = ImageDraw.Draw(Image.new("L", (4, 4)))
            pos, y = [], 0
            for ln in lines:
                x = 0
                for w_ in ln.split():
                    wd = tmp.textlength(w_ + " ", font=f)
                    pos.append((x, y, wd, w_))
                    x += wd
                y += 0.050 * H
            ev["_c"] = (f, pos)
        f, pos = ev["_c"]
        fr = fr.convert("RGB")
        ph = int(0.30 * H)
        g = (np.linspace(0, 1, ph, dtype=np.float32) ** 1.5 * 0.72 * a)[:, None, None]
        arr = np.asarray(fr, dtype=np.float32).copy()
        arr[H - ph:] *= (1 - g)
        fr = Image.fromarray(arr.astype("uint8"))
        x0, y0 = int(0.04 * W), int(H - 0.255 * H)
        lay = Image.new("RGBA", (int(0.86 * W), int(0.24 * H)), (0, 0, 0, 0))
        d = ImageDraw.Draw(lay)
        fs = _esf(0.029 * H)
        d.text((0, 0), "SOURCE: ", font=fs, fill=(190, 190, 195, 255))
        d.text((d.textlength("SOURCE: ", font=fs), 0), ev["src"], font=fs, fill=(255, 255, 255, 255))
        bw = int(0.80 * W)
        d.rectangle((0, int(0.042 * H), bw, int(0.042 * H) + 3), fill=(255, 255, 255, 60))
        d.rectangle((0, int(0.042 * H), int(bw * _smooth01((u - 0.3) / max(1.0, D - 1.2))), int(0.042 * H) + 3), fill=(45, 130, 235, 255))
        d.text((0, 0.058 * H), ev["title"].upper(), font=_esf(0.029 * H), fill=(255, 255, 255, 255))
        hp = _smooth01((u - 0.5) / max(1.0, D - 1.4)) * len(pos)
        for i, (x, y, wd, w_) in enumerate(pos):
            yy = 0.100 * H + y
            if i < hp:
                d.rectangle((x - 2, yy - 1, x + wd - 3, yy + 0.043 * H), fill=(24, 76, 138, 255))
            d.text((x, yy), w_, font=f, fill=(255, 255, 255, 255))
        return _put(fr, lay, x0, y0, a)


# ---------------------------------------------------------------- 10 colour_mood
_MOOD_RX = {
    "horror": _rx(r"भूत|आत्मा|चुड़ैल|प्रेत|डरावन|साया|साये|परछाई|श्राप|शैतान|कब्र|क़ब्र|श्मशान|हवेली|खौफ|चीख|अंधेरी रात|haunted|ghost|curse|scream|\bdemon"),
    "tense": _rx(r"पुलिस|जांच|जाँच|कत्ल|क़त्ल|हत्या|मुकदमा|अपराध|चोर|गिरफ्तार|धमकी|police|murder|crime|investigat"),
    "sad": _rx(r"रोया|रोई|रोने|रोते|आँसू|आंसू|बिछड़|अकेल|दर्द|तन्हा|दुख|गम\b|sad|tears|\bcry|lonely"),
    "happy": _rx(r"खुश|ख़ुश|हँस|हंस|शादी|जश्न|मुस्कान|त्योहार|happy|laugh|wedding|celebrat"),
    "flashback": _rx(r"बचपन|साल पहले|पुरानी बात|यादें|याद आ|flashback|years ago|childhood"),
    "shock": _rx(r"मर गया|मर गई|मौत|लाश|खून|हत्या|चीख|dead|died|killed|corpse"),
}
_GRADES = {  # sat, contrast, gain, tint (r, g, b), vignette
    "neutral": dict(sat=1.0, con=1.0, gain=1.0, tint=(1.0, 1.0, 1.0), vig=0.10),
    "horror": dict(sat=0.68, con=1.14, gain=0.92, tint=(1.06, 0.94, 0.94), vig=0.42),
    "tense": dict(sat=0.78, con=1.12, gain=0.95, tint=(0.94, 1.0, 1.04), vig=0.30),
    "sad": dict(sat=0.55, con=1.04, gain=0.94, tint=(0.92, 0.98, 1.08), vig=0.30),
    "happy": dict(sat=1.12, con=1.04, gain=1.04, tint=(1.05, 1.0, 0.94), vig=0.10),
    "flashback": dict(sat=0.45, con=1.05, gain=1.0, tint=(1.08, 1.0, 0.86), vig=0.28),
    "bw": dict(sat=0.04, con=1.20, gain=1.0, tint=(1.0, 1.0, 1.0), vig=0.35),
}


def _mood_scores(text):
    return {k: len(rx.findall(_ud.normalize("NFD", str(text or "")))) for k, rx in _MOOD_RX.items()}


def story_mood(ctx):
    """The mood of the WHOLE story from its narration: horror / tense / sad / happy / neutral (decided from the words, never fixed)."""
    if "_mood" in ctx:
        return ctx["_mood"]
    tot = {k: 0 for k in _MOOD_RX}
    n = max(1, len(ctx["sents"]))
    for s in ctx["sents"]:
        for k, v in _mood_scores(s[2]).items():
            tot[k] += v
    if tot["horror"] >= max(3, 0.10 * n):
        m = "horror"
    else:
        cand = {k: v for k, v in tot.items() if k in ("tense", "sad", "happy") and v >= max(2, 0.06 * n)}
        m = max(cand, key=cand.get) if cand else "neutral"
    ctx["_mood"] = m
    return m


_VIG = {}


def _grade(fr, P):
    np = _np()
    fr = fr.convert("RGB")
    if abs(P["sat"] - 1) > 0.02:
        fr = ImageEnhance.Color(fr).enhance(max(0.0, P["sat"]))
    if abs(P["con"] - 1) > 0.02:
        fr = ImageEnhance.Contrast(fr).enhance(P["con"])
    if "m" not in _VIG:
        yy, xx = np.mgrid[0:H, 0:W]
        _VIG["m"] = (((xx - W / 2) / (W / 2)) ** 2 + ((yy - H / 2) / (H / 2)) ** 2).astype(np.float32) / 2.0
    mul = (1.0 - P["vig"] * _VIG["m"])[..., None] * (np.array(P["tint"], np.float32) * P["gain"])[None, None, :]
    return Image.fromarray((np.asarray(fr, dtype=np.float32) * mul).clip(0, 255).astype("uint8"))


def _glerp(a, b, k):
    return {"sat": a["sat"] + (b["sat"] - a["sat"]) * k, "con": a["con"] + (b["con"] - a["con"]) * k, "gain": a["gain"] + (b["gain"] - a["gain"]) * k,
            "vig": a["vig"] + (b["vig"] - a["vig"]) * k, "tint": tuple(a["tint"][i] + (b["tint"][i] - a["tint"][i]) * k for i in range(3))}


@edit_system("colour_mood", 40, "colour",
             "ALWAYS, decided from the story: the whole narration is scanned for mood words (horror / tense-crime / sad / happy) and gives the story's base grade; each sentence can change it (flashback words -> faded sepia, a strong word of another mood -> that grade); a death / shock word turns the picture black-and-white for ~1 s and then colour returns (at most once per ES_COLOUR_MOOD_SHOCK_GAP s, default 30)",
             "A colour grade over the whole video: horror = desaturated, dark red-tinted, heavy vignette; tense = cold blue-green; sad = pale blue; happy = warm and bright; flashback = faded sepia; neutral = almost untouched. Changes glide over 0.8 s.",
             "reference video c43090fe (dark desaturated horror grade, black-and-white flashes); made automatic for any story mood")
class _ColourMood:
    sample = [(0.0, 3.0, "रात को हवेली में एक भूत की चीख सुनाई दी"), (3.0, 6.0, "बचपन की याद आई"), (6.0, 9.0, "उसकी लाश मिली"), (9.0, 12.0, "सब कुछ शांत था")]

    @staticmethod
    def plan(ctx):
        base = story_mood(ctx)
        log(f"colour mood of this story: {base}")
        gap = _envf("colour_mood", "SHOCK_GAP", 30)
        segs, last_shock = [], -1e9
        for s in ctx["sents"]:
            sc = _mood_scores(s[2])
            name = base
            if sc["flashback"] >= 1:
                name = "flashback"
            else:
                best = max(("horror", "tense", "sad", "happy"), key=lambda k: sc[k])
                if sc[best] >= 2 or (sc[best] >= 1 and base == "neutral"):
                    name = best
            shock = sc["shock"] >= 1 and s[0] - last_shock >= gap and s[0] > 3.0
            if shock:
                last_shock = s[0]
            segs.append([s[0], s[1], name, shock])
        evs = []
        for i, (a, b, name, shock) in enumerate(segs):
            a = 0.0 if i == 0 else a
            if not shock and evs and evs[-1]["name"] == name and not evs[-1]["shock"]:
                evs[-1]["t1"] = max(evs[-1]["t1"], b)
                continue
            p = _GRADES[name]
            evs.append({"t0": a, "t1": b, "name": name, "p": p, "pre": _GRADES["bw"] if shock else (evs[-1]["p"] if evs else p),
                        "hold": 1.0 if shock else 0.0, "ramp": 0.9 if shock else 0.8, "shock": shock})
        for i in range(len(evs) - 1):
            evs[i]["t1"] = evs[i + 1]["t0"]
        if evs:
            evs[-1]["t1"] = ctx["dur"] + 1.0
        return evs

    @staticmethod
    def draw(fr, t, ev):
        u = t - ev["t0"]
        k = _smooth01((u - ev["hold"]) / ev["ramp"])
        return _grade(fr, _glerp(ev["pre"], ev["p"], k))


# ---------------------------------------------------------------- 11 horror_fx
_FOG = {}


@edit_system("horror_fx", 41, "colour",
             "only when the story mood is horror / tense (from colour_mood's scan): in every sentence with fear words (डर, चीख, भूत, आत्मा, साया, खून, लाश, कब्र, श्राप, ghost, scream, blood ...) for up to 5 s; in other moods only sentences with 2 or more fear words",
             "Pulsing red tint, drifting fog, small camera shake and short glitch strips with colour split while the scary sentence is spoken; builds up and dies down smoothly.",
             "reference video c43090fe (horror story: red flashes, glitch hits)")
class _HorrorFx:
    sample = [(0.0, 3.0, "रात को हवेली में भूत की चीख सुनाई दी"), (3.0, 6.0, "डर के मारे उसका खून जम गया, साया दिखा"), (6.0, 9.0, "आत्मा का श्राप और चीख")]
    FEAR = _rx(r"डर|खौफ|चीख|भूत|आत्मा|साया|साये|परछाई|खून|लाश|कब्र|क़ब्र|श्राप|शैतान|haunted|ghost|scream|blood|dark")

    @staticmethod
    def plan(ctx):
        base = story_mood(ctx)
        need = 1 if base in ("horror", "tense") else 2
        evs = []
        for s in ctx["sents"]:
            n = len(_HorrorFx.FEAR.findall(_ud.normalize("NFD", str(s[2]))))
            if n >= need:
                ts, te = s[0], min(s[1] + 0.3, s[0] + 5.0, ctx["dur"] - 0.05)
                if te - ts >= 1.0 and (not evs or ts >= evs[-1]["t1"]):
                    evs.append({"t0": ts, "t1": te, "amp": min(1.0, 0.55 + 0.15 * n)})
        return evs

    @staticmethod
    def draw(fr, t, ev):
        np = _np()
        u = t - ev["t0"]
        k = min(1.0, u / 0.5) * min(1.0, (ev["t1"] - t) / 0.6) * ev["amp"]
        if k <= 0.02:
            return fr
        if "f" not in _FOG:
            sm = Image.new("L", (14, 8))
            rr0 = random.Random(3)
            sm.putdata([rr0.randint(0, 255) for _ in range(112)])
            _FOG["f"] = np.asarray(sm.resize((W, H), Image.BICUBIC).filter(ImageFilter.GaussianBlur(25)), dtype=np.float32) / 255.0
        arr = np.asarray(fr.convert("RGB"), dtype=np.float32).copy()
        rr = random.Random(int(t * 30) * 7919 + int(ev["t0"] * 10))
        pulse = 0.5 + 0.5 * math.sin(t * 5.5)
        arr[..., 0] += 38 * k * pulse
        arr[..., 1:] *= 1.0 - 0.20 * k * pulse
        fog = np.roll(_FOG["f"], int(t * 22), axis=1)
        arr += (fog[..., None] * (34 * k)) * np.array([1.0, 0.9, 0.9], np.float32)
        if rr.random() < 0.28 * k:
            arr = np.roll(arr, (rr.randint(-int(5 * k) - 1, int(5 * k) + 1), rr.randint(-int(7 * k) - 1, int(7 * k) + 1)), axis=(0, 1))
        if rr.random() < 0.20 * k:
            for _ in range(rr.randint(1, 3)):
                y0 = rr.randrange(0, H - 40)
                hh = rr.randint(8, 40)
                dx = rr.randint(25, 80) * rr.choice((-1, 1))
                st = np.roll(arr[y0:y0 + hh], dx, axis=1)
                st[..., 0] = np.roll(st[..., 0], 10, axis=1)
                arr[y0:y0 + hh] = st
        return Image.fromarray(arr.clip(0, 255).astype("uint8"))


# ======================================================================================================================================================
# ROUND 3: the remaining overlays seen in the reference + the DIRECTOR that decides which overlay may appear and when.
# ======================================================================================================================================================
_DIGITS = str.maketrans("०१२३४५६७८९", "0123456789")
_NUMW = {"एक": 1, "दो": 2, "तीन": 3, "चार": 4, "पांच": 5, "पाँच": 5, "छह": 6, "छः": 6, "सात": 7, "आठ": 8, "नौ": 9, "दस": 10, "बारह": 12, "पंद्रह": 15, "बीस": 20, "तीस": 30}


def _why(ev, text, key):
    ev["why"] = f"{key}: «{_clip(text, 46)}»"


# ---------------------------------------------------------------- 15 location_title
@edit_system("location_title", 45, "callout",
             "once, at the very start (first 3 sentences) when the narration names the PLACE of the story (<name> गाँव / शहर / जिला / village / city); ~4.5 s from the first sentence",
             "A big white place name with a soft shadow and a small line below it (the date if the narration has one, else 'A TRUE STORY') rises at the bottom-left and fades.",
             "reference video c43090fe, 0-4 s ('SHARIFPURA / Mainpuri, Uttar Pradesh')")
class _LocationTitle:
    sample = [(0.5, 4.0, "शरीफपुरा गाँव में १९ जुलाई 1985 की बात है")]

    @staticmethod
    def plan(ctx):
        for s in ctx["sents"][:3]:
            m = _has(_MapRoute.PL, s[2])
            if not m:
                continue
            ts, te = max(0.4, s[0]), min(max(0.4, s[0]) + 4.5, ctx["dur"] - 0.1)
            if te - ts < 2.5 or not _free(ctx, ts, te, "bottom"):
                continue
            _take(ctx, ts, te, "bottom")
            fd = find_date(" ".join(str(x[2]) for x in ctx["sents"][:3]))
            ev = {"t0": ts, "t1": te, "place": _ud.normalize("NFC", m.group(1)), "sub": fd[1] if fd else "A TRUE STORY"}
            _why(ev, s[2], "place at the start")
            return [ev]
        return []

    @staticmethod
    def draw(fr, t, ev):
        u, D = t - ev["t0"], ev["t1"] - ev["t0"]
        if "_c" not in ev:
            f1, f2 = _esf(0.085 * H), _esf(0.030 * H)
            tmp = ImageDraw.Draw(Image.new("L", (4, 4)))
            name = ev["place"].upper()
            lay = Image.new("RGBA", (int(max(tmp.textlength(name, font=f1), tmp.textlength(ev["sub"], font=f2)) + 40), int(0.16 * H)), (0, 0, 0, 0))
            d = ImageDraw.Draw(lay)
            d.text((22, 10), name, font=f1, fill=(0, 0, 0, 170), stroke_width=3, stroke_fill=(0, 0, 0, 170))
            d.text((18, 6), name, font=f1, fill=(255, 255, 255, 255))
            d.text((20, int(0.105 * H)), ev["sub"], font=f2, fill=(235, 235, 235, 255))
            ev["_c"] = lay.filter(ImageFilter.GaussianBlur(0.4))
        lay = ev["_c"]
        a = _smooth01(u / 0.6) * (1 - _smooth01((u - (D - 0.6)) / 0.6))
        return _put(fr, lay, 0.03 * W, H - lay.height - 0.075 * H + (1 - _smooth01(u / 0.6)) * 30, a)


# ---------------------------------------------------------------- 16 compare_split
@edit_system("compare_split", 55, "callout",
             "when ONE sentence compares before and now (an 'old' word पहले / पुराना / बीते AND a 'new' word अब / नया / आज / बदल); ~4 s; at least ES_COMPARE_SPLIT_GAP s (60) apart; at most ES_COMPARE_SPLIT_MAX (2)",
             "The picture is split in two halves: the left stays as it is with the word NOW, the right turns faded black-and-white sepia with the word BEFORE; a white line divides them.",
             "reference video c43090fe, 340-346 s ('NEW STYLE' / 'OLD STYLE' split)")
class _CompareSplit:
    sample = [(7.0, 11.0, "पहले वह साड़ी पहनती थी लेकिन अब नए कपड़े पहनने लगी")]
    OLD = _rx(r"पहले|पुराना|पुरानी|पुराने|बीते|\bold\b|before")
    NEW = _rx(r"\bअब\b|नया|नई|नए|आज|बदल|\bnow\b|\bnew\b")

    @staticmethod
    def plan(ctx):
        def m(tx):
            return {} if (_has(_CompareSplit.OLD, tx) and _has(_CompareSplit.NEW, tx)) else None
        evs = _plan_hits("compare_split", ctx, "bottom", m, 4.0, 60, 2, first=6.0)
        for e in evs:
            _why(e, e["text"], "old + new in one sentence")
        return evs

    @staticmethod
    def draw(fr, t, ev):
        u, D = t - ev["t0"], ev["t1"] - ev["t0"]
        a = _smooth01(u / 0.5) * (1 - _smooth01((u - (D - 0.5)) / 0.5))
        if a <= 0.01:
            return fr
        fr = fr.convert("RGB")
        sx = int(W * (1.0 - 0.5 * a))  # the split line slides in from the right edge to the middle
        old = ImageOps.colorize(ImageOps.grayscale(fr), (22, 16, 10), (232, 214, 176))
        old = ImageEnhance.Contrast(old).enhance(0.9)
        out = fr.copy()
        out.paste(old.crop((sx, 0, W, H)), (sx, 0))
        d = ImageDraw.Draw(out)
        d.line((sx, 0, sx, H), fill=(255, 255, 255), width=4)
        if "_l" not in ev:
            ev["_l"] = _esf(0.052 * H)
        f = ev["_l"]
        al = _smooth01((u - 0.5) / 0.4)
        if al > 0.05:
            lay = Image.new("RGBA", (W, H), (0, 0, 0, 0))
            ld = ImageDraw.Draw(lay)
            ld.text((0.06 * W, 0.80 * H), "NOW", font=f, fill=(255, 255, 255, 255), stroke_width=3, stroke_fill=(0, 0, 0, 255))
            ld.text((W - 0.06 * W - ld.textlength("BEFORE", font=f), 0.80 * H), "BEFORE", font=f, fill=(255, 255, 255, 255), stroke_width=3, stroke_fill=(0, 0, 0, 255))
            out = _put(out, lay, 0, 0, al * (1 - _smooth01((u - (D - 0.5)) / 0.5)))
        return out


# ---------------------------------------------------------------- 17 zoom_circle
@edit_system("zoom_circle", 60, "callout",
             "when a spoken sentence points at a DETAIL (हाथ, उंगली, आँख, पैर, चेहरा, निशान, अंगूठी, चप्पल / जूते, ताला, घड़ी, hand, eyes, foot, face, mark, ring); ~3.6 s; at least ES_ZOOM_CIRCLE_GAP s (20) apart; at most ES_ZOOM_CIRCLE_MAX (5); a red X is drawn over it when the sentence says नहीं / never",
             "A round magnifier with a white ring pops in on the side where the character is not standing, showing a 2x close-up of the middle of the picture; if the sentence denies something a red cross is drawn over it.",
             "reference video c43090fe, 340-350 s (round close-up insets with a red cross)")
class _ZoomCircle:
    sample = [(6.0, 10.0, "उसके हाथ में कोई अंगूठी नहीं थी")]
    RX = _rx(r"हाथ|उंगली|उँगली|आँख|आंख|पैर|पाँव|चेहरा|निशान|अंगूठी|चप्पल|जूते|ताला|घड़ी|\bhands?\b|\beyes?\b|\bfoot\b|\bface\b|\bmark\b|\bring\b")
    NEG = _rx(r"नहीं|कभी न|न था|न थी|\bnot\b|\bnever\b")

    @staticmethod
    def plan(ctx):
        def m(tx):
            return {"neg": bool(_has(_ZoomCircle.NEG, tx))} if _has(_ZoomCircle.RX, tx) else None
        evs = _plan_hits("zoom_circle", ctx, "right", m, 3.6, 20, 5, first=5.0)
        for e in evs:
            _why(e, e["text"], "detail word")
        return evs

    @staticmethod
    def draw(fr, t, ev):
        u, D = t - ev["t0"], ev["t1"] - ev["t0"]
        sc = _back(u / 0.4) * (1 - _smooth01((u - (D - 0.35)) / 0.35))
        if sc <= 0.03:
            return fr
        fr = fr.convert("RGB")
        dm = int(0.34 * H)
        cw = int(dm / 2.2)
        cx, cy = int(W * 0.5), int(H * 0.46)
        crop = fr.crop((cx - cw // 2, cy - cw // 2, cx + cw // 2, cy + cw // 2)).resize((dm, dm), Image.LANCZOS)
        lay = Image.new("RGBA", (dm + 20, dm + 20), (0, 0, 0, 0))
        mk = Image.new("L", (dm, dm), 0)
        ImageDraw.Draw(mk).ellipse((0, 0, dm - 1, dm - 1), fill=255)
        d = ImageDraw.Draw(lay)
        d.ellipse((0, 0, dm + 19, dm + 19), fill=(255, 255, 255, 255))
        lay.paste(crop, (10, 10), mk)
        if ev.get("neg"):
            pr = _smooth01((u - 0.7) / 0.4)
            pr2 = _smooth01((u - 1.0) / 0.4)
            d = ImageDraw.Draw(lay)
            a_, b_ = dm * 0.12 + 10, dm * 0.88 + 10
            d.line((a_, a_, a_ + (b_ - a_) * pr, a_ + (b_ - a_) * pr), fill=(215, 25, 32, 255), width=max(6, dm // 22))
            d.line((b_, a_, b_ - (b_ - a_) * pr2, a_ + (b_ - a_) * pr2), fill=(215, 25, 32, 255), width=max(6, dm // 22))
        lay = _shadow(lay, off=(4, 6), blur=8, alpha=150)
        right = (ev.get("slot") or 0) <= 0  # characters on the right -> circle on the left
        lay2 = lay.resize((max(4, int(lay.width * sc)), max(4, int(lay.height * sc))), Image.BILINEAR)
        ax = 0.74 * W if right else 0.24 * W
        return _put(fr, lay2, ax - lay2.width / 2, 0.30 * H - lay2.height / 2)


# ---------------------------------------------------------------- 18 time_span
@edit_system("time_span", 60, "callout",
             "when a spoken sentence says a LENGTH OF TIME (3 महीने, तीन दिन, 10 साल, 2 हफ्ते, 5 घंटे, 3 months ...); ~3.6 s; at least ES_TIME_SPAN_GAP s (25) apart; at most ES_TIME_SPAN_MAX (6)",
             "The number and unit in big red heavy letters ('3 MONTHS') with a black shadow pop in at the lower right; a small white caption (the sentence) stays under it.",
             "reference video c43090fe, 560-570 s ('3 MONTH' in red over the picture with a small caption)")
class _TimeSpan:
    sample = [(5.0, 9.0, "ठीक तीन महीने बाद वह दोबारा बीमार पड़ गई")]
    RX = _rx(r"(?<![0-9०-९])([0-9०-९]{1,2}|एक|दो|तीन|चार|पांच|पाँच|छह|छः|सात|आठ|नौ|दस|बारह|पंद्रह|बीस|तीस)\s*(महीने|महीना|दिन|साल|वर्ष|हफ्ते|हफ़्ते|घंटे|मिनट|years?|months?|days?|weeks?|hours?)")
    UN = [("महीन", "MONTH"), ("month", "MONTH"), ("दिन", "DAY"), ("day", "DAY"), ("साल", "YEAR"), ("वर्ष", "YEAR"), ("year", "YEAR"), ("हफ", "WEEK"), ("week", "WEEK"), ("घंटे", "HOUR"), ("hour", "HOUR"), ("मिनट", "MINUTE")]

    @staticmethod
    def plan(ctx):
        def m(tx):
            mm = _has(_TimeSpan.RX, tx)
            if not mm:
                return None
            raw = _ud.normalize("NFC", mm.group(1)).translate(_DIGITS)
            n = int(raw) if raw.isdigit() else _NUMW.get(raw)
            if not n or n > 99 or (n == 1 and "दिन" in _ud.normalize("NFC", mm.group(2))):  # 'एक दिन' = 'one day', a story opener, not a length of time
                return None
            un = next((v for k, v in _TimeSpan.UN if k in mm.group(2).lower() or k in _ud.normalize("NFC", mm.group(2))), None)
            if not un:
                return None
            return {"big": f"{n} {un}{'S' if n > 1 else ''}"}
        evs = _plan_hits("time_span", ctx, "mid", m, 3.6, 25, 6, first=4.0)
        for e in evs:
            _why(e, e["text"], "length of time")
        return evs

    @staticmethod
    def draw(fr, t, ev):
        u, D = t - ev["t0"], ev["t1"] - ev["t0"]
        if "_c" not in ev:
            f, f2 = _esf(0.135 * H), _esf(0.027 * H)
            tmp = ImageDraw.Draw(Image.new("L", (4, 4)))
            tw = int(tmp.textlength(ev["big"], font=f))
            cap = _wrap(_clip(ev["text"], 90), f2, max(tw, 0.28 * W))[:2]
            lay = Image.new("RGBA", (int(max(tw, 0.28 * W)) + 50, int(0.135 * H * 1.45 + 0.04 * H * len(cap) + 20)), (0, 0, 0, 0))
            d = ImageDraw.Draw(lay)
            d.text((16, 14), ev["big"], font=f, fill=(0, 0, 0, 190), stroke_width=4, stroke_fill=(0, 0, 0, 190))
            d.text((10, 8), ev["big"], font=f, fill=(214, 24, 34, 255), stroke_width=2, stroke_fill=(255, 235, 235, 255))
            y = int(0.135 * H * 1.30)
            for ln in cap:
                d.text((12, y), ln, font=f2, fill=(255, 255, 255, 255), stroke_width=1, stroke_fill=(0, 0, 0, 200))
                y += int(0.036 * H)
            ev["_c"] = lay
        lay = ev["_c"]
        sc = _back(u / 0.3) * (1 - _smooth01((u - (D - 0.35)) / 0.35))
        if sc <= 0.03:
            return fr
        lay2 = lay.resize((max(4, int(lay.width * sc)), max(4, int(lay.height * sc))), Image.BILINEAR)
        return _put(fr, lay2, W * 0.97 - lay2.width, H * 0.55)


# ---------------------------------------------------------------- 19 source_page
@edit_system("source_page", 30, "camera",
             "RARELY, when a spoken sentence names a SOURCE (same words as source_card); ~5.4 s; at least ES_SOURCE_PAGE_GAP s (90) apart; at most ES_SOURCE_PAGE_MAX (2); it takes the whole screen so source_card is skipped for that sentence",
             "The picture is replaced by an old cream parchment page with a darkened edge: small 'Source' label, bold serif title, the narration as body text in a column, and the current picture as a sepia photo with a torn edge at the right.",
             "reference video c43090fe, 470-480 s (cream page with 'Source: podscripts' title, text and a sepia picture)")
class _SourcePage:
    sample = [(10.0, 15.0, "इस रिपोर्ट के अनुसार गाँव में तीन लोग रात को गायब हुए थे")]

    @staticmethod
    def plan(ctx):
        def m(text):
            for kind, rx in _SRC_KINDS:
                if _has(rx, text):
                    return {"kind": kind}
        evs = _plan_hits("source_page", ctx, "full", m, 5.4, 90, 2, first=10.0)
        for e in evs:
            _why(e, e["text"], "source named, full page")
        return evs

    @staticmethod
    def draw(fr, t, ev):
        np = _np()
        u, D = t - ev["t0"], ev["t1"] - ev["t0"]
        a_in, a_out = _smooth01(u / 0.5), _smooth01((u - (D - 0.5)) / 0.5)
        fr = fr.convert("RGB")
        if "_c" not in ev:
            pg = _paper(W, H, seed=int(ev["t0"]) % 30, tone=(233, 220, 192), torn=False).convert("RGB")
            yy, xx = np.mgrid[0:H, 0:W]
            v = 1.0 - 0.38 * (((xx - W / 2) / (W / 2)) ** 2 + ((yy - H / 2) / (H / 2)) ** 2) / 2
            pg = Image.fromarray((np.asarray(pg, dtype=np.float32) * v[..., None]).clip(0, 255).astype("uint8")).convert("RGBA")
            d = ImageDraw.Draw(pg)
            d.text((0.06 * W, 0.07 * H), "Source: " + _SRC_TITLE.get(ev["kind"], "Report"), font=_esf(0.030 * H), fill=(110, 96, 78, 255))
            ws = ev["text"].split()
            d.text((0.06 * W, 0.12 * H), " ".join(ws[:5]), font=_esf(0.062 * H), fill=(30, 24, 16, 255))
            ys = 0.25 * H
            for ln in _wrap(ev["text"] + " " + (ev.get("after") or ""), _esf(0.036 * H), 0.50 * W)[:12]:
                d.text((0.06 * W, ys), ln, font=_esf(0.036 * H), fill=(58, 48, 36, 255))
                ys += 0.052 * H
            ev["_c"] = pg
        lay = ev["_c"].copy()
        ph = ImageOps.colorize(ImageOps.grayscale(fr).resize((int(0.34 * W), int(0.34 * W * 0.6)), Image.BILINEAR), (30, 20, 10), (240, 225, 190)).convert("RGBA")
        card = _torn(ph.width + 24, ph.height + 24, (248, 242, 228), seed=4, amp=6)
        card.paste(ph, (12, 12))
        lay.alpha_composite(_shadow(card.rotate(2.5, resample=Image.BICUBIC, expand=True), off=(6, 8), blur=8, alpha=120), (int(0.60 * W), int(0.16 * H)))
        al = a_in * (1 - a_out)
        return Image.blend(fr, lay.convert("RGB"), al)


# ---------------------------------------------------------------- 20 text_page
@edit_system("text_page", 30, "camera",
             "RARELY, when a spoken sentence has a LONG QUOTE or written text of more than 14 words (inside quotes, or with लिखा था / है); ~5.6 s; at least ES_TEXT_PAGE_GAP s (60) apart; at most ES_TEXT_PAGE_MAX (2); it takes the whole screen so caption_strip is skipped for that sentence",
             "The picture is replaced by a dark page: an orange 'SOURCE' label, the quoted text in big white letters on the left with a yellow highlighter sweeping a phrase, and the current picture in a rounded panel on the right.",
             "reference video c43090fe, 126-134 s and 458-466 s (dark page with orange 'SOURCE' label and big white text)")
class _TextPage:
    sample = [(10.0, 16.0, "डायरी में लिखा था “मैं हर रात उस खिड़की के पास किसी की परछाई देखती हूँ जो मुझे बुलाती है और मैं डर जाती हूँ”")]
    Q = re.compile(r"[“\"]([^”\"]{30,200})[”\"]")
    L = _rx(r"लिखा (?:है|था|गया)|written")

    @staticmethod
    def plan(ctx):
        def m(tx):
            q = _TextPage.Q.search(str(tx))
            body = q.group(1) if q else (str(tx) if _has(_TextPage.L, tx) else None)
            if body and len(body.split()) > 14:
                return {"body": _clip(body, 190)}
        evs = _plan_hits("text_page", ctx, "full", m, 5.6, 60, 2, first=10.0)
        for e in evs:
            _why(e, e["text"], "long quote")
        return evs

    @staticmethod
    def draw(fr, t, ev):
        u, D = t - ev["t0"], ev["t1"] - ev["t0"]
        a = _smooth01(u / 0.5) * (1 - _smooth01((u - (D - 0.5)) / 0.5))
        fr = fr.convert("RGB")
        if "_c" not in ev:
            bg = Image.new("RGBA", (W, H), (14, 14, 18, 255))
            d = ImageDraw.Draw(bg)
            d.rectangle((0.05 * W, 0.12 * H, 0.05 * W + d.textlength("SOURCE", font=_esf(0.030 * H)) + 24, 0.12 * H + 0.046 * H), fill=(240, 150, 20, 255))
            d.text((0.05 * W + 12, 0.12 * H + 0.023 * H), "SOURCE", font=_esf(0.030 * H), fill=(20, 14, 6, 255), anchor="lm")
            f = _esf(0.050 * H)
            lines = _wrap(ev["body"], f, 0.52 * W)[:6]
            ys, rects = 0.22 * H, []
            for ln in lines:
                d.text((0.05 * W, ys), ln, font=f, fill=(255, 255, 255, 255))
                rects.append((0.05 * W, ys + 0.004 * H, 0.05 * W + d.textlength(ln, font=f), ys + 0.066 * H))
                ys += 0.088 * H
            ev["_c"] = (bg, rects)
        bg, rects = ev["_c"]
        lay = bg.copy()
        hl = Image.new("RGBA", lay.size, (0, 0, 0, 0))
        hd = ImageDraw.Draw(hl)
        sel = rects[1:3]
        hp = _smooth01((u - 1.0) / 2.0) * sum(r[2] - r[0] for r in sel)
        for r in sel:
            tk = max(0.0, min(r[2] - r[0], hp))
            hp -= r[2] - r[0]
            if tk > 0:
                hd.rectangle((r[0] - 4, r[1], r[0] + tk, r[3]), fill=(250, 214, 20, 120))
        lay.alpha_composite(hl)
        pw, ph = int(0.34 * W), int(0.34 * W * 0.9)
        pic = fr.resize((pw, ph), Image.BILINEAR).convert("RGBA")
        mk = Image.new("L", (pw, ph), 0)
        ImageDraw.Draw(mk).rounded_rectangle((0, 0, pw - 1, ph - 1), 22, fill=255)
        lay.paste(pic, (int(0.62 * W), int(0.22 * H)), mk)
        return Image.blend(fr, lay.convert("RGB"), a)


# ---------------------------------------------------------------- 22 dust
_DUST = {}


@edit_system("dust", 42, "colour",
             "the whole video (ES_DUST=0 removes it); about ES_DUST_COUNT (60) specks",
             "Tiny warm-white specks float slowly upwards over the whole picture and twinkle, like dust in the light.",
             "reference video c43090fe (floating dust specks in the warm scenes)")
class _Dust:
    sample = [(0.0, 3.0, "कहानी")]

    @staticmethod
    def plan(ctx):
        return [{"t0": 0.0, "t1": ctx["dur"] + 1.0}]

    @staticmethod
    def draw(fr, t, ev):
        if "p" not in _DUST:
            rr = random.Random(77)
            n = int(_envf("dust", "COUNT", 60))
            _DUST["p"] = [(rr.random(), rr.random(), rr.uniform(0.012, 0.035), rr.uniform(-0.01, 0.012), rr.uniform(1.2, 3.4), rr.random() * 6.28, rr.uniform(0.6, 1.8)) for _ in range(n)]
        lay = Image.new("RGBA", (W, H), (0, 0, 0, 0))
        d = ImageDraw.Draw(lay)
        for (x0, y0, vy, vx, sz, ph, tw) in _DUST["p"]:
            x = ((x0 + vx * t) % 1.0) * W
            y = ((y0 - vy * t) % 1.0) * H
            a = int(40 + 110 * (0.5 + 0.5 * math.sin(t * tw + ph)))
            d.ellipse((x - sz, y - sz, x + sz, y + sz), fill=(255, 238, 205, a))
        return Image.alpha_composite(fr.convert("RGBA"), lay).convert("RGB")


# ---------------------------------------------------------------- source_card looks 3 (blue box)
def _blue_box(fr, u, D, ev):
    if "_b" not in ev:
        bw = int(0.44 * W)
        f1, f2 = _esf(0.030 * H), _esf(0.0255 * H)
        lines = _wrap(ev["text"], f2, bw * 0.90)[:4]
        lh = int(0.036 * H)
        hh = int(0.058 * H)
        bh = hh + lh * len(lines) + 24
        base = Image.new("RGBA", (bw, bh), (8, 8, 18, 238))
        d = ImageDraw.Draw(base)
        d.rectangle((0, 0, bw, hh), fill=(30, 48, 225, 255))
        d.text((16, hh / 2), "Source: " + _SRC_TITLE.get(ev["kind"], "Report"), font=f1, fill=(255, 255, 255, 255), anchor="lm")
        tw_ = Image.new("RGBA", (bw, bh), (0, 0, 0, 0))
        tk_ = Image.new("RGBA", (bw, bh), (0, 0, 0, 0))
        wd_, kd_ = ImageDraw.Draw(tw_), ImageDraw.Draw(tk_)
        ys, rects = hh + 14, []
        for ln in lines:
            wd_.text((16, ys), ln, font=f2, fill=(255, 255, 255, 255))
            kd_.text((16, ys), ln, font=f2, fill=(10, 10, 10, 255))
            rects.append((16, ys, 16 + wd_.textlength(ln, font=f2), ys + lh * 0.95))
            ys += lh
        ev["_b"] = (base, tw_, tk_, rects)
    base, tw_, tk_, rects = ev["_b"]
    lay = base.copy()
    ym = Image.new("L", lay.size, 0)
    yd = ImageDraw.Draw(ym)
    sel = rects[1:3] or rects[:1]
    hp = _smooth01((u - 0.9) / 1.8) * sum(r[2] - r[0] for r in sel)
    for r in sel:
        tk = max(0.0, min(r[2] - r[0], hp))
        hp -= r[2] - r[0]
        if tk > 0:
            yd.rectangle((r[0] - 3, r[1], r[0] + tk, r[3]), fill=255)
    lay.paste(Image.new("RGBA", lay.size, (252, 224, 30, 255)), (0, 0), ym)
    lay.alpha_composite(tw_)
    lay.paste(tk_, (0, 0), ImageChops.multiply(ym, tk_.split()[3]))
    lay2 = _shadow(lay, off=(5, 7), blur=8, alpha=140)
    e_in, e_out = _smooth01(u / 0.5), _smooth01((u - (D - 0.45)) / 0.45)
    x = W + 10 - (lay2.width + 0.02 * W + 10) * e_in + e_out * (lay2.width + 60)
    return _put(fr, lay2, x, H - lay2.height - 0.04 * H)


# ---------------------------------------------------------------- THE DIRECTOR
# ================================================================ round 4 (from the second set of reference screenshots)
_MASKS = {}


def _subject_mask(cx, rx=0.26, ry=0.62, cy=0.52):
    k = (round(cx, 2), rx, ry, cy)
    if k not in _MASKS:
        np = _np()
        yy, xx = np.mgrid[0:H, 0:W].astype(np.float32)
        e = np.clip(1.0 - (((xx - cx * W) / (rx * W)) ** 2 + ((yy - cy * H) / (ry * H)) ** 2), 0, 1)
        _MASKS[k] = np.clip(e * 2.2, 0, 1) ** 0.8
    return _MASKS[k]


def _gray3(arr, contrast=1.0):
    np = _np()
    g = (arr[..., 0] * 0.30 + arr[..., 1] * 0.59 + arr[..., 2] * 0.11)
    g = (g - 118.0) * contrast + 118.0
    return np.stack([g, g, g], axis=-1)


def _slot_cx(ev):
    s = ev.get("slot") or 0
    return 0.5 + (0.12 if s > 0 else (-0.12 if s < 0 else 0.0))


@edit_system("selective_colour", 57, "callout",
             "when a spoken sentence shows a person's feeling (रोई, घबरा, सहम, हैरान, चौंक, काँप, अकेली, बेचैन ...); ~3.8 s; at least ES_SELECTIVE_COLOUR_GAP s (20) apart; at most ES_SELECTIVE_COLOUR_MAX (4)",
             "The whole picture turns black-and-white except the person in the middle, who stays in full colour (soft oval around the person); the grey part is a little darker; fades in and out.",
             "reference screenshots set 2 (woman in blue saree in colour, room and door grey)")
class _SelectiveColour:
    sample = [(4.0, 8.0, "वह घबरा गई और सहम कर चुप हो गई")]
    RX = _rx(r"रो\s*पड़|रोई|रोने|रोती|घबरा|सहम|हैरान|चौंक|काँप|कांप|अकेल|बेचैन|तड़प|सन्न|परेशान|बेबस")

    @staticmethod
    def plan(ctx):
        return _plan_hits("selective_colour", ctx, "mid", lambda tx: {} if _has(_SelectiveColour.RX, tx) else None, 3.8, 20, 4, first=3.0)

    @staticmethod
    def draw(fr, t, ev):
        u, D = t - ev["t0"], ev["t1"] - ev["t0"]
        a = _inout(u, D, 0.6, 0.6)
        if a <= 0.004:
            return fr
        np = _np()
        arr = np.asarray(fr.convert("RGB"), np.float32)
        gr = _gray3(arr, 1.12) * 0.88
        m = _subject_mask(_slot_cx(ev))[..., None]
        k = 1.0 - (1.0 - m) * a
        return Image.fromarray(np.clip(arr * k + gr * (1 - k), 0, 255).astype(np.uint8))


@edit_system("red_poster", 58, "callout",
             "when a spoken sentence is violent / horror (चीख, खून, लाश, मौत, हत्या, भूत, आत्मा, साया, डरावना, चिल्ला ...); ~3.4 s; at least ES_RED_POSTER_GAP s (28) apart; at most ES_RED_POSTER_MAX (3)",
             "Poster look: the picture becomes high-contrast black-and-white (posterised) and a deep red glow lights the background behind the person, dark red towards the edges; fades in and out.",
             "reference screenshots set 2 ('Do you remember what you said?', red glow behind a grey portrait)")
class _RedPoster:
    sample = [(4.0, 8.0, "तभी उसने एक डरावनी चीख मारी और लाश की तरफ देखा")]
    RX = _rx(r"चीख|खून|ख़ून|लाश|मौत|हत्या|भूत|आत्मा|साया|डरावन|चिल्ला|कत्ल|क़त्ल|मर\s*जा|मर\s*गय|मरी\b")

    @staticmethod
    def plan(ctx):
        return _plan_hits("red_poster", ctx, "full", lambda tx: {} if _has(_RedPoster.RX, tx) else None, 3.4, 28, 3, first=4.0)

    @staticmethod
    def draw(fr, t, ev):
        u, D = t - ev["t0"], ev["t1"] - ev["t0"]
        a = _inout(u, D, 0.5, 0.5)
        if a <= 0.004:
            return fr
        np = _np()
        arr = np.asarray(fr.convert("RGB"), np.float32)
        gr = np.floor(_gray3(arr, 1.35) / 24.0) * 24.0 + 10.0
        cx = _slot_cx(ev)
        yy, xx = np.mgrid[0:H, 0:W].astype(np.float32)
        dist = np.sqrt(((xx - cx * W) / (0.55 * W)) ** 2 + ((yy - 0.45 * H) / (0.75 * H)) ** 2)
        glow = np.clip(1.15 - dist, 0, 1) ** 1.2
        red = np.stack([40 + 215 * glow, 6 + 22 * glow, 10 + 28 * glow], axis=-1)
        m = _subject_mask(cx, 0.24, 0.66)[..., None]
        bg = gr * 0.30 + red * 0.95
        out = np.minimum(255.0, gr * m + bg * (1 - m))
        return Image.fromarray(np.clip(arr * (1 - a) + out * a, 0, 255).astype(np.uint8))


@edit_system("circle_gallery", 59, "callout",
             "when a spoken sentence says something she / he did NOT do any more or never did (पहले ... नहीं, कभी नहीं, नहीं पहनती, नहीं खाती ...); ~4 s; at least ES_CIRCLE_GALLERY_GAP s (25) apart; at most ES_CIRCLE_GALLERY_MAX (3)",
             "The right part of the picture goes dark and three round photos (ringed in white, warm red tint) pop in one after the other, each struck through by a glowing red X - 'this is no longer so'.",
             "reference screenshots set 2 (three circles with red X beside the woman)")
class _CircleGallery:
    sample = [(4.0, 8.0, "पहले वह साड़ी पहनती थी लेकिन अब कभी नहीं पहनती")]
    RX = _rx(r"कभी\s*नहीं|नहीं\s*(?:पहन|खा|कर|बोल|जात|रहत|हँस|हंस|पी)|न\s*ही|अब\s*नहीं|\bnever\b|no longer")

    @staticmethod
    def plan(ctx):
        return _plan_hits("circle_gallery", ctx, "right", lambda tx: {} if _has(_CircleGallery.RX, tx) else None, 4.0, 25, 3, first=3.0)

    @staticmethod
    def draw(fr, t, ev):
        u, D = t - ev["t0"], ev["t1"] - ev["t0"]
        a = _inout(u, D, 0.4, 0.4)
        if a <= 0.004:
            return fr
        np = _np()
        fr = fr.convert("RGB")
        arr = np.asarray(fr, np.float32)
        xs = np.linspace(0, 1, W, dtype=np.float32)[None, :, None]
        dark = 1.0 - 0.62 * a * np.clip((xs - 0.36) / 0.14, 0, 1)
        out = Image.fromarray(np.clip(arr * dark, 0, 255).astype(np.uint8)).convert("RGBA")
        d0 = int(0.36 * H)
        spots = [(0.60, 0.26, d0, (0.06, 0.18, 0.40, 0.55)), (0.86, 0.30, d0, (0.42, 0.10, 0.40, 0.55)), (0.73, 0.72, int(0.36 * H), (0.18, 0.40, 0.45, 0.58))]
        if "_c" not in ev:
            lay = []
            for (fx, fy, dd, (x0, y0, cw, ch)) in spots:
                crop = fr.crop((int(x0 * W), int(y0 * H), int((x0 + cw) * W), int((y0 + ch) * H))).resize((dd, dd), Image.LANCZOS)
                crop = ImageEnhance.Color(crop).enhance(0.75)
                crop = Image.blend(crop, Image.new("RGB", crop.size, (170, 30, 30)), 0.22)
                mk = Image.new("L", (dd * 2, dd * 2), 0)
                pts = [(dd + (dd - 4) * math.cos(k * math.pi / 8 + 0.1), dd + (dd - 4) * math.sin(k * math.pi / 8 + 0.1)) for k in range(16)]
                ImageDraw.Draw(mk).polygon(pts, fill=255)
                mk = mk.resize((dd, dd), Image.LANCZOS)
                c = crop.convert("RGBA")
                c.putalpha(mk)
                ring = Image.new("RGBA", (dd, dd), (0, 0, 0, 0))
                ImageDraw.Draw(ring).polygon([(p[0] / 2, p[1] / 2) for p in pts], outline=(255, 255, 255, 235), width=3)
                c.alpha_composite(ring)
                xl = Image.new("RGBA", (int(dd * 1.12), int(dd * 1.12)), (0, 0, 0, 0))
                xd = ImageDraw.Draw(xl)
                o = int(dd * 0.04)
                xd.line((o, o, xl.width - o, xl.height - o), fill=(235, 25, 35, 255), width=5)
                xd.line((xl.width - o, o, o, xl.height - o), fill=(235, 25, 35, 255), width=5)
                glow = xl.filter(ImageFilter.GaussianBlur(7))
                xl2 = Image.alpha_composite(glow, xl)
                lay.append((c, xl2))
            ev["_c"] = lay
        for i, ((fx, fy, dd, _r), (c, xl)) in enumerate(zip(spots, ev["_c"])):
            q = _back((u - 0.25 * i) / 0.35)
            if q <= 0.01:
                continue
            sc = max(0.05, q)
            cs = c.resize((max(2, int(c.width * sc)), max(2, int(c.height * sc))), Image.LANCZOS)
            out.alpha_composite(cs, (int(fx * W - cs.width / 2), int(fy * H - cs.height / 2)))
            qx = _smooth01((u - 0.25 * i - 0.45) / 0.3)
            if qx > 0.01:
                xs_ = xl.resize((max(2, int(xl.width * sc)), max(2, int(xl.height * sc))), Image.LANCZOS)
                al = xs_.split()[3].point(lambda v: int(v * qx))
                xs_.putalpha(al)
                out.alpha_composite(xs_, (int(fx * W - xs_.width / 2), int(fy * H - xs_.height / 2)))
        return out.convert("RGB")


def _news_bg(seed=3):
    key = ("newsbg", seed)
    if key in _MASKS:
        return _MASKS[key]
    np = _np()
    r = random.Random(seed)
    im = Image.new("RGB", (W, H), (214, 198, 160))
    d = ImageDraw.Draw(im)
    for c in range(0, 9):
        x0 = int(c * W / 8.5) + 8
        y = 14
        while y < H - 20:
            if r.random() < 0.07:
                hh = r.randint(26, 54)
                d.rectangle((x0, y, x0 + int(W / 8.5) - 22, y + hh * 0.55), fill=(88, 78, 62))
                y += hh
                continue
            for _ in range(r.randint(3, 9)):
                if y >= H - 20:
                    break
                d.rectangle((x0, y, x0 + int(W / 8.5) - 22 - r.randint(0, 40), y + 3), fill=(128, 116, 94))
                y += 8
            y += r.randint(6, 18)
    im = im.filter(ImageFilter.GaussianBlur(0.9))
    a = np.asarray(im, np.float32)
    yy, xx = np.mgrid[0:H, 0:W].astype(np.float32)
    v = 1.0 - 0.42 * np.clip((((xx - W / 2) / (W / 2)) ** 2 + ((yy - H / 2) / (H / 2)) ** 2) - 0.2, 0, 1)
    a = a * v[..., None] + np.random.RandomState(seed).randn(H, W, 1) * 4.0
    _MASKS[key] = Image.fromarray(np.clip(a, 0, 255).astype(np.uint8))
    return _MASKS[key]


@edit_system("newspaper_collage", 56, "camera",
             "when a spoken sentence names a STUDY / research / journal / book / publication (शोध, अध्ययन, रिसर्च, जर्नल, पुस्तक, किताब, प्रकाशित, study, journal, research); ~5.5 s; at least ES_NEWSPAPER_COLLAGE_GAP s (40) apart; at most ES_NEWSPAPER_COLLAGE_MAX (3)",
             "Full-screen collage on an old newspaper background: a torn white page with 'Source: ...' as a serif heading, a red rule, the narration as body text with a yellow highlighter sweeping over two lines, and a tilted photo with a white border (a crop of the current picture) lying beside it; slides in and out.",
             "reference screenshots set 2 ('Claims of Reincarnation ... by Satwant Pasricha, Ph.D.' on newspaper with a photo)")
class _NewsCollage:
    sample = [(10.0, 15.0, "एक शोध के अनुसार यह मामला बहुत पुराना और अजीब था")]
    RX = _rx(r"शोध|अध्ययन|रिसर्च|जर्नल|पुस्तक|किताब|प्रकाशित|\bstudy\b|journal|research|\bbook\b")

    @staticmethod
    def plan(ctx):
        evs = _plan_hits("newspaper_collage", ctx, "full", lambda tx: {} if _has(_NewsCollage.RX, tx) else None, 5.5, 40, 3, first=8.0)
        for e in evs:
            e["why"] = "study / research «" + _clip(e["text"], 36) + "»"
        return evs

    @staticmethod
    def draw(fr, t, ev):
        u, D = t - ev["t0"], ev["t1"] - ev["t0"]
        a = _inout(u, D, 0.5, 0.5)
        if a <= 0.004:
            return fr
        fr = fr.convert("RGB")
        if "_c" not in ev:
            pw, ph = int(0.44 * W), int(0.66 * H)
            pg = _torn(pw, ph, (240, 240, 236), seed=int(ev["t0"]) % 40, amp=8, grad=((232, 232, 228), (250, 250, 247)))
            d = ImageDraw.Draw(pg)
            words = ev["text"].split()
            hi = not ev["text"].isascii()
            ft, fs, fb = (_esf(0.040 * H), _esf(0.030 * H), _esf(0.0285 * H)) if hi else (_serif(0.040 * H), _serif(0.030 * H), _serif(0.0285 * H, False))
            y = 0.06 * H
            for ln in _wrap("Source: " + _SRC_TITLE.get(_kind_of(ev["text"]), "Study") + " - " + " ".join(words[:4]), ft, pw * 0.82)[:3]:
                d.text((pw / 2, y), ln, font=ft, fill=(25, 25, 27, 255), anchor="mt")
                y += 0.055 * H
            d.line((pw * 0.08, y + 0.01 * H, pw * 0.92, y + 0.01 * H), fill=(176, 36, 40, 255), width=3)
            y += 0.04 * H
            d.text((pw / 2, y), " ".join(words[4:9]), font=fs, fill=(30, 30, 32, 255), anchor="mt")
            y += 0.055 * H
            rects = []
            for ln in _wrap(" ".join(words[9:]) + " " + (ev.get("after") or ""), fb, pw * 0.82)[:8]:
                d.text((pw * 0.09, y), ln, font=fb, fill=(40, 40, 42, 255))
                rects.append((pw * 0.09, y, pw * 0.09 + d.textlength(ln, font=fb), y + 0.036 * H))
                y += 0.043 * H
            ph_w, ph_h = int(0.27 * W), int(0.44 * H)
            crop = fr.crop((int(0.30 * W), int(0.05 * H), int(0.70 * W), int(0.85 * H))).resize((ph_w, ph_h), Image.LANCZOS)
            crop = ImageEnhance.Color(crop).enhance(0.9)
            card = Image.new("RGBA", (ph_w + 24, ph_h + 34), (245, 243, 236, 255))
            card.paste(crop, (12, 12))
            ev["_c"] = (pg, rects, card)
        pg, rects, card = ev["_c"]
        lay = pg.copy()
        hl = Image.new("RGBA", lay.size, (0, 0, 0, 0))
        hd = ImageDraw.Draw(hl)
        hp = _smooth01((u - 1.0) / 1.8) * sum(r[2] - r[0] for r in rects[1:3])
        for r in rects[1:3]:
            tk = max(0.0, min(r[2] - r[0], hp))
            hp -= r[2] - r[0]
            if tk > 0:
                hd.rectangle((r[0] - 4, r[1], r[0] + tk, r[3]), fill=(255, 220, 40, 150))
        lay.alpha_composite(hl)
        bg = _news_bg().copy().convert("RGBA")
        sl = (1 - _smooth01(u / 0.7)) * 0.25 * W + _smooth01((u - (D - 0.6)) / 0.6) * 0.4 * W
        bg = _put(bg, _shadow(lay.rotate(1.2, resample=Image.BICUBIC, expand=True), off=(6, 9), blur=10, alpha=150), 0.07 * W - sl, 0.15 * H)
        bg = _put(bg, _shadow(card.rotate(-7, resample=Image.BICUBIC, expand=True), off=(6, 9), blur=9, alpha=150), 0.60 * W + sl, 0.22 * H)
        return Image.blend(fr, bg.convert("RGB"), a)


def _kind_of(text):
    for kind, rx in _SRC_KINDS:
        if _has(rx, text):
            return kind
    return "report"


@edit_system("halftone_vignette", 61, "callout",
             "when a spoken sentence is a MEMORY / dream / childhood (याद, यादें, बीते, बचपन, सपना, स्मृति); ~4 s; at least ES_HALFTONE_VIGNETTE_GAP s (30) apart; at most ES_HALFTONE_VIGNETTE_MAX (3)",
             "Old-memory look: a fine halftone dot texture over the picture, the picture edges melt into a soft blur / darkness (vignette), colours a little faded and warm; fades in and out.",
             "reference screenshots set 2 ('I don't remember anything' scene with dotted texture and blurred edges)")
class _HalftoneVignette:
    sample = [(4.0, 8.0, "उसे बचपन की यादें और पुराना सपना बार बार आता था")]
    RX = _rx(r"याद|स्मृति|बीते|बचपन|सपना|सपने|ख्वाब|पुरानी\s*बात")

    @staticmethod
    def plan(ctx):
        return _plan_hits("halftone_vignette", ctx, "mid", lambda tx: {} if _has(_HalftoneVignette.RX, tx) else None, 4.0, 30, 3, first=3.0)

    @staticmethod
    def draw(fr, t, ev):
        u, D = t - ev["t0"], ev["t1"] - ev["t0"]
        a = _inout(u, D, 0.6, 0.6)
        if a <= 0.004:
            return fr
        np = _np()
        fr = fr.convert("RGB")
        if "dots" not in _MASKS:
            yy, xx = np.mgrid[0:H, 0:W].astype(np.float32)
            p = (np.sin((xx + yy) * 2 * np.pi / 7.0) * np.sin((xx - yy) * 2 * np.pi / 7.0))
            _MASKS["dots"] = (1.0 - 0.16 * np.clip(p * 2.0 + 0.2, 0, 1))[..., None]
            e = ((xx - W / 2) / (W / 2)) ** 2 + ((yy - H / 2) / (H / 2)) ** 2
            _MASKS["edge"] = np.clip((e - 0.35) / 0.9, 0, 1)[..., None]
        arr = np.asarray(fr, np.float32)
        bl = np.asarray(fr.filter(ImageFilter.GaussianBlur(16)), np.float32)
        e = _MASKS["edge"]
        out = arr * (1 - 0.85 * e) + bl * 0.85 * e
        out = out * (1 - 0.5 * e)
        out = out * _MASKS["dots"]
        gr = _gray3(out)
        out = out * 0.78 + gr * 0.22
        out = out * np.array([1.05, 1.0, 0.90], np.float32)
        return Image.fromarray(np.clip(arr * (1 - a) + out * a, 0, 255).astype(np.uint8))


_FULL_SYS = {"newspaper_collage", "desk_collage", "newspaper_headline", "map_route", "document_highlight", "source_page", "text_page"}
_CALL_PRIO = {"map_route": 9, "source_card": 8, "document_highlight": 8, "caption_strip": 7, "person_badge": 7, "compare_split": 6, "time_span": 6, "speech_bubble": 5,
              "impact_text": 5, "quote_big": 6, "double_exposure": 3, "selective_colour": 3, "red_poster": 4, "circle_gallery": 5, "newspaper_collage": 8, "halftone_vignette": 3, "zoom_circle": 4, "location_title": 10}


def es_director(plans, ctx):
    """The rules that decide WHICH overlay may appear WHEN (so the video never turns into a fireworks show):
    1. at most ES_DIRECTOR_FULL_GAP s (default 20) between two full-screen overlays (desk, newspaper, map, page ...), none in the first 6 s and none in the last 5 s;
    2. the opening place title (location_title) has the screen to itself; a callout (card, bubble, badge, big words ...) needs ES_DIRECTOR_CALL_GAP s (default 4) of quiet after the previous one;
    3. at most ES_DIRECTOR_MAX_PER_MIN (default 5) callouts inside any 60 s window - the ones with the lowest priority go first;
    4. year_slider, name_tag, colour_mood, horror_fx, and dust are never limited (they are part of the look, not a call-out).
    Every kept overlay writes the reason into the log / overlay_plan.txt."""
    full_gap, call_gap = _envf("director", "FULL_GAP", 20), _envf("director", "CALL_GAP", 4)
    per_min = int(_envf("director", "MAX_PER_MIN", 5))
    dur = ctx["dur"]
    fulls, calls = [], []
    for sd, evs in plans:
        for e in evs:
            if sd["name"] in _FULL_SYS:
                fulls.append((sd["name"], e, evs))
            elif sd["name"] in _CALL_PRIO:
                calls.append((sd["name"], e, evs))
    drop = []
    last = -1e9
    for n, e, evs in sorted(fulls, key=lambda x: x[1]["t0"]):
        if e["t0"] < 6.0 or e["t1"] > dur - 5.0 or e["t0"] - last < full_gap:
            drop.append((e, evs))
        else:
            last = e["t1"]
    keep = []
    loc_end = max([e["t1"] for n, e, evs in calls if n == "location_title"] or [0.0])
    for n, e, evs in sorted(calls, key=lambda x: (-_CALL_PRIO[x[0]], x[1]["t0"])):
        if n != "location_title" and e["t0"] < loc_end:  # the opening title has the screen to itself
            drop.append((e, evs))
            continue
        if n == "location_title":
            e["_sys"] = n
            keep.append(e)
            continue
        near = [k for k in keep if abs(k["t0"] - e["t0"]) < 30.0 and k.get("_sys") != "location_title"]
        spaced = all(e["t0"] >= k["t1"] + call_gap or e["t1"] + call_gap <= k["t0"] for k in keep if k.get("_sys") != "location_title")
        if len(near) >= per_min or not spaced:
            drop.append((e, evs))
        else:
            e["_sys"] = n
            keep.append(e)
    for e, evs in drop:
        if e in evs:
            evs.remove(e)
    lines = ["OVERLAY PLAN (which overlay, when, why)"]
    rows = []
    for sd, evs in plans:
        for e in evs:
            if sd["name"] in ("colour_mood", "horror_fx", "dust"):
                continue
            rows.append((e["t0"], sd["name"], e["t1"], e.get("why") or (e.get("label") and "date «" + str(e["label"]) + "»") or (e.get("lines") and "name «" + " ".join(e["lines"]) + "» spoken") or e.get("text", "")[:60]))
    for t0, n, t1, why in sorted(rows):
        lines.append(f"{t0:6.1f}-{t1:6.1f}s  {n:<20} {why}")
    if drop:
        lines.append(f"({len(drop)} overlays dropped by the director rules)")
    try:
        (WORK / "overlay_plan.txt").write_text("\n".join(lines), encoding="utf-8")
    except Exception:  # noqa
        pass
    log(f"director: {len(rows)} overlays kept, {len(drop)} dropped (see overlay_plan.txt)")
    for ln in lines[:60]:
        log("  " + ln)
    return plans


FLAT_ONLY = (os.environ.get("FLAT_ONLY") or "1") not in ("0", "off", "false", "no")  # 1 = only the flat scroll (no 3D glide, no frame zoom)


def build_video_scroll(scenes, tdir, mixed=False, pattern=None):
    """No cut, no jump, no fade: all the pictures lie on ONE surface, joined to each other, tilted back and gently curved like a map seen in flight. The camera rests on a
    picture (with a very slow drift) while its sentence is spoken. At the end of the sentence the next picture normally comes by a 3D GLIDE, in which the camera flies over the
    surface from every side and corner. Mixed mode: where the picture shows a window or a door, a 16:9 frame is put there and the camera ZOOMS IN through the frame into the
    next picture; at the next change it ZOOMS OUT of a frame again; after that the normal glides go on."""
    import bisect
    np = _np()
    tdir.mkdir(parents=True, exist_ok=True)
    segs, T, sents_es = [], 0.0, []
    for sc in scenes:
        for sh, s0, s1 in _shot_slots(sc):
            sents_es.append((T + s0, T + s1, str(sh.get("text_hi") or ""), {l_.get("name"): l_.get("slot", 0.0) for l_ in (sh.get("char_layers") or []) if l_.get("name")}))
            img = sh.get("image")  # (a stock clip is shown by its first picture in this mode)
            if segs and (not img or str(img) == segs[-1]["img"]):
                segs[-1]["t1"] = T + s1
            elif img:
                segs.append({"img": str(img), "t1": T + s1, "chars": list(sh.get("char_layers") or [])})
        T += sc["dur"]
    if not segs:
        raise RuntimeError("no picture to fly over")
    n = len(segs)
    imgs = [s["img"] for s in segs]
    Px, Py = _PW + _GAP, _PHS + _GAP
    rnd = random.Random()
    dirs = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, 1), (1, -1), (-1, -1)]  # every side and every corner
    pos, used, cell, last = [(0.0, 0.0)], {(0, 0)}, (0, 0), None
    for k in range(n - 1):  # the next picture lies on some side of the last one, never on top of an old one and not straight back
        free = [d for d in dirs if (cell[0] + d[0], cell[1] + d[1]) not in used]
        cand = [d for d in free if last is None or (d != last and d != (-last[0], -last[1]))] or free or dirs
        d = rnd.choice(cand)  # every side and every corner equally likely
        cell, last = (cell[0] + d[0], cell[1] + d[1]), d
        used.add(cell)
        pos.append((cell[0] * Px, cell[1] * Py))
    kx_, ky_ = _PW / Px, _PHS / Py  # the FLAT sheet (inside a frame): the same cells, but the pictures touch each other (no gap)
    pos2 = [(p_[0] * kx_, p_[1] * ky_) for p_ in pos]
    ex, ey = [], []  # unit vector of the move from picture k to k+1
    for k in range(n - 1):
        dx, dy = pos[k + 1][0] - pos[k][0], pos[k + 1][1] - pos[k][1]
        L = math.hypot(dx, dy)
        ex.append(dx / L)
        ey.append(dy / L)
    ex.append(ex[-1] if ex else 1.0)
    ey.append(ey[-1] if ey else 0.0)
    m = 0.04 * W  # the slow drift while resting on a picture (pixels each way)
    tb = [s["t1"] for s in segs[:-1]]  # the end of every picture's sentence
    openings = {}
    if mixed and not pattern and not FLAT_ONLY:  # which pictures show a window or a door? (looked at as a plain picture)
        for b_ in range(n - 1):
            o = _opening_check(_scroll_panel(imgs[b_]).resize((W, H), Image.BILINEAR))
            if o is not None:
                openings[b_] = o
        log(f"windows / doors found in {len(openings)} of {n - 1} pictures")
    btype, kinds_eff, portals_eff = [], {}, {}  # how the next picture comes: "glide" (3D flight), "fglide" (the same glide but FLAT, inside the frame) or "effect" (a zoom through the frame)
    flat_k = [False] * n  # True = the camera is INSIDE a frame on this picture: no 3D, a plain flat picture; the scroll between pictures goes on the same way, flat
    inside, cool, flat_left = False, 0, 0
    for k in range(n - 1):
        if pattern:
            want_fx = pattern[k % len(pattern)] == "effect"
        elif inside:
            want_fx = flat_left <= 0
        else:
            want_fx = bool(mixed) and cool <= 0 and openings.get(k) is not None
        if want_fx and not inside:  # the camera zooms INTO the frame: from now on flat
            btype.append("effect")
            kinds_eff[k] = "frame_in"
            if openings.get(k) is not None:
                portals_eff[k] = openings[k]
            inside, flat_left = True, rnd.randint(2, 4)
            flat_k[k + 1] = True
        elif want_fx and inside:  # the camera comes OUT of a frame: 3D again
            btype.append("effect")
            kinds_eff[k] = "frame_out"
            inside, cool = False, ZOOM_GAP
        elif inside:  # flat scroll inside the frame
            btype.append("fglide")
            flat_left -= 1
            flat_k[k + 1] = True
        else:
            btype.append("glide")
            cool = max(0, cool - 1)
    if FLAT_ONLY:  # no 3D glide and no zoom through a frame: only the flat scroll over one sheet, in every direction
        btype, kinds_eff, portals_eff = ["fglide"] * (n - 1), {}, {}
        flat_k = [True] * n
        _sdw = next((x for x in EDIT_SYSTEMS if x["name"] == "picture_wipe"), None)
        if _sdw is not None and es_enabled(_sdw) and n > 4:
            _wr, _every, _b = random.Random(11), max(2, int(os.environ.get("ES_PICTURE_WIPE_EVERY") or 4)), 2
            while _b < n - 2:
                btype[_b] = "wipe"
                _b += _every + _wr.randint(0, 2)
    seeds = [rnd.randint(0, 10 ** 6) for _ in range(max(0, n - 1))]
    h = []
    for k, bt in enumerate(tb):  # half length of the change: a little different every time, never more than a third of the shorter neighbouring sentence
        lo, hi = (tb[k - 1] if k else 0.0), (tb[k + 1] if k + 1 < len(tb) else T)
        base = SCROLL_SEC if btype[k] in ("glide", "fglide") else (0.8 if btype[k] == "wipe" else TRANSITION_SEC)
        h.append(max(0.05, min(base / 2 * rnd.uniform(0.85, 1.15), 0.33 * min(bt - lo, hi - bt))))
    a = [0.0] + [tb[k] + h[k] for k in range(n - 1)]  # when the camera arrives at picture k
    d_ = [tb[k] - h[k] for k in range(n - 1)] + [T]   # when it leaves picture k
    vk = [2 * m / max(d_[k] - a[k], 1e-3) for k in range(n)]

    def pos_rest(k, t):  # resting on picture k: a slow drift in the direction of the next move (also a little before / after, so it carries on under a transition)
        s = (t - a[k]) / max(d_[k] - a[k], 1e-3)
        return pos[k][0] + ex[k] * (-m + 2 * m * s), pos[k][1] + ey[k] * (-m + 2 * m * s)

    def pos_glide(k, t):  # gliding from picture k to k+1: a smooth curve that starts and ends with the speed of the drift
        dt = a[k + 1] - d_[k]
        s = (t - d_[k]) / dt
        h00, h10, h01, h11 = 2 * s ** 3 - 3 * s ** 2 + 1, s ** 3 - 2 * s ** 2 + s, -2 * s ** 3 + 3 * s ** 2, s ** 3 - s ** 2
        x0_, y0_ = pos[k][0] + ex[k] * m, pos[k][1] + ey[k] * m
        x1_, y1_ = pos[k + 1][0] - ex[k + 1] * m, pos[k + 1][1] - ey[k + 1] * m
        return (h00 * x0_ + h10 * dt * vk[k] * ex[k] + h01 * x1_ + h11 * dt * vk[k + 1] * ex[k + 1],
                h00 * y0_ + h10 * dt * vk[k] * ey[k] + h01 * y1_ + h11 * dt * vk[k + 1] * ey[k + 1])

    def world_frame_of(b_):
        """Where the 16:9 frame of the change after picture b_ lies IN THE WORLD: on the window / door of its picture (or at its subject), put on the flat picture and
        carried over to the surface, so it is a part of that picture and rolls with it. Returns (its four world corners, the colour ratio of the two pictures)."""
        host = b_ if kinds_eff[b_] == "frame_in" else b_ + 1
        flat = _scroll_panel(imgs[host]).resize((W, H), Image.BILINEAR)
        rect = _frame_geom(portals_eff.get(b_) or _find_portal(flat), _focus_spot(flat))
        ox, oy = pos[host][0] - _PW / 2, pos[host][1] - _PHS / 2
        corners = [(ox + x_ * _PW / W, oy + y_ * _PHS / H) for x_, y_ in ((rect[0], rect[1]), (rect[2], rect[1]), (rect[2], rect[3]), (rect[0], rect[3]))]
        ma = np.asarray(_scroll_panel(imgs[b_]).resize((64, 36), Image.BILINEAR), np.float32).reshape(-1, 3).mean(axis=0)
        mb = np.asarray(_scroll_panel(imgs[b_ + 1]).resize((64, 36), Image.BILINEAR), np.float32).reshape(-1, 3).mean(axis=0)
        return corners, np.clip((ma + 8.0) / (mb + 8.0), 0.6, 1.6)
    places = {b_: world_frame_of(b_) for b_ in kinds_eff}
    ov_plan = []  # a frame is a part of a picture: from the start on the picture the camera is going to zoom INTO; after the zoom OUT on the picture it comes out to
    for bnd, kd in kinds_eff.items():
        if kd == "frame_in":
            ov_plan.append((bnd, 0.0, tb[bnd] - h[bnd]))
        else:
            ov_plan.append((bnd, tb[bnd] + h[bnd], (tb[bnd + 1] + h[bnd + 1]) if bnd + 1 < n - 1 else T))
    N = int(round(T * FPS))
    CH_ = 240  # the video is rendered in pieces of 8 seconds, several at the same time
    es_plans = es_plan({"sents": sents_es, "dur": T, "rnd": rnd, "names": [{"en": c_.get("name"), "hi": c_.get("name_hi")} for c_ in (CAST.get("chars") or {}).values()]})  # the edit systems (year slider ...): decided once from the script
    layers = {}  # the cut-out characters of every picture: where they stand in the world (3D surface and flat sheet) and where they stand on the screen when the camera rests on their picture
    fxs, fys = W / (0.84 * _PW), H / (0.84 * _PHS)  # flat view: world pixels -> screen pixels
    for j, sg in enumerate(segs):
        for L in sg.get("chars") or []:
            if not Path(L["png"]).exists():
                continue
            U, V = pos[j][0] + L["slot"] * 0.30 * _PW, pos[j][1] + 0.30 * _PHS
            R3, R3b = _world_to_screen(U, V, pos[j][0], pos[j][1]), _world_to_screen(U + 100, V, pos[j][0], pos[j][1])
            if R3 is None or R3b is None:
                continue
            sd_ = (1 if ex[j - 1] > 0 else -1) if (j > 0 and abs(ex[j - 1]) > 0.35) else (1 if L["slot"] >= 0 else -1)  # from the side the new picture comes from
            layers.setdefault(j, []).append({"keys": L.get("keys") or [{"png": L["png"], "rel": 1.0, "pose": "stand"}], "kw": L.get("kw"), "move": L.get("move") or "stay", "vin": (_unit((pos2[j][0] - pos2[j - 1][0]) * fxs, (pos2[j][1] - pos2[j - 1][1]) * fys) if j > 0 else (float(sd_), 0.0)),
                                             "vout": (_unit(-(pos2[j + 1][0] - pos2[j][0]) * fxs, -(pos2[j + 1][1] - pos2[j][1]) * fys) if j < n - 1 else (-float(sd_), 0.0)),
                                             "size": L.get("size") or "", "depth": L.get("depth") or "mid", "appear": L.get("appear", 0.0), "leave": L.get("leave", 1.0), "dir": L.get("dir") or sd_,
                                             "side": sd_, "png": L["png"], "U": U, "V": V, "U2": pos2[j][0] + L["slot"] * 0.30 * _PW, "V2": pos2[j][1] + 0.30 * _PHS,
                                             "R3": R3, "sx0": (R3b[0] - R3[0]) / 100.0})
    if layers:
        log(f"character cut-outs: {sum(len(v) for v in layers.values())} on {len(layers)} pictures")

    def render_chunk(c):
        cache, wcache, fcache = {}, {}, {}

        def fcanvas_for(k):  # the flat sheet around picture k: the pictures lie edge to edge like one sheet
            if k not in fcache:
                for old in [x for x in fcache if abs(x - k) > 2]:
                    del fcache[old]
                fcache[k] = _world_canvas(k, imgs, pos2, (_PW, _PHS))
            return fcache[k]

        def canvas_for(k):  # the world around picture k (the camera uses it from the middle of the change before k to the middle of the change after k)
            if k not in cache:
                for old in [x for x in cache if abs(x - k) > 2]:
                    del cache[old]
                cache[k] = _world_canvas(k, imgs, pos)
            return cache[k]

        def view(k, p):
            cv, cx0, cy0 = canvas_for(k)
            return _world_frame(cv, cx0, cy0, p[0], p[1])

        def fview(k, p):  # the same place seen FLAT (inside a frame): one flat sheet of touching pictures, the camera only scrolls over it
            cv, cx0, cy0 = fcanvas_for(k)
            return _flat_frame(cv, cx0, cy0, p[0] * kx_, p[1] * ky_)

        def effect_window(b):  # picture b changes into b+1 by a zoom through the 16:9 frame; the frame has its fixed place in the world (its corners), on one of the pictures
            if b not in wcache:
                for old in [x for x in wcache if x < b - 2]:
                    del wcache[old]
                wcache[b] = {"t0": tb[b] - h[b], "kind": kinds_eff[b], "aux": {"ratio": places[b][1]}, "corners": places[b][0], "inner": None}
            return wcache[b]

        def frame_quad(win, po):  # the four corners the frame has on the screen, in the perspective of the surface the picture lies on
            quad = [_world_to_screen(U, V, po[0], po[1]) for U, V in win["corners"]]
            return None if any(q is None for q in quad) else quad

        def with_frames(fr, t, ux, uy):  # the frames that are a part of the pictures rolling by
            for bnd, t_from, t_to in ov_plan:
                if t_from <= t < t_to:
                    win = effect_window(bnd)
                    quad = frame_quad(win, (ux, uy))
                    if quad is None or all(q[0] < -0.4 * W for q in quad) or all(q[0] > 1.4 * W for q in quad) or all(q[1] < -0.4 * H for q in quad) or all(q[1] > 1.4 * H for q in quad):
                        continue
                    if win["inner"] is None:  # what is in the frame: the next picture (frame_in) / the picture the camera has come out of (frame_out), as the camera sees it
                        if win["kind"] == "frame_in":
                            pi_ = pos_rest(bnd + 1, win["t0"])
                            win["inner"] = _gain(add_chars(fview(bnd + 1, pi_), around(bnd + 1), pi_, True, win["t0"]), win["aux"]["ratio"], 1.0)
                        else:
                            pi_ = pos_rest(bnd, tb[bnd] + h[bnd])
                            win["inner"] = add_chars(fview(bnd, pi_), around(bnd), pi_, True, tb[bnd] + h[bnd])
                    fr = _frame_quad_card(fr, win["inner"], quad)
            return fr

        spr_cache = {}

        def add_chars(fr, ks, cam, flat, t):
            """Lay the cut-out characters of the pictures ks over the frame. A character is a separate layer in front of its picture: it comes in WITH the picture that glides in, but a little faster
            (parallax), settles with the picture and then pushes in very slowly; when the picture goes away it is carried off the same way."""
            if not layers:
                return fr
            todo = []
            for j in ks:
                for L in layers.get(j, ()):
                    if flat:
                        cx_, cy_ = cam[0] * kx_, cam[1] * ky_
                        A = ((L["U2"] - cx_) * fxs + W / 2, (L["V2"] - cy_) * fys + H / 2)
                        Rr = ((L["U2"] - pos2[j][0]) * fxs + W / 2, (L["V2"] - pos2[j][1]) * fys + H / 2)
                        pers = 1.0
                    else:
                        A, A2 = _world_to_screen(L["U"], L["V"], cam[0], cam[1]), _world_to_screen(L["U"] + 100, L["V"], cam[0], cam[1])
                        if A is None or A2 is None or L["sx0"] <= 0:
                            continue
                        Rr = L["R3"]
                        pers = min(2.0, max(0.3, ((A2[0] - A[0]) / 100.0) / L["sx0"]))
                    fx, fy = Rr[0] + CHAR_PARALLAX * (A[0] - Rr[0]), Rr[1] + CHAR_PARALLAX * (A[1] - Rr[1])
                    dxp, dyp = fx - Rr[0], fy - Rr[1]  # how far the camera has carried it: this part is NEVER clamped, so the character travels with its picture the whole way
                    side = L["side"]  # the character slides in from the edge of the screen (fast, slowing down), while its picture glides in slowly; on leaving it slides out the other way
                    # direction rule: the character moves WITH its picture, the same way the background glides (the parallax below). Only a character that comes in later in the sentence
                    # (appear > 0), the very first one, and one that leaves early get an extra slide, and that slide goes along the SAME glide direction.
                    ein = eout = 0.0
                    vin, vout = L["vin"], L["vout"]
                    if j == 0:
                        t_in0, t_in1 = a[0] - 0.9, a[0] + 0.3
                    else:
                        t_in0, t_in1 = d_[j - 1], a[j]
                    if L["appear"] > 0.02 or j == 0:
                        t_in0 += L["appear"] * (d_[j] - a[j])
                        t_in1 += L["appear"] * (d_[j] - a[j])
                        if t < t_in0 - 0.05:
                            continue
                        ein = (1.0 - _smoother01(min(1.0, max(0.0, (t - t_in0) / max(t_in1 - t_in0, 0.3))))) ** 2
                    elif L["appear"] <= 0.02 and j > 0 and t < d_[j - 1] - 0.05:
                        continue
                    t_lv = a[j] + L["leave"] * (d_[j] - a[j])  # when it leaves early
                    if L["leave"] < 0.999 and t > t_lv:
                        q_out = (t - t_lv) / 0.9
                        if q_out > 1.0:
                            continue
                        eout = _smooth01(q_out) ** 1.6
                    dsz, dsy = DEPTHS.get(L["depth"], DEPTHS["mid"])
                    base_h = SIZES.get(L["size"], CHAR_H)
                    z = 1.0 + 0.06 * min(1.0, max(0.0, (t - a[j]) / max(d_[j] - a[j], 1e-3)))
                    # the actor: key-frame poses of the sentence + its movement (walk / run / jump across, approach, fall, lunge)
                    mv, dr, keys = L["move"], L["dir"], L["keys"]
                    s_ = min(1.0, max(0.0, (t - (a[j] - 0.4)) / max(d_[j] - a[j] + 0.4, 1e-3)))
                    dx = dy = ang = 0.0
                    zz = 1.0
                    if mv == "walk_across":
                        dx, dy = dr * (s_ - 0.5) * 0.34 * W, -abs(math.sin(t * 7.0)) * 0.012 * H
                    elif mv == "run_across":
                        dx, dy = dr * (s_ - 0.5) * 0.62 * W, -abs(math.sin(t * 11.0)) * 0.022 * H
                    elif mv == "jump_across":
                        dx, dy = dr * (s_ - 0.5) * 0.74 * W, -4.0 * 0.24 * H * max(0.0, (s_ - 0.2) / 0.62) * (1 - min(1.0, max(0.0, (s_ - 0.2) / 0.62))) if 0.2 <= s_ <= 0.82 else 0.0
                        if s_ < 0.2:
                            dx = dr * (-0.5) * 0.74 * W + dr * 0.0
                        elif s_ > 0.82:
                            dx = dr * 0.5 * 0.74 * W
                        else:
                            dx = dr * (-0.5 + (s_ - 0.2) / 0.62) * 0.74 * W
                    elif mv == "approach":
                        zz, dy = 0.78 + 0.42 * _smooth01(s_), 0.03 * H * s_
                    elif mv == "retreat":
                        zz, dy = 1.18 - 0.42 * _smooth01(s_), -0.02 * H * s_
                    elif mv == "fall":
                        ang, dy = -dr * 82.0 * _smooth01(max(0.0, (s_ - 0.3) / 0.5)), 0.05 * H * _smooth01(max(0.0, (s_ - 0.3) / 0.5))
                    elif mv == "lunge":
                        dx = dr * 0.16 * W * math.sin(math.pi * min(1.0, s_ * 1.2) ) ** 2
                    else:
                        zz = 1.0 + 0.012 * math.sin(t * 2.3)
                    fx = min(max(Rr[0] + dx, 0.06 * W), 0.94 * W) + dxp
                    fy += dy + dsy * H
                    todo_k = [(0, 1.0)]
                    if len(keys) > 1:  # key frames: the pose that belongs to this part of the sentence; at a change the next pose is faded in over the old one (no pop)
                        wts = L["kw"] or [1.0 / len(keys)] * len(keys)
                        acc, cur = 0.0, 0
                        todo_k = []
                        for ki_ in range(len(keys) - 1):
                            acc += wts[ki_]
                            w_ = _smooth01((s_ - (acc - 0.05)) / 0.10)
                            if w_ <= 0.0:
                                break
                            if w_ >= 1.0:
                                cur = ki_ + 1
                                continue
                            todo_k = [(ki_, 1.0), (ki_ + 1, w_)]
                            break
                        if not todo_k:
                            todo_k = [(cur, 1.0)]
                    for kk, wgt in todo_k:
                        rel = keys[kk]["rel"]
                        hq = int(round(min(0.96, max(0.40, base_h * dsz)) * H * pers * z * zz * rel / 4.0)) * 4
                        if hq < 24 or hq > 2.2 * H or fx < -0.7 * W or fx > 1.7 * W or fy - hq > H or fy < 0:
                            continue
                        todo.append((min(max(fy - dyp, hq * (1.04 * abs(math.cos(math.radians(ang))) + 0.32 * abs(math.sin(math.radians(ang)))) + 0.01 * H), 1.06 * H) + dyp, fx, hq, keys[kk]["png"], dr < 0, ang, wgt, ein, eout, vin, vout))  # the whole head stays in the picture
            for fy, fx, hq, png, flip, ang, wgt, ein, eout, vin, vout in sorted(todo, key=lambda x: (x[0], -x[6])):  # the ones farther away (higher on the screen) first
                spr, ax, ay = _char_sprite(spr_cache, png, hq)
                if flip:
                    spr = ImageOps.mirror(spr)
                    ax = spr.width - ax
                if ang:
                    spr2 = spr.rotate(ang, Image.BICUBIC, expand=True, center=(ax, ay))
                    ax, ay = ax + (spr2.width - spr.width) / 2.0, ay + (spr2.height - spr.height) / 2.0
                    spr = spr2
                half = spr.width / 2.0 + 0.02 * W  # a character slides in from outside the screen and leaves until it is completely out (nothing is cut off or switched off in the middle)
                for amt, (ux, uy) in ((ein, vin), (eout, vout)):  # slide until the figure is completely outside the screen, along the glide direction
                    if amt <= 0.0:
                        continue
                    ox = oy = 0.0
                    if abs(ux) > 0.2:
                        ox = ((W + half - fx) if ux > 0 else -(fx + half)) * min(1.0, abs(ux) * 1.6)
                    if abs(uy) > 0.2:
                        oy = ((H - (fy - ay) + 0.02 * H) if uy > 0 else -(fy + spr.height - ay + 0.02 * H)) * min(1.0, abs(uy) * 1.6)
                    fx, fy = fx + amt * ox, fy + amt * oy
                m_ = spr.split()[3]
                if wgt < 0.999:
                    m_ = m_.point(lambda v, w=wgt: int(v * w))
                fr.paste(spr, (int(round(fx - ax)), int(round(fy - ay))), m_)
            return fr

        def around(k):
            return [x for x in (k - 1, k, k + 1, k + 2) if 0 <= x < n]

        def frames():
            for i, fr in enumerate(frames0(), c * CH_):
                yield es_apply(es_plans, fr, (i + 0.5) / FPS)

        def frames0():
            for i in range(c * CH_, min(N, (c + 1) * CH_)):
                t = (i + 0.5) / FPS
                bi = bisect.bisect_left(tb, t)
                b = next((x for x in (bi - 1, bi) if 0 <= x < n - 1 and tb[x] - h[x] <= t <= tb[x] + h[x]), None)
                if b is not None and btype[b] == "fglide":
                    cv, cx0, cy0 = fcanvas_for(bisect.bisect_right(tb, t))
                    ux, uy = pos_glide(b, t)
                    yield add_chars(_flat_frame(cv, cx0, cy0, ux * kx_, uy * ky_), around(bisect.bisect_right(tb, t)), (ux, uy), True, t)
                elif b is not None and btype[b] == "wipe":
                    p = min(max((t - (tb[b] - h[b])) / (2 * h[b]), 0.0), 1.0)
                    pa, pb = pos_rest(b, t), pos_rest(b + 1, t)
                    A = add_chars(fview(b, pa), around(b), pa, True, t)
                    B = add_chars(fview(b + 1, pb), around(b + 1), pb, True, t)
                    yield _wipe_frame(A, B, p, 1 if b % 2 == 0 else -1, 3 + b % 3, ("post", "curl", "paper")[(b // 2) % 3])
                elif b is not None and btype[b] == "glide":
                    cv, cx0, cy0 = canvas_for(bisect.bisect_right(tb, t))
                    ux, uy = pos_glide(b, t)
                    yield add_chars(with_frames(_world_frame(cv, cx0, cy0, ux, uy), t, ux, uy), around(bisect.bisect_right(tb, t)), (ux, uy), False, t)
                elif b is not None:
                    win = effect_window(b)
                    kind, aux = win["kind"], win["aux"]
                    p = min(max((t - win["t0"]) / (2 * h[b]), 0.001), 0.999)
                    pa, pb = pos_rest(b, t), pos_rest(b + 1, t)  # both pictures keep drifting, so nothing ever stands still
                    quad = frame_quad(win, pa if kind == "frame_in" else pb)
                    fw = ((quad[1][0] - quad[0][0]) + (quad[2][0] - quad[3][0])) / 2 if quad is not None else 0.3 * W
                    aux = dict(aux, frame=(quad[0][0], quad[0][1], quad[0][0] + fw, quad[0][1] + fw * 9 / 16) if quad is not None else _frame_geom(None, (0.5, 0.5)))
                    if quad is not None:
                        aux["quad"] = quad
                    if kind == "frame_in":  # 3D outside, flat inside the frame
                        yield _transition_frame(kind, add_chars(view(b, pa), around(b), pa, False, t), add_chars(fview(b + 1, pb), around(b + 1), pb, True, t), p, aux)
                    else:  # flat inside the frame, 3D outside
                        yield _transition_frame(kind, add_chars(fview(b, pa), around(b), pa, True, t), add_chars(view(b + 1, pb), around(b + 1), pb, False, t), p, aux)
                else:
                    k = min(max(bisect.bisect_right(a, t) - 1, 0), n - 1)
                    ux, uy = pos_rest(k, t)
                    yield add_chars(fview(k, (ux, uy)), around(k), (ux, uy), True, t) if flat_k[k] else add_chars(with_frames(view(k, (ux, uy)), t, ux, uy), around(k), (ux, uy), False, t)
        part = tdir / f"scroll_{c:04d}.mp4"
        _pipe_encode(part, frames())
        return part

    from concurrent.futures import ThreadPoolExecutor
    chunks = (N + CH_ - 1) // CH_
    with ThreadPoolExecutor(max_workers=max(1, min(4, os.cpu_count() or 1))) as ex_:
        futs = [ex_.submit(render_chunk, c) for c in range(chunks)]
        parts = []
        for c, f in enumerate(futs):
            parts.append(f.result())
            log(f"video part {c + 1}/{chunks} done")
    lst = tdir / "parts.txt"
    lst.write_text("".join(f"file '{q.resolve().as_posix()}'\n" for q in parts), encoding="utf-8")
    silent = tdir / "silent.mp4"
    run(["ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", lst, "-c", "copy", silent])
    log(f"video built: 3D mode, {n} pictures joined on one curved surface, {N / FPS:.1f}s; changes: {btype.count('glide')} 3D glides, {btype.count('fglide')} flat glides inside frames, {btype.count('effect')} zooms through the 16:9 frame ({', '.join(kinds_eff[k] for k in sorted(kinds_eff))})")
    return silent


if __name__ == "__main__":
    try:
        if "--selftest" in sys.argv:
            selftest()
        elif "--systems" in sys.argv:
            print(es_catalog())
        elif "--check" in sys.argv:
            sys.exit(0 if check() else 1)
        elif "--voices" in sys.argv:
            WORK.mkdir(parents=True, exist_ok=True)
            voice_samples()
        else:
            log("BOT VERSION:", BOT_VERSION)
            pipeline()
    except Exception as exc:
        traceback.print_exc()
        if "--selftest" not in sys.argv:
            notify(f"❌ Video banane mein error aaya:\n{type(exc).__name__}: {str(exc)[:700]}\n\n"
                   "GitHub → Actions mein us run ka log dekh sakte hain. Agle schedule par bot dobara koshish karega.")
        sys.exit(1)
