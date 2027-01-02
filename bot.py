#!/usr/bin/env python3
"""
Hindi true-story video bot: every video is made on a story that is trending in India right now (real, documented cases).

Flow:  topic -> research -> script -> Hindi voice (natural, no effects) -> one picture per spoken sentence
       -> flat glide video (all pictures on one flat sheet, the camera glides over it) + quiet music -> thumbnail -> Telegram / YouTube

Modes:
  python bot.py              full run (one video)
  python bot.py --check      health check of all keys / services (sends result to Telegram)
  python bot.py --voices     send short samples of the available voices to Telegram
  python bot.py --selftest   offline build test (no internet, fake pictures, fake voice)

Pictures zoom slowly and change with transitions; editing overlays, sound effects and quiet music are added on top.
The Chatterbox voice is used as it is made: no equaliser, no compressor, no limiter, no tone matching (only one volume gain in the final mix, VOICE_LEVEL).
"""
import asyncio
import base64
import threading
import difflib
import glob
import io
import json
import math
import os
import random

import re
import shutil
import subprocess
import sys
import time
import traceback
from datetime import datetime, timezone
from functools import lru_cache
from pathlib import Path
from urllib.parse import quote, unquote

import requests
from chatterbox_voice import hindi_numbers
_HI_MASK = (("आत्महत्या", "आत्मह@या"), ("हत्या", "ह@या"), ("मर्डर", "म@डर"), ("कत्ल", "क@ल"), ("क़त्ल", "क@ल"), ("सुसाइड", "सु@साइड"),
            ("बलात्कार", "बल@त्कार"), ("लाश", "ल@श"), ("मौत", "म@त"), ("खून", "ख@न"))
_EN_MASK = re.compile(r"\b(murder|kill|suicide|rape|harass|dead\b|death|blood|gun\b|drug|sex|abus|terror|kidnap|violen|assault|shoot)(\w*)", re.I)


def censor(text):
    """Masks words that YouTube / Facebook restrict, in everything that is WRITTEN (screen, title, description). Links stay untouched."""
    if not isinstance(text, str):
        return text
    parts = re.split(r"(https?://\S+)", text)
    for i in range(0, len(parts), 2):
        t = _EN_MASK.sub(lambda m: re.sub(r"(?<=\w)[aeiouAEIOU]", "@", m.group(), count=1), parts[i])
        for a, b in _HI_MASK:
            t = t.replace(a, b)
        parts[i] = re.sub(r"(?<![\u0900-\u097f])रेप(?![\u0900-\u097f])", "र@प", t)
    return "".join(parts)


def _mask_fonts():
    from PIL import ImageFont as _F
    for name in ("getbbox", "getlength", "getmask", "getmask2"):
        orig = getattr(_F.FreeTypeFont, name)

        def wrapped(self, text, *a, _orig=orig, **k):
            return _orig(self, censor(text), *a, **k)
        setattr(_F.FreeTypeFont, name, wrapped)


_mask_fonts()

from PIL import Image, ImageChops, ImageDraw, ImageEnhance, ImageFilter, ImageFont, ImageOps, features

BOT_VERSION = "round-20 overlay sync, long hook storytelling, 2s disclaimer, safe words, text-free thumbnail"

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
    "Speak as ONE single male Hindi storyteller with a strong, confident, energetic voice, telling a close friend a gripping true incident. "
    "This is NOT a news bulletin: never read sentence by sentence like headlines. Let each sentence run into the next with a continuing, curious intonation; "
    "keep commas light, pauses very short, and slow slightly only before a surprise. Natural rise and fall, no hammering on words. "
    "The same voice and energy from the first word to the last; no shouting, no whispering, no acting out characters"))
TTS_PROVIDER = os.environ.get("TTS_PROVIDER", "auto").strip().lower()  # auto | gemini | edge | chatterbox
GEMINI_VOICE = (os.environ.get("GEMINI_VOICE") or "Algieba").strip().strip("'\"").capitalize()
GEMINI_TTS_MODELS = [m for m in os.environ.get(
    "GEMINI_TTS_MODELS", "gemini-3.1-flash-tts-preview,gemini-2.5-flash-preview-tts").split(",") if m.strip()]
GEMINI_TTS_GAP = float(os.environ.get("GEMINI_TTS_GAP", "4"))
GEMINI_CHUNK_WORDS = int(os.environ.get("GEMINI_CHUNK_WORDS") or "150")  # the narration is spoken in pieces of whole sentences (a long single request makes glitches)
EDGE_CHUNK_WORDS = int(os.environ.get("EDGE_CHUNK_WORDS") or "60")
VOICE_GAP = float(os.environ.get("VOICE_GAP") or "0.12")  # silence between two spoken pieces (seconds)
MAX_PAUSE = float(os.environ.get("MAX_PAUSE") or "0.22")  # longest silence left between two sentences (seconds)
# used only to estimate how many words a script needs: spoken Hindi words per minute at VOICE_SPEED = 1.0
BASE_WPM = float(os.environ.get("BASE_WPM") or "165")
WPM = float(os.environ.get("WPM_ESTIMATE") or "213")
WPM_MIN, WPM_MAX = 90.0, 330.0
MUSIC_VOLUME = float(os.environ.get("MUSIC_VOLUME") or "0.06")
MIN_SEC, MAX_SEC = 180, 300


def _fixed_sec():
    v = (os.environ.get("VIDEO_SECONDS") or os.environ.get("TEST_SECONDS") or "0").strip().lower()
    return int(v) if v.isdigit() else 0  # 0 / off / no / full / empty = normal 3-5 minute video


FIXED_SEC = _fixed_sec()  # >0 = the video is made about this many seconds long, whatever the length of the story
TEST_SEC = FIXED_SEC if 0 < FIXED_SEC < 120 else 0  # only really short videos use the cheap "test" limits
UPLOAD_MODE = os.environ.get("UPLOAD_MODE", "telegram").strip().lower()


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

_KEYS = {"cur": 0, "dead": {}, "used": set()}  # which key is in use / until when a limited key rests


def gkey():
    """The Gemini key to use now: the current one, or (if it is resting) the first backup that is ready."""
    if not GEMINI_KEYS:
        return ""
    now = time.time()
    ok = [i for i in range(len(GEMINI_KEYS)) if _KEYS["dead"].get(i, 0) <= now]
    cur = _KEYS["cur"] if _KEYS["cur"] in ok else (ok[0] if ok else min(range(len(GEMINI_KEYS)), key=lambda i: _KEYS["dead"].get(i, 0)))
    _KEYS["cur"] = cur
    _KEYS["used"].add(cur + 1)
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

CF_ACCOUNT = os.environ.get("CF_ACCOUNT_ID", "")

CF_TOKEN = os.environ.get("CF_API_TOKEN", "")


CF_ACCOUNTS = [(a_, t_) for a_, t_ in ((CF_ACCOUNT, CF_TOKEN),
                                       (os.environ.get("CF_ACCOUNT_ID_2", ""), os.environ.get("CF_API_TOKEN_2", "")),
                                       (os.environ.get("CF_ACCOUNT_ID_3", ""), os.environ.get("CF_API_TOKEN_3", ""))) if a_ and t_]


TG_TOKEN = os.environ.get("TELEGRAM_BOT_TOKEN", "")

TG_CHAT = os.environ.get("TELEGRAM_CHAT_ID", "")

REAL_LOOK = ("amateur smartphone snapshot taken by a bystander, unposed and imperfect, flat natural daylight or plain indoor light, muted true-to-life colours, "
             "deep focus, ordinary-looking people with uneven skin, pores and stray hair, worn creased clothes, cluttered lived-in background, "
             "the whole head inside the frame, honest everyday expression that fits the moment, relaxed natural posture")
STYLE_PHOTO = (REAL_LOOK + ", the subject the words talk about is clear (a loose group of separate people when many people are meant, one person when one is meant), no text, no letters, no watermark, no logo, no real person's face")




STYLE_THUMB = ("ultra dramatic hero shot, one single main subject large and centered (close-up), bright rim light, vivid saturated colors, "
               "shallow depth of field, simple uncluttered background, high contrast, professional youtube thumbnail background, "
               "no text, no letters, no watermark")


STYLES = [  # how the story is told
    ("chronicle", "Documentary chronicle: cold open, then events in order with rising stakes."),
    ("investigation", "Documentary investigation: follow the evidence and the people who examined it."),
    ("two-versions", "Documentary of competing accounts: build each fairly and test them against the evidence."),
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


def story_context(topic, script):
    """One call: where and among whom does the story happen? Every picture then stays inside that country / culture / era."""
    STORY_CTX.update({"on": False, "adj": "", "look": "", "text": ""})
    if not GEMINI_KEY:
        return STORY_CTX
    try:
        out = gemini_json(f"""Topic / story: {topic}
{_ctx_text(script)[:2500]}
Does this story happen among PEOPLE of a specific country / culture (a family, a village, a case, a historical event)? Answer with JSON only:
{{"people": true or false, "country": "India", "adjective": "Indian", "region": "e.g. rural Uttar Pradesh village", "era": "e.g. 1980s", "look": "10-18 English words describing how every picture must look: architecture, clothes, objects, light, e.g. 'rural Indian village, mud-brick houses, hand pump, charpai, women in sarees, natural daylight, 1980s'"}}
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


def with_nationality(prompt):
    """The story's country goes FIRST into every picture prompt with people: picture models otherwise pick any face (and a long prompt gets cut at the end)."""
    p = str(prompt)
    if not STORY_CTX["on"] or not (HUMAN_RE.search(p) or "Exactly these people" in p or re.search(r"\b(person|face|portrait)\b", p, re.I)):
        return p
    adj, place = STORY_CTX["adj"], STORY_CTX["text"].split(":")[0].strip(" /")
    return f"All people are {adj}, with {adj} faces, skin tone, hair and clothes ({place}). {p}"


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
"query_en" (1-3 plain words for a real stock photo of the main thing named), "entity_en" (exact Wikipedia title if a specific named place/animal/thing, else ""), "prompt_en" (realistic mobile-phone photo description; show every person the situation involves; for people give the facial expression and a simple natural body pose that fit the situation), "clip_en" (subject + exact action like "lion drinking water" ONLY if the sentence describes a visible action, else "").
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

FALLBACK_SCENE = "a quiet real place from the story, natural light, mobile phone photo"

TRUSTED_ONLY = os.environ.get("TRUSTED_ONLY", "1") != "0"  # facts only from trusted organisations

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

STORY_CATEGORIES = [  # the owner's four types of TRUE stories
    "LOVE AND BETRAYAL: cheating after ten years of love; a groom who vanished on the wedding day; someone who left home for love; an online romance that turned dangerous; a hidden truth between husband and wife; a love story with a painful end; a husband who was already married; a fraud of crores in the name of love; one-sided love that turned frightening",
    "HORROR AND MYSTERY: mysterious places of India; strange night sounds; a house or village whose people disappeared; strange marks found in a jungle; an unsolved train journey; an old hotel's mystery; a whole family that vanished; an incident science has not fully explained; famous Indian paranormal cases",
    "SCAM AND FRAUD: a big online fraud; a fake godman; a chit fund scam of crores; a fake job racket; an ordinary man who built a cheating empire; a fake marriage gang; a bank fraud; a social media influencer's big cheating; a fake lottery; a scam of crores that started in a small town",
    "EMOTION AND SURVIVAL: a family reunited after 20 years; from poverty to riches; surviving days in a jungle; coming back from death; an orphan's struggle; a mother's fight for her child; surviving a train accident; someone who never gave up; a lost child who came home years later; a poor person's moving life",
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


STORY_SEED = [  # well documented real Indian stories: used when Gemini cannot propose topics
    ("Saroo Brierley", "सालों बाद घर लौटा बच्चा"), ("Dashrath Manjhi", "पहाड़ काटने वाले दशरथ मांझी"),
    ("Arunima Sinha", "अरुणिमा सिन्हा का हौसला"), ("Harshad Mehta securities scam 1992", "हर्षद मेहता स्कैम"), ("Abdul Karim Telgi stamp paper scam", "तेलगी स्टाम्प पेपर घोटाला"),
    ("Saradha Group financial scandal", "शारदा चिटफंड घोटाला"), ("Natwarlal", "महाठग नटवरलाल"),
    ("Kuldhara village", "कुलधरा गाँव का रहस्य"), ("Bhangarh Fort", "भानगढ़ किले की कहानी"), ("Roopkund skeleton lake", "रूपकुंड के कंकाल"),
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
    """An automatic run = a TRUE story that has already happened, of one of the four types, for an Indian audience."""
    covered = [v.get("topic_en", "") for v in done.get("videos", [])][-300:]
    for cat in random.sample(STORY_CATEGORIES, len(STORY_CATEGORIES))[:3]:
        cat += ". Never a murder or violent crime case."
        prompt = f"""You plan videos for a Hindi true-story YouTube channel for an Indian audience.
Type and examples: {cat}
The examples only show the KIND of story. Suggest 8 REAL, specific cases of this type that really happened and are widely documented (name, place, year), mostly from India, gripping enough that Indian viewers click and watch till the end.
Rules: no invented or composite stories, no rumours or legends told as fact; a paranormal case only when it is documented and can be told as claims versus findings; prefer closed cases with a court verdict or official record; no sexual crimes, nothing centred on a child victim or on suicide; never name a person as guilty without a conviction.
Do NOT repeat these already covered topics: {json.dumps(covered, ensure_ascii=False)}
Return JSON: [{{"topic_en": "name of the real case with place and year", "topic_hi": "..."}}]"""
        try:
            items = gemini_json(prompt, temperature=1.0)
        except Exception as e:  # noqa
            log("Story topic generation failed:", str(e)[:100])
            break
        tried = 0
        for it in items if isinstance(items, list) else []:
            t = str(it.get("topic_en") or "").strip()
            if not t or is_dup(t, done) or tried >= 5:
                continue
            tried += 1
            found = trusted_domains_wiki(t)
            if len(found) < TRUSTED_MIN and not _GEM_LIMITED[0]:
                found |= trusted_domains_for(t)
            log(f"  true story candidate: {t[:70]} | trusted organisations: {len(found)}")
            if len(found) >= TRUSTED_MIN:   # only a story that can be shown to be real is used
                return "story", t, (it.get("topic_hi") or t)
    for a, b in random.sample(STORY_SEED, len(STORY_SEED)):
        if not is_dup(a, done):
            return "story", a, b
    return None


def pick_topic_any(done):
    """The topic of a run = a documented true story of one of the five types."""
    if not GEMINI_KEY:
        raise RuntimeError("GEMINI_API_KEY is missing: the bot needs it to choose a trending story")
    r = pick_story_topic(done)
    if r:
        return r
    raise RuntimeError("Koi nayi sachi kahani nahi mil saki. Thodi der baad workflow dobara chalayein ya custom title dein.")


SRC_PARAS = {}   # "1.2" -> {"title","url","text"}

SRC_LIST = []    # [{"title","url"}]


def trim_words(t, n=36):
    w = t.split()
    if len(w) <= n:
        return t
    cut = " ".join(w[:n])
    k = max(cut.rfind(". "), cut.rfind("? "), cut.rfind("! "))
    return cut[:k + 1] if k > len(cut) * 0.5 else cut.rstrip(",;:") + "."


def wiki_sources(topic, want=6):
    """Wikipedia articles that document the topic (plain-text paragraphs, always reachable): a guaranteed supply of REAL source text."""
    import html as _html
    titles = []
    if GEMINI_KEY:
        try:
            out = gemini_json_opt(f"Topic / story: {topic}\nList up to 5 EXACT English Wikipedia article titles that document the real facts, people, places or studies behind this (no guesses: only articles that surely exist). "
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


def _pdf_paragraphs(data, max_n=30):
    try:
        from pypdf import PdfReader
        text = " ".join((pg.extract_text() or "") for pg in PdfReader(io.BytesIO(data)).pages[:30])
        w = re.sub(r"\s+", " ", text).split()
        return [" ".join(w[a:a + 60]) for a in range(0, len(w) - 25, 60)][:max_n]
    except Exception:  # noqa
        return []


def _open_source(g):
    import html as _html
    try:
        r = requests.get(g["uri"], headers={"User-Agent": "Mozilla/5.0 (compatible; story-video-bot/1.0)"}, timeout=25, allow_redirects=True)
        ctype = r.headers.get("content-type", "html")
        if not r.ok:
            return None
        if "pdf" in ctype:
            title, paras = g.get("title") or r.url, _pdf_paragraphs(r.content[:15_000_000])
        elif "html" in ctype:
            h = r.text[:1_500_000]
            tt = re.search(r"<title[^>]*>(.*?)</title>", h, re.S | re.I)
            title = _html.unescape(_strip_html(tt.group(1))).replace("|", "-")[:90] if tt else (g.get("title") or r.url)
            paras = _page_paragraphs(h, 16)
        else:
            return None
        return (title[:90], r.url, paras) if paras else None
    except Exception as e:  # noqa
        log("  source page failed:", type(e).__name__)
        return None


def collect_sources(max_src=40, topic=""):
    """Open every page the research found (web pages and PDFs, at most 4 per site), then Wikipedia and the trusted pages it cites."""
    from concurrent.futures import ThreadPoolExecutor
    SRC_PARAS.clear()
    SRC_LIST.clear()
    seen, hosts = set(), {}
    with ThreadPoolExecutor(max_workers=6) as ex:
        results = list(ex.map(_open_source, GROUND_SRC[:90]))
    for res in results:
        if not res or len(SRC_LIST) >= max_src:
            continue
        title, url, paras = res
        host = _dom(url)
        if url in seen or hosts.get(host, 0) >= 4:
            continue
        seen.add(url)
        hosts[host] = hosts.get(host, 0) + 1
        k = len(SRC_LIST) + 1
        SRC_LIST.append({"title": title, "url": url})
        for j, t in enumerate(paras, 1):
            SRC_PARAS[f"{k}.{j}"] = {"title": title, "url": url, "text": t}
    if topic:
        for name, fn in (("Wikipedia", wiki_sources), ("cited trusted pages", free_trusted_sources)):
            try:
                log(f"  {name}: {fn(topic)} more sources")
            except Exception as e:  # noqa
                log(f"  {name} failed:", type(e).__name__, str(e)[:80])
    log(f"real sources collected: {len(SRC_LIST)} pages from {len({_dom(x['url']) for x in SRC_LIST})} sites, {len(SRC_PARAS)} paragraphs")


def research(topic):
    """ARTICLE FIRST: three differently-angled web searches so that several REAL articles (NASA, Britannica, Smithsonian, universities, news) are found.
    The pages themselves are opened afterwards (collect_sources) and the story is written FROM their passages."""
    angles = [
        "the verified facts: who, where, exactly when, and what happened step by step",
        "the ORIGINAL primary records: research papers and PDFs, court, police or government documents, official statements",
        "in-depth reports from national and international news organisations, oldest first reports and latest updates",
        "local and regional-language reporting (search in Hindi and in the language of the place) with details the big outlets miss",
        "witness, family and participant accounts and interviews, with who said what",
        "a dated timeline: what happened before, during and after, and where the people are now",
        "the investigators and experts involved: who they are, their method, evidence and conclusions",
        "criticism, doubts, contradictions between sources and every alternative explanation",
        "the background needed to understand it: place, society, law, science or medicine behind the case",
        "surprising, little-known documented details, exact numbers and quoted words",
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


def passages_block(limit=220):
    """The real article passages the story must be built from, taken in turns from every source (numbered for the scene field "src")."""
    if not SRC_PARAS:
        return ""
    keys = sorted(SRC_PARAS, key=lambda k: (int(k.split(".")[1]), int(k.split(".")[0])))[:limit]
    out = ["REAL ARTICLE PASSAGES (the story MUST be built from these; [id] is used in the scene field \"src\"):"]
    for k in keys:
        v = SRC_PARAS[k]
        out.append(f'[{k}] ({v["title"][:55]}) {v["text"]}')
    return "\n".join(out)


STORY_VOICE = """
=== STORYTELLING: ONE CASE, TOLD FROM THE VERY BEGINNING, IN ORDER ===
VOICE: one confident narrator telling a friend a true story, in simple spoken Hindi. One case and one main person (or place / thing) from the first word to the last.
PART A - THE HOOK ("hook": true): one real, striking moment of THIS main person, shown action by action (time, place, what was seen and heard); then why it shocked everyone; then 2 or 3 questions whose answers the story will give. Do not reveal the answer. Do not list unrelated facts.
PART B - THE STORY, starting with a bridge like "पूरी बात शुरू से समझते हैं":
 1. Where: village / city, district, state, year.
 2. Who: the main person: birth, age, family, parents, childhood, nature.
 3. Daily life: study, work, money, where they live.
 4. Married life or closest relations: who, when, children, how things were between them.
 5. The first change or trouble, then each next event in date order, one step at a time.
 6. The main incident in detail, then who reacted, police / experts, what they found.
 7. The truth or the different explanations, what happened to each person, what is still unknown.
FLOW RULES: every sentence follows from the one before it (उसके बाद, कुछ दिन बाद, इसी बीच, लेकिन, क्योंकि). Never jump to another time, place or person without saying so. Introduce a new person with the relation to the main person before using the name. Never tell the same thing twice. Never add a second case, general history or general knowledge. A step the sources do not cover is skipped, never invented.
TELL IT, DO NOT REPORT IT: the timeline is only your notes; never turn each note into its own sentence.
 - Join facts into one moving sentence with जब, क्योंकि, लेकिन, और फिर, जिसके बाद; vary sentence length (12-28 words mostly, a very short one only at a shock).
 - Each sentence starts from where the last one ended. Speak to the listener now and then: "अब हुआ यूँ कि...", "आप सोचिए...", "यहाँ तक सब ठीक था, लेकिन...".
 - BAD (headlines): "रमेश एक किसान था। उसकी शादी हुई। वह शहर गया।"
 - GOOD (a story): "तो रमेश गाँव में खेती करता था, और घर ठीक-ठाक चल रहा था, लेकिन शादी के कुछ महीने बाद जब खर्च बढ़ने लगे, तो उसने तय किया कि अब शहर जाना ही पड़ेगा।"
No greeting, no likes / subscribe requests, no "thank you". No graphic description of wounds or bodies.
"""


SCRIPT_RULES = """RULES FOR THE SCRIPT
- EVERYDAY WORDS ONLY: never use shuddh / bookish Hindi. When the everyday spoken word is English, use that English word, written in Devanagari:
  एडमिशन (not दाखिला), कैटेगरी (not श्रेणी), सिस्टम (not प्रणाली), ट्रांसफॉर्मेशन (not रूपांतरण), इन्वेस्टिगेशन (not अन्वेषण), गवर्नमेंट or सरकार, रिपोर्ट (not प्रतिवेदन). This also applies to the title and thumbnail text.
- Narration language: simple, spoken Hindi in Devanagari, like one person telling a friend what happened, in one unbroken flow, in the order it happened. Never like news headlines.
- Write every number in Hindi words (e.g. "चार अरब", "तीन हज़ार"). No digits, no English letters, no emojis in narration.
- Begin with the HOOK exactly as PART A below says (several scenes, "hook": true), then tell the story as PART B says.
- SAFE SPOKEN WORDS (the narration must be safe for YouTube and Facebook): never say मर्डर, हत्या, कत्ल, आत्महत्या, सुसाइड, बलात्कार, रेप, लाश. Say it softly: जान ले ली, जान चली गई, अपनी जान दे दी, गंभीर अपराध, शव -> बेजान शरीर. Never use symbols like @ or # in the narration.
- NO recap, NO summary, NO call to subscribe/like/comment, no "thank you". Follow the aftermath rule of the structure below.
- Tell it as a story with real people, places and years: set the scene, build the tension, show what investigators / witnesses / records say, and end on the strongest documented fact or the unanswered question. Name every source organisation the first time its finding is used (e.g. "वर्जीनिया यूनिवर्सिटी के शोधकर्ताओं के अनुसार").
- Facts: ONLY what the real source passages report. Where it is a claim, a witness account or still debated, say so ("जांचकर्ताओं के अनुसार", "रिपोर्ट्स के मुताबिक", "गाँववालों का दावा था"). Never invent names, dates, dialogue, statistics or quotes. If unsure, leave it out.
- Neutral on religion and politics; report what happened and what the sources say, never mock or promote any belief.
- Say real sizes, numbers and dates with their unit and year, as the sources give them.

VISUAL PLAN: the picture must match the exact words being spoken at that moment, and nothing else is drawn on the video (no text, labels, maps or effects).
Every scene has "shots": split the scene narration into 2-5 consecutive shots ("text_hi" = a phrase of the narration, together EXACTLY the scene narration, in order). Each shot is the ONE real picture shown while that phrase is spoken.
- Every shot has "prompt_en": a description, as of a real candid smartphone photo (mobile phone, natural light, ordinary real look), of exactly what the phrase talks about (one clear subject large in the frame, no text in the image). Start it with the literal subject.
  PEOPLE COUNT MUST MATCH THE WORDS: one person said -> exactly one person; two people -> exactly two; a family, villagers, a crowd, witnesses, "many/सब/गाँव वाले/लोग" -> a real GROUP of 6 to 12 clearly separate people standing or sitting loosely side by side (not one person, not a tangled pile), most faces visible. Write the number of people in the prompt ("a group of nine villagers ...").
  FRAMING: whenever a person is shown, the WHOLE head including the hair is fully inside the picture with clear empty space above the head (at least 15% of the picture height); never crop the top of a head or the forehead; put the people in the lower and middle part of the frame.
  THE FEELING MUST BE SEEN: judge the situation of the sentence; whether or not an emotion word is spoken, the prompt must describe the face AND the body: anger/gussa = deep frown, clenched teeth, wide shouting mouth, tight fists or a pointing hand, leaning forward; fear = wide eyes, pale face, backing away; grief = crying, tears, hands on the face; shock = open mouth, hands to the cheeks; calm = relaxed face. Never a neutral blank face when an emotion is spoken.
  Keep the body shapes right: clear natural poses seen from the side or the front, limbs not tangled or hidden behind each other, hands not the main subject. A person is always a normal human body (two arms, two legs); an animal always has its own animal body; NEVER put a person and an animal in the same picture as one body, and never write a half-human half-animal creature.
- "query_en": 1-3 plain English words for a REAL stock photo of that exact thing; "" if it cannot be photographed. "entity_en": the exact English Wikipedia title of a specific named place / animal / thing; "" otherwise.
- Only when the phrase describes something that MOVES or is being DONE (walking, running, flying, flowing water, fire): "motion": true and "clip_en" = subject + the exact action in English (e.g. "lion running"). At most one shot in four.
- Never show something different from what is said. Every picture and clip is a REAL photograph / real camera footage, never a cartoon, drawing, statue or 3D render.
"mood" of the whole video's background music: one of mystery, epic, wonder, calm, tense, life, space.
""" + STORY_VOICE


MOOD_NAMES = ["mystery", "epic", "wonder", "calm", "tense", "life", "space"]


HOOK_FORMS = [
    "a documented moment at the peak of the story, stopped just before the outcome",
    "a single real object, record or sentence, and why it should not exist",
    "a quiet ordinary day with exact date and place, broken by one detail",
    "the aftermath first: what was left behind, then the question of how it happened",
]
MID_FORMS = [
    "let a new piece of evidence overturn the obvious explanation",
    "set two accounts of the same moment side by side",
    "pause on what nobody involved knew at that time",
    "follow one person's choice and its consequence",
]
END_FORMS = [
    "where each main person or place is today, then one quiet closing image",
    "the strongest documented fact, without comment",
    "the one question the evidence still cannot answer",
]
_VARIETY = {}


def variety_note():
    """One random hook / middle / ending form for THIS video (the same for all its parts), so no two videos open, turn or close the same way."""
    if not _VARIETY:
        _VARIETY.update(h=random.choice(HOOK_FORMS), m=random.sample(MID_FORMS, 2), e=random.choice(END_FORMS))
    return ("\nTHIS VIDEO'S FORMS (use these, in fresh words, no stock phrases): OPENING = " + _VARIETY["h"] + ". "
            "MIDDLE = once or twice, at different places: " + "; ".join(_VARIETY["m"]) + ". ENDING = " + _VARIETY["e"] + ".\n")


TITLE_LOCK = {"t": ""}


def title_rule():
    if not TITLE_LOCK["t"]:
        return ""
    return (f'\nTHE OWNER\'S TITLE IS FIXED: "{TITLE_LOCK["t"]}". The whole video is ONLY about the exact event / person this title names. '
            "Never switch to another or a similar story. Ignore every passage about something else. If sources say less, tell less; if they contradict the title\'s claim, say what is really known about this same event.\n")


def custom_brief(title):
    """Finds out (with a web search) which real event the owner's title means."""
    text, _ = gemini(f'A Hindi video title about a real, possibly very recent, trending event in India: "{title}"\nUsing web search, identify exactly which event it means. '
                     'Answer ONLY JSON: {"found": true, "event_en": "one sentence with the names, place and date", "title_hi": "the same title in Devanagari, same meaning"}. '
                     'Use "found": false if no report about it exists.', search=True, temperature=0.1)
    return parse_json(text)


def keep_relevant_sources(title, event):
    """Throws out the collected pages that are about something else (they also stay out of the research file)."""
    if not SRC_LIST:
        return
    text = {}
    for v in SRC_PARAS.values():
        text[v["url"]] = (text.get(v["url"], "") + " " + v["text"])[:600]
    rows = [f'{i}: {x["title"][:90]} | {text.get(x["url"], "")}' for i, x in enumerate(SRC_LIST)]
    try:
        out = gemini_json(f'Case: {title} {event}\nKeep ONLY pages that report THIS specific case (the same people / place / event). A page about a similar case, the general subject, '
                          'or other people is NOT kept. When unsure, do not keep it. Return ONLY JSON {"keep": [numbers]}\n' + "\n".join(rows), 0.0)
        keep = {SRC_LIST[int(i)]["url"] for i in out["keep"] if 0 <= int(i) < len(SRC_LIST)}
    except Exception as e:  # noqa
        log("source relevance check failed, matching by words:", str(e)[:100])
        q = norm_words(title)
        keep = {x["url"] for x in SRC_LIST if len(q & norm_words(x["title"] + " " + text.get(x["url"], ""))) >= min(3, len(q))}
    log(f"sources about this case: {len(keep)} of {len(SRC_LIST)}")
    SRC_LIST[:] = [x for x in SRC_LIST if x["url"] in keep]
    for k in [k for k, v in SRC_PARAS.items() if v["url"] not in keep]:
        del SRC_PARAS[k]


HOOK = {"lo": 90.0, "hi": 120.0, "words_lo": 250, "words_hi": 330}


HOOK_SHARE = 0.10   # the hook has this share of the story's words


def set_hook_length(video_sec, wpm):
    """Story + hook fill the video; the hook is 10% of the story."""
    words = int(video_sec / 60 * wpm / (1 + HOOK_SHARE) * HOOK_SHARE)
    sec = words / max(1.0, wpm) * 60
    HOOK.update(lo=sec, hi=sec, words_lo=words, words_hi=words)


def trim_hook(text, limit):
    """Cuts whole sentences out of the middle until the hook fits; the opening shock and the closing lines stay."""
    sents = [x for x in re.split(r"(?<=[।?!])\s+", " ".join(str(text).split())) if x]
    size = lambda xs: sum(len(x.split()) for x in xs)
    while size(sents) > limit and len(sents) > 3:
        del sents[-3]
    while size(sents) > limit and len(sents) > 1:
        del sents[-2]
    out = " ".join(sents)
    if size(sents) > limit:
        out = " ".join(out.split()[:limit]).rstrip(",") + "..."
    return out


PLAIN_PART = [False]   # True while a later part of the story is written (no hook there)
CASE = {"beats": []}


def case_file(topic, facts):
    """The timeline of the ONE case, built from the sources. The story is written along it."""
    out = gemini_json(f"""From the sources below build the timeline of ONE case only: {topic}
Leave out everything about other cases, other people with similar names and general background.
Order: place and year; who the main person is (age, family, childhood, work, home); marriage / close relations; the first change; every later event in date order; the incident; reaction, police, experts; truth / other explanations; where things stand.
Many sources report the same things: merge them, every event appears EXACTLY ONCE. Each beat is one short fact the sources actually state. Return ONLY JSON {{"beats": ["...", "..."]}}
SOURCES:
{str(facts)[:60000]}""", 0.2)
    return [str(b).strip() for b in out.get("beats", []) if str(b).strip()]


def hook_rule():
    if PLAIN_PART[0]:
        return ""
    return (f'\nHOOK LENGTH for this video: the "hook": true scenes together have {HOOK["words_lo"]}-{HOOK["words_hi"]} spoken words '
            f'({HOOK["lo"]:.0f}-{HOOK["hi"]:.0f} seconds). The story starts only after that.\n')


def hook_scenes(scenes):
    """How many leading scenes form the hook (their marks, else enough scenes for the hook length)."""
    n = 0
    while n < len(scenes) - 1 and scenes[n].get("hook"):
        n += 1
    if n:
        return n
    words = 0
    while n < len(scenes) - 1 and words < HOOK["words_lo"]:
        words += len(scenes[n]["narration_hi"].split())
        n += 1
    return n


def fit_hook(script, facts=""):
    """Rewrites the opening when its length does not match the video length."""
    scenes = script["scenes"]
    n = hook_scenes(scenes)
    for sc in scenes[:n]:
        sc["hook"] = True
    have = sum(len(sc["narration_hi"].split()) for sc in scenes[:n])
    mid = (HOOK["words_lo"] + HOOK["words_hi"]) // 2
    for _ in range(2):
        if HOOK["words_lo"] * 0.92 <= have <= HOOK["words_hi"] * 1.08:
            break
        log(f"hook has {have} words, needs {HOOK['words_lo']}-{HOOK['words_hi']}: rewriting it")
        prompt = (f"Rewrite ONLY the opening HOOK of this Hindi true-story script so it has about {mid} spoken words (now {have}), in scenes of 15-32 words. "
                  "Moment by moment, building open questions, without revealing the answer. Only facts from the sources; everyday words in Devanagari; "
                  "no हत्या / मर्डर / आत्महत्या / रेप. Every scene has \"hook\": true and the same JSON shape with shots. " + title_rule()
                  + 'Return ONLY JSON {"scenes": [...]}.\n' + f"SOURCES:\n{str(facts)[:45000]}\nHOOK NOW:\n"
                  + json.dumps({"scenes": scenes[:n]}, ensure_ascii=False, default=str))
        try:
            part = validate_script(gemini_json(prompt, 0.6), min_scenes=1)["scenes"]
            got = sum(len(sc["narration_hi"].split()) for sc in part)
            if abs(got - mid) >= abs(have - mid):
                continue
            for sc in part:
                sc["hook"] = True
            scenes[:n] = part
            n, have = len(part), got
        except Exception as e:  # noqa
            log("hook rewrite failed:", str(e)[:100])
    return script


def build_script_prompt(topic, cat, style, target_sec, facts, words):
    n_scenes = max(5 if TEST_SEC else (max(6, int(target_sec) // 15) if FIXED_SEC else 14), round(words / 21))
    test_note = ("\nTEST MODE: this is a very short test video. Use only about 5-6 scenes and a hook of 15-18 words. Ignore the minimum counts below.\n") if TEST_SEC else ""
    return f"""You are a script writer for a {CH_DESC} YouTube channel.
TOPIC: {topic}{title_rule()}{hook_rule()}
CATEGORY: {cat}
STRUCTURE: strictly chronological, exactly as under STORYTELLING
TARGET: about {words} Hindi words of narration in total ({target_sec} seconds), around {n_scenes} scenes (each scene 15-32 spoken words).{test_note}
{SCRIPT_RULES}{variety_note()}
ARTICLE-FIRST RULE: the REAL ARTICLE PASSAGES below are the truth. Build the story from them: every fact, number, name and date in the narration must come from a passage (or from the bullet facts), told in your own simple Hindi but keeping the claim exactly as the article states it. In each scene put the id of the main passage it is based on in "src" (for example "2.3"; empty string when the scene states no article fact).

VERIFIED FACTS AND ARTICLE PASSAGES TO USE (may be empty):
{facts[:70000]}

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
  {{"narration_hi": "...", "src": "1.2", "hook": true,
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


def _explode_scenes(s, max_words=30):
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
            out.append({"narration_hi": c, "type": "photo", "items": []})
    s = dict(s)
    s["scenes"] = out
    return s


def validate_script(s, verbatim=False, min_scenes=None):
    need = min_scenes if min_scenes is not None else (4 if TEST_SEC else 8)
    s = _find_scene_list(s) or s
    if isinstance(s, dict) and isinstance(s.get("scenes"), list) and len(s["scenes"]) < need:
        s = _explode_scenes(s)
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


LONG_SCRIPT_SEC = 240  # a longer video is written in parts of about PART_SEC seconds each

PART_SEC = 150


def expand_script(script, target_words, facts=""):
    """The model wrote a script that is too SHORT for the chosen video length: it is lengthened with more real detail from the source passages (never invented), in the same order."""
    cur = word_count(script)
    prompt = (f"This {'true-story' if STORY_STYLE else 'explainer'} script (JSON) has only {cur} words, but the video must be about {target_words} words long when spoken. "
              f"LENGTHEN it to AT LEAST {target_words} words: add more scenes and more detail of the story, in the real order, mostly BEFORE the last scene; "
              "use ONLY facts from the source passages below (never invent names, dates, quotes or events); keep the hook and the strong ending; "
              "keep every existing field and the exact JSON shape (each scene 15-32 spoken words, text_hi parts of the shots must add up to narration_hi). Return ONLY the full JSON.\n"
              + (f"SOURCE PASSAGES:\n{str(facts)[:35000]}\n" if facts else "")
              + "SCRIPT:\n" + json.dumps(script, ensure_ascii=False))
    return validate_script(gemini_json(prompt, 0.5))


def resize_script(script, target_words, facts=""):
    """Grow / shrink the script a few scenes at a time (one huge JSON rewrite gets cut off and fails)."""
    scenes, out = script["scenes"], []
    keep = 0
    while keep < len(scenes) - 1 and scenes[keep].get("hook"):
        keep += 1
    out = list(scenes[:keep])
    fixed = sum(len(sc["narration_hi"].split()) for sc in out)
    cur = word_count(script)
    ratio = min(2.0, max(0.5, (target_words - fixed) / max(1, cur - fixed)))
    whole = " ".join(sc["narration_hi"] for sc in scenes)
    for a in range(keep, len(scenes), 6):
        block = scenes[a:a + 6]
        have = sum(len(sc["narration_hi"].split()) for sc in block)
        want = int(have * ratio)
        prompt = (f"These are scenes {a + 1}-{a + len(block)} of {len(scenes)} of one Hindi true-story suspense script. Rewrite ONLY these scenes so they have about {want} spoken words (now {have}). "
                  + ("Add more scenes and real detail from the source passages, without repeating anything told elsewhere in the story. " if ratio > 1 else "Cut the least important details. ")
                  + "Never invent facts. Stay with the same case; new detail must belong to the same moment of the story, never to another time. Keep the order, every 'hook' field, the safe spoken words (no हत्या / मर्डर / आत्महत्या / रेप), the hooks, the everyday spoken words (common English words in Devanagari) and the same JSON shape; text_hi of the shots must add up to narration_hi. "
                  + title_rule() + 'Return ONLY JSON {"scenes": [...]}.\n'
                  + f"SOURCE PASSAGES:\n{str(facts)[:45000]}\nWHOLE STORY (context only):\n{whole}\nSCENES TO REWRITE:\n"
                  + json.dumps({"scenes": block}, ensure_ascii=False, default=str))
        try:
            part = validate_script(gemini_json(prompt, 0.5), min_scenes=1)["scenes"]
            got = sum(len(sc["narration_hi"].split()) for sc in part)
            if (ratio > 1 and got > have) or (ratio < 1 and 0 < got < have):
                out += part
                continue
        except Exception as e:  # noqa
            log("resizing a block failed:", str(e)[:100])
        out += block
    return dict(script, scenes=out)


def ensure_length(script, target_words, facts=""):
    """Up to 4 rounds until the script has at least ~95% of the words the chosen length needs."""
    for attempt in range(1, 5):
        cur = word_count(script)
        if cur >= target_words * 0.95:
            break
        log(f"script has {cur} words, the selected length needs ~{target_words}: lengthening (round {attempt})")
        script = resize_script(script, target_words, facts)
        if word_count(script) <= cur:
            break
    return script


HARD_WORDS = ("दाखिल", "श्रेणी", "प्रणाली", "रूपांतरण", "अन्वेषण", "प्रतिवेदन", "प्रक्रिया", "संस्थान", "विश्वविद्यालय", "चिकित्स", "अधिकारी", "अनुसंधान", "शोधकर्ता",
              "घटनाक्रम", "संदिग्ध", "साक्ष्य", "प्रमाण", "आश्चर्य", "रहस्योद्घाटन", "तत्पश्चात", "उपरांत", "किंतु", "परंतु", "यद्यपि", "अत्यंत", "व्यतीत", "प्रारंभ", "समाप्त", "उपयोग", "विशेषज्ञ",
              "विवाह", "पश्चात", "निवासी", "वर्ष", "ज्ञात", "अत्यधिक", "महत्वपूर्ण", "उत्पन्न", "प्राप्त", "संबंध", "आवश्यक")


RISKY_SPOKEN = re.compile(r"(हत्या|मर्डर|कत्ल|क़त्ल|सुसाइड|बलात्कार|(?<![\u0900-\u097f])रेप(?![\u0900-\u097f])|लाश)")


def flow_pass(script):
    """Turns headline-like lines into one continuous telling (same facts, same order, about the same length)."""
    scenes = script["scenes"]
    for a in range(0, len(scenes), 12):
        part = {str(i): scenes[i]["narration_hi"] for i in range(a, min(a + 12, len(scenes)))}
        before = " ".join(scenes[i]["narration_hi"] for i in range(max(0, a - 2), a))
        try:
            out = gemini_json("These are consecutive parts of one Hindi true story, spoken aloud. They sound like separate news headlines. Rewrite them so ONE person is telling a friend "
                              "the story in one unbroken flow: join facts with जब, क्योंकि, लेकिन, फिर, जिसके बाद; each part picks up from the one before; keep names, facts, order, every question as a question ending with ?, and about "
                              "the same number of words; add no new fact. Everyday words in Devanagari; no हत्या / मर्डर / आत्महत्या / रेप. Return ONLY JSON with the same keys.\n"
                              + f"JUST BEFORE (context, do not return): {before}\n" + json.dumps(part, ensure_ascii=False), 0.5)
            for k, old in part.items():
                new = clean_narration(str(out.get(k) or ""))
                if not new or not 0.8 <= len(new.split()) / max(1, len(old.split())) <= 1.25:
                    continue
                sc, w = scenes[int(k)], new.split()
                sc["narration_hi"] = new
                shots = sc.get("shots") or []
                for j, sh in enumerate(shots):
                    sh["text_hi"] = " ".join(w[j * len(w) // len(shots):(j + 1) * len(w) // len(shots)]) or new
        except Exception as e:  # noqa
            log("story flow pass failed:", str(e)[:100])
    return script


def simplify_words(script):
    """Second safety net: scenes that still contain bookish words are reworded."""
    bad = {str(i): sc["narration_hi"] for i, sc in enumerate(script["scenes"]) if any(w in sc["narration_hi"] for w in HARD_WORDS) or RISKY_SPOKEN.search(sc["narration_hi"])}
    keys = list(bad)
    for a in range(0, len(keys), 10):
        part = {k: bad[k] for k in keys[a:a + 10]}
        try:
            out = gemini_json("Reword these Hindi narration lines into everyday spoken Hinglish written fully in Devanagari. Replace every bookish / shuddh word with the common word "
                              "(usually the English word, e.g. दाखिला -> एडमिशन, प्रणाली -> सिस्टम). Also replace words social platforms restrict (हत्या, मर्डर, कत्ल -> जान ले ली; आत्महत्या, सुसाइड -> अपनी जान दे दी; रेप, बलात्कार -> गंभीर अपराध; लाश -> बेजान शरीर). Fix grammar to match. Keep the meaning, facts, sentence count and length. "
                              "Return ONLY JSON with the same keys.\n" + json.dumps(part, ensure_ascii=False), 0.2)
            for k in part:
                new = clean_narration(str(out.get(k) or ""))
                old = part[k].split()
                if not new or not 0.8 <= len(new.split()) / len(old) <= 1.25:
                    continue
                sc, w = script["scenes"][int(k)], new.split()
                sc["narration_hi"] = new
                shots = sc.get("shots") or []
                for j, sh in enumerate(shots):
                    sh["text_hi"] = " ".join(w[j * len(w) // len(shots):(j + 1) * len(w) // len(shots)]) or new
        except Exception as e:  # noqa
            log("simple-words pass failed:", str(e)[:100])
    return script


SPOKEN_RULE = """भाषा का सबसे ज़रूरी नियम (हर वाक्य पर लागू): शुद्ध या किताबी हिंदी बिल्कुल नहीं। वैसे लिखो जैसे आज एक आम इंसान अपने दोस्त से बात करता है (Hinglish), लेकिन हर शब्द देवनागरी में; अंग्रेज़ी के अक्षर (A-Z) नहीं।
जिन बातों के लिए लोग रोज़ अंग्रेज़ी शब्द बोलते हैं, वहाँ वही शब्द लो: पुलिस, केस, फ़ैमिली, ऑफ़िस, कंपनी, फ़ोन, मैसेज, प्लान, शक, रिपोर्ट, इन्वेस्टिगेशन, एडमिशन, अरेस्ट, कोर्ट।
गलत: "विवाह के उपरांत उनके संबंधों में तनाव उत्पन्न होने लगा।"  सही: "शादी के बाद दोनों के रिश्ते में टेंशन शुरू हो गई।"
गलत: "अन्वेषण के दौरान एक महत्वपूर्ण साक्ष्य प्राप्त हुआ।"  सही: "इन्वेस्टिगेशन में पुलिस के हाथ एक बड़ा सबूत लगा।"
ज़बरदस्ती हर शब्द अंग्रेज़ी मत करो; घर, रात, गाँव, डर, सच जैसे आम हिंदी शब्द वैसे ही रहें।"""


def story_prompt(topic, words, facts):
    hook = int((HOOK["words_lo"] + HOOK["words_hi"]) / 2)
    beats = "\n".join("- " + b for b in CASE["beats"]) or "(make the order of events yourself from the sources)"
    return f"""तुम भारत के सबसे अच्छे हिंदी suspense story narrator हो। नीचे दिए एक ही सच्चे मामले की पूरी कहानी एकदम शुरू से, बारीकी से, एक साथ लिखो।
विषय: {topic}{title_rule()}

इस हिस्से में कोई hook, झलक या सारांश नहीं है। पहला वाक्य कहानी की सबसे पहली कड़ी से शुरू होगा (साल, गाँव या शहर, वह इंसान)।
लंबाई: लगभग {words} शब्द।

क्रम:
1. साल, गाँव या शहर, ज़िला, और वहाँ का माहौल।
2. मुख्य इंसान: जन्म, घर-परिवार, पढ़ाई, काम, स्वभाव, रोज़ की ज़िंदगी। एक-दो छोटी बातें जो आगे मायने रखेंगी।
3. शादी या करीबी रिश्ते: कब, किससे, कैसा चल रहा था।
4. पहला बदलाव या पहली खटपट, फिर हालात कैसे बिगड़े, तारीख के क्रम में।
5. बड़ी घटना वाला दिन, पल-पल।
6. पता कैसे चला, कौन आया, जाँच, एक-एक सुराग।
7. मोड़, सच या अलग-अलग दावे, अंजाम, आज क्या स्थिति है, और एक गहरी बात।

बारीकी का नियम: कोई कड़ी मत कूदो। हर घटना को पूरा सुनाओ: कब, कहाँ, कौन, क्या हुआ, और उसके तुरंत बाद क्या हुआ। एक बात से दूसरी पर जाने से पहले बताओ कि दोनों कैसे जुड़ती हैं। "मुख्य बिंदु" गिनाने जैसा कभी न लगे।
सुनाने का तरीका: जैसे कोई सामने बैठकर किस्सा सुना रहा हो: तभी, लेकिन, इसी बीच, जिसके बाद, और यहीं से। जवाब और वजह अपनी बारी से पहले मत खोलो। हर हिस्से के आखिर में हल्का सा खिंचाव।
{SPOKEN_RULE}
सवाल वाले वाक्य के आखिर में ? ज़रूर लगाओ।
हत्या, मर्डर, कत्ल, आत्महत्या, सुसाइड, रेप, लाश मत लिखो; "जान ले ली", "अपनी जान दे दी", "बेजान शरीर" लो।
हर घटना सिर्फ़ एक बार। सिर्फ़ sources की बातें; कुछ मत गढ़ो। नमस्कार, like-subscribe, धन्यवाद नहीं।

घटनाओं का क्रम:
{beats}

SOURCES:
{str(facts)[:70000]}

सिर्फ़ कहानी लिखो, कोई heading, list या note नहीं।"""


def hook_prompt(story, words):
    return f"""नीचे एक सच्ची घटना की पूरी कहानी है। इसके वीडियो के लिए ज़्यादा से ज़्यादा {words} शब्द का HOOK लिखो, जो किसी फ़िल्म के trailer जैसा हो। यह छोटा पर अपने आप में पूरा होना चाहिए, बीच में कटा हुआ बिल्कुल न लगे।

इतने शब्दों में इसी क्रम से पूरा करो:
 (क) एक झटका देने वाला पहला वाक्य।
 (ख) दो या तीन जुड़े हुए पल, जो हर बार दांव बढ़ाएँ (एक से दूसरे पर "लेकिन", "और फिर" जैसे जोड़ से जाओ)।
 (ग) एक-दो बड़े सवाल।
 (घ) आखिरी वाक्य जो hook को साफ़ तौर पर बंद करे और कहानी की तरफ़ ले जाए, जैसे "इसका जवाब जानने के लिए चलते हैं बिल्कुल शुरुआत में।"

नियम:
- यह कहानी की शुरुआत नहीं है और उसे क्रम से मत सुनाओ। पूरी कहानी में से 4-5 सबसे चौंकाने वाले, बेचैन करने वाले पल चुनो और तेज़ी से, एक के बाद एक, जोड़कर रखो।
- पहला वाक्य सबसे झटका देने वाली बात हो।
- हर पल अधूरा छोड़ो: क्या हुआ उसका इशारा, पर क्यों, कैसे और किसने, यह कभी नहीं। अंत मत बताओ।
- साल-जन्म-परिवार जैसी परिचय वाली बातें यहाँ मत रखो; वो कहानी में आएँगी।
- आखिर में 2-3 तीखे सवाल, और एक छोटा वाक्य कि इन जवाबों के लिए शुरू से चलना होगा।
- {SPOKEN_RULE}
- हत्या, मर्डर, आत्महत्या, रेप, लाश मत लिखो। कहानी के बाहर का कोई तथ्य नहीं।
- कहानी के वाक्य हूबहू मत दोहराओ; नए, छोटे और ज़ोरदार वाक्य लिखो।

कहानी:
{story}

सिर्फ़ hook लिखो।"""


def split_story(text):
    """The narration -> scenes of about 25 words, cut at sentence ends; the hook scenes are marked."""
    text = re.sub(r"[*#_`]+", " ", str(text))
    head, mark, tail = text.partition("[STORY]")
    pieces = [(head, True), (tail, False)] if mark else [(head, False)]
    scenes = []
    for part, is_hook in pieces:
        cur = []
        for sent in re.split(r"(?<=[।?!])\s+", " ".join(part.replace("[HOOK]", " ").split())):
            cur += sent.split()
            if len(cur) >= 22:
                scenes.append((" ".join(cur), is_hook))
                cur = []
        if cur:
            scenes.append((" ".join(cur), is_hook))
    return [{"narration_hi": clean_narration(t), "hook": h} for t, h in scenes if t.strip()]


def write_script(topic, cat, style, target_sec, facts, wpm):
    """The whole story in ONE piece (so it has one thread), then pictures and source ids are added to it."""
    words = int(target_sec / 60 * wpm)
    beats = CASE["beats"]
    if not beats:
        try:
            beats = CASE["beats"] = case_file(topic, facts)
        except Exception as e:  # noqa
            log("timeline could not be made:", str(e)[:100])
    if beats:      # few known facts = a shorter video, never padding
        words = min(words, int((HOOK["words_lo"] + HOOK["words_hi"]) / 2) + 80 * len(beats))
    CASE["words"] = words
    CASE["info"] = (f"Story: {len(SRC_LIST)} source pages ({sum(len(v['text'].split()) for v in SRC_PARAS.values())} words), {len(beats)} events, "
                    f"target {words} words ({int(target_sec / 60 * wpm)} for the chosen time)")
    log(CASE["info"])
    hook_words = int((HOOK["words_lo"] + HOOK["words_hi"]) / 2)
    words = max(200, int(words / (1 + HOOK_SHARE)))   # the story itself; the hook (10% of it) comes on top
    prompt, best = story_prompt(topic, words, facts), []
    for attempt in (1, 2):
        more = ""
        if best:
            have = sum(len(x["narration_hi"].split()) for x in best)
            more = (f"\n\nतुम्हारा पिछला draft {have} शब्द का था, चाहिए लगभग {words}। उसी कहानी को दोबारा पूरा लिखो, "
                    + ("sources की और बारीकियाँ जोड़कर (दोहराकर नहीं)।" if have < words else "कम ज़रूरी बातें हटाकर।") + "\nपिछला draft:\n"
                    + " ".join(x["narration_hi"] for x in best))
        try:
            text, _ = gemini(prompt + more, temperature=0.8)
            got = split_story(text)
            if len(got) >= 4 and (not best or abs(sum(len(x["narration_hi"].split()) for x in got) - words)
                                  < abs(sum(len(x["narration_hi"].split()) for x in best) - words)):
                best = got
        except Exception as e:  # noqa
            log(f"story writing failed (try {attempt}):", str(e)[:120])
        if best and abs(sum(len(x["narration_hi"].split()) for x in best) - words) <= words * 0.12:
            break
    if not best:
        raise ValueError("the story could not be written")
    for x in best:
        x["hook"] = False
    story_words = sum(len(x["narration_hi"].split()) for x in best)
    hook_words = max(30, int(story_words * HOOK_SHARE))
    HOOK.update(words_lo=hook_words, words_hi=hook_words)
    log(f"story has {story_words} words -> hook {hook_words} words")
    story_text, hook_text, note = " ".join(x["narration_hi"] for x in best), "", ""
    for attempt in (1, 2, 3):
        try:
            text, _ = gemini(hook_prompt(story_text, hook_words) + note, temperature=0.8)
        except Exception as e:  # noqa
            log(f"hook writing failed (try {attempt}):", str(e)[:100])
            continue
        text = " ".join(text.replace("[HOOK]", " ").replace("[STORY]", " ").split())
        n = len(text.split())
        whole = text.rstrip(' "\u201d\u2019').endswith(("।", "?", "!"))
        if not hook_text or abs(n - hook_words) < abs(len(hook_text.split()) - hook_words):
            hook_text = text
        if whole and hook_words * 0.7 <= n <= hook_words * 1.05:
            hook_text = text
            break
        note = (f"\n\nपिछला hook {n} शब्द का था{'' if whole else ' और अधूरा था'}। सीमा {hook_words} शब्द है। उसे काटो मत, दोबारा छोटा और पूरा लिखो, "
                f"आखिरी बंद करने वाले वाक्य के साथ।\nपिछला hook:\n{text}")
    if hook_text:
        if len(hook_text.split()) > hook_words * 1.1:
            hook_text = trim_hook(hook_text, hook_words)
        trailer = split_story(hook_text)
        for x in trailer:
            x["hook"] = True
        log(f"hook: {len(hook_text.split())} words (limit {hook_words})")
        best = trailer + best
    meta = {}
    for a in range(0, len(best), 25):
        part = {str(i): best[i]["narration_hi"] for i in range(a, min(a + 25, len(best)))}
        ask = ('"title_hi" (curiosity title in everyday spoken Hinglish written fully in Devanagari, never shuddh / bookish Hindi), "mood", "tags" (8 search tags), ' if a == 0 else "")
        try:
            out = gemini_json(f"Scenes of a Hindi true story about {topic}. Return ONLY JSON with {ask}and \"s\": "
                              '{"<scene number>": {"src": "id of the source passage that supports it, or \"\"", "prompt": "one realistic photo in English showing exactly '
                              'this moment, with every person (gender, age), their facial expression and pose"}}. '
                              f"mood is one of {', '.join(MOOD_NAMES)}.\nPASSAGES:\n{passages_block()[:30000]}\nSCENES:\n" + json.dumps(part, ensure_ascii=False), 0.3)
            meta.update({k: out[k] for k in ("title_hi", "mood", "tags") if k in out})
            for k, v in (out.get("s") or {}).items():
                if k in part and isinstance(v, dict):
                    sc = best[int(k)]
                    sc["src"] = str(v.get("src") or "")
                    sc["shots"] = [{"text_hi": sc["narration_hi"], "prompt_en": str(v.get("prompt") or "")}]
        except Exception as e:  # noqa
            log("picture descriptions failed for some scenes:", str(e)[:100])
    for sc in best:
        sc.setdefault("shots", [{"text_hi": sc["narration_hi"], "prompt_en": "a tense quiet moment in an Indian village, realistic photo"}])
    script = validate_script(dict(meta, scenes=best), min_scenes=1)
    log(f"story written in one piece: {word_count(script)} words, {len(script['scenes'])} scenes")
    return script


def remove_repeats(script):
    """Removes later scenes that only tell again what an earlier scene already told."""
    scenes = script["scenes"]
    listing = "\n".join(f"{i}: {sc['narration_hi']}" for i, sc in enumerate(scenes))
    try:
        out = gemini_json("This is one Hindi story, scene by scene. Some later scenes (or whole stretches) may tell the SAME events again in other words. "
                          "List the numbers of the later scenes that add no new information. The opening hook may preview the story: do not list a later full telling of it. "
                          'Return ONLY JSON {"remove": [numbers]}.\n' + listing, 0.0)
        hook = hook_scenes(scenes)
        drop = {int(i) for i in out.get("remove", []) if hook <= int(i) < len(scenes)}
        if drop and len(drop) <= len(scenes) * 0.6:
            log(f"removed {len(drop)} scenes that repeated the story")
            script["scenes"] = [sc for i, sc in enumerate(scenes) if i not in drop]
    except Exception as e:  # noqa
        log("repeat check failed:", str(e)[:100])
    return script


def fit_words(script, words, facts):
    """The length is settled HERE, in text, so that the voice has to be made only once."""
    for _ in range(3):
        have = word_count(script)
        if abs(have - words) <= words * 0.05:
            break
        log(f"script has {have} words, needs ~{words}: adjusting the text")
        script = resize_script(script, words, facts)
        if word_count(script) == have:
            break
    return script


def rescale_script(script, target_words):
    cur = word_count(script)
    prompt = (f"Rewrite this Hindi true-story script so total narration is about {target_words} words "
              f"(now {cur}). {'Trim less important details' if target_words < cur else 'Add more real detail from the sources, never invent facts'}. "
              "Keep the hook, structure, rules, shots (text_hi parts must still add up to narration_hi) and the exact JSON shape (add or remove whole scenes if needed). Return ONLY JSON.\n"
              + json.dumps(script, ensure_ascii=False))
    return validate_script(gemini_json(prompt, 0.4))


def tts_one(text, out_path):
    """Edge neural voice (free, always available). Plain voice, only the speed (rate) is set."""
    import edge_tts
    rate = _edge_rate()

    async def go():
        await edge_tts.Communicate(text, VOICE, rate=rate, pitch="-6Hz").save(str(out_path))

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


_tts_model = [None]   # the speech model of this video: a second model sounds like another voice


_TTS_BAD = {}   # text -> how often Gemini gave a broken recording for it


def tts_gemini(text, out_path):
    """A piece that comes out broken is asked again with another seed; the third time it is spoken in two halves."""
    sents = [x for x in re.split(r"(?<=[।?!])\s+", text.strip()) if x]
    if _TTS_BAD.get(text, 0) >= 2 and len(sents) > 1:
        halves = []
        for n, part in enumerate((sents[:len(sents) // 2], sents[len(sents) // 2:])):
            p = Path(f"{out_path}.half{n}.wav")
            _tts_gemini_once(" ".join(part), p)
            halves.append(p)
        joined = Path(str(out_path) + ".join.wav")
        run(["ffmpeg", "-y", "-i", halves[0], "-i", halves[1], "-filter_complex", "[0:a][1:a]concat=n=2:v=0:a=1[a]", "-map", "[a]", joined])
        joined.replace(out_path)
        return
    _tts_gemini_once(text, out_path)


HOOK_STYLE = os.environ.get("HOOK_STYLE") or (
    "Speak as ONE single male Hindi storyteller, the same voice as the rest of the video. This is the OPENING HOOK of a gripping true story: "
    "energetic, urgent and confident at a NORMAL speaking speed (do not rush), like a top Indian YouTube creator grabbing the viewer. Keep the sentences flowing "
    "with only tiny pauses; rising, curious intonation at the end of sentences. No shouting")
HOOK_TEXT = [""]
HOOK_N = [0]


def is_hook_text(text):
    key = " ".join(re.findall(r"[\u0900-\u097f]+", text)[:5])
    return bool(key) and key in HOOK_TEXT[0]


def _tts_gemini_once(text, out_path):
    """Gemini speech (more natural, free tier has a small quota). Raises on any problem."""
    if not GEMINI_KEY:
        raise RuntimeError("no GEMINI_API_KEY")
    gap = time.time() - _tts_last[0]
    if gap < GEMINI_TTS_GAP:
        time.sleep(GEMINI_TTS_GAP - gap)
    style = HOOK_STYLE if is_hook_text(text) else VOICE_STYLE
    prompt = f"{style}. Only very short pauses at commas and full stops. Read this Hindi script: {text}"
    body = {"contents": [{"parts": [{"text": prompt}]}],
            "generationConfig": {"responseModalities": ["AUDIO"], "temperature": 0.4, "seed": 7 + 31 * _TTS_BAD.get(text, 0),
                                 "speechConfig": {"voiceConfig": {"prebuiltVoiceConfig": {"voiceName": GEMINI_VOICE}}}}}
    last = None
    for model in ([_tts_model[0]] if _tts_model[0] else GEMINI_TTS_MODELS):
        for attempt in range(3):
            _tts_last[0] = time.time()
            try:
                r = requests.post(f"{GBASE}/models/{model}:generateContent",
                                  headers={"x-goog-api-key": gkey()}, json=body, timeout=max(180, int(len(text.split()) * 0.6)))   # a long take needs long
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
                cand = r.json()["candidates"][0]
                if cand.get("finishReason") not in (None, "STOP"):     # cut off: words would be missing
                    _TTS_BAD[text] = _TTS_BAD.get(text, 0) + 1
                    raise ValueError("audio was cut off")
                part = cand["content"]["parts"][0]["inlineData"]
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
            # judged WITHOUT the silence: long empty stretches are cut later anyway
            spoken = Path(str(out_path) + ".spoken.wav")
            run(["ffmpeg", "-y", "-i", out_path, "-af", "silenceremove=start_periods=1:start_threshold=-45dB:stop_periods=-1:stop_duration=0.5:stop_threshold=-45dB:stop_silence=0.3", spoken])
            spw = ffprobe_dur(spoken) / max(1, len(text.split()))
            spoken.unlink(missing_ok=True)
            if not ((0.235 if len(text.split()) > 500 else 0.22) <= spw <= 1.2):
                _TTS_BAD[text] = _TTS_BAD.get(text, 0) + 1
                raise RuntimeError(f"Gemini voice length looks wrong ({spw:.2f}s/word)")
            _tts_model[0] = model
            return
    raise RuntimeError(f"Gemini TTS failed: {last}")


def match_loudness(wav, target=-20.0):
    """One constant gain per spoken piece, so that no piece sounds nearer or farther than the others."""
    r = subprocess.run(["ffmpeg", "-hide_banner", "-nostats", "-i", str(wav), "-af", "loudnorm=print_format=json", "-f", "null", "-"], capture_output=True, text=True)
    m = re.search(r'"input_i"\s*:\s*"(-?[0-9.]+)"', r.stderr)
    if m:
        out = Path(str(wav) + ".lv.wav")
        run(["ffmpeg", "-y", "-i", wav, "-af", f"volume={target - float(m.group(1)):.2f}dB,alimiter=limit=0.95:level=false", "-ar", "44100", "-c:a", "pcm_s16le", out])
        out.replace(wav)


def _voice_profile(x, rate=44100):
    """(median pitch in Hz, average spectrum in bands) of a piece of speech."""
    np = _np()
    n = 2048
    fr = x[:len(x) - len(x) % n].reshape(-1, n)
    if not len(fr):
        return 0.0, None
    e = np.sqrt((fr ** 2).mean(axis=1))
    fr = fr[e > 0.4 * np.percentile(e, 80)]
    spec = np.abs(np.fft.rfft(fr * np.hanning(n), axis=1)) ** 2
    edges = (np.array([80, 160, 300, 600, 1000, 1800, 3000, 5000, 8000, 12000]) * n / rate).astype(int)
    bands = np.array([10 * np.log10(spec[:, a:b].mean() + 1e-9) for a, b in zip(edges[:-1], edges[1:])])
    ac = np.fft.irfft(np.abs(np.fft.rfft(fr, 2 * n, axis=1)) ** 2, axis=1)[:, :n]
    lo, hi = rate // 260, rate // 70
    lag = lo + ac[:, lo:hi].argmax(axis=1)
    voiced = ac[np.arange(len(ac)), lag] > 0.35 * ac[:, 0]
    return (float(np.median(rate / lag[voiced])) if voiced.sum() > 5 else 0.0), bands - bands.mean()


def match_voice(path, ref, is_story):
    """Only a gentle tone correction towards the first story piece (no pitch shifting: that sounds robotic)."""
    np = _np()
    try:
        x = np.frombuffer(subprocess.run(["ffmpeg", "-v", "error", "-i", str(path), "-f", "s16le", "-ac", "1", "-ar", "44100", "-"],
                                         capture_output=True, check=True).stdout, np.int16).astype(np.float32)
        _f0, bands = _voice_profile(x)
        if bands is None:
            return
        if "bands" not in ref:
            if is_story:
                ref["bands"] = bands
            return
        gain = np.clip(ref["bands"] - bands, -2.5, 2.5)
        freq = np.fft.rfftfreq(len(x), 1 / 44100)
        y = np.fft.irfft(np.fft.rfft(x) * 10 ** (np.interp(freq, [113, 219, 424, 775, 1342, 2324, 3873, 6325, 9800], gain) / 20), len(x))
        subprocess.run(["ffmpeg", "-v", "error", "-y", "-f", "s16le", "-ac", "1", "-ar", "44100", "-i", "-", "-c:a", "pcm_s16le", "-f", "wav", str(path)],
                       input=np.clip(y, -32767, 32767).astype(np.int16).tobytes(), check=True)
    except Exception as e:  # noqa
        log("voice piece could not be matched:", type(e).__name__, str(e)[:80])


def make_voice(scenes, tdir, synth=None, chunk_words=60, post_tempo=1.0, raw=False):
    """The narration is spoken piece by piece (whole sentences, same voice, same settings) and the pieces are joined with a short natural silence.
    raw=True (Chatterbox): the sound is not processed at all. Otherwise long silences are shortened and the speed is set here:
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
    split = []       # the hook has its own delivery: it never shares a piece with the story
    for idxs in chunks:
        a_ = [k for k in idxs if sents[k][0] < HOOK_N[0]]
        b_ = [k for k in idxs if sents[k][0] >= HOOK_N[0]]
        split += [g for g in (a_, b_) if g]
    chunks, voice_ref = split, {}
    gap, tail = tdir / "gap.wav", tdir / "tail.wav"
    for p_, d_ in ((gap, VOICE_GAP), (tail, 0.8)):
        run(["ffmpeg", "-y", "-f", "lavfi", "-i", "anullsrc=r=44100:cl=mono", "-t", f"{d_:.3f}", "-c:a", "pcm_s16le", p_])
    # cut only the empty padding the TTS engines put before / after the speech (a small margin of silence is kept)
    trim = "silenceremove=start_periods=1:start_threshold=-48dB:start_silence=0.06"
    parts, cuts, t = [], [], 0.0  # cuts[k-1] = absolute time of the boundary between sentence k-1 and k
    ci = -1
    while ci + 1 < len(chunks):
        ci += 1
        idxs = chunks[ci]
        text = " ".join(sents[k][3] for k in idxs)
        nwords = max(1, len(text.split()))
        wav = tdir / f"c{ci:03d}.wav"
        last_err = None
        big = len(idxs) > 1 and nwords > 250 and synth is tts_gemini
        for attempt in range(2 if big else 3):
            try:
                src = tdir / f"c{ci:03d}.src"
                synth(text, src)
                af = f"{trim},areverse,{trim},areverse"
                # long pauses inside a piece (between sentences) are shortened to MAX_PAUSE; done before the sentence times are measured
                af += f",silenceremove=stop_periods=-1:stop_duration={MAX_PAUSE}:stop_threshold=-40dB:stop_silence={MAX_PAUSE}"
                if raw:   # only the empty padding at both ends goes; pauses and sound stay as spoken
                    af = f"{trim},areverse,{trim},areverse"
                if abs(post_tempo - 1.0) > 0.005:
                    af += f",atempo={post_tempo:.4f}"
                # level the piece FIRST: the silence limit (-40 dB) would otherwise cut the speech of a quiet, calm voice
                pre = tdir / f"c{ci:03d}.pre.wav"
                run(["ffmpeg", "-y", "-i", src, "-ar", "44100", "-ac", "1", "-c:a", "pcm_s16le", pre])
                if not raw:
                    match_loudness(pre)
                run(["ffmpeg", "-y", "-i", pre, "-af", af, "-c:a", "pcm_s16le", wav])
                d = ffprobe_dur(wav)
                if d < 0.6 * ffprobe_dur(pre) / post_tempo:  # too much was cut away: keep the pauses rather than lose words
                    log(f"voice piece {ci + 1}: pause shortening cut too much, keeping the piece as spoken")
                    plain = f"atempo={post_tempo:.4f}" if abs(post_tempo - 1.0) > 0.005 else "anull"
                    run(["ffmpeg", "-y", "-i", pre, "-af", plain, "-c:a", "pcm_s16le", wav])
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
            if big:       # one take did not work: two halves instead of giving up the voice
                log(f"the long voice piece failed, it is spoken in two halves: {str(last_err)[:100]}")
                chunks[ci:ci + 1] = [idxs[:len(idxs) // 2], idxs[len(idxs) // 2:]]
                ci -= 1
                continue
            raise RuntimeError(f"voice piece {ci + 1}/{len(chunks)} could not be made: {last_err}")
        if not raw:
            match_voice(wav, voice_ref, is_story=bool(idxs) and sents[idxs[0]][0] >= HOOK_N[0])
            match_loudness(wav)
        d = ffprobe_dur(wav)
        loc = []
        if len(idxs) > 1:
            weights = [max(1, sum(len(w) + 1 for w in hindi_numbers(sents[k][3]).split())) for k in idxs]
            heard = wav
            if raw:   # pauses are searched on a levelled COPY; the voice itself is not touched
                heard = tdir / f"c{ci:03d}.find.wav"
                shutil.copyfile(wav, heard)
                match_loudness(heard)
            sil = [x for x in detect_silences(heard) if 0.15 < x[0] and x[1] < d - 0.1]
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
            wl = [max(2.0, len(hindi_numbers(w)) + 1.0) for w in txt.split()]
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


HOOK_SPEED = float(os.environ.get("HOOK_SPEED") or "1.0")   # the hook alone is spoken this much faster than the rest


def tighten_hook(voice, scenes, n):
    """Cuts the silences between the sentences of the hook (about 0.06 s stays) and moves the timings with them."""
    np = _np()
    raw = subprocess.run(["ffmpeg", "-v", "error", "-i", str(voice), "-f", "s16le", "-ac", "1", "-ar", "44100", "-"], capture_output=True).stdout
    x = np.frombuffer(raw, np.int16).copy()
    rate, step = 44100, 441
    end = min(len(x), int(sum(sc["dur"] for sc in scenes[:n]) * rate))
    frames = x[:end - end % step].astype(np.float32).reshape(-1, step)
    if not len(frames):
        return voice
    rms = np.sqrt((frames ** 2).mean(axis=1))
    quiet = rms < max(120.0, 0.06 * float(np.percentile(rms, 90)))
    keep = np.ones(len(x), bool)
    i = 0
    while i < len(quiet):
        j = i
        while j < len(quiet) and quiet[j] == quiet[i]:
            j += 1
        if quiet[i] and (j - i) * step > 0.20 * rate:
            keep[i * step + int(0.07 * rate):j * step - int(0.07 * rate)] = False
        i = j
    kept = np.concatenate([[0], np.cumsum(keep)])

    def moved(t):
        return float(kept[min(len(x), max(0, int(round(t * rate))))]) / rate
    start = 0.0
    for sc in scenes[:n]:
        dur = sc["dur"]
        new0 = moved(start)

        def rel(v, s0=start, n0=new0):
            return moved(s0 + v) - n0
        sc["dur"] = rel(dur)
        if sc.get("speech_dur"):
            sc["speech_dur"] = rel(sc["speech_dur"])
        if sc.get("wt"):
            sc["wt"] = [(rel(a), rel(b)) for a, b in sc["wt"]]
        if sc.get("sent"):
            sc["sent"] = [(a, b, rel(s0_), rel(s1_)) for a, b, s0_, s1_ in sc["sent"]]
        start += dur
    out = Path(voice).with_name("voice_tight.wav")
    subprocess.run(["ffmpeg", "-v", "error", "-y", "-f", "s16le", "-ac", "1", "-ar", "44100", "-i", "-", "-c:a", "pcm_s16le", str(out)],
                   input=x[keep].tobytes(), check=True)
    log(f"hook pauses cut: {(len(x) - int(keep.sum())) / rate:.1f}s")
    return out


def speed_up_hook(voice, scenes):
    """Tempo change (same pitch) of the hook part of the narration only; every timing of the hook scenes moves with it."""
    n = hook_scenes(scenes) if len(scenes) > 1 else 0
    if not n:
        return voice
    try:
        voice = tighten_hook(voice, scenes, n)
    except Exception as e:  # noqa
        log("hook pauses could not be cut:", type(e).__name__, str(e)[:100])
    if abs(HOOK_SPEED - 1.0) < 0.001:
        return voice
    end = sum(sc["dur"] for sc in scenes[:n])
    out = Path(voice).with_name("voice_hook.wav")
    run(["ffmpeg", "-y", "-i", voice, "-filter_complex",
         f"[0:a]asplit[a][b];[a]atrim=0:{end:.4f},asetpts=PTS-STARTPTS,atempo={HOOK_SPEED}[h];"
         f"[b]atrim=start={end:.4f},asetpts=PTS-STARTPTS[r];[h][r]concat=n=2:v=0:a=1[o]", "-map", "[o]", "-c:a", "pcm_s16le", out])
    k = 1.0 / HOOK_SPEED
    for sc in scenes[:n]:
        sc["dur"] *= k
        if sc.get("speech_dur"):
            sc["speech_dur"] *= k
        if sc.get("wt"):
            sc["wt"] = [(a * k, b * k) for a, b in sc["wt"]]
        if sc.get("sent"):
            sc["sent"] = [(a, b, s0 * k, s1 * k) for a, b, s0, s1 in sc["sent"]]
    log(f"hook voice x{HOOK_SPEED:.2f}: hook is now {end * k:.1f}s")
    return out


def _make_voice_chatterbox(scenes, tdir):
    """Exactly two takes: the whole hook (energetic) and the whole story. make_voice then times them like any other voice."""
    import chatterbox_voice
    groups = []
    for part in (scenes[:HOOK_N[0]], scenes[HOOK_N[0]:]):
        sents = []  # the same sentences make_voice builds, so the text of each take is identical
        for sc in part:
            wds = sc["narration_hi"].split()
            sents += [" ".join(wds[a:b]) for a, b in (sentence_ranges(wds) or [[0, len(wds)]])]
        if sents:
            groups.append(" ".join(sents))
    paths = chatterbox_voice.make_wavs(groups, WORK / "chatterbox", log=log, hooks=1 if HOOK_N[0] else 0)
    ready = dict(zip(groups, paths))
    return make_voice(scenes, tdir, synth=lambda text, out: shutil.copyfile(ready[text], out),
                      chunk_words=10 ** 9, post_tempo=VOICE_SPEED, raw=True)


def make_voice_auto(scenes, tdir):
    HOOK_N[0] = hook_scenes(scenes) if len(scenes) > 1 else 0
    HOOK_TEXT[0] = " ".join(" ".join(re.findall(r"[\u0900-\u097f]+", sc["narration_hi"])) for sc in scenes[:hook_scenes(scenes)])
    voice = _make_voice_raw(scenes, tdir)
    return voice if TTS_PROVIDER == "chatterbox" else speed_up_hook(voice, scenes)


def _make_voice_raw(scenes, tdir):
    """Natural Gemini voice if the free quota allows, otherwise the Edge voice for the WHOLE video."""
    if TTS_PROVIDER == "chatterbox":  # no fallback: the video is never made with another voice
        v = _make_voice_chatterbox(scenes, tdir)
        VOICE_USED[0] = "chatterbox"
        return v
    VOICE_USED[0] = "edge"
    if TTS_PROVIDER in ("auto", "gemini") and GEMINI_KEY:
        for model in GEMINI_TTS_MODELS:
            _tts_model[0] = model
            _KEYS["dead"].clear()
            try:
                v = make_voice(scenes, tdir, synth=tts_gemini, chunk_words=400,   # very long takes turn flat and robotic
                                 post_tempo=VOICE_SPEED)
                VOICE_USED[0] = "gemini " + GEMINI_VOICE
                return v
            except Exception as e:  # noqa
                VOICE_USED[0] = "edge (Gemini voice failed: " + str(e)[:140] + ")"
                log(f"Gemini voice failed with {model}; the whole voice is made again:", e)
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
            tts_gemini(sample, p)
            run(["ffmpeg", "-y", "-i", p, "-b:a", "128k", d / f"{nm}.mp3"])
            tg_send_file(d / f"{nm}.mp3", "audio", f"Gemini voice: {nm}")
            sent.append(nm)
        except Exception as e:  # noqa
            bad.append(f"{nm} ({str(e)[:60]})")
    try:
        tts_one(sample, d / "edge.mp3")
        tg_send_file(d / "edge.mp3", "audio", "Edge voice: Madhur (backup)")
    except Exception as e:  # noqa
        bad.append("edge")
    notify("Awaaz ke namune bhej diye.\nPasand wali awaaz ka naam (jaise Orus) GitHub -> Settings -> Secrets and variables -> "
           "Actions -> Variables -> New variable: naam GEMINI_VOICE, value wahi naam.\n" + ("Nahi ban saki: " + ", ".join(bad) if bad else ""))


FONT_NAMES = {
    "label": ["Mukta-ExtraBold.ttf", "Hind-Bold.ttf", "Mukta-Bold.ttf"],
    "thumb": ["Mukta-ExtraBold.ttf", "Hind-Bold.ttf", "Mukta-Bold.ttf"],
    "cond": ["BebasNeue-Regular.ttf", "Anton-Regular.ttf", "Khand-Bold.ttf"],
}


SYS_ROLE = {  # Latin-only fallback when the nicer font could not be downloaded
    "cond": ["/usr/share/fonts/truetype/dejavu/DejaVuSansCondensed-Bold.ttf", "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"],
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


def load_font(size, role="thumb"):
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


def phone_finish(path):
    """Takes away the glossy AI look: a little less colour and contrast, softer detail and fine sensor grain."""
    try:
        np = _np()
        with Image.open(path) as f:
            im = f.convert("RGB")
        im = ImageEnhance.Contrast(ImageEnhance.Color(im).enhance(0.88)).enhance(0.95).filter(ImageFilter.GaussianBlur(0.6))
        a = np.asarray(im, np.float32)
        grain = np.random.default_rng(im.width).normal(0, 4.5, a.shape[:2])[..., None]
        Image.fromarray(np.clip(a + grain, 0, 255).astype(np.uint8)).save(path, quality=92)
    except Exception as e:  # noqa
        log("  photo finish failed:", type(e).__name__)


def img_cloudflare(prompt, out, size=(1920, 1080), dims=None):
    if not CF_ACCOUNTS or CF_STATE["dead"]:
        return False
    for a in range(3 + len(CF_ACCOUNTS)):
        acc, tok = CF_ACCOUNTS[min(CF_STATE["i"], len(CF_ACCOUNTS) - 1)]
        url = f"https://api.cloudflare.com/client/v4/accounts/{acc}/ai/run/@cf/black-forest-labs/flux-1-schnell"
        hdr = {"Authorization": f"Bearer {tok}"}
        try:
            payload = {"prompt": prompt[:2000], "steps": int(os.environ.get("CF_STEPS") or "3")}  # 3 instead of 4: fewer neurons, more pictures per day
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
            phone_finish(out)
            return True
        b64 = (r.json().get("result") or {}).get("image")
        if not b64:
            note_fail("cloudflare", "no image in reply")
            return False
        fit_image(base64.b64decode(b64), out, size)
        phone_finish(out)
        return True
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


VERIFY = {"n": 0, "off": os.environ.get("VERIFY_IMAGES", "0") == "0", "no": 0, "slow": 0}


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
                                                                  "orientation": "horizontal", "min_width": 1000, "safesearch": "true",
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


HORDE = {"n": 0, "fail": 0}
HORDE_API = "https://aihorde.net/api/v2/generate"


def detail_score(raw_bytes):
    """How much fine detail a picture has (variance of the Laplacian at 512 px width): a blurred / washed-out picture gives a very small number."""
    import io
    np = _np()
    with Image.open(io.BytesIO(raw_bytes)) as f:
        g = f.convert("L")
    a = np.asarray(g.resize((512, max(2, g.height * 512 // g.width)), Image.LANCZOS), np.float32)
    lap = a[:-2, 1:-1] + a[2:, 1:-1] + a[1:-1, :-2] + a[1:-1, 2:] - 4 * a[1:-1, 1:-1]
    return float(lap.var())


def img_horde(prompt, out, size):
    """Free community GPUs (AI Horde): used when Cloudflare cannot make the picture, before the slow local model. Switches itself off after 3 failures in a row."""
    if os.environ.get("HORDE", "1") == "0" or HORDE["fail"] >= 3 or HORDE["n"] >= int(os.environ.get("HORDE_MAX") or "150") or elapsed_min() > 120:
        return False
    hdr = {"apikey": os.environ.get("HORDE_API_KEY") or "0000000000", "Client-Agent": "story-video-bot:1.0:github"}
    body = {"prompt": prompt[:1000], "models": [os.environ.get("HORDE_MODEL") or "Flux.1-Schnell fp8 (Compact)"],
            "params": {"width": 1024, "height": 576, "steps": 4, "cfg_scale": 1, "sampler_name": "k_euler", "n": 1},
            "nsfw": False, "censor_nsfw": True, "r2": True}
    rid, why = None, "timed out in the queue"
    try:
        r = requests.post(HORDE_API + "/async", headers=hdr, json=body, timeout=30)
        rid = r.json().get("id") if r.ok else None
        if not rid:
            why = f"HTTP {r.status_code} {r.text[:150]}"
        end = time.time() + float(os.environ.get("HORDE_WAIT") or "90")
        while rid and time.time() < end:
            time.sleep(4)
            c = requests.get(f"{HORDE_API}/check/{rid}", headers=hdr, timeout=30).json()
            if c.get("faulted") or c.get("is_possible") is False:
                why = "no worker can make it"
                break
            if c.get("done"):
                g = requests.get(f"{HORDE_API}/status/{rid}", headers=hdr, timeout=30).json()["generations"][0]
                if g.get("censored"):
                    why = "picture was censored"
                    break
                img = requests.get(g["img"], timeout=60)
                img.raise_for_status()
                sharp = detail_score(img.content)
                log(f"AI Horde picture: sharpness {sharp:.0f}, model {g.get('model')}, worker {g.get('worker_name')}")
                if sharp < float(os.environ.get("HORDE_MIN_SHARP") or "50"):
                    why = f"blurred picture (sharpness {sharp:.0f})"
                    break
                fit_image(img.content, out, size)  # no phone_finish here: it softens, and these pictures are soft already
                HORDE["n"] += 1
                HORDE["fail"] = 0
                return True
    except Exception as e:  # noqa
        why = f"{type(e).__name__}: {str(e)[:120]}"
    if rid:  # do not leave an abandoned request in the shared queue
        try:
            requests.delete(f"{HORDE_API}/status/{rid}", headers=hdr, timeout=15)
        except requests.RequestException:
            pass
    HORDE["fail"] += 1
    note_fail("ai-horde", why)
    log("AI Horde picture failed:", why)
    return False


POLLI = {"n": 0, "fail": 0, "last": 0.0, "nokey": False}


def img_pollinations(prompt, out, size):
    """Third source (after Cloudflare and AI Horde). With POLLINATIONS_API_KEY: gen.pollinations.ai. Without a key (or when the key has no credit left):
    the old free address, one picture per 45 s, WITH a small Pollinations logo in a corner."""
    if os.environ.get("POLLINATIONS", "1") == "0" or POLLI["fail"] >= 3 or POLLI["n"] >= int(os.environ.get("POLLINATIONS_MAX") or "60") or elapsed_min() > 120:
        return False
    key = "" if POLLI["nokey"] else os.environ.get("POLLINATIONS_API_KEY", "").strip()
    text = quote(prompt[:700], safe="")
    params = {"width": 1024, "height": 576, "seed": random.randint(1, 10 ** 9), "safe": "true"}
    why = "no picture"
    for attempt in (1, 2):
        try:
            if key:
                r = requests.get(f"https://gen.pollinations.ai/image/{text}", headers={"Authorization": f"Bearer {key}"},
                                 params=dict(params, model="flux"), timeout=120)
                if r.status_code in (401, 402, 403):  # wrong key / credit used up: the keyless address for the rest of the run
                    log(f"Pollinations key refused (HTTP {r.status_code}): continuing without key")
                    POLLI["nokey"], key = True, ""
                    continue
            else:
                time.sleep(max(0.0, POLLI["last"] + 46 - time.time()))
                POLLI["last"] = time.time()
                r = requests.get(f"https://image.pollinations.ai/prompt/{text}", params=params, timeout=120)
            if r.ok and r.headers.get("content-type", "").startswith("image"):
                fit_image(r.content, out, size)
                phone_finish(out)
                POLLI["n"] += 1
                POLLI["fail"] = 0
                return True
            why = f"HTTP {r.status_code}"
            if r.status_code not in (402, 429):
                break
        except Exception as e:  # noqa  (the address holds the prompt: only the error type is logged)
            why = type(e).__name__
    POLLI["fail"] += 1
    note_fail("pollinations", why)
    log("Pollinations picture failed:", why)
    return False


def img_local_sd(prompt, out, size):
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
        w, h = 768, 432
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


PHOTO_CREDIT = {}   # picture path -> where it came from (shown on the overlay)
AI_CREDIT = "AI generated image"


def commons_credit(file_url):
    """"Wikimedia Commons · author · licence" of a Commons file, or "" when its licence is not free / unknown."""
    try:
        name = unquote(file_url.split("?")[0].split("/")[-2 if "/thumb/" in file_url else -1])
        r = requests.get("https://commons.wikimedia.org/w/api.php", headers=WIKI_UA, timeout=20, params={
            "action": "query", "format": "json", "titles": "File:" + name, "prop": "imageinfo", "iiprop": "extmetadata"}).json()
        meta = (next(iter(r["query"]["pages"].values())).get("imageinfo") or [{}])[0].get("extmetadata", {})
        if not _lic_ok(meta):
            return ""
        who = _strip_html(meta.get("Artist", {}).get("value"))[:30]
        return " · ".join(x for x in ("Wikimedia Commons", who, meta.get("LicenseShortName", {}).get("value", "")) if x)
    except Exception:  # noqa
        return ""


def free_photo(query, out, size=(1920, 1080), person=False):
    """A free-licence photo from the internet for an overlay. Returns its credit line, or "".
    person=True: a NAMED person, only a Commons file whose title has the full name (never a stranger)."""
    q = norm_words(query)
    if not q:
        return ""
    need = len(q) if person else max(1, len(q) - (len(q) > 2))

    def save(url, credit, page):
        data = requests.get(url, headers=WIKI_UA, timeout=60).content
        fit_image(data, out, size)
        IMG_CREDITS.append(f"{query}: {credit} {page}".strip())
        PHOTO_CREDIT[str(out)] = credit
        return credit
    try:
        r = requests.get("https://commons.wikimedia.org/w/api.php", headers=WIKI_UA, timeout=25, params={
            "action": "query", "format": "json", "generator": "search", "gsrsearch": query + " filetype:bitmap", "gsrnamespace": 6, "gsrlimit": 15,
            "prop": "imageinfo", "iiprop": "url|extmetadata|mime|size", "iiurlwidth": 1920}).json()
        for pg in sorted((r.get("query") or {}).get("pages", {}).values(), key=lambda x: x.get("index", 99)):
            ii, title = (pg.get("imageinfo") or [{}])[0], pg.get("title", "")
            meta = ii.get("extmetadata", {})
            if (ii.get("mime") not in ("image/jpeg", "image/png") or (ii.get("width") or 0) < 800 or not _lic_ok(meta)
                    or len(q & norm_words(title)) < need or any(b in title.lower() for b in BAD_TITLE) or unreal(title, query)):
                continue
            who = _strip_html(meta.get("Artist", {}).get("value"))[:30]
            credit = " · ".join(x for x in ("Wikimedia Commons", who, meta.get("LicenseShortName", {}).get("value", "")) if x)
            return save(ii.get("thumburl") or ii.get("url"), credit, ii.get("descriptionurl", ""))
    except Exception as e:  # noqa
        log("  free photo (commons) failed:", type(e).__name__)
    if person:
        return ""
    try:   # Openverse: openly licensed pictures; only licences that allow commercial use and editing
        r = requests.get("https://api.openverse.org/v1/images/", headers=WIKI_UA, timeout=25,
                         params={"q": query, "license": "cc0,pdm,by,by-sa", "category": "photograph", "page_size": 15}).json()
        for h in r.get("results") or []:
            words = norm_words((h.get("title") or "") + " " + " ".join(t.get("name", "") for t in h.get("tags") or []))
            if len(q & words) < need or (h.get("width") or 0) < 800 or unreal(h.get("title") or "", query):
                continue
            lic = "CC0 / Public domain" if h.get("license") in ("cc0", "pdm") else f"CC {str(h.get('license')).upper()} {h.get('license_version') or ''}".strip()
            credit = " · ".join(x for x in (str(h.get("source") or "Openverse").title(), str(h.get("creator") or "")[:30], lic) if x)
            try:
                return save(h["url"], credit, h.get("foreign_landing_url") or "")
            except Exception:  # noqa
                continue
    except Exception as e:  # noqa
        log("  free photo (openverse) failed:", type(e).__name__)
    for name, fn in (("Pixabay", pixabay_photo), ("Pexels", pexels_photo)):
        try:
            if fn(query, out, size):
                PHOTO_CREDIT[str(out)] = f"{name} · free licence"
                IMG_CREDITS.append(f"{query}: {name}")
                return PHOTO_CREDIT[str(out)]
        except Exception as e:  # noqa
            log(f"  free photo ({name}) failed:", type(e).__name__)
    return ""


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
            if lic == "see Wikipedia":   # a Wikipedia lead image can be non-free: only Commons files with a free licence are used
                credit = commons_credit(url) if "/wikipedia/commons/" in url else ""
                if not credit:
                    continue
            else:
                credit = " · ".join(x for x in ("Wikimedia Commons", author[:30], lic) if x)
            fit_image(data, out, size)
            PHOTO_CREDIT[str(out)] = credit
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


def gen_image(prompt, out, kind="photo", query="", entity="", ai_only=False, refs=()):
    if ai_only:  # true-story cast pictures: AI only, built from the story bible (see CAST)
        return gen_image_cast(prompt, out, refs)
    prompt = with_nationality(prompt)
    query, entity = english_search(query), english_search(entity)
    suffix = {"photo": STYLE_PHOTO, "thumb": STYLE_THUMB}[kind]
    size = (1920, 1080)
    full = f"{prompt}, {suffix}, {ANATOMY}"
    ai = [("cloudflare", lambda: img_cloudflare(full, out, size, (1344, 756))),
          ("horde", lambda: img_horde(full, out, size)),
          ("pollinations", lambda: img_pollinations(full, out, size))]
    chain = list(ai)
    rq = query or query_from_prompt(prompt)
    if rq and os.environ.get("REAL_PHOTOS") != "0":
        # REAL free picture of the exact subject first: the named place/animal/thing from Wikipedia & Commons, then stock photos; AI is the last resort
        real = []
        if os.environ.get("REAL_WIKI", "1") != "0" and kind == "photo":
            real.append(("wikimedia", lambda: wiki_real_photo(entity or rq, out, size)))
        if PIXABAY_KEY:
            real.append(("pixabay", lambda: pixabay_photo(rq, out, size)))
        if kind == "photo":
            real.append(("pexels-real", lambda: pexels_photo(rq, out, size)))
        chain = real + ai if os.environ.get("REAL_PHOTOS") == "1" else ai + real
    chain.append(("local-sd", lambda: img_local_sd(prompt.split(", no text")[0] + ", " + {"photo": "a real smartphone photo, natural light, real skin texture",
                                                  "thumb": "ultra dramatic hero shot, vivid, highly detailed"}[kind], out, size)))
    if PIXABAY_KEY:  # last resort when the AI quota is used up: a real photo of the main thing in the prompt
        chain.append(("pixabay-fallback", lambda: pixabay_photo(rq, out, size, kind)))
    chain.append(("pexels-photo", lambda: pexels_photo(prompt[:60], out, size)))
    subj = entity or rq
    for name, fn in chain:
        try:
            if fn() and Path(out).exists():
                if name in ("wikimedia", "pexels-real") and kind == "photo" and not verify_image(out, subj):
                    Path(out).unlink(missing_ok=True)
                    continue
                if name != "wikimedia":
                    PHOTO_CREDIT[str(out)] = AI_CREDIT if name in ("cloudflare", "horde", "pollinations", "local-sd") else ("Pixabay" if "pixabay" in name else "Pexels") + " · free licence"
                return True
        except Exception as e:  # noqa
            note_fail(name, type(e).__name__)
            log(f"  image source {name} failed: {type(e).__name__}: {str(e)[:120]}")
    return False


SR = 44100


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
# every background music is dramatic (dark strings, epic, choir, pulse, bhairav flute, sitar, folk). It is composed (synthesized) by the bot itself: original, so no copyright claim is possible.
DRAMATIC_STYLES = ["dark_strings", "cinematic_epic", "choir_mystery", "pulse_tension", "bhairav_flute", "sitar_dusk", "folk_pluck"]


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
    pool = [k for k in DRAMATIC_STYLES if k in MUSIC_STYLES]      # ONLY dramatic styles are ever chosen
    cands = [k for k in pool if mood in MUSIC_STYLES[k]["tags"]] or pool
    fresh = [k for k in cands if k not in recent[-3:]] or [k for k in pool if k not in recent[-3:]] or cands
    k = random.choice(fresh)
    try:
        STATE.mkdir(parents=True, exist_ok=True)
        f.write_text(json.dumps((recent + [k])[-8:]))
    except Exception:  # noqa
        pass
    return k


def make_music(duration, out, mood="wonder", style=None):
    """Original music: one of 13 styles (Indian flute / sitar / tabla, strings, choir, glass, piano, marimba, drone...), different every video."""
    np = _np()
    style = style or pick_music_style(mood)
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
    # the drama layer (all styles): a deep sub drone, a heavy hit on every chord change and a slow riser into every fourth chord
    tt_ = np.arange(n, dtype=np.float32) / SR
    sub = (np.sin(2 * np.pi * midi_hz(root - 24) * tt_) + 0.35 * np.sin(2 * np.pi * midi_hz(root - 12) * tt_)) * (0.55 + 0.45 * np.sin(2 * np.pi * tt_ / (chord_len * 2)) ** 2)
    buf += sub.astype(np.float32) * 0.10
    boom = sfx_impact(0.5, 1.6)
    t0, k = chord_len, 1
    while t0 < total - 1:
        add(boom, t0, 0.55 if k % 4 else 0.85)
        if k % 4 == 3:       # the riser before the big hit
            rl = int(min(chord_len, 6.0) * SR)
            rt = np.arange(rl, dtype=np.float32) / SR
            ris = _filt(np.random.randn(rl).astype(np.float32), "bp", (300, 2500)) * (rt / (rl / SR)) ** 2.2
            ris += np.sin(2 * np.pi * np.cumsum(120 + 500 * (rt / (rl / SR)) ** 2) / SR) * (rt / (rl / SR)) ** 2 * 0.5
            add(ris.astype(np.float32), t0 + chord_len - rl / SR, 0.22)
        t0 += chord_len
        k += 1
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


def _dom(url):
    try:
        from urllib.parse import urlparse
        d = urlparse(url).netloc.lower()
        return d[4:] if d.startswith("www.") else d
    except Exception:  # noqa
        return ""


def ensure_sources(topic):
    """Runs after collect_sources: never leave a video without real source text."""
    if len(SRC_PARAS) >= 6:
        return
    try:
        qs = []
        if GEMINI_KEY:
            out = gemini_json_opt(f"Topic / story: {topic}\nGive 4 short ENGLISH Wikipedia search phrases (people, places, events, studies, concepts) that document the real facts of this. "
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


DISCLAIMER_SEC = float(os.environ.get("DISCLAIMER_SEC") or "2")   # 0 = no disclaimer
DISCLAIMER_TEXT = os.environ.get("DISCLAIMER_TEXT") or (
    "This video is made only for information and awareness. It is based on news reports, public records and the sources listed. "
    "Every accused person is innocent unless proven guilty by a court. "
    "We do not intend to defame any person, family, religion, caste, community or institution. "
    "We do not support any kind of crime or superstition. "
    "Some pictures are only for illustration and may be AI generated. Viewer discretion is advised.")


def hook_end(scenes):
    """Second at which the hook ends (after its last scene): the disclaimer goes here."""
    return sum(sc["dur"] for sc in scenes[:hook_scenes(scenes)])


def disclaimer_card(out):
    im = Image.new("RGB", (W, H), (0, 0, 0))
    d = ImageDraw.Draw(im)
    head, body = load_font(int(H * 0.11), "thumb"), load_font(int(H * 0.042), "thumb")
    d.text((W / 2, H * 0.15), "DISCLAIMER", font=head, fill=(225, 25, 35), anchor="mm")
    lines = wrap_text(d, DISCLAIMER_TEXT, body, int(W * 0.8))
    for i, line in enumerate(lines):
        d.text((W / 2, H * 0.31 + i * H * 0.075), line, font=body, fill=(255, 255, 255), anchor="mm")
    im.save(out)


def insert_disclaimer(video, at, tail=None):
    """Puts the black disclaimer card into the finished video at second `at`. On the card there is only a sound effect (no voice, no music)."""
    video = Path(video)
    card, hit, tmp = video.with_name("disclaimer.png"), video.with_name("disclaimer.wav"), video.with_name("with_disclaimer.mp4")
    disclaimer_card(card)
    write_wav(hit, sfx_impact(0.7, 1.6))
    D = DISCLAIMER_SEC
    if tail:      # the hook's suspense music goes on and fades away on the card
        mixed = video.with_name("disclaimer_mix.wav")
        run(["ffmpeg", "-y", "-i", hit, "-i", tail, "-filter_complex",
             f"[0:a]aresample=44100,apad,atrim=0:{D}[h];[1:a]aresample=44100,atrim={at:.3f}:{at + D:.3f},asetpts=PTS-STARTPTS,volume={MUSIC_VOLUME},"
             f"afade=t=out:st=0:d={D}[m];[h][m]amix=inputs=2:duration=first:normalize=0[o]", "-map", "[o]", "-ac", "2", mixed])
        hit = mixed
    af = "aresample=44100,aformat=channel_layouts=stereo"
    fc = (f"[0:v]split[a][b];[0:a]asplit[c][d];"
          f"[a]trim=0:{at:.3f},setpts=PTS-STARTPTS,fade=t=out:st={at - 0.3:.3f}:d=0.3,format=yuv420p,setsar=1[v0];"
          f"[c]atrim=0:{at:.3f},asetpts=PTS-STARTPTS,{af},afade=t=out:st={at - 0.12:.3f}:d=0.12[a0];"
          f"[1:v]scale={W}:{H},fps={FPS},trim=0:{D},setpts=PTS-STARTPTS,fade=t=in:d=0.12,fade=t=out:st={D - 0.15:.2f}:d=0.15,format=yuv420p,setsar=1[v1];"
          f"[2:a]{af},apad,atrim=0:{D},asetpts=PTS-STARTPTS[a1];"
          f"[b]trim=start={at:.3f},setpts=PTS-STARTPTS,fade=t=in:d=0.4,format=yuv420p,setsar=1[v2];"
          f"[d]atrim=start={at:.3f},asetpts=PTS-STARTPTS,{af},afade=t=in:d=0.12[a2];"
          f"[v0][a0][v1][a1][v2][a2]concat=n=3:v=1:a=1[v][au]")
    run(["ffmpeg", "-y", "-i", video, "-loop", "1", "-t", str(D), "-i", card, "-i", hit, "-filter_complex", fc, "-map", "[v]", "-map", "[au]",
         "-c:v", "libx264", "-preset", "veryfast", "-crf", "19", "-pix_fmt", "yuv420p"] + _COLOR + ["-c:a", "aac", "-b:a", "192k", "-movflags", "+faststart", tmp])
    tmp.replace(video)


def mux_final(silent, voice, music, out, max_mb=None, sfx=None, disclaimer_at=0.0):
    """Voice (only one constant gain) + quiet music that fades in at the start and out at the end. No ducking, no compressor, no processing of the voice."""
    dur = ffprobe_dur(voice)
    tail = None
    if disclaimer_at and DISCLAIMER_SEC > 0:
        try:
            used = MUSIC_USED[0]
            tail = Path(music).with_name("hook_music.wav")
            make_music(disclaimer_at + DISCLAIMER_SEC + 1, tail, "tense", style="dark_strings")
            MUSIC_USED[0] = used
            both = Path(music).with_name("music_with_hook.wav")
            run(["ffmpeg", "-y", "-i", tail, "-i", music, "-filter_complex",
                 f"[0:a]aresample=44100,aformat=channel_layouts=stereo,atrim=0:{disclaimer_at:.3f},asetpts=PTS-STARTPTS[h];"
                 f"[1:a]aresample=44100,aformat=channel_layouts=stereo,atrim=start={disclaimer_at:.3f},asetpts=PTS-STARTPTS,afade=t=in:d=1.0[n];"
                 "[h][n]concat=n=2:v=0:a=1[o]", "-map", "[o]", both])
            music = both
        except Exception as e:  # noqa
            tail = None
            log("hook music could not be made:", type(e).__name__, str(e)[:120])
    g = _voice_gain_db(voice)
    log(f"voice level: constant gain {g:+.1f} dB (volume only)")
    fc = (f"[1:a]aresample=44100,aformat=channel_layouts=stereo,volume={g}dB[v];"
          f"[2:a]aresample=44100,aformat=channel_layouts=stereo,volume={MUSIC_VOLUME},afade=t=in:st=0:d=1.2,afade=t=out:st={max(0.0, dur - 2.5):.2f}:d=2.5[m];")
    if sfx:   # sound effects: exactly 5% louder than the music (same peak level x 1.05)
        sv = sfx_volume(music, sfx)
        log(f"sfx volume {sv:.5f} (music {MUSIC_VOLUME}): the loudest effect is {SFX_RATIO}x the loudest music peak")
        fc += (f"[3:a]aresample=44100,aformat=channel_layouts=stereo,volume={sv:.5f}[s];"
               "[v][m][s]amix=inputs=3:duration=first:dropout_transition=0:normalize=0[a]")
    else:
        fc += "[v][m]amix=inputs=2:duration=first:dropout_transition=0:normalize=0[a]"
    run(["ffmpeg", "-y", "-i", silent, "-i", voice, "-i", music] + (["-i", str(sfx)] if sfx else []) + ["-filter_complex", fc,
         "-map", "0:v", "-map", "[a]", "-c:v", "copy", "-c:a", "aac", "-b:a", "192k", "-movflags", "+faststart", "-shortest", out])
    if disclaimer_at and DISCLAIMER_SEC > 0:
        try:
            insert_disclaimer(out, disclaimer_at, tail)
            dur += DISCLAIMER_SEC
        except Exception as e:  # noqa
            log("disclaimer could not be added:", type(e).__name__, str(e)[:300])
            FX_NOTE[0] += "⚠️ Disclaimer video me nahi jud saka, log dekho.\n"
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


THUMB_ACCENT = [(255, 224, 0), (255, 86, 70), (90, 225, 255), (150, 240, 90), (255, 160, 40)]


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


def thumb_finish(src, out, zx=0.35, zy=0.4, inset=True):
    """Click-worthy picture WITHOUT any text: punchy colours, dark edges, and (optionally) a red-ringed close-up of the key detail with an arrow."""
    from PIL import ImageEnhance
    W_, H_ = 1280, 720
    im = Image.open(src).convert("RGB")
    k = max(W_ / im.width, H_ / im.height)
    im = im.resize((int(im.width * k) + 1, int(im.height * k) + 1), Image.LANCZOS)
    x, y = (im.width - W_) // 2, (im.height - H_) // 2
    im = im.crop((x, y, x + W_, y + H_))
    im = ImageEnhance.Sharpness(ImageEnhance.Contrast(ImageEnhance.Color(im).enhance(1.3)).enhance(1.18)).enhance(1.5)
    edge = Image.new("L", (W_, H_), 0)
    ImageDraw.Draw(edge).ellipse((-220, -200, W_ + 220, H_ + 200), fill=255)
    im = Image.composite(im, ImageEnhance.Brightness(im).enhance(0.35), edge.filter(ImageFilter.GaussianBlur(120)))
    if inset:
        d_, r = 300, 95
        cx, cy = int(zx * W_), int(zy * H_)
        crop = im.crop((cx - r, cy - r, cx + r, cy + r)).resize((d_, d_), Image.LANCZOS)
        ix, iy = (W_ - d_ - 50) if zx < 0.5 else 50, 60
        mask = Image.new("L", (d_, d_), 0)
        ImageDraw.Draw(mask).ellipse((0, 0, d_ - 1, d_ - 1), fill=255)
        im.paste(crop, (ix, iy), mask)
        d = ImageDraw.Draw(im)
        d.ellipse((ix - 6, iy - 6, ix + d_ + 6, iy + d_ + 6), outline=(235, 20, 30), width=14)
        sx, sy = ix + (40 if zx < 0.5 else d_ - 40), iy + d_ - 10
        ex, ey = cx + (90 if zx < 0.5 else -90), cy
        ang = math.atan2(ey - sy, ex - sx)
        d.line((sx, sy, ex, ey), fill=(235, 20, 30), width=18)
        d.polygon([(ex + 34 * math.cos(ang), ey + 34 * math.sin(ang))]
                  + [(ex + 34 * math.cos(ang + t), ey + 34 * math.sin(ang + t)) for t in (2.4, -2.4)], fill=(235, 20, 30))
    im.save(out, quality=92)


def _cutout(path, soft=True):
    """RGBA cut-out of the main subject; a soft-edged picture when it cannot be cut (soft=False: None)."""
    mask = subject_mask(path)
    im = ImageOps.fit(Image.open(path).convert("RGB"), (OW, OH), Image.LANCZOS)
    box = mask.getbbox() if mask is not None else None
    if box:
        cut = im.crop(box).convert("RGBA")
        cut.putalpha(mask.crop(box).convert("L").filter(ImageFilter.GaussianBlur(1)))
        return cut
    if not soft:
        return None
    cut = ImageOps.fit(im, (640, 800), Image.LANCZOS).convert("RGBA")
    a = Image.new("L", cut.size, 0)
    ImageDraw.Draw(a).ellipse((30, 30, 610, 900), fill=255)
    cut.putalpha(a.filter(ImageFilter.GaussianBlur(45)))
    return cut


def _place(base, cut, x, y, glow, shadow=0.75):
    """Cut-out with a drop shadow and a coloured rim light."""
    full = Image.new("L", base.size, 0)
    full.paste(cut.getchannel("A"), (x, y))
    dark = Image.new("RGBA", base.size, (0, 0, 0, 0))
    off = Image.new("L", base.size, 0)
    off.paste(cut.getchannel("A"), (x - 26, y + 14))
    dark.putalpha(off.filter(ImageFilter.GaussianBlur(24)).point(lambda v: int(v * shadow)))
    base.alpha_composite(dark)
    halo = Image.new("RGBA", base.size, glow + (0,))
    halo.putalpha(full.filter(ImageFilter.MaxFilter(15)).filter(ImageFilter.GaussianBlur(12)).point(lambda v: int(v * 0.9)))
    base.alpha_composite(halo)
    base.alpha_composite(cut, (x, y))


def compose_thumb(bg, person, element, out, flip=False, colour=(255, 40, 30), words=""):
    from PIL import ImageEnhance
    TW, TH = 1280, 720
    base = ImageOps.fit(Image.open(bg).convert("RGB"), (TW, TH), Image.LANCZOS).filter(ImageFilter.GaussianBlur(1.5))
    base = ImageEnhance.Brightness(ImageEnhance.Contrast(ImageEnhance.Color(base).enhance(1.25)).enhance(1.2)).enhance(0.6).convert("RGBA")
    grad = Image.linear_gradient("L").rotate(90 if flip else -90).resize((TW, TH))       # darker behind the text
    shade = Image.new("RGBA", (TW, TH), (0, 0, 0, 0))
    shade.putalpha(grad.point(lambda v: int(max(0, v - 60) * 1.05)))
    base.alpha_composite(shade)
    # the person: big, on one half
    cut = _cutout(person)
    k = max(TH * 0.98 / cut.height, 1e-3)
    if cut.width * k > TW * 0.54:
        k = TW * 0.54 / cut.width
    cut = cut.resize((int(cut.width * k), int(cut.height * k)), Image.LANCZOS)
    cut = Image.merge("RGBA", (*ImageEnhance.Sharpness(ImageEnhance.Contrast(cut.convert("RGB")).enhance(1.12)).enhance(1.7).split(), cut.getchannel("A")))
    px = 10 if flip else TW - cut.width - 10
    _place(base, cut, px, TH - cut.height, colour)
    free_x = (cut.width + 40) if flip else 40
    free_w = TW - cut.width - 80
    # the mood object in the free half, below the words
    if element and Path(element).exists():
        obj = _cutout(element, soft=False) or _cutout(element)
        k = min(free_w * 0.8 / obj.width, TH * 0.48 / obj.height)
        obj = obj.resize((max(1, int(obj.width * k)), max(1, int(obj.height * k))), Image.LANCZOS)
        _place(base, obj, int(free_x + (free_w - obj.width) / 2), TH - obj.height - 12, (255, 255, 255), 0.9)
    # one or two big English words, only in the free half
    parts = re.sub(r"[^A-Za-z0-9 ?!]", "", str(words)).upper().split()[:2]
    if parts:
        d = ImageDraw.Draw(base)
        y = 34
        for i, w_ in enumerate(parts):
            size = 190
            while size > 60 and d.textlength(w_, font=load_font(size, "thumb")) > free_w - 30:
                size -= 6
            font = load_font(size, "thumb")
            fill = (255, 215, 0) if i == len(parts) - 1 else (255, 255, 255)
            x = free_x + (free_w - d.textlength(w_, font=font)) / 2
            d.text((x + 7, y + 9), w_, font=font, fill=(0, 0, 0), stroke_width=10, stroke_fill=(0, 0, 0))
            d.text((x, y), w_, font=font, fill=fill, stroke_width=8, stroke_fill=(15, 0, 0))
            y += int(size * 1.02)
    edge = Image.new("L", (TW, TH), 0)
    ImageDraw.Draw(edge).ellipse((-200, -170, TW + 200, TH + 170), fill=255)
    base = Image.composite(base.convert("RGB"), ImageEnhance.Brightness(base.convert("RGB")).enhance(0.45), edge.filter(ImageFilter.GaussianBlur(110)))
    base.save(out, quality=93)


THUMB_COLOURS = {"ghost": (90, 220, 255), "mystery": (90, 220, 255), "research": (60, 255, 140), "creature": (120, 255, 60), "scam": (255, 200, 0),
                 "love": (255, 40, 90), "crime": (255, 35, 25), "survival": (255, 140, 0)}


def thumb_plan(script, topic_en):
    hero = next((c.get("desc") for c in (CAST.get("chars") or {}).values() if c.get("desc")), "")
    opening = " ".join(sc["narration_hi"] for sc in script["scenes"][:8])[:900]
    return gemini_json(f"""Plan a professional YouTube thumbnail for this true story. Everything must fit THIS story.
STORY: {topic_en}
OPENING: {opening}
MAIN CHARACTER (if fitting): {hero}
Return ONLY JSON:
{{"mood": "one of {', '.join(THUMB_COLOURS)}",
 "words": "1 or 2 short ENGLISH words that name the topic and make people curious",
 "person": "the main person of the story, waist up, facing the camera, strong emotion, clothes of the region and time, plain solid light grey studio background",
 "background": "the story's key place as a dramatic wide photo matching the mood, no people",
 "element": "ONE object or thing that shows what the story is about (money bundles, old house, ghostly figure, lab equipment, creature...), whole, on a plain solid light grey background"}}
If the main subject is a real accused person, show an anonymous affected person instead. No likeness of a real person, no gore, no letters in the pictures.""", 0.7)


def make_thumbs_visual(script, topic_en, imgdir, outdir):
    """Two thumbnails: cut-out person, mood background and object, big English words."""
    plan = thumb_plan(script, topic_en)
    tail = ", ultra detailed cinematic photo, dramatic lighting, no text, no watermark"
    paths = {}
    for key in ("person", "background", "element"):
        p = imgdir / f"thumb_{key}.png"
        if img_cloudflare(str(plan.get(key) or topic_en)[:600] + tail, p, (1920, 1080), (1344, 756)):
            paths[key] = p
    if len(paths) < 3:        # the painter's limit is used up: the story's own pictures fill the gaps
        own = dict(zip(("person", "background", "element"), story_pictures(script)))
        paths = {k: paths.get(k) or own[k] for k in own}
    colour = THUMB_COLOURS.get(str(plan.get("mood")), (255, 40, 30))
    res = []
    for flip, name in ((False, "thumbnail.jpg"), (True, "thumbnail_alt.jpg")):
        compose_thumb(paths["background"], paths["person"], paths["element"], outdir / name, flip, colour, plan.get("words") or "THE TRUTH")
        res.append(outdir / name)
    return res


def story_pictures(script):
    """(person, place, key moment) from the video's OWN painted pictures."""
    shots = [sh for sc in script["scenes"] for sh in sc.get("shots") or [] if sh.get("image") and Path(sh["image"]).exists()]
    shots = [sh for sh in shots if is_ai_picture(sh["image"])] or shots
    if not shots:
        raise RuntimeError("the video has no picture")
    people = [sh for sh in shots if PEOPLE_RE.search(str(sh.get("prompt_en") or ""))] or shots
    person = people[0]["image"]
    others = [sh["image"] for sh in shots if sh["image"] != person] or [person]
    return person, others[0], others[len(others) // 2]


def thumbs_from_story(script, outdir):
    person, place, moment = story_pictures(script)
    res = []
    for flip, name in ((False, "thumbnail.jpg"), (True, "thumbnail_alt.jpg")):
        compose_thumb(place, person, None, outdir / name, flip, (255, 40, 30), "THE TRUTH")
        res.append(outdir / name)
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
    # urllib3 uses the FIRST number while the file is being sent: a slow upload of a big video needs a long one
    return requests.post(f"https://api.telegram.org/bot{TG_TOKEN}/{method}", timeout=(900, 900) if "files" in kw else 300, **kw)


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
    data = {"chat_id": TG_CHAT, "caption": caption[:900]}
    if kind == "video":
        data["supports_streaming"] = "true"
    for attempt in (1, 2, 3):   # a failed upload never stops the run: the files must still reach the Actions "Artifacts"
        try:
            with open(path, "rb") as f:
                r = tg_api(method, data=data, files={field: f})
            ok = r.ok and r.json().get("ok")
            if not ok:
                log("telegram file send failed:", r.text[:200])
            return bool(ok)
        except requests.ConnectionError as e:   # the upload broke off: try again
            log(f"telegram upload attempt {attempt} failed:", type(e).__name__)
            time.sleep(15 * attempt)
        except Exception as e:  # noqa
            log("telegram file send failed:", type(e).__name__)
            break
    return False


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
        brk, before = FX_STATE.get("break_at") or 0, sum(x.get("dur", 0) for x in scenes[:scenes.index(sc)])
        t0 += sc.get("dur", 0) + (DISCLAIMER_SEC if brk and before < brk - 0.05 <= before + sc.get("dur", 0) else 0)
    a = Path(outdir) / "subtitles.srt"
    a.write_text(censor("\n".join(srt)), encoding="utf-8")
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

ANATOMY = ("anatomically correct, people stand or sit slightly apart with arms and hands clearly visible or resting naturally, natural body proportions, every person has exactly one head, two arms and two legs, hands with five fingers, joints bending only the natural way, "
           "animals have their own correct anatomy (four legs, no human legs or arms), never a mix of human and animal, no extra or merged limbs, simple clear natural pose")
CAST_SUFFIX = (REAL_LOOK + ", natural real human faces, no text, no letters, no watermark, no logo, " + ANATOMY)

CAST_FRAMING = ("medium", "wide", "medium wide", "over-the-shoulder", "low-angle", "detail")


def _slug(s):
    return re.sub(r"[^a-z0-9_]+", "_", str(s or "").lower()).strip("_")[:24]


def cast_build(script):
    """One Gemini call: the visual bible of the story. Does nothing unless the story is about people (STORY_CTX) and a Gemini key exists."""
    CAST.update({"on": False, "style": "", "chars": {}, "locs": {}, "refs": {}, "gem_dead": False, "gem_fail": 0, "gem_ok": 0})
    if not (CAST_ON and GEMINI_KEY):
        log("cast: off (CAST=0 or no Gemini key)")
        return CAST
    text = " ".join(sc["narration_hi"] for sc in script["scenes"])
    prompt = f"""A true-story documentary will be illustrated with AI pictures. To keep EVERY picture consistent (same people, same village), write the VISUAL BIBLE once.
Story setting: {STORY_CTX.get('text', '')}
Story (Hindi or English):
{text[:7000]}

Return ONLY JSON:
{{"style": "ONE English line (max 30 words): the look of every picture, e.g. 'true-to-life phone camera colours, natural window light, rural Uttar Pradesh 1980s'",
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


def more_pictures(scenes):
    """A long sentence gets several pictures, one for each part of what it tells, so that the video keeps gliding."""
    added = 0
    for sc in scenes:
        new = []
        for sh in sc.get("shots") or []:
            w = str(sh.get("text_hi") or "").split()
            n = min(3, max(2, round(len(w) / 14))) if len(w) >= 20 else 1     # about 5 s per picture
            if n == 1:
                new.append(sh)
                continue
            cuts = [0]
            for j in range(1, n):      # cut at a comma near the even place
                mid = j * len(w) // n
                near = [i + 1 for i in range(max(cuts[-1] + 4, mid - 4), min(len(w) - 4, mid + 4)) if w[i].endswith(",")]
                cuts.append(min(near, key=lambda i: abs(i - mid)) if near else mid)
            cuts.append(len(w))
            angles = ("", "medium shot from the waist up showing the expression, same moment: ", "wider shot showing what happens next: ")
            for j in range(n):
                p = dict(sh, text_hi=" ".join(w[cuts[j]:cuts[j + 1]]), prompt_en=angles[j] + str(sh.get("prompt_en") or ""))
                p.pop("image", None)
                new.append(p)
            added += n - 1
        sc["shots"] = new
    log(f"extra pictures for long sentences: {added}")


def cast_apply(sh, r):
    """Rebuild one picture prompt from the fixed descriptions + what happens in this sentence (who, how many people, the feeling)."""
    ids = [c for c in (r.get("chars") or []) if c in CAST["chars"]][:3]
    loc = r.get("loc") if r.get("loc") in CAST["locs"] else (next(iter(CAST["locs"]), "") if not ids else "")
    act = clean_short(r.get("action_en"), 260) or clean_short(sh.get("prompt_en"), 260) or "a quiet moment of the story"
    fr = str(r.get("framing") or "medium").lower()
    fr = fr if fr in CAST_FRAMING else "medium"
    try:
        crowd = int(float(r.get("crowd") or 0))
    except Exception:  # noqa
        crowd = 0
    crowd = crowd if crowd >= 4 else 0
    crowd = min(crowd, 12)
    if crowd:
        fr = fr if fr in ("medium", "wide") else "wide"      # a group needs room
    who = "" if crowd else clean_short(r.get("people"), 140)
    feel = clean_short(r.get("emotion_en"), 70)
    parts = [f"{fr} shot, " + (f"clear facial expression {feel}, " if feel else "") + (f"Exactly these people: {who}; " if who else "") + act]
    if crowd:
        parts.append(f"a loose group of {crowd + len(ids)} clearly separate people in total standing side by side (not overlapping, most faces visible), the named characters among them, the others ordinary villagers of the same region")
    emo = clean_short(r.get("emotion_en"), 160)
    if emo:
        parts.append("The feeling must be clearly visible in the faces and the body language: " + emo)
    for c in ids:
        parts.append(f"{CAST['chars'][c]['name']}: {CAST['chars'][c]['desc']}")
    if loc:
        parts.append("Setting: " + CAST["locs"][loc])
    parts.append(CAST["style"])
    sh["prompt_en"] = clean_short(". ".join(p_.rstrip(". ") for p_ in parts), 1100)
    sh["query_en"] = sh["entity_en"] = sh["clip_en"] = ""
    sh["motion"] = False
    sh["ai_only"] = True
    sh["cast_ids"] = ids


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
For each sentence return: "chars": ids of the main characters visible (0-3; [] for an empty place, an object or a detail), "crowd": how many ADDITIONAL unnamed people are in the picture (0 normally; 5 to 11 when the sentence is about villagers, a family, witnesses, a crowd, a gathering, "everyone"), "loc": a location id or "", "action_en": what is visible, one English sentence (max 30 words: pose, action, objects; never repeat the characters' looks, they are added automatically), "people": every human in the picture with gender and age, e.g. "one adult woman and one small boy" ("" when nobody). Always state every person with gender and age in words (मां = an adult woman, पिता = an adult man, बेटा = a boy or son of the fitting age, बेटी = a girl or daughter, पत्नी = woman, पति = man), also people who have no name. "emotion_en": read the SITUATION of the sentence (and its neighbours) and give the feeling each person would have, even when no feeling word is spoken, shown as face + body (e.g. "furious: deep frown, clenched teeth, shouting open mouth, pointing hand, leaning forward" / "terrified: wide eyes, pale, backing away" / "grieving: crying, hands on the face"); "" only when no person is in the picture, "framing": one of {', '.join(CAST_FRAMING)}.
Vary the framing from sentence to sentence. Show only what the sentence says, never invent events. When the situation involves more than one person, show all of them and how they react to each other. Choose only simple natural poses (standing, sitting, walking, turning, one hand to the face): no twisted bodies, no overlapping or interlocked limbs, no complicated hand actions.
Return ONLY JSON: {{"shots":[{{"id":"S0.1","chars":[],"crowd":0,"loc":"","action_en":"","people":"","emotion_en":"","framing":"medium"}}]}}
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
                          "Create a NEW 16:9 picture of this moment that looks like a real unedited, slightly imperfect smartphone photo (flat natural light, grain, real skin texture, not cinematic, not illustrated). Keep the same people (face, age, clothes) as in the reference photos, but their FACIAL EXPRESSION and BODY LANGUAGE must show exactly the feeling described below (anger, fear, grief ... ), do NOT copy the neutral expression of the reference, and show exactly the number of people described: " + prompt + " No text or letters in the picture."})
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


def gen_image_cast(prompt, out, refs=(), suffix=None):
    """One attempt, no checking call: the people are stated clearly at the start of the prompt."""
    m = re.search(r"Exactly these people: ([^;.]+)", prompt)
    if re.search(r"\b(man|woman|boy|girl|person|people|face|child)\b", prompt, re.I):
        prompt = "Natural human anatomy, one head per person, face upright, seen from a normal distance. " + prompt
    if m:
        who = m.group(1)
        prompt = f"Exactly these people and nobody else: {who}. " + prompt
        # one reference face with two different kinds of people tends to make both look like the reference
        if len(refs) < 2 and re.search(r"\b(and|two|three)\b|,", who, re.I):
            refs = ()
    return _gen_image_cast(with_nationality(prompt), out, refs, suffix)


def _gen_image_cast(prompt, out, refs=(), suffix=None):
    """AI only (never a stock photo of a stranger): Gemini with reference portraits -> Cloudflare Flux -> local SD-Turbo."""
    size = (1920, 1080)
    full = f"{prompt}, {suffix or CAST_SUFFIX}"
    chain = []
    if refs:
        chain.append(("gemini-ref", lambda: img_gemini_ref(prompt, out, list(refs), size)))
    chain.append(("cloudflare", lambda: img_cloudflare(full, out, size, (1344, 756))))
    chain.append(("horde", lambda: img_horde(full, out, size)))
    chain.append(("pollinations", lambda: img_pollinations(full, out, size)))
    chain.append(("local-sd", lambda: img_local_sd(prompt + ", a real smartphone photo, natural light, real skin texture", out, size)))
    for name, fn in chain:
        try:
            if fn() and Path(out).exists():
                PHOTO_CREDIT[str(out)] = AI_CREDIT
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
    log(f"cast: reference portraits made for {sorted(CAST['refs'])}")


IMG_NOTE = [""]


def emergency_picture(out, seed=0):
    """Last resort when not a single picture could be made: a dark atmospheric frame (the camera still glides over it)."""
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
    if not (CF_ACCOUNT and CF_TOKEN):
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
    use_g = TTS_PROVIDER in ("auto", "gemini") and bool(GEMINI_KEY)
    wpm_key = ("gemini" if use_g else "edge") + f"@{VOICE_SPEED:.2f}-v2"  # the measured speed belongs to one voice AND one VOICE_SPEED
    wpm = WPM   # fixed by the owner: a measured speed does not replace it
    if not (WPM_MIN <= wpm <= WPM_MAX):
        log(f"saved speaking speed {wpm:.0f} words/min is outside {WPM_MIN:.0f}-{WPM_MAX:.0f}: {WPM:.0f} is used")
        wpm = WPM
    if custom:  # the owner's own topic: used instead of the automatic topic
        topic_en = " ".join(custom.split())[:200]  # only a one-line TITLE is given: the bot researches and writes the whole story itself
        cat = "custom"
        TITLE_LOCK["t"] = topic_en
        brief = {}
        try:
            brief = custom_brief(topic_en)
        except Exception as e:  # noqa
            log("title could not be looked up first:", str(e)[:100])
        if brief.get("found") is False:
            raise RuntimeError(f"Is title ki koi report search me nahi mili: {topic_en}. Title me naam, jagah ya saal jod kar dobara chalayein.")
        if brief.get("event_en"):
            topic_en = f'{topic_en} [{str(brief["event_en"])[:300]}]'
        log(f"CUSTOM_STORY is set: the story is made only from your title: {topic_en}")
    else:
        cat, topic_en = "story", ""   # chosen below, together with its sources
    style = random.choice(STYLES)
    target = FIXED_SEC or random.randint(MIN_SEC, MAX_SEC)
    set_hook_length(target, wpm)
    log(f"hook length for this video: {HOOK['lo']:.0f}-{HOOK['hi']:.0f} s")
    tried = {"videos": list(done.get("videos", []))}
    for round_ in range(1, 4):
        if not custom:
            cat, topic_en, _ = pick_topic_any(tried)
        log(f"TOPIC: {topic_en} | category={cat} | target={target}s | wpm={wpm:.0f} | voice speed x{VOICE_SPEED:.2f}")
        GROUND_SRC.clear()
        facts, sources = research(topic_en)
        try:
            collect_sources(topic=topic_en)
        except Exception as e:  # noqa
            log("collect_sources failed:", str(e)[:100])
        try:
            ensure_sources(topic_en)
        except Exception as e:  # noqa
            log("ensure_sources failed:", str(e)[:100])
        keep_relevant_sources(TITLE_LOCK["t"] or topic_en, brief.get("event_en", "") if custom else "")
        block_ = passages_block()
        CASE["beats"], checked = [], False
        try:
            CASE["beats"] = case_file(topic_en, (facts or "") + "\n\n" + block_)
            checked = True
        except Exception as e:  # noqa
            log("timeline could not be made:", str(e)[:100])
        sites = len({src_domain(x["url"]) for x in SRC_LIST})
        log(f"this case: {len(SRC_LIST)} pages from {sites} websites, timeline of {len(CASE['beats'])} steps")
        if custom:
            if not SRC_PARAS and not (facts or "").strip():
                raise RuntimeError("Aapke title ke baare me koi source nahi mila, isliye dusri kahani banane ke bajaye run rok diya.")
            break
        if sites >= 2 and (not checked or len(CASE["beats"]) >= 10):
            break
        log("too little is reported about this case: another topic is chosen")
        tried["videos"].append({"topic_en": topic_en})
    else:
        raise RuntimeError("3 topics try kiye, kisi par poori kahani ke layak source nahi mile. Thodi der baad chalayein ya custom title dein.")
    if block_:
        facts = (facts or "") + "\n\n" + block_
    script = write_script(topic_en, cat, style, target, facts, wpm)
    script = simplify_words(script)          # nothing else rewrites the story
    log(f"final script: {word_count(script)} words for {fmt_time(target)} at {wpm:.0f} words/min; the voice is made once")
    if custom:   # the video carries the owner's title
        own = TITLE_LOCK["t"] if re.search("[\u0900-\u097f]", TITLE_LOCK["t"]) else str(brief.get("title_hi") or TITLE_LOCK["t"])
        script["title_hi"] = own[:95]
    scenes = script["scenes"]
    mood = script["mood"] or "wonder"
    log(f"script ready: {len(scenes)} scenes, {word_count(script)} words, mood={mood}")

    tdir = WORK / "voice"
    voice = make_voice_auto(scenes, tdir)
    total = ffprobe_dur(voice)
    log(f"voice ({VOICE_USED[0]}) length {fmt_time(total)} (target {fmt_time(target)})")
    if FIXED_SEC:   # no second voice: the measured speed below makes the next video's word count more exact
        log(f"voice is {(total - target) / target * 100:+.1f}% from the selected {fmt_time(target)}")
    else:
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
    story_context(topic_en, script)
    try:
        snap_to_sentences(scenes, topic_en)
        more_pictures(scenes)
    except Exception as e:  # noqa
        log("snap_to_sentences failed:", type(e).__name__, str(e)[:100])
    try:
        apply_context(scenes)
    except Exception as e:  # noqa
        log("apply_context failed:", type(e).__name__, str(e)[:100])
    try:
        cast_build(script)
        cast_plan(scenes, topic_en)
    except Exception as e:  # noqa
        CAST["on"] = False
        log("cast failed, normal pictures are used:", type(e).__name__, str(e)[:120])
    prov = "gemini" if VOICE_USED[0].startswith("gemini") else VOICE_USED[0].split()[0]
    measured = round(word_count(script) / (total / 60), 1)
    if WPM_MIN <= measured <= WPM_MAX:  # only a normal full-length video teaches the speed
        wpms[f"{prov}@{VOICE_SPEED:.2f}-v2"] = measured
    save_json(WPM_FILE, wpms)

    imgdir = WORK / "img"
    imgdir.mkdir()
    try:
        cast_refs(scenes, imgdir)
    except Exception as e:  # noqa
        log("cast refs failed:", type(e).__name__, str(e)[:120])
    failed, requested = make_visuals(scenes, imgdir)
    abort_pct = float(os.environ.get("IMAGE_ABORT_PCT") or "0")  # 0 = the video is ALWAYS made; e.g. 35 = cancel when more than 35% of the pictures are missing
    if failed:
        log(f"{failed}/{requested} pictures could not be made (quota): pictures of this video are used again. Image problems: {fail_summary()}")
        IMG_NOTE[0] = f"⚠️ {failed}/{requested} picture quota ki wajah se nayi nahi ban payi (purani pictures dobara use hui). Kal ke run mein limit reset hoti hai.\n"
    if abort_pct and failed > requested * abort_pct / 100.0:
        raise RuntimeError(f"too many pictures missing ({failed}/{requested}); not publishing junk. "
                           f"Image problems: {fail_summary()}")

    try:
        FX_STATE["plan"] = fx_prepare(scenes, topic_en, imgdir)
    except Exception as e:  # noqa
        log("edit fx failed, the plain glide is used:", type(e).__name__, str(e)[:160])
        FX_NOTE[0] = f"⚠️ Edit overlays: code crash ({type(e).__name__}), video bina overlay ke bani. Log mein 'edit fx' dekho.\n"
        traceback.print_exc()
        FX_STATE["plan"] = []
    FX_STATE["break_at"] = hook_end(scenes) if DISCLAIMER_SEC > 0 else 0.0
    silent = build_video(scenes, WORK / "build")
    music = WORK / "music.wav"
    make_music(total, music, mood)
    outdir = WORK / "out"
    outdir.mkdir()
    final = outdir / "video.mp4"
    sfx = None
    try:
        sfx = make_sfx(FX_STATE.get("fxs"), total, WORK / "sfx.wav")
    except Exception as e:  # noqa
        log("sfx failed, the video gets no sound effects:", type(e).__name__, str(e)[:120])
    mux_final(silent, voice, music, final, max_mb=44 if UPLOAD_MODE == "telegram" else None, sfx=sfx,
              disclaimer_at=FX_STATE.get("break_at") or 0.0)
    log(f"final video {fmt_time(ffprobe_dur(final))}, {final.stat().st_size / 1e6:.1f} MB")

    any_img = next((sh["image"] for s in scenes for sh in s["shots"] if sh.get("image")), None)
    outdir.mkdir(exist_ok=True)
    thumb, thumb_alt, thumb2 = outdir / "thumbnail.jpg", None, None
    try:
        made = make_thumbs_visual(script, topic_en, imgdir, outdir)
        thumb, thumb_alt = made[0], (made[1] if len(made) > 1 else None)
    except Exception as e:  # noqa
        log("AI thumbnail failed, a picture of the story is used:", type(e).__name__, str(e)[:160])
        try:
            made = thumbs_from_story(script, outdir)
            thumb, thumb_alt = made[0], made[1]
        except Exception as e2:  # noqa
            log("thumbnail from the story pictures failed:", type(e2).__name__, str(e2)[:160])
            thumb_finish(any_img, thumb, 0.5, 0.4, inset=False)

    tags3 = " ".join("#" + re.sub(r"\s+", "", t) for t in script["tags"][:3])
    lines = [script["description_hi"], ""]
    if SRC_LIST:
        lines.append("📚 Sources:")
        lines += [f"• {x['title']} — {x['url']}" for x in SRC_LIST[:15]]
    elif sources:
        lines.append("📚 जानकारी के लिए खोज में देखे गए स्रोत: " + ", ".join(sources))
    if IMG_CREDITS:
        lines += ["🖼 Image credits (free licences):"] + ["• " + c for c in IMG_CREDITS[:40]]
    lines += ["🤖 इस वीडियो में AI आवाज़ और कहीं-कहीं AI से बनी तस्वीरों का उपयोग किया गया है।", "", tags3]
    meta = {"title": censor(script["title_hi"]), "description": censor("\n".join(lines)), "tags": [censor(t) for t in script["tags"]]}
    (outdir / "meta.json").write_text(json.dumps(meta, ensure_ascii=False, indent=1), encoding="utf-8")

    refs = outdir / "Research_References.txt"
    refs.write_text("References\n\n" + "\n\n".join(f"{n}. {x['title']}\n{x['url']}" for n, x in enumerate(SRC_LIST, 1)), encoding="utf-8")
    sites = len({_dom(x["url"]) for x in SRC_LIST})
    note = []
    if sites < 8:
        note.append(f"⚠️ Research kam mila: sirf {len(SRC_LIST)} pages, {sites} websites. Facts khud check karein.")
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

    head = (f"✅ Nayi video ready: {meta['title']}\nLambai: {fmt_time(total)} (chuni thi: {fmt_time(target)})\n{CASE.get('info', '')}\nWords: {word_count(script)} (chahiye the: {int(target / 60 * wpm)}), speed: {word_count(script) / max(total, 1) * 60:.0f} words/min\nTopic: {topic_en}\n"
            f"Awaaz: {VOICE_USED[0]} (speed x{VOICE_SPEED:.2f})\nGemini keys: {len(GEMINI_KEYS)} mili, istemal hui: {', '.join(map(str, sorted(_KEYS['used']))) or '-'}\nSetting: {os.environ.get('SETTINGS_CHECK') or 'purani daily.yml chal rahi hai'}\nMusic mood: {mood}\n" + IMG_NOTE[0] + FX_NOTE[0])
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
        tg_send_file(refs, "doc", f"Research: {len(SRC_LIST)} sources")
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
    t("fonts", lambda: ", ".join(Path(font_path(r)).name for r in ("thumb", "cond")))

    def sound():
        import numpy, scipy  # noqa
        make_music(6, Path("check_music.wav"), "wonder")
        return "numpy+scipy ok, music synth ok"

    t("music", sound)
    t("gemini-text", lambda: gemini("Reply with the single word: ready", temperature=0)[0])

    def voice_check():
        p = Path("check_voice.src")
        tts_gemini("नमस्ते दोस्तों, आज हम प्रकृति की एक अद्भुत बात जानेंगे।", p)
        d = ffprobe_dur(p)
        p.unlink(missing_ok=True)
        return f"natural Gemini voice {GEMINI_VOICE} works ({d:.1f}s)"

    def edge_check():
        p = Path("check.mp3")
        tts_one("नमस्ते दोस्तों, आज हम प्रकृति की एक अद्भुत बात जानेंगे", p)
        return f"{p.stat().st_size} bytes"

    def chatterbox_check():
        import chatterbox_voice
        lines = ["क्या आप जानते हैं, उस रात गाँव में क्या हुआ था?", "नमस्ते दोस्तों, आज हम प्रकृति की एक अद्भुत बात जानेंगे।"]
        paths = chatterbox_voice.make_wavs(lines, WORK / "check_cb", log=log, hooks=1)
        for name, p in zip(("hook", "story"), paths):  # both go to Telegram: listen to them
            run(["ffmpeg", "-y", "-i", p, "-b:a", "128k", p.with_suffix(".mp3")])
            tg_send_file(p.with_suffix(".mp3"), "audio", f"Chatterbox awaaz: {name}")
        return "Chatterbox works"

    if TTS_PROVIDER == "chatterbox":
        t("voice-chatterbox", chatterbox_check)
    else:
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


def _ctx_text(script):
    """The text the story-context question is asked about: the narration of the script."""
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


_COLOR = ["-colorspace", "bt709", "-color_primaries", "bt709", "-color_trc", "bt709", "-color_range", "tv"]


def _to_img(a):
    np = _np()
    return Image.fromarray(np.clip(a + 0.5, 0, 255).astype(np.uint8))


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



_PH = int(round(H * 1.08))

_PW = int(round(_PH * 16 / 9))


HEADROOM = 0.19     # the top of a head must lie at least this far (of the picture height) below the top edge; the picture is shown only 78% (the rest is the room for the glide)


def pad_top(im, need):
    """Make the picture a little smaller by adding soft room at the top (and the sides, same aspect): a head that touches the top edge gets headroom."""
    import cv2
    np = _np()
    ph = int(round(im.height * need))
    nh = im.height + ph
    nw = int(round(nh * im.width / im.height))
    padx = max(0, (nw - im.width) // 2)
    arr = np.asarray(im)
    big = cv2.copyMakeBorder(arr, ph, 0, padx, max(0, nw - im.width - padx), cv2.BORDER_REPLICATE)
    soft = cv2.GaussianBlur(big, (0, 0), max(10, im.width / 50))
    m = np.zeros(big.shape[:2], np.float32)
    m[ph:ph + im.height, padx:padx + im.width] = 1.0
    m = cv2.GaussianBlur(m, (0, 0), 10)[..., None]
    return Image.fromarray((big * m + soft * (1 - m)).clip(0, 255).astype(np.uint8))


def head_tops(im):
    """Where (fraction of the height) the tops of the heads in the picture are: OpenCV face detectors (front and both profiles); [] when none / not available."""
    try:
        import cv2
        np = _np()
        w0 = 640
        g = cv2.cvtColor(np.asarray(im.resize((w0, max(1, int(im.height * w0 / im.width))))), cv2.COLOR_RGB2GRAY)
        g = cv2.equalizeHist(g)
        tops = []
        for name in ("haarcascade_frontalface_default.xml", "haarcascade_profileface.xml"):
            if not os.path.exists(cv2.data.haarcascades + name):
                continue
            cc = cv2.CascadeClassifier(cv2.data.haarcascades + name)
            if cc.empty():
                continue
            for flip in ((False,) if "frontal" in name else (False, True)):
                gg = cv2.flip(g, 1) if flip else g
                for (x, y, fw, fh) in cc.detectMultiScale(gg, 1.1, 5, minSize=(int(0.045 * w0), int(0.045 * w0))):
                    tops.append((y - 0.40 * fh) / g.shape[0])
        return tops
    except Exception:  # noqa
        return []


@lru_cache(maxsize=96)
def headroom_image(path):
    """The picture, with room above the heads when a head would be cut by the top of the video frame."""
    im = Image.open(path).convert("RGB")
    try:
        tops = head_tops(im)
        if tops:
            need = HEADROOM - min(tops)
            if need > 0.015:
                need = min(need, 0.17)
                log(f"headroom: head too high in {Path(str(path)).name} (top at {min(tops):.2f}), picture made {need * 100:.0f}% smaller at the top")
                return pad_top(im, need)
    except Exception as e:  # noqa
        log("headroom check failed:", type(e).__name__, str(e)[:60])
    return im


@lru_cache(maxsize=64)
def _scroll_panel(path):
    return ImageOps.fit(headroom_image(str(path)), (_PW, _PH), Image.LANCZOS)


SEAM_HALF = 0.07    # neighbouring pictures lie ON TOP of each other by twice this share; the join is made inside that overlap
PITCH_X, PITCH_Y = _PW - 2 * int(SEAM_HALF * _PW), _PH - 2 * int(SEAM_HALF * _PH)   # distance from picture to picture on the sheet


def _join_strip(A, B):
    """Joins two versions of the same strip (rows x width x 3; A wins on the left, B on the right) so that the join is not seen:
    it runs along the path where the two pictures differ least (never a straight line), detail changes within a few pixels
    (no blur, no double image) and only light and colour change over the whole strip. Both ends of the path are pinned to
    the middle, so neighbouring joins meet exactly."""
    import cv2
    np = _np()
    L, w = A.shape[:2]
    a, b = A.astype(np.float32), B.astype(np.float32)
    mid, edge = w // 2, max(2, w // 5)
    cost = cv2.GaussianBlur(np.abs(a - b).sum(axis=2), (0, 0), 2)
    cost += np.abs(np.arange(w, dtype=np.float32) - mid) * 0.15
    cost[:, :edge] += 1e6
    cost[:, w - edge:] += 1e6
    cost[[0, L - 1], :] += 1e7
    cost[[0, L - 1], mid] -= 1e7
    acc, back = cost[0].copy(), np.zeros((L, w), np.int8)
    for y in range(1, L):
        cand = np.stack([np.r_[np.inf, acc[:-1]], acc, np.r_[acc[1:], np.inf]])
        pick = cand.argmin(axis=0)
        back[y] = pick - 1
        acc = cand[pick, np.arange(w)] + cost[y]
    path = np.empty(L, np.float32)
    x = mid  # pinned end
    for y in range(L - 1, -1, -1):
        path[y] = x
        x = min(w - 1, max(0, x + int(back[y, x])))
    path = cv2.GaussianBlur(path.reshape(-1, 1), (0, 0), 14, borderType=cv2.BORDER_REPLICATE).ravel()  # no zigzag
    path = mid + (path - mid) * np.minimum(1.0, np.minimum(np.arange(L), np.arange(L)[::-1]) / 40.0)
    xs = np.arange(w, dtype=np.float32) + 0.5
    mask = np.clip((xs[None, :] - path[:, None]) / (0.55 * w) + 0.5, 0.0, 1.0).astype(np.float32)
    # multi-band blend: fine detail changes over a few pixels, every coarser layer of light and colour over a wider stretch
    ga, gb, gm = [a], [b], [mask]
    while len(ga) < 7 and min(ga[-1].shape[:2]) >= 8:
        for g in (ga, gb, gm):
            g.append(cv2.pyrDown(g[-1]))
    out = ga[-1] + (gb[-1] - ga[-1]) * gm[-1][..., None]
    for i in range(len(ga) - 2, -1, -1):
        size = (ga[i].shape[1], ga[i].shape[0])
        la = ga[i] - cv2.pyrUp(ga[i + 1], dstsize=size)
        lb = gb[i] - cv2.pyrUp(gb[i + 1], dstsize=size)
        out = cv2.pyrUp(out, dstsize=size) + la + (lb - la) * gm[i][..., None]
    # both borders of the strip are exactly the picture itself, so no second line can appear there
    t = np.clip(np.minimum(xs, w - xs) / (0.2 * w), 0.0, 1.0)
    keep = (t * t * (3 - 2 * t))[None, :, None]
    own = np.where((xs < mid)[None, :, None], a, b)
    out = own + (out - own) * keep
    return np.clip(out + 0.5, 0, 255).astype(np.uint8)


def _graded_panel(path, gain):
    """The picture as a panel of the sheet: its colour moved a small part of the way towards the colour of the pictures around it (gain), so the joins are smooth."""
    np = _np()
    return _to_img(np.asarray(_scroll_panel(path), np.float32) * gain[None, None, :])


def _world_canvas(k, imgs, pos, pitch=None):
    """The part of the world around picture k as ONE texture: the pictures k-1 .. k+2 where they really lie, a narrow melting stretch between them. Every EMPTY place around
    them is filled with ANOTHER picture of the video (never a mirror image of the same picture), so wherever the camera looks there is a connected, different picture."""
    np = _np()
    n = len(imgs)
    pitch = pitch or (PITCH_X, PITCH_Y)
    idx = [i for i in range(k - 1, k + 3) if 0 <= i < n]
    idx += [i for i in range(n) if i not in idx and abs(pos[i][0] - pos[k][0]) <= 1.8 * _PW and abs(pos[i][1] - pos[k][1]) <= 1.8 * _PH]  # pictures that lie next to it (also by their place, not only by their turn) join the sheet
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
    cells = {(int(round(p_[0] / pitch[0])), int(round(p_[1] / pitch[1]))): im_ for p_, im_ in items}
    cx = range(min(c[0] for c in cells), max(c[0] for c in cells) + 1)
    cy = range(min(c[1] for c in cells), max(c[1] for c in cells) + 1)
    for r_ in cy:  # corners of the sheet that no picture covers yet
        for c_ in cx:
            if (c_, r_) not in cells:
                rr = random.Random(c_ * 7919 + r_ * 104729 + 17)
                near = {cells.get((c_ + a_, r_ + b_)) for a_ in (-1, 0, 1) for b_ in (-1, 0, 1)}
                cells[(c_, r_)] = rr.choice([p_ for p_ in pool if p_ not in near] or pool)
    uniq = list(dict.fromkeys(cells.values()))
    means = {u_: np.asarray(_scroll_panel(u_).resize((32, 18), Image.BILINEAR), np.float32).reshape(-1, 3).mean(axis=0) for u_ in uniq}
    gmean = sum(means.values()) / len(means)  # the common colour / brightness of all the pictures that meet here
    mx, my = int(SEAM_HALF * _PW), int(SEAM_HALF * _PH)
    tiles = {}
    for u_ in uniq:
        gain = np.clip((gmean + 8.0) / (means[u_] + 8.0), 0.7, 1.45) ** 0.55  # moved towards it, so that two neighbours do not differ too much in light and colour
        tiles[u_] = np.asarray(_graded_panel(u_, gain))  # only real picture, nothing mirrored
    CW, CH = len(cx) * PITCH_X, len(cy) * PITCH_Y
    sheet = np.zeros((CH + 2 * my, CW + 2 * mx, 3), np.uint8)
    for j, r_ in enumerate(cy):
        row = np.zeros((_PH, CW + 2 * mx, 3), np.uint8)
        for i, c_ in enumerate(cx):  # pictures side by side
            tile, x = tiles[cells[(c_, r_)]], i * PITCH_X
            if i:
                row[:, x:x + 2 * mx] = _join_strip(row[:, x:x + 2 * mx], tile[:, :2 * mx])
                row[:, x + 2 * mx:x + tile.shape[1]] = tile[:, 2 * mx:]
            else:
                row[:, x:x + tile.shape[1]] = tile
        y = j * PITCH_Y
        if not j:
            sheet[:row.shape[0]] = row
            continue
        over_a, over_b = sheet[y:y + 2 * my].copy(), row[:2 * my]
        sheet[y + 2 * my:y + row.shape[0]] = row[2 * my:]
        edges = [0] + [mx + i * PITCH_X for i in range(len(cx) + 1)] + [CW + 2 * mx]
        for e0, e1 in zip(edges, edges[1:]):  # rows below each other, one picture width at a time (same join in every canvas)
            joined = _join_strip(over_a[:, e0:e1].transpose(1, 0, 2), over_b[:, e0:e1].transpose(1, 0, 2))
            sheet[y:y + 2 * my, e0:e1] = joined.transpose(1, 0, 2)
    canvas = Image.fromarray(np.ascontiguousarray(sheet[my:my + CH, mx:mx + CW]))
    return canvas, cx[0] * PITCH_X - PITCH_X / 2, cy[0] * PITCH_Y - PITCH_Y / 2


def _flat_frame(canvas, x0, y0, ux, uy):
    """The camera looks straight down at the sheet: the picture it is over fills the screen as a plain 16:9 picture (84% of it is visible), and it moves over the sheet."""
    hw, hh = 0.42 * _PW, 0.42 * _PH
    CW, CH = canvas.size
    bx0, by0 = min(max(ux - x0 - hw, 0.0), CW - 2 * hw), min(max(uy - y0 - hh, 0.0), CH - 2 * hh)
    return canvas.resize((W, H), Image.BICUBIC, box=(bx0, by0, bx0 + 2 * hw, by0 + 2 * hh))


# =====================================================================================================================
# EDIT FX: the editing techniques of the reference video, added as OVERLAYS on top of the flat glide.
# Every overlay is glued to the picture of its sentence: it comes in with its own animation exactly when the matching
# word is spoken and, when the sentence ends, it leaves together with the picture (it glides away with it).
# The glide itself is not touched.
# =====================================================================================================================
import bisect

FX_ON = os.environ.get("EDIT_FX", "1") != "0"
FX_IMG_MAX = int(os.environ.get("FX_IMAGES_MAX") or "90")    # most extra pictures (for splits, collages, circles...) one video may make
FX_NET = os.environ.get("FX_NET", "1") != "0"                  # maps: real places / satellite tiles from the internet (falls back to a drawn map)
OW, OH = int(round(W / 0.84)), int(round(H / 0.84))           # size of one picture panel on the screen (the screen shows 84% of it)
OX, OY = (OW - W) // 2, (OH - H) // 2                          # where the visible 1280x720 window sits inside the panel
FX_RED = (200, 26, 38)
FX_YEL = (255, 214, 10)

FONT_NAMES.update({
    "pop_sb": ["Poppins-SemiBold.ttf", "Poppins-Bold.ttf", "Poppins-Medium.ttf"],
    "pop_b": ["Poppins-Bold.ttf", "Poppins-SemiBold.ttf"],
    "pop_m": ["Poppins-Medium.ttf", "Poppins-Regular.ttf", "Poppins-SemiBold.ttf"],
    "pop_r": ["Poppins-Regular.ttf", "Poppins-Medium.ttf"],
    "serif_b": ["Tinos-Bold.ttf", "LiberationSerif-Bold.ttf", "NotoSerif-Bold.ttf"],
    "serif_r": ["Tinos-Regular.ttf", "LiberationSerif-Regular.ttf", "NotoSerif-Regular.ttf"],
    "heavy": ["Anton-Regular.ttf", "BebasNeue-Regular.ttf"],
    "tech": ["Rajdhani-Bold.ttf", "Teko-Bold.ttf", "BebasNeue-Regular.ttf", "Anton-Regular.ttf"],
    "type": ["SpecialElite-Regular.ttf", "CourierPrime-Bold.ttf"],
})
_LIB = "/usr/share/fonts/truetype/liberation/"
_NOTO = "/usr/share/fonts/truetype/noto/"
_DJ = "/usr/share/fonts/truetype/dejavu/"
SYS_ROLE.update({
    "pop_sb": [_NOTO + "NotoSans-Bold.ttf", _LIB + "LiberationSans-Bold.ttf", _DJ + "DejaVuSans-Bold.ttf"],
    "pop_b": [_NOTO + "NotoSans-Bold.ttf", _LIB + "LiberationSans-Bold.ttf", _DJ + "DejaVuSans-Bold.ttf"],
    "pop_m": [_NOTO + "NotoSans-Medium.ttf", _NOTO + "NotoSans-Regular.ttf", _LIB + "LiberationSans-Regular.ttf", _DJ + "DejaVuSans.ttf"],
    "pop_r": [_NOTO + "NotoSans-Regular.ttf", _LIB + "LiberationSans-Regular.ttf", _DJ + "DejaVuSans.ttf"],
    "serif_b": [_LIB + "LiberationSerif-Bold.ttf", _NOTO + "NotoSerif-Bold.ttf", _DJ + "DejaVuSerif-Bold.ttf", "/usr/share/fonts/truetype/freefont/FreeSerifBold.ttf"],
    "serif_r": [_LIB + "LiberationSerif-Regular.ttf", _NOTO + "NotoSerif-Regular.ttf", _DJ + "DejaVuSerif.ttf", "/usr/share/fonts/truetype/freefont/FreeSerif.ttf"],
    "heavy": [_DJ + "DejaVuSansCondensed-Bold.ttf", _DJ + "DejaVuSans-Bold.ttf"],
    "tech": [_DJ + "DejaVuSansCondensed-Bold.ttf", _DJ + "DejaVuSans-Bold.ttf"],
    "type": [_DJ + "DejaVuSansMono-Bold.ttf", _DJ + "DejaVuSans-Bold.ttf"],
})


@lru_cache(maxsize=256)
def FX_F(role, size):
    return load_font(int(max(6, round(size))), role)


def _c01(x):
    return 0.0 if x < 0 else 1.0 if x > 1 else x


def ease_out(x):
    x = _c01(x)
    return 1 - (1 - x) ** 3


def ease_io(x):
    x = _c01(x)
    return x * x * (3 - 2 * x)


def ease_back(x):
    x = _c01(x)
    c1 = 1.70158
    return 1 + (c1 + 1) * (x - 1) ** 3 + c1 * (x - 1) ** 2


def lerp(a, b, t):
    return a + (b - a) * t


def prog(t, a, b):
    """0..1 progress of time t between a and b."""
    return _c01((t - a) / max(1e-6, b - a))


def fx_alpha(spr, op):
    """The sprite with its opacity multiplied by op."""
    if op >= 0.999:
        return spr
    if op <= 0.002:
        return None
    a = spr.getchannel("A").point([int(i * op) for i in range(256)])
    out = spr.copy()
    out.putalpha(a)
    return out


class It:
    """One thing drawn by an overlay: sprite, place (in 1280x720 picture coordinates), opacity, and f = it follows the moving picture (outlines, name tags and
    bubbles that belong to a person) instead of staying fixed on the screen."""
    __slots__ = ("s", "x", "y", "a", "f")

    def __init__(self, s, x, y, a=1.0, f=False):
        self.s, self.x, self.y, self.a, self.f = s, x, y, a, f


def with_credit(fn, paths):
    """Picture credits are listed in the video description, not on the screen."""
    return fn


def fx_blank(w, h):
    return Image.new("RGBA", (max(1, int(w)), max(1, int(h))), (0, 0, 0, 0))


def txt(text, role, size, fill=(255, 255, 255), stroke=0, stroke_fill=(0, 0, 0), shadow=None, spacing=4, align="left", max_w=None, extrude=None, fill2=None):
    return text_layer(text, FX_F(role, size), fill, fill2, stroke, stroke_fill, shadow, max_w, spacing, align, extrude)


def crop_alpha(spr):
    bb = spr.getchannel("A").getbbox()
    return spr.crop(bb) if bb else spr


def rot_spr(spr, ang, expand=True):
    return spr.rotate(ang, Image.BICUBIC, expand=expand)


def scale_spr(spr, k):
    if abs(k - 1) < 0.01:
        return spr
    return spr.resize((max(1, int(spr.width * k)), max(1, int(spr.height * k))), Image.LANCZOS if k < 1 else Image.BICUBIC)


def center_at(spr, cx, cy):
    return cx - spr.width / 2, cy - spr.height / 2


# ---------- gradients / fades (the black fades behind cards and bars) ----------
@lru_cache(maxsize=64)
def fade_sprite(w, h, side, strength=215, reach=1.0, col=(0, 0, 0)):
    """Black (or coloured) fade that is solid at `side` ('b','t','l','r', 'bl','br','tl','tr') and melts to nothing over `reach` of the sprite."""
    np = _np()
    ys, xs = np.mgrid[0:h, 0:w].astype(np.float32)
    nx, ny = xs / max(1, w - 1), ys / max(1, h - 1)
    d = {"b": 1 - ny, "t": ny, "l": nx, "r": 1 - nx}
    if side in d:
        v = d[side]
    else:
        v = np.zeros_like(nx)
        for ch in side:
            v = np.maximum(v, 0) + 0
        v = np.sqrt(sum((d[ch]) ** 2 for ch in side) / len(side)) if len(side) > 1 else d[side]
    a = np.clip(1 - v / max(1e-3, reach), 0, 1)
    a = a * a * (3 - 2 * a) * strength
    out = np.zeros((h, w, 4), np.uint8)
    out[..., 0], out[..., 1], out[..., 2] = col
    out[..., 3] = a.astype(np.uint8)
    return Image.fromarray(out, "RGBA")


def fx_dim(alpha=150):
    """The background of a full-screen overlay: only a see-through black fade, so the gliding picture stays visible behind it."""
    return Image.new("RGBA", (OW, OH), (0, 0, 0, alpha))


def vignette_sprite(w, h, strength=170):
    np = _np()
    ys, xs = np.mgrid[0:h, 0:w].astype(np.float32)
    d = np.hypot((xs / w - 0.5) / 0.62, (ys / h - 0.5) / 0.62)
    a = np.clip((d - 0.55) / 0.6, 0, 1) ** 1.6 * strength
    out = np.zeros((h, w, 4), np.uint8)
    out[..., 3] = a.astype(np.uint8)
    return Image.fromarray(out, "RGBA")


# ---------- paper ----------
def torn_mask(w, h, amp=5, seed=0, step=6, sides="ltrb"):
    r = random.Random(seed)
    pts = []

    def run(x0, y0, x1, y1, nx, ny, on):
        n = max(2, int(math.hypot(x1 - x0, y1 - y0) / step))
        for i in range(n):
            t = i / n
            j = r.uniform(0, amp) if on else 0
            pts.append((x0 + (x1 - x0) * t + nx * j, y0 + (y1 - y0) * t + ny * j))
    run(0, 0, w, 0, 0, 1, "t" in sides)
    run(w, 0, w, h, -1, 0, "r" in sides)
    run(w, h, 0, h, 0, -1, "b" in sides)
    run(0, h, 0, 0, 1, 0, "l" in sides)
    m = Image.new("L", (w * 2, h * 2), 0)
    ImageDraw.Draw(m).polygon([(x * 2, y * 2) for x, y in pts], fill=255)
    return m.resize((w, h), Image.LANCZOS)


def paper_sprite(w, h, seed=1, fill=(249, 248, 244), amp=5, shadow=True, sides="ltrb", pad=14, grain=6):
    """A torn sheet of paper with a soft shadow. Returns (RGBA sprite, pad): the writing starts at (pad, pad)."""
    np = _np()
    m = torn_mask(w, h, amp, seed, sides=sides)
    base = np.zeros((h, w, 3), np.float32)
    base[:] = fill
    if grain:
        rs = np.random.RandomState(seed)
        base += rs.normal(0, grain, (h, w, 1)).astype(np.float32)
    sheet = Image.fromarray(np.clip(base, 0, 255).astype(np.uint8), "RGB").convert("RGBA")
    sheet.putalpha(m)
    out = fx_blank(w + 2 * pad, h + 2 * pad)
    if shadow:
        sh = Image.new("L", out.size, 0)
        sh.paste(m.point(lambda v: int(v * 0.55)), (pad + 3, pad + 5))
        sh = sh.filter(ImageFilter.GaussianBlur(5))
        sa = Image.new("RGBA", out.size, (0, 0, 0, 255))
        sa.putalpha(sh)
        out = Image.alpha_composite(out, sa)
    out.alpha_composite(sheet, (pad, pad))
    return out, pad


def parchment(w, h, seed=3):
    """Old yellowed paper: the background of the full-page source cards."""
    np = _np()
    rs = np.random.RandomState(seed)
    ys, xs = np.mgrid[0:h, 0:w].astype(np.float32)
    n = rs.normal(0, 1, (h // 8 + 2, w // 8 + 2)).astype(np.float32)
    n = np.asarray(Image.fromarray(((n - n.min()) / (np.ptp(n) + 1e-6) * 255).astype(np.uint8)).resize((w, h), Image.BICUBIC), np.float32) / 255.0
    d = np.hypot((xs / w - 0.5) / 0.7, (ys / h - 0.5) / 0.7)
    base = np.array([243, 232, 205], np.float32)
    img = base[None, None, :] * (0.93 + 0.1 * n[..., None]) * (1 - 0.18 * np.clip(d - 0.55, 0, 1)[..., None])
    img += rs.normal(0, 3, (h, w, 1)).astype(np.float32)
    return Image.fromarray(np.clip(img, 0, 255).astype(np.uint8), "RGB")


def wood_table(w, h, seed=5, dark=0.55, bluish=False):
    """A dark wooden table top (grain along x) with a vignette."""
    np = _np()
    rs = np.random.RandomState(seed)
    ys, xs = np.mgrid[0:h, 0:w].astype(np.float32)
    rows = rs.normal(0, 1, (h // 3 + 2, 1)).astype(np.float32)
    rows = np.asarray(Image.fromarray(((rows - rows.min()) / (np.ptp(rows) + 1e-6) * 255).astype(np.uint8)).resize((w, h), Image.BICUBIC), np.float32) / 255.0
    fine = rs.normal(0, 1, (h, w // 12 + 2)).astype(np.float32)
    fine = np.asarray(Image.fromarray(((fine - fine.min()) / (np.ptp(fine) + 1e-6) * 255).astype(np.uint8)).resize((w, h), Image.BICUBIC), np.float32) / 255.0
    plank = ((ys // max(60, h // 7)).astype(np.int32) % 2).astype(np.float32)
    g = 0.55 * rows + 0.3 * fine + 0.15 * plank
    base = np.array([74, 52, 36] if not bluish else [44, 62, 78], np.float32)
    img = base[None, None, :] * (0.55 + 0.9 * g[..., None]) * dark / 0.55
    d = np.hypot((xs / w - 0.5) / 0.75, (ys / h - 0.5) / 0.75)
    img *= (1 - 0.65 * np.clip(d - 0.35, 0, 1) ** 1.3)[..., None]
    return Image.fromarray(np.clip(img, 0, 255).astype(np.uint8), "RGB")


# ---------- photos ----------
_USED = threading.local()


def fx_load(path, w=0, h=0):
    used = getattr(_USED, "paths", None)
    if used is not None:
        used.append(str(path))
    return _fx_load(path, w, h)


@lru_cache(maxsize=48)
def _fx_load(path, w=0, h=0):
    im = Image.open(path).convert("RGB")
    return ImageOps.fit(im, (w, h), Image.LANCZOS) if w and h else im


def polaroid(img, w, border=0.035, rot=0.0, shadow=True, bw=False, caption=None, cap_role="pop_b", cap_size=18, cap_fill=(20, 20, 20), ratio=None, grain=True):
    """White-framed photo, slightly rotated, with a soft shadow. img: PIL RGB or a path."""
    if isinstance(img, (str, Path)):
        img = fx_load(str(img))
    ratio = ratio or (img.height / img.width)
    bd = max(3, int(w * border))
    ph = int(round((w - 2 * bd) * ratio))
    pic = ImageOps.fit(img, (w - 2 * bd, ph), Image.LANCZOS)
    if bw:
        pic = ImageOps.autocontrast(ImageOps.grayscale(pic), 1).convert("RGB")
        pic = ImageEnhance.Contrast(pic).enhance(1.1)
    cap_h = int(cap_size * 1.9) if caption else 0
    frame = Image.new("RGBA", (w, ph + 2 * bd + cap_h), (247, 246, 242, 255))
    frame.paste(pic, (bd, bd))
    if caption:
        d = ImageDraw.Draw(frame)
        f = FX_F(cap_role, cap_size)
        tw = d.textlength(caption, font=f)
        d.text(((w - tw) / 2, bd + ph + (cap_h + bd) / 2 - cap_size * 0.62), caption, font=f, fill=cap_fill)
    pad = 16
    out = fx_blank(frame.width + 2 * pad, frame.height + 2 * pad)
    if shadow:
        sh = Image.new("L", out.size, 0)
        sh.paste(255, (pad + 3, pad + 6, pad + 3 + frame.width, pad + 6 + frame.height))
        sh = sh.filter(ImageFilter.GaussianBlur(6)).point(lambda v: int(v * 0.6))
        sa = Image.new("RGBA", out.size, (0, 0, 0, 255))
        sa.putalpha(sh)
        out = Image.alpha_composite(out, sa)
    out.alpha_composite(frame, (pad, pad))
    return rot_spr(out, rot) if rot else out


def circle_photo(img, d, ring=(255, 255, 255), ring_w=3, glow=None, poly=0):
    """Round (or slightly polygonal) thumbnail with a thin ring."""
    if isinstance(img, (str, Path)):
        img = fx_load(str(img))
    pic = ImageOps.fit(img, (d, d), Image.LANCZOS).convert("RGBA")
    ss = 3
    m = Image.new("L", (d * ss, d * ss), 0)
    if poly:
        pts = [(d * ss / 2 + math.cos(2 * math.pi * i / poly) * d * ss / 2.02, d * ss / 2 + math.sin(2 * math.pi * i / poly) * d * ss / 2.02) for i in range(poly)]
        ImageDraw.Draw(m).polygon(pts, fill=255)
    else:
        ImageDraw.Draw(m).ellipse([0, 0, d * ss - 1, d * ss - 1], fill=255)
    m = m.resize((d, d), Image.LANCZOS)
    pad = 14 if glow else 6
    out = fx_blank(d + 2 * pad, d + 2 * pad)
    if glow:
        gl = Image.new("L", out.size, 0)
        ImageDraw.Draw(gl).ellipse([pad - 2, pad - 2, pad + d + 2, pad + d + 2], fill=210)
        gl = gl.filter(ImageFilter.GaussianBlur(7))
        ga = Image.new("RGBA", out.size, tuple(glow) + (255,))
        ga.putalpha(gl)
        out = Image.alpha_composite(out, ga)
    pic.putalpha(m)
    out.alpha_composite(pic, (pad, pad))
    rg = Image.new("L", (d * ss, d * ss), 0)
    if poly:
        ImageDraw.Draw(rg).polygon(pts, outline=255, width=ring_w * ss)
    else:
        ImageDraw.Draw(rg).ellipse([0, 0, d * ss - 1, d * ss - 1], outline=255, width=ring_w * ss)
    rg = rg.resize((d, d), Image.LANCZOS)
    rl = Image.new("RGBA", (d, d), tuple(ring) + (255,))
    rl.putalpha(rg)
    out.alpha_composite(rl, (pad, pad))
    return out


# ---------- the red brush "patti" with white text ----------
def patti(text, size=34, color=FX_RED, role="heavy", pad_x=22, pad_y=8, seed=2, grunge=True, max_w=None):
    """Red brush-stroke label with white condensed text (name tags, new/old, split captions). Long text wraps into 2 lines."""
    f = FX_F(role, size)
    tmp = ImageDraw.Draw(Image.new("L", (4, 4)))
    text = str(text).strip() or " "
    if max_w and tmp.textlength(text, font=f) > max_w:
        text = "\n".join(wrap_text(tmp, text, f, max_w))
    bb = tmp.multiline_textbbox((0, 0), text, font=f, align="center", spacing=2)
    tw, th = bb[2] - bb[0], bb[3] - bb[1]
    w, h = int(tw + 2 * pad_x + 26), int(th + 2 * pad_y + 12)
    r = random.Random(seed)
    ss = 2
    m = Image.new("L", (w * ss, h * ss), 0)
    d = ImageDraw.Draw(m)
    top, bot = 4, h - 4
    pts = [(2, top + r.uniform(0, 4))]
    for i in range(1, 12):
        pts.append((2 + (w - 14) * i / 12, top + r.uniform(-1.5, 2.5)))
    pts.append((w - 3, top + r.uniform(0, 5)))
    pts.append((w - 10, (top + bot) / 2 + r.uniform(-3, 3)))
    pts.append((w - 3, bot - r.uniform(0, 5)))
    for i in range(11, 0, -1):
        pts.append((2 + (w - 14) * i / 12, bot + r.uniform(-2.5, 1.5)))
    pts.append((2, bot - r.uniform(0, 4)))
    pts.append((9, (top + bot) / 2 + r.uniform(-2, 2)))
    d.polygon([(x * ss, y * ss) for x, y in pts], fill=255)
    m = m.resize((w, h), Image.LANCZOS)
    out = Image.new("RGBA", (w, h), tuple(color) + (255,))
    out.putalpha(m)
    t = Image.new("L", (w, h), 0)
    ImageDraw.Draw(t).multiline_text(((w - tw) / 2 - bb[0] + 4, (h - th) / 2 - bb[1] - 1), text, font=f, fill=255, align="center", spacing=2)
    if grunge:
        np = _np()
        rs = np.random.RandomState(seed)
        nz = (rs.rand(h, w) > 0.06).astype(np.uint8) * 255
        t = ImageChops.multiply(t, Image.fromarray(nz, "L"))
    white = Image.new("RGBA", (w, h), (255, 255, 255, 255))
    white.putalpha(t)
    out.alpha_composite(white)
    return out


def wipe_x(spr, p):
    """Left-to-right reveal of a sprite (p 0..1)."""
    if p >= 0.999:
        return spr
    w = max(1, int(spr.width * p))
    if p <= 0.01:
        return None
    out = fx_blank(spr.width, spr.height)
    out.paste(spr.crop((0, 0, w, spr.height)), (0, 0))
    return out


# ---------- text block with word boxes: the evidence that is underlined while it is spoken ----------
class TB:
    """Paragraphs of text laid out in lines. Remembers the box of every word of the paragraph that is marked, so a highlight can follow the speech."""

    def __init__(self, paras, max_w, align="left", line_gap=1.22):
        probe = ImageDraw.Draw(Image.new("L", (4, 4)))
        lines = []  # (para index, [(word, x_rel, w)], font, fill, line_h, is_marked)
        self.max_w = max_w
        for pi, p in enumerate(paras):
            f = FX_F(p["role"], p["size"])
            words = str(p["t"]).split()
            cur, curw = [], 0
            sp = probe.textlength(" ", font=f)
            row = []
            for w_ in words:
                ww = probe.textlength(w_, font=f)
                if cur and curw + sp + ww > max_w:
                    row.append(cur)
                    cur, curw = [], 0
                cur.append((w_, curw + (sp if cur else 0), ww))
                curw += (sp if len(cur) > 1 else 0) + ww
            if cur:
                row.append(cur)
            for ln in row:
                lines.append((pi, ln, f, p.get("fill", (255, 255, 255)), int(p["size"] * line_gap), bool(p.get("mark")), p.get("gap", 0), p.get("align", align), p.get("stroke", 0), p.get("shadow")))
        self.paras = paras
        y = 0
        self.words = []   # dicts: para, idx, x0, y0, x1, y1, c0, c1 (marked paragraph only)
        placed = []
        wmax = 0
        for (pi, ln, f, fill, lh, marked, gap, al, strk, shd) in lines:
            y += gap if (placed and placed[-1][0] != pi) else 0
            lw = (ln[-1][1] + ln[-1][2]) if ln else 0
            wmax = max(wmax, lw)
            placed.append((pi, ln, f, fill, lh, marked, y, lw, al, strk, shd))
            y += lh
        self.total_chars = sum(sum(len(w_[0]) + 1 for w_ in pl[1]) for pl in placed)
        self.w, self.h = int(max(wmax, 1)) + 8, int(y) + 10
        self.sprite = fx_blank(self.w, self.h)
        d = ImageDraw.Draw(self.sprite)
        cc = {}
        wi = {}
        self.lines = []   # (y0, y1, x0, x1, chars) of every line, in reading order (for the typewriter reveal)
        for (pi, ln, f, fill, lh, marked, yy, lw, al, strk, shd) in placed:
            x_off = 0 if al == "left" else ((self.w - 8 - lw) if al == "right" else (self.w - 8 - lw) / 2)
            self.lines.append((yy, yy + lh, x_off, x_off + lw + 6, sum(len(w_[0]) + 1 for w_ in ln)))
            for (w_, xr, ww) in ln:
                x = x_off + xr + 2
                if shd:
                    d.text((x + shd[0], yy + shd[1]), w_, font=f, fill=(0, 0, 0, shd[2]))
                d.text((x, yy), w_, font=f, fill=tuple(fill) + (255,), stroke_width=strk, stroke_fill=(0, 0, 0, 255))
                if marked:
                    c0 = cc.get(pi, 0)
                    wi[pi] = wi.get(pi, -1) + 1
                    asc, desc = f.getmetrics()
                    self.words.append({"para": pi, "idx": wi[pi], "x0": x, "x1": x + ww, "y0": yy + asc * 0.12, "y1": yy + asc + desc * 0.55, "yb": yy + asc * 1.02 + 2, "c0": c0, "c1": c0 + len(w_), "line": yy})
                    cc[pi] = c0 + len(w_) + 1

    def find(self, quote):
        """Char range (in the marked paragraph) of the evidence text; falls back to the whole paragraph."""
        for pi, p in enumerate(self.paras):
            if p.get("mark"):
                body = " ".join(str(p["t"]).split())
                q = " ".join(str(quote or "").split())
                i = body.lower().find(q.lower()) if q else -1
                return (i, i + len(q)) if i >= 0 else (0, len(body))
        return (0, 0)

    def partial(self, p):
        """The text as if it was being typed: p 0..1 of all characters, line after line, the last line cut at the typing position."""
        if p >= 0.999:
            return self.sprite
        budget = self.total_chars * _c01(p)
        m = Image.new("L", self.sprite.size, 0)
        md = ImageDraw.Draw(m)
        for (y0, y1, x0, x1, n) in self.lines:
            if budget <= 0:
                break
            if budget >= n:
                md.rectangle([0, int(y0), self.sprite.width, int(y1)], fill=255)
                budget -= n
            else:
                md.rectangle([0, int(y0), int(x0 + (x1 - x0) * budget / max(1, n)), int(y1)], fill=255)
                budget = 0
        out = self.sprite.copy()
        out.putalpha(ImageChops.multiply(out.getchannel("A"), m))
        return out

    def phrase_box(self, phrase):
        """Box (x0, y0, x1, y1) of the words of `phrase` in the marked paragraph (first line of it), or None."""
        for pi, p in enumerate(self.paras):
            if p.get("mark"):
                body = " ".join(str(p["t"]).split())
                i = body.lower().find(" ".join(str(phrase or "").split()).lower())
                if i < 0 or not phrase:
                    return None
                j = i + len(" ".join(str(phrase).split()))
                ws = [w_ for w_ in self.words if w_["c1"] > i and w_["c0"] < j]
                if not ws:
                    return None
                ln = ws[0]["line"]
                ws = [w_ for w_ in ws if w_["line"] == ln]
                return (min(w_["x0"] for w_ in ws), min(w_["y0"] for w_ in ws), max(w_["x1"] for w_ in ws), max(w_["y1"] for w_ in ws))
        return None

    def marks(self, rng, p, style="underline", color=(220, 30, 40), thick=2, pad=2):
        """(under sprite, over sprite) with the highlight of the part of rng that has been spoken so far (p 0..1)."""
        under, over = fx_blank(self.w, self.h), fx_blank(self.w, self.h)
        a, b = rng
        if b <= a or p <= 0:
            return under, over
        du, do = ImageDraw.Draw(under), ImageDraw.Draw(over)
        inr = [w_ for w_ in self.words if w_["c1"] > a and w_["c0"] < b]
        total = sum(w_["x1"] - w_["x0"] + 6 for w_ in inr) or 1.0
        done = total * _c01(p)            # the highlight runs smoothly over the pixels of the words, not word by word
        segs = {}   # per line: [x_start, x_end, y0, y1, yb]
        cum = 0.0
        for w_ in inr:
            ww = w_["x1"] - w_["x0"] + 6
            if cum >= done:
                break
            frac = _c01((done - cum) / ww)
            x1 = w_["x0"] + (w_["x1"] - w_["x0"]) * frac
            s = segs.setdefault(w_["line"], [w_["x0"], x1, w_["y0"], w_["y1"], w_["yb"]])
            s[1] = max(s[1], x1)
            cum += ww
        for s in segs.values():
            if style == "underline":
                do.line([(s[0] - pad, s[4]), (s[1] + pad, s[4] + 0.6)], fill=tuple(color) + (255,), width=thick)
            elif style == "marker":
                du.rounded_rectangle([s[0] - 3, s[2], s[1] + 3, s[3]], radius=3, fill=tuple(color) + (235,))
            elif style == "mu":   # marker with a thin red line under it (reference 6:30)
                du.rounded_rectangle([s[0] - 3, s[2], s[1] + 3, s[3]], radius=3, fill=tuple(color) + (235,))
                do.line([(s[0] - 3, s[4] + 2), (s[1] + 3, s[4] + 2.6)], fill=(222, 30, 40, 255), width=2)
            elif style == "box":
                du.rounded_rectangle([s[0] - 3, s[2] - 1, s[1] + 3, s[3] + 1], radius=4, fill=tuple(color) + (110,))
        return under, over


# ---------- the person cut out of a picture (outline glow, name behind the head, ...) ----------
_SEG = {"sess": None, "tried": False, "cache": {}}
_SEG_LOCK = threading.RLock()


def _seg_session():
    if not _SEG["tried"]:
        _SEG["tried"] = True
        try:
            from rembg import new_session
            for nm in ("u2net_human_seg", "u2net", "u2netp"):
                try:
                    _SEG["sess"] = new_session(nm)
                    log("cutout: rembg", nm)
                    break
                except Exception as e:  # noqa
                    log("cutout model", nm, "failed:", str(e)[:80])
        except Exception as e:  # noqa
            log("cutout: rembg not available (" + type(e).__name__ + "), GrabCut is used")
    return _SEG["sess"]


def _grabcut(im):
    import cv2
    np = _np()
    w0, h0 = 480, 270
    a = np.asarray(im.resize((w0, h0), Image.BILINEAR), np.uint8)[..., ::-1].copy()
    cx, cy = subject_center(im)
    cxp = int(cx * w0) if cx <= 1 else int(cx / im.width * w0)
    rect = (int(max(1, cxp - 0.36 * w0)), 4, int(min(w0 - 2, 0.72 * w0)), h0 - 8)
    if rect[0] + rect[2] > w0 - 1:
        rect = (rect[0], rect[1], w0 - 1 - rect[0], rect[3])
    mask = np.zeros((h0, w0), np.uint8)
    bgm, fgm = np.zeros((1, 65), np.float64), np.zeros((1, 65), np.float64)
    cv2.grabCut(a, mask, rect, bgm, fgm, 4, cv2.GC_INIT_WITH_RECT)
    m = np.where((mask == 1) | (mask == 3), 255, 0).astype(np.uint8)
    k = np.ones((5, 5), np.uint8)
    m = cv2.morphologyEx(m, cv2.MORPH_OPEN, k)
    m = cv2.morphologyEx(m, cv2.MORPH_CLOSE, np.ones((9, 9), np.uint8))
    n, lab, stats, _c = cv2.connectedComponentsWithStats(m)
    keep = np.zeros_like(m)
    for i in range(1, n):
        if stats[i, cv2.CC_STAT_AREA] > 0.04 * w0 * h0:
            keep[lab == i] = 255
    return Image.fromarray(keep, "L")


def _subject_mask(path, main=False):
    """Soft mask (L, size OWxOH, the picture panel) of the people in a picture, or None when it cannot be cut out well."""
    key = (str(path), bool(main))
    if key in _SEG["cache"]:
        return _SEG["cache"][key]
    res = None
    try:
        im = ImageOps.fit(headroom_image(str(path)), (OW, OH), Image.LANCZOS)
        small = im.resize((640, 360), Image.LANCZOS)
        m = None
        sess = _seg_session()
        if sess is not None:
            try:
                from rembg import remove
                m = remove(small, session=sess, only_mask=True)
                m = m.convert("L") if hasattr(m, "convert") else None
            except Exception as e:  # noqa
                log("cutout rembg failed:", type(e).__name__, str(e)[:80])
        if m is None:
            try:
                m = _grabcut(small)
            except Exception as e:  # noqa
                log("cutout grabcut failed:", type(e).__name__, str(e)[:80])
        if m is not None:
            np = _np()
            if main:   # only the main person: the biggest piece of the cut-out and the pieces that are nearly as big
                try:
                    import cv2
                    mm = (np.asarray(m, np.uint8) > 127).astype(np.uint8)
                    n_, lab, st, _c = cv2.connectedComponentsWithStats(mm)
                    if n_ > 2:
                        big = max(st[i, cv2.CC_STAT_AREA] for i in range(1, n_))
                        keep = np.zeros_like(mm)
                        for i in range(1, n_):
                            if st[i, cv2.CC_STAT_AREA] >= 0.45 * big:
                                keep[lab == i] = 255
                        m = Image.fromarray(keep, "L")
                except Exception:  # noqa
                    pass
            frac = float((np.asarray(m, np.float32) > 127).mean())
            if 0.03 < frac < 0.85:
                res = m.resize((OW, OH), Image.BICUBIC).filter(ImageFilter.GaussianBlur(1.6))
            else:
                log(f"cutout rejected (covers {frac:.2f} of the picture)")
    except Exception as e:  # noqa
        log("cutout failed:", type(e).__name__, str(e)[:80])
    _SEG["cache"][key] = res
    return res


def subject_mask(path, main=False):
    with _SEG_LOCK:   # the cut-out model is used by one render thread at a time
        return _subject_mask(path, main)


def mask_bbox(m, thr=120):
    return m.point(lambda v: 255 if v > thr else 0).getbbox()


def outline_glow(m, color=(255, 150, 40), width=3, glow=24, glow_a=190, behind=True):
    """RGBA of the outline of a person (and a soft glow of the same colour behind it)."""
    big = m.point(lambda v: 255 if v > 110 else 0)
    dil = big.filter(ImageFilter.MaxFilter(2 * width + 1))
    ring = ImageChops.subtract(dil, big).filter(ImageFilter.GaussianBlur(0.8))
    out = fx_blank(*m.size)
    if glow:
        g = dil.filter(ImageFilter.GaussianBlur(glow)).point(lambda v: int(min(255, v * glow_a / 255 * 1.4)))
        g = ImageChops.multiply(g, ImageChops.invert(big.filter(ImageFilter.GaussianBlur(1.5))))  # the glow is BEHIND the person: nothing on the person
        ga = Image.new("RGBA", m.size, tuple(color) + (255,))
        ga.putalpha(g)
        out = Image.alpha_composite(out, ga)
    ra = Image.new("RGBA", m.size, tuple(color) + (255,))
    ra.putalpha(ring)
    return Image.alpha_composite(out, ra)


MULTI_PEOPLE = set()   # pictures that were asked to show more than one person


def one_person(path, m):
    """True only when the picture clearly has ONE person. When in doubt: no outline."""
    if m is None or str(path) in MULTI_PEOPLE:
        return False
    try:
        import cv2
        np = _np()
        gray = np.asarray(ImageOps.fit(headroom_image(str(path)), (960, 540)).convert("L"))
        casc = cv2.CascadeClassifier(cv2.data.haarcascades + "haarcascade_frontalface_default.xml")
        if len(casc.detectMultiScale(gray, 1.1, 5, minSize=(28, 28))) > 1:
            return False
        a = (np.asarray(m.resize((240, 135)), np.uint8) > 120).astype(np.uint8)
        n, _lab, st, _c = cv2.connectedComponentsWithStats(a, 8)
        areas = sorted((int(st[i, cv2.CC_STAT_AREA]) for i in range(1, n)), reverse=True)
        return bool(areas) and not (len(areas) > 1 and areas[1] > max(150, 0.12 * areas[0]))
    except Exception:  # noqa
        return False


def cutout_rgba(path, m):
    """The person only (the picture's own pixels where the mask is set)."""
    im = ImageOps.fit(headroom_image(str(path)), (OW, OH), Image.LANCZOS).convert("RGBA")
    im.putalpha(m)
    return im


# =====================================================================================================================
# THE TECHNIQUES.  Every prep_<kind>(ov) returns fn(tl, dur) -> [It, ...]   (tl = seconds since the overlay started)
# ov: {"img": picture path, "p": params, "assets": {name: path}, "dur": nominal length, "seed": int}
# Coordinates in It are panel coordinates (OWxOH); C(x, y) turns picture-frame coordinates (1280x720) into them.
# =====================================================================================================================
def C(x, y):
    return x + OX, y + OY


def fx_panel(ov):
    return ImageOps.fit(headroom_image(str(ov["img"])), (OW, OH), Image.LANCZOS)


def person_clusters(m, n):
    np = _np()
    a = np.asarray(m.resize((190, 107), Image.BILINEAR), np.uint8) > 120
    ys, xs = np.nonzero(a)
    if len(xs) < 20 or n < 1:
        return []
    xs = xs.astype(np.float32)
    cs = np.quantile(xs, [(i + 0.5) / n for i in range(n)]).astype(np.float32)
    lab = np.zeros(len(xs), np.int32)
    for _ in range(14):
        lab = np.argmin(np.abs(xs[:, None] - cs[None, :]), axis=1)
        for i in range(n):
            if (lab == i).any():
                cs[i] = xs[lab == i].mean()
    sx, sy = OW / 190.0, OH / 107.0
    out = []
    for i in sorted(range(n), key=lambda j: cs[j]):
        sel = lab == i
        if not sel.any():
            continue
        out.append({"cx": float(cs[i] * sx), "x0": float(xs[sel].min() * sx), "x1": float(xs[sel].max() * sx),
                    "y0": float(ys[sel].min() * sy), "y1": float(ys[sel].max() * sy)})
    return out


def glow_text(text, role, size, fill=(255, 255, 255), glow=(255, 60, 30), blur=14, ga=0.9, stroke=0, stroke_fill=(0, 0, 0), spacing=0):
    t = txt(text, role, size, fill, stroke=stroke, stroke_fill=stroke_fill, spacing=spacing)
    pad = blur * 3
    out = fx_blank(t.width + 2 * pad, t.height + 2 * pad)
    g = Image.new("L", out.size, 0)
    g.paste(t.getchannel("A"), (pad, pad))
    g = g.filter(ImageFilter.GaussianBlur(blur)).point(lambda v: int(min(255, v * 1.6 * ga)))
    ga_ = Image.new("RGBA", out.size, tuple(glow) + (255,))
    ga_.putalpha(g)
    out = Image.alpha_composite(out, ga_)
    out.alpha_composite(t, (pad, pad))
    return out


def stroke_spr(w, h, pts, color, width, glow=10):
    """Poly-line with glow, used for the red X and green tick."""
    pad = glow * 3
    spr = fx_blank(w + 2 * pad, h + 2 * pad)
    L = Image.new("L", spr.size, 0)
    d = ImageDraw.Draw(L)
    d.line([(x + pad, y + pad) for x, y in pts], fill=255, width=width, joint="curve")
    for x, y in pts:
        d.ellipse([x + pad - width / 2, y + pad - width / 2, x + pad + width / 2, y + pad + width / 2], fill=255)
    g = L.filter(ImageFilter.GaussianBlur(glow)).point(lambda v: min(255, int(v * 1.5)))
    ga = Image.new("RGBA", spr.size, tuple(color) + (255,))
    ga.putalpha(g)
    spr = Image.alpha_composite(spr, ga)
    core = Image.new("RGBA", spr.size, tuple(min(255, c + 60) for c in color) + (255,))
    core.putalpha(L)
    spr.alpha_composite(core)
    return spr, pad


def partial_poly(pts, p):
    """First part (0..1) of a poly-line, as a list of points."""
    segs = [math.hypot(pts[i + 1][0] - pts[i][0], pts[i + 1][1] - pts[i][1]) for i in range(len(pts) - 1)]
    tot = sum(segs) or 1
    goal, acc, out = tot * _c01(p), 0, [pts[0]]
    for i, s in enumerate(segs):
        if acc + s <= goal:
            out.append(pts[i + 1])
            acc += s
        else:
            f = (goal - acc) / max(1e-6, s)
            out.append((pts[i][0] + (pts[i + 1][0] - pts[i][0]) * f, pts[i][1] + (pts[i + 1][1] - pts[i][1]) * f))
            break
    return out


@lru_cache(maxsize=64)
def _mark_sprite(kind, d, color, glow=9, width=9):
    """Red X or green tick that fits a box of d px, as a function of the drawn part p (cached per 1/12)."""
    return kind, d, color


def mark_poly(kind, d):
    if kind == "x":
        return [[(0.12 * d, 0.12 * d), (0.88 * d, 0.88 * d)], [(0.88 * d, 0.12 * d), (0.12 * d, 0.88 * d)]]
    return [[(0.1 * d, 0.55 * d), (0.38 * d, 0.84 * d), (0.92 * d, 0.16 * d)]]


def draw_mark(kind, d, p, color=None, width=None):
    """RGBA sprite of the mark (kind 'x' red / 'v' green) drawn up to p."""
    color = color or ((255, 40, 40) if kind == "x" else (60, 235, 90))
    width = width or max(5, int(d * 0.075))
    polys = mark_poly(kind, d)
    n = len(polys)
    spr, pad = None, 0
    base = fx_blank(int(d + 30 * 3), int(d + 30 * 3))
    for i, pl in enumerate(polys):
        pp = _c01(p * n - i)
        if pp <= 0:
            continue
        s, pad = stroke_spr(int(d), int(d), partial_poly(pl, pp), color, width, glow=10)
        base.alpha_composite(s, (0, 0)) if s.width <= base.width else None
    return base, 30


# ---------------------------------------------------------------- name_patti
def person_at(mask, pos):
    """The part of the cut-out mask that belongs to the person whose face is at pos."""
    cx = int(pos[0] * OW)
    window = Image.new("L", mask.size, 0)
    window.paste(mask.crop((max(0, cx - int(0.15 * OW)), 0, min(OW, cx + int(0.15 * OW)), OH)), (max(0, cx - int(0.15 * OW)), 0))
    return window if window.getbbox() else None


def prep_spotlight(ov):
    """Yellow or red glowing outline around the person the sentence is about."""
    mask = subject_mask(ov["img"])
    items = []
    if mask is not None and not one_person(ov["img"], mask):
        mask = person_at(mask, ov["p"]["pos"]) if ov["p"].get("pos") else None
    if mask is not None:
        colour = (255, 40, 40) if ov["p"].get("red") else (255, 205, 40)
        full = outline_glow(mask, colour, 5, 32, 225)
        bb = full.getchannel("A").getbbox()
        if bb:
            items = [(full.crop(bb), bb[0], bb[1])]

    def fn(tl, dur):
        return [It(g, x, y, ease_out(prog(tl, 0.0, 0.4)), True) for g, x, y in items]
    return fn


PEOPLE_COUNT = {}   # picture -> how many people the AI saw in it
_FEMALE_RE = re.compile(r"\b(woman|girl|female|lady|mother|wife|daughter|bride)\b", re.I)
_MALE_RE = re.compile(r"\b(man|boy|male|father|husband|son|groom)\b", re.I)


def gender_of(desc):
    """"m" / "f" from a character description, "" when it does not say."""
    f, m = _FEMALE_RE.search(desc), _MALE_RE.search(desc)
    if f and (not m or f.start() < m.start()):
        return "f"
    return "m" if m else ""


def locate_names(img, names):
    """Where each NAMED person is in the picture: [(x, y) of the face, or None]. A man's name never goes to a woman and the other way round."""
    none = [None] * len(names)
    if not (GEMINI_KEY and img and names):
        return none
    who, want = [], []
    for nm in names:
        c = next((c for c in (CAST.get("chars") or {}).values() if str(c.get("name", "")).split()[:1] and str(c["name"]).split()[0].lower() == nm.split()[0].lower()), None)
        desc = c["desc"] if c else ""
        who.append(f"{nm}: {desc or 'no description'}")
        want.append(gender_of(desc))
    try:
        im = Image.open(img).convert("RGB")
        im.thumbnail((896, 896))
        buf = io.BytesIO()
        im.save(buf, "JPEG", quality=85)
        txt_, _ = gemini("Match these people of a story to the faces in this picture, using gender, age and clothes:\n" + "\n".join(who)
                         + '\nNever give a man\'s name to a woman or a woman\'s name to a man. A person who is not in the picture, or whom you cannot tell for certain, is null. '
                         'Answer ONLY JSON {"people": number of persons visible, "p": [{"x": 0.3, "y": 0.3, "face": "m" or "f", "name_gender": "m" or "f"} or null, ...]} '
                         "in the same order; x, y = face centre as fractions of width and height.", temperature=0.0, image=base64.b64encode(buf.getvalue()).decode())
        d = parse_json(txt_)
        PEOPLE_COUNT[str(img)] = int(d.get("people") or 0)
        pos = []
        for i, p in enumerate((list(d["p"]) + none)[:len(names)]):
            expected = (want[i] or str((p or {}).get("name_gender") or "")) if p else ""
            pos.append((float(p["x"]), float(p["y"])) if p and expected and str(p.get("face")) == expected else None)
        found = [p for p in pos if p]
        if any(abs(a[0] - b[0]) < 0.08 for i, a in enumerate(found) for b in found[i + 1:]):   # two names on one face
            return none
        return pos
    except Exception as e:  # noqa
        log("names could not be matched to faces:", str(e)[:80])
        return none


def neutral_names(names, at=None, ymax=0.82):
    """One name at a time in the lower middle: used when it is not certain which face is whose."""
    sprs = [txt(nm, "heavy", 54, (240, 240, 240), shadow=(2, 3, 5, 0.8), max_w=int(0.8 * W)) for nm in names]
    fade = fade_sprite(OW, int(0.32 * OH), "b", 150, 1.0)

    def fn(tl, dur):
        out = [It(fade, 0, OH - fade.height, ease_out(prog(tl, 0.0, 0.5)))]
        i, start = name_turn_at(at, len(sprs), tl, dur)
        s_ = wipe_x(sprs[i], ease_out(prog(tl, start + 0.1, start + 0.5)))
        if s_ is not None:
            out.append(It(s_, OX + W / 2 - sprs[i].width / 2, OY + ymax * H, 1.0))
        return out
    return fn


def name_turn_at(at, n, tl, dur):
    """Which of n names is on screen at time tl, and since when (at = the share of the overlay at which each name is spoken)."""
    times = [(at[i] if at and i < len(at) and at[i] is not None else i / n) * dur for i in range(n)]
    times[times.index(min(times))] = 0.0
    now = max((t, i) for i, t in enumerate(times) if t <= tl) if tl >= 0 else (0.0, 0)
    return now[1], now[0]


def prep_name_patti(ov):
    p = ov["p"]
    name = str(p.get("name") or "").upper()
    pos = (p.get("pos") or [None])[0]
    if "pos" in p and not pos:
        return neutral_names([name], ymax=float(p.get("ymax") or 0.82))
    pat = patti(name, size=int(p.get("size") or 62), seed=ov["seed"])
    mask = subject_mask(ov["img"]) if p.get("cutout", True) else None
    glow = None
    gx, gy = 0, 0
    if mask is not None and one_person(ov["img"], mask):
        full = outline_glow(mask, (255, 205, 70), 2, 30, 150)
        bb = full.getchannel("A").getbbox()
        if bb:
            bb = (max(0, bb[0] - 4), max(0, bb[1] - 4), min(OW, bb[2] + 4), min(OH, bb[3] + 4))
            glow, gx, gy = full.crop(bb), bb[0], bb[1]
        mb = mask_bbox(mask)
    else:
        mb = None
    if mb:
        px = mb[0] + (mb[2] - mb[0]) * 0.74 - pat.width / 2
        py = mb[1] + (mb[3] - mb[1]) * 0.80 - pat.height / 2
        px = min(max(px, OX + 30), OX + W - pat.width - 30)
        py = min(max(py, OY + 0.55 * H), OY + 0.88 * H)
    else:
        px, py = OX + 0.60 * W, OY + 0.79 * H
    if pos:   # right under the face of exactly this person
        px = min(max(pos[0] * OW - pat.width / 2, OX + 30), OX + W - pat.width - 30)
        py = min(max(pos[1] * OH + 0.2 * H, OY + 0.55 * H), OY + 0.86 * H)
    if p.get("ymax"):          # stays above the year / month slider
        py = min(py, OY + float(p["ymax"]) * H - pat.height / 2)
    if p.get("avoid_left"):   # a place name stands in the lower left corner at the same time
        px = max(px, OX + 0.50 * W)
    py -= float(p.get("lift") or 0)      # a year slider is at the bottom: the tag stands above it

    def fn(tl, dur):
        out = []
        if glow is not None:
            out.append(It(glow, gx, gy, ease_out(prog(tl, 0.0, 0.45)), True))
        s = wipe_x(pat, prog(tl, 0.45, 1.25))    # ribbon and letters come together (S, SU, SUM ... as in the reference)
        if s is not None:
            out.append(It(s, px, py, 1.0, True))
        return out
    return fn


# ---------------------------------------------------------------- relation_names (names next to the people)
def prep_relation_names(ov):
    names = [str(n).upper() for n in (ov["p"].get("names") or [])][:3]
    pos = ov["p"].get("pos")
    if pos is not None:
        ymax, at = float(ov["p"].get("ymax") or 0.84), ov["p"].get("at")
        if len(pos) != len(names) or not all(pos):
            return neutral_names(names, at, ymax)
        sprs = [txt(nm, "heavy", 54, (240, 240, 240), shadow=(2, 3, 5, 0.8)) for nm in names]
        fade = fade_sprite(OW, int(0.32 * OH), "b", 120, 1.0)
        placed = [(min(max(fx_ * OW - spr.width / 2, OX + 24), OX + W - spr.width - 24),
                   min(max(fy_ * OH + 0.2 * H, OY + 0.4 * H), OY + ymax * H - spr.height / 2))
                  for spr, (fx_, fy_) in zip(sprs, pos)]

        def fn_pos(tl, dur):
            i, start = name_turn_at(at, len(sprs), tl, dur)
            out = [It(fade, 0, OH - fade.height, ease_out(prog(tl, 0.0, 0.5)))]
            s_ = wipe_x(sprs[i], ease_out(prog(tl, start + 0.1, start + 0.5)))
            if s_ is not None:
                out.append(It(s_, placed[i][0], placed[i][1], 1.0, True))
            return out
        return fn_pos
    mask = subject_mask(ov["img"])
    cl = person_clusters(mask, len(names)) if mask is not None else []
    glow = None
    gx = gy = 0
    if mask is not None and one_person(ov["img"], mask):
        full = outline_glow(mask, (255, 130, 40), 3, 22, 200)
        bb = full.getchannel("A").getbbox()
        if bb:
            glow, gx, gy = full.crop(bb), bb[0], bb[1]
    items = []
    n = len(names)
    for i, nm in enumerate(names):
        words = nm.split()
        big = (i == n - 1) or n == 1
        size = 74 if big else 54
        spr = txt("\n".join(words) if len(words) > 1 and big else nm, "heavy", size, (240, 240, 240), shadow=(2, 3, 5, 0.8), spacing=-4, align="left")
        if cl and i < len(cl):
            c = cl[i]
            if big:
                x = min(c["x1"] + 14, OX + W - spr.width - 24)
                y = c["y0"] + 0.18 * (c["y1"] - c["y0"])
            else:
                x = c["cx"] - spr.width / 2
                y = OY + 0.88 * H - spr.height / 2 - float(ov["p"].get("lift") or 0)
        else:
            x = OX + (0.28 + 0.4 * i / max(1, n - 1 if n > 1 else 1)) * W - spr.width / 2 if n > 1 else OX + 0.62 * W
            y = OY + (0.45 if big else 0.84) * H
        items.append((spr, x, y, 0.35 + 0.45 * i))
    fade = fade_sprite(OW, int(0.32 * OH), "b", 120, 1.0)

    def fn(tl, dur):
        out = []
        if glow is not None:
            out.append(It(glow, gx, gy, ease_out(prog(tl, 0.0, 0.5)), True))
        out.append(It(fade, 0, OH - fade.height, ease_out(prog(tl, 0.0, 0.5))))
        for spr, x, y, t0 in items:
            s = wipe_x(spr, ease_out(prog(tl, t0, t0 + 0.45)))
            if s is not None:
                out.append(It(s, x, y, 1.0, True))
        return out
    return fn


# ---------------------------------------------------------------- year slider (also month / date / range)
MONTHS3 = ["JAN", "FEB", "MAR", "APR", "MAY", "JUN", "JUL", "AUG", "SEP", "OCT", "NOV", "DEC"]


def slider_label(p):
    y, mo, d = p.get("year"), p.get("month"), p.get("day")
    y2, mo2 = p.get("year2"), p.get("month2")

    def one(y, mo, d):
        s = ""
        if d:
            s += f"{int(d)} "
        if mo:
            s += (MONTHS3[int(mo) - 1] if isinstance(mo, int) or str(mo).isdigit() else str(mo)[:3].upper()) + " "
        return (s + str(int(y))).strip()
    a = one(y, mo, d)
    return a + " - " + one(y2, mo2, None) if y2 else a


def prep_year_slider(ov):
    p = ov["p"]
    year = int(p.get("year") or 2000)
    full = bool(p.get("day"))
    step = 10 if full else 2
    ppy = (210 / step)          # pixels per year
    direction = -1 if p.get("backward") else 1
    label = slider_label(p)
    span = 46
    y0 = year - span
    sw = int(2 * span * ppy) + W
    strip = fx_blank(sw, 90)
    d = ImageDraw.Draw(strip)
    ft = FX_F("cond", 25)
    first = (y0 // step) * step
    for yy in range(first, year + span + step, step):
        x = (yy - y0) * ppy + W / 2
        d.line([(x, 38), (x, 58)], fill=(255, 255, 255, 235), width=2)
        s = f"{yy}s" if step == 10 else str(yy)
        tw = d.textlength(s, font=ft)
        d.text((x - tw / 2, 6), s, font=ft, fill=(235, 235, 235, 235))
    d.line([(0, 48), (sw, 48)], fill=(255, 255, 255, 235), width=2)
    # the visible window of the strip: centred on `year`; at the start it is shifted by 11 years (earlier or later)
    lab = txt(label, "cond", 33, (255, 255, 255), stroke=0)
    bw_, bh_ = lab.width + 30, lab.height + 10
    box = fx_blank(bw_, bh_)
    ImageDraw.Draw(box).rounded_rectangle([0, 0, bw_ - 1, bh_ - 1], radius=5, fill=(8, 34, 92, 245), outline=(190, 210, 255, 235), width=2)
    box.alpha_composite(lab, ((bw_ - lab.width) // 2, (bh_ - lab.height) // 2 - 1))
    fade_b = fade_sprite(OW, int(0.27 * OH), "b", 235, 1.0)
    fade_l = fade_sprite(int(0.16 * OW), int(0.27 * OH), "l", 150, 1.0)
    fade_r = fade_sprite(int(0.16 * OW), int(0.27 * OH), "r", 150, 1.0)
    ybar = OY + int(0.885 * H)

    def fn(tl, dur):
        a_in = ease_out(prog(tl, 0.0, 0.45))
        t_end = 2.1      # a long scroll that slows down softly; reference: the line draws in from the left, the ticks fade in, the years scroll, then the date pops
        k = ease_settle(prog(tl, 0.2, t_end))
        off = (1 - k) * 32 * ppy * direction   # the strip slides: later years come from the right when going forward
        sx = int(W / 2 - (W / 2) + off)
        win = strip.crop((int(sw / 2 - W / 2 - off), 0, int(sw / 2 + W / 2 - off), 90))
        out = [It(fade_b, 0, OH - fade_b.height, a_in), It(fade_l, 0, OH - fade_l.height, a_in), It(fade_r, OW - fade_r.width, OH - fade_r.height, a_in)]
        wsl = wipe_x(win, ease_out(prog(tl, 0.1, 0.6)))
        if wsl is not None:
            out.append(It(fx_alpha(wsl, ease_out(prog(tl, 0.1, 0.5))) or wsl, OX, ybar - 48, 1.0))
        dot = fx_blank(26, 26)
        ImageDraw.Draw(dot).ellipse([2, 2, 23, 23], fill=(255, 255, 255, 255))
        out.append(It(dot, OX + W / 2 - 13, ybar - 13, ease_out(prog(tl, 0.5, 0.8))))
        stop = 0.2 + 0.62 * (t_end - 0.2)          # the soft slide already looks stopped here
        pb = ease_back(prog(tl, stop, stop + 0.25))
        if pb > 0.02:
            bsp = scale_spr(box, pb)
            out.append(It(bsp, OX + W / 2 - bsp.width / 2, ybar - 40 - bsp.height / 2 - box.height / 2 + (box.height - bsp.height) / 2, _c01(pb * 1.6)))
        return out
    return fn


# ---------------------------------------------------------------- place_corner
def prep_place_corner(ov):
    p = ov["p"]
    name = str(p.get("name") or "").upper()
    sub = str(p.get("admin") or "").upper()
    key = lambda t: re.sub(r"[^\w]+", "", t.lower())
    sub = ", ".join(x.strip() for x in sub.split(",") if x.strip() and key(x) != key(name))
    big = txt(name, "tech", 78, (255, 255, 255), shadow=(2, 3, 6, 0.75), spacing=2)
    small = txt(sub, "tech", 27, (255, 255, 255), shadow=(1, 2, 4, 0.7), spacing=2) if sub else None
    fade = fade_sprite(int(0.62 * OW), int(0.42 * OH), "bl", 190, 1.0)
    x0 = OX + 0.052 * W
    yb = OY + 0.845 * H - float(p.get("lift") or 0)

    def fn(tl, dur):
        out = [It(fade, 0, OH - fade.height, ease_out(prog(tl, 0.0, 0.5)))]
        s = wipe_x(big, prog(tl, 0.25, 0.95))
        if s is not None:
            out.append(It(s, x0 - 14, yb - big.height + 12, 1.0))
        if small is not None:
            s2 = wipe_x(small, prog(tl, 0.7, 1.3))
            if s2 is not None:
                out.append(It(s2, x0 - 8, yb + 6, 1.0))
        return out
    return fn


# ---------------------------------------------------------------- talking bubbles
def bubble_sprite(text, tail_dx, tail_dy, size=30, max_w=250, seed=1):
    t = txt(text.upper(), "cond", size, (12, 12, 12), spacing=0, align="center", max_w=max_w)
    tb = crop_alpha(t)
    w, h = tb.width + 44, tb.height + 34
    pad = 60
    r = random.Random(seed)
    cv = fx_blank(w + 2 * pad, h + 2 * pad)
    L = Image.new("L", (cv.width * 2, cv.height * 2), 0)
    d = ImageDraw.Draw(L)
    x0, y0, x1, y1 = pad * 2, pad * 2, (pad + w) * 2, (pad + h) * 2
    d.rounded_rectangle([x0, y0, x1, y1], radius=int(min(w, h) * 0.45) * 2, fill=255)
    bx = (x0 + x1) / 2 + max(-w * 0.28, min(w * 0.28, tail_dx * 0.4)) * 2
    by = y1 if tail_dy > 0 else y0
    tipx, tipy = (x0 + x1) / 2 + tail_dx * 2, by + tail_dy * 2
    d.polygon([(bx - 26 * 2, by - (6 if tail_dy > 0 else -6) * 2), (bx + 12 * 2, by - (6 if tail_dy > 0 else -6) * 2), (tipx, tipy)], fill=255)
    fill = L.resize(cv.size, Image.LANCZOS)
    edge = L.filter(ImageFilter.MaxFilter(11)).resize(cv.size, Image.LANCZOS)
    blk = Image.new("RGBA", cv.size, (10, 10, 10, 255))
    blk.putalpha(edge)
    cv = Image.alpha_composite(cv, blk)
    wh = Image.new("RGBA", cv.size, (255, 255, 255, 255))
    wh.putalpha(fill)
    cv.alpha_composite(wh)
    cv.alpha_composite(tb, (pad + (w - tb.width) // 2, pad + (h - tb.height) // 2))
    return cv, pad


def locate_speaker(img, who):
    """Where the head of the speaking man / woman is in this picture, as fractions (x, y). None when no such person is clearly there."""
    female = who.lower() in ("woman", "girl", "female")
    if who.lower() not in ("man", "boy", "male", "woman", "girl", "female") or not GEMINI_KEY:
        return None
    try:
        im = Image.open(img).convert("RGB")
        im.thumbnail((768, 768))
        buf = io.BytesIO()
        im.save(buf, "JPEG", quality=85)
        txt_, _ = gemini(f'Is there clearly a {"woman or girl" if female else "man or boy"} in this picture whose face is visible? Answer ONLY JSON '
                         '{"found": true, "x": 0.4, "y": 0.3} with x, y = centre of that face as fractions of width and height.',
                         temperature=0.0, image=base64.b64encode(buf.getvalue()).decode())
        d = parse_json(txt_)
        return (float(d["x"]), float(d["y"])) if d.get("found") else None
    except Exception as e:  # noqa
        log("speaker could not be located, no bubble:", str(e)[:80])
        return None


def prep_talk_bubbles(ov):
    lines = ov["p"].get("lines") or []
    built = []
    for i, l in enumerate(lines[:4]):
        if not l.get("pos"):
            continue
        hx, hy = l["pos"][0] * OW - OX, l["pos"][1] * OH - OY      # the speaker's face
        text = str(l.get("text") or "")
        probe, pad = bubble_sprite(text, 0, 52, seed=ov["seed"] + i)
        half = (probe.width - 2 * pad) / 2
        cx = hx + half * 0.8 + 30 if hx < W / 2 else hx - half * 0.8 - 30
        cx = min(max(cx, half + 12), W - half - 12)
        by = max(8, hy - probe.height - 5)
        tdx = max(-half - 45, min(half + 45, hx - cx))          # the tail points to the speaker
        spr, pad = bubble_sprite(text, tdx, 52, seed=ov["seed"] + i)
        built.append((spr, cx - spr.width / 2, by))
    n = max(1, len(built))

    def fn(tl, dur):
        out = []
        seg = max(1.6, (dur) / n)
        for i, (spr, bx, by) in enumerate(built):
            t0 = i * seg
            if tl < t0:
                continue
            lt = tl - t0
            last = i == n - 1
            k = ease_back(prog(lt, 0.0, 0.32)) * (0.9 + 0.1 * prog(lt, 0.3, seg))
            if not last and lt > seg - 0.25:
                k *= max(0.0, (seg - lt) / 0.25)
            if k <= 0.03:
                continue
            s = scale_spr(spr, k)
            out.append(It(s, *C(bx + spr.width / 2 - s.width / 2, by + spr.height / 2 - s.height / 2), 1.0, True))
        return out
    return fn


# ---------------------------------------------------------------- question mark
def prep_red_cross(ov):
    """A big red cross where the question mark would be: the sentence says "no"."""
    S = 300
    im = Image.new("RGBA", (S, S), (0, 0, 0, 0))
    d = ImageDraw.Draw(im)
    for a_, b_ in (((50, 50), (250, 250)), ((250, 50), (50, 250))):
        d.line([a_, b_], fill=(228, 28, 36, 255), width=52)
        for x, y in (a_, b_):
            d.ellipse([x - 26, y - 26, x + 26, y + 26], fill=(228, 28, 36, 255))
    np = _np()
    ys, xs = np.mgrid[0:OH, 0:OW].astype(np.float32)
    al = (np.clip(1 - np.hypot((xs / OW - 0.5) / 0.62, (ys / OH - 0.57) / 0.55), 0, 1) ** 0.8 * 175).astype(np.uint8)
    bg = Image.fromarray(np.stack([np.zeros_like(al)] * 3 + [al], -1), "RGBA")

    im = im.resize((190, 190), Image.LANCZOS)

    def fn(tl, dur):
        sp = scale_spr(im, max(0.05, ease_back(prog(tl, 0.05, 0.5))))
        return [It(bg, 0, 0, ease_out(prog(tl, 0.0, 0.3))), It(sp, *C(W / 2 - sp.width / 2, 0.57 * H - sp.height / 2), 1.0)]
    return fn


def ease_settle(x):
    """Quick start, long soft stop."""
    x = _c01(x)
    return 1 - (1 - x) ** 5


def prep_insert(ov):
    src = ov["assets"].get("pic")
    if not src or str(src) == str(ov.get("img")):
        return lambda tl, dur: []
    card = polaroid(src, 560, 0.03, rot=3 if ov["p"].get("side") == "right" else -3, bw=False, ratio=1.45)
    left = ov["p"].get("side") == "left"

    def fn(tl, dur):
        k = ease_out(prog(tl, 0.0, 0.5))
        x = OX + (0.05 * W if left else W - card.width - 0.05 * W) + (1 - k) * (-160 if left else 160)
        return [It(card, x, OY + 0.16 * H, k)]
    return fn


def anchor_words(rows, plan):
    """Moves an overlay to the moment its own word is spoken (never earlier than planned)."""
    by = {r["id"]: r for r in rows}
    for o in plan:
        r = by.get(o["row"])
        rx = ANCHOR_RE.get(o["kind"])
        if not (r and rx and r.get("words")) or o.get("split") or o["kind"] in ("question", "red_cross", "month_slider"):
            continue
        text = " ".join(w[0] for w in r["words"])
        m = rx.search(text)
        if m:
            i = min(len(r["words"]) - 1, text[:m.start()].count(" "))
            o["t0"] = max(o["t0"], r["words"][i][1] - 0.2)


def prep_question(ov):
    q = txt("?", "pop_b", 330, (255, 255, 255), stroke=0, shadow=(4, 8, 12, 0.7))
    q = crop_alpha(q)
    np = _np()
    ys, xs = np.mgrid[0:OH, 0:OW].astype(np.float32)
    d = np.hypot((xs / OW - 0.5) / 0.62, (ys / OH - 0.57) / 0.55)
    a = (np.clip(1 - d, 0, 1) ** 0.8 * 175).astype(np.uint8)
    bg = Image.fromarray(np.stack([np.zeros_like(a)] * 3 + [a], -1), "RGBA")

    def fn(tl, dur):
        a_in = ease_out(prog(tl, 0.0, 0.4))
        k = ease_back(prog(tl, 0.1, 0.6))
        bob = math.sin(tl * 2.2) * 5
        s = scale_spr(q, max(0.05, k))
        return [It(bg, 0, 0, a_in), It(s, *C(W / 2 - s.width / 2, 0.57 * H - s.height / 2 + bob), 1.0)]
    return fn


# ---------------------------------------------------------------- tick / cross circles
CIRC_POS = [(0.50, 0.28), (0.80, 0.28), (0.63, 0.70), (0.88, 0.70)]


def prep_tick_cross(ov):
    items = (ov["p"].get("items") or [])[:4]
    d = 200
    circs = []
    for i, it in enumerate(items):
        im = (ov["assets"].get(f"i{i}") or alt_img(ov, i))
        circs.append((circle_photo(im, d, (255, 255, 255), 3, poly=14), bool(it.get("ok")), it.get("label")))
    spacing = max(0.55, min(1.0, (ov["dur"] - 0.6) / max(1, len(circs))))

    def fn(tl, dur):
        out = []
        for i, (c, ok, lab) in enumerate(circs):
            t0 = 0.25 + i * spacing
            if tl < t0:
                continue
            lt = tl - t0
            k = ease_back(prog(lt, 0, 0.3))
            s = scale_spr(c, max(0.05, k))
            cx, cy = CIRC_POS[i]
            x, y = C(cx * W - s.width / 2, cy * H - s.height / 2)
            out.append(It(s, x, y, 1.0))
            pm = prog(lt, 0.3, 0.7)
            if pm > 0:
                mk, pad = draw_mark("v" if ok else "x", d * 0.95, pm)
                mk = scale_spr(mk, max(0.05, k))
                out.append(It(mk, x + (s.width - mk.width) / 2, y + (s.height - mk.height) / 2, 1.0))
        return out
    return fn


# ---------------------------------------------------------------- new vs old
def prep_new_old(ov):
    p = ov["p"]
    old = ov["assets"].get("old") or alt_img(ov)
    np = _np()
    im = fx_load(old, OW, OH)
    g = ImageOps.grayscale(im)
    g = ImageEnhance.Contrast(g).enhance(1.15)
    ga = np.asarray(g, np.float32)[..., None] / 255.0
    ys, xs = np.mgrid[0:OH, 0:OW].astype(np.float32)
    red = np.array([150, 14, 18], np.float32)
    side = np.clip((xs / OW - 0.5) / 0.5, 0, 1)[..., None]
    out = ga * 255.0 * 0.8 * (0.35 + 0.65 * ga) + red[None, None, :] * (0.30 * (1 - ga))
    out = out * (1 - 0.35 * np.clip(side - 0.6, 0, 1))
    panel = Image.fromarray(np.clip(out, 0, 255).astype(np.uint8), "RGB").convert("RGBA")
    xs0 = int(OX + 0.50 * W)
    m = Image.new("L", (OW, OH), 0)
    md = ImageDraw.Draw(m)
    md.rectangle([xs0, 0, OW, OH], fill=255)
    m = m.filter(ImageFilter.GaussianBlur(14))
    panel.putalpha(m)
    dark = fade_sprite(OW, OH, "b", 150, 1.0)
    ln = txt(str(p.get("label_new") or "NEW STYLE").upper().replace(" ", "\n"), "heavy", 64, (250, 250, 250), stroke=1, stroke_fill=(0, 0, 0), spacing=-6, align="center", shadow=(2, 3, 5, 0.8))
    lo = txt(str(p.get("label_old") or "OLD STYLE").upper().replace(" ", "\n"), "heavy", 64, (250, 250, 250), stroke=1, stroke_fill=(0, 0, 0), spacing=-6, align="center", shadow=(2, 3, 5, 0.8))

    def fn(tl, dur):
        k = ease_out(prog(tl, 0.0, 0.4))
        out = [It(dark, 0, 0, k * 0.8)]
        pn = panel.copy()
        wm = Image.new("L", (OW, OH), 0)
        ImageDraw.Draw(wm).rectangle([xs0, 0, int(xs0 + (OW - xs0) * k), OH], fill=255)
        pn.putalpha(ImageChops.multiply(pn.getchannel("A"), wm.filter(ImageFilter.GaussianBlur(6))))
        out.append(It(pn, 0, 0, 1.0))
        s1, s2 = wipe_x(ln, prog(tl, 0.45, 0.95)), wipe_x(lo, prog(tl, 0.7, 1.2))
        if s1 is not None:
            out.append(It(s1, *C(0.075 * W, 0.83 * H - ln.height / 2), 1.0))
        if s2 is not None:
            out.append(It(s2, *C(0.90 * W - lo.width, 0.83 * H - lo.height / 2), 1.0))
        return out
    return fn


# ---------------------------------------------------------------- diagonal split (before / now)
def diag_mask(x_top, x_bot, w=OW, h=OH):
    m = Image.new("L", (w * 2, h * 2), 0)
    ImageDraw.Draw(m).polygon([(x_top * 2, 0), (w * 2, 0), (w * 2, h * 2), (x_bot * 2, h * 2)], fill=255)
    return m.resize((w, h), Image.LANCZOS)


def prep_split_ba(ov):
    other = ov["assets"].get("other") or alt_img(ov)
    right = fx_load(other, OW, OH).convert("RGBA")
    xt, xb = OX + 0.575 * W, OX + 0.455 * W

    def fn(tl, dur):
        k = ease_out(prog(tl, 0.0, 0.6))
        off = (1 - k) * (OW - xb + 40)
        m = diag_mask(xt + off, xb + off)
        pn = right.copy()
        pn.putalpha(m)
        ln = fx_blank(OW, OH)
        ImageDraw.Draw(ln).line([(xt + off, 0), (xb + off, OH)], fill=(255, 255, 255, 255), width=4)
        pn.alpha_composite(ln)
        return [It(pn, 0, 0, 1.0)]
    return fn


# ---------------------------------------------------------------- split compare (2 or 3 pictures, red patti under each)
def prep_split_compare(ov):
    its = (ov["p"].get("items") or [])[:3]
    n = max(2, len(its))
    ims = [fx_load(ov["assets"].get(f"i{i}") or alt_img(ov, i), OW, OH) for i in range(n)]
    pats = [patti(str((its[i].get("label") if i < len(its) else "") or "").strip() or " ", size=22, role="pop_b", pad_x=18, pad_y=7, seed=ov["seed"] + i, grunge=False, max_w=int(W / n * 0.62)) for i in range(n)]
    cuts = [OX + W * (i / n) for i in range(n + 1)]
    sl = 0.07 * W

    def fn(tl, dur):
        out = []
        base = fx_blank(OW, OH)
        for i in range(n):
            t0 = i * 0.28
            k = ease_out(prog(tl, t0, t0 + 0.55))
            if k <= 0:
                continue
            xa = (cuts[i] - (sl if i else 0) - OX * (1 if i == 0 else 0)) if i else 0
            xl_top, xl_bot = (cuts[i] + sl / 2 if i else -10), (cuts[i] - sl / 2 if i else -10)
            xr_top, xr_bot = (cuts[i + 1] + sl / 2 if i < n - 1 else OW + 10), (cuts[i + 1] - sl / 2 if i < n - 1 else OW + 10)
            off = (1 - k) * (OW if i else -OW) * 0.5
            m = Image.new("L", (OW * 2, OH * 2), 0)
            ImageDraw.Draw(m).polygon([(xl_top * 2, 0), (xr_top * 2, 0), (xr_bot * 2, OH * 2), (xl_bot * 2, OH * 2)], fill=255)
            m = m.resize((OW, OH), Image.LANCZOS)
            pn = ims[i].convert("RGBA")
            pn.putalpha(m)
            if abs(off) > 1:
                sh = fx_blank(OW, OH)
                sh.paste(pn, (int(off), 0))
                pn = sh
            base.alpha_composite(pn)
            if i:
                ln = fx_blank(OW, OH)
                ImageDraw.Draw(ln).line([(xl_top + off, 0), (xl_bot + off, OH)], fill=(255, 255, 255, 255), width=4)
                base.alpha_composite(ln)
        out.append(It(base, 0, 0, 1.0))
        for i in range(n):
            a = ease_back(prog(tl, 0.45 + i * 0.28, 0.8 + i * 0.28))
            if a > 0.05:
                s = scale_spr(pats[i], a)
                cx = (cuts[i] + cuts[i + 1]) / 2 + (0 if i == 0 else (0.18 * W / n))
                out.append(It(s, cx - s.width / 2, OY + 0.86 * H - s.height / 2, 1.0))
        return out
    return fn


# ---------------------------------------------------------------- past time: dark-green splash with the past picture
def splash_field(seed, w=OW, h=OH, cx=0.86, cy=0.5):
    """Arrival time (0..1) of every pixel of an ink splash that grows from (cx, cy) with a ragged edge; < 1 = inside the final shape."""
    np = _np()
    rs = np.random.RandomState(seed)
    ys, xs = np.mgrid[0:h, 0:w].astype(np.float32)

    def noise(scale, amp):
        n = rs.rand(h // scale + 2, w // scale + 2).astype(np.float32)
        return np.asarray(Image.fromarray((n * 255).astype(np.uint8)).resize((w, h), Image.BICUBIC), np.float32) / 255.0 * amp
    dx, dy = (xs / w - cx) / 0.50, (ys / h - cy) / 0.80
    dist = np.sqrt(dx * dx + dy * dy)
    return dist + noise(90, 0.28) + noise(28, 0.14) + noise(9, 0.06) - 0.24 + np.clip((0.50 - xs / w) * 7, 0, 6)   # never further left than the middle of the picture


def prep_past_green(ov):
    src = ov["assets"].get("past")
    if not src:                      # never the same picture as the one behind it
        return lambda tl, dur: []
    w, h = int(0.40 * W), int(0.62 * H)
    past = ImageOps.fit(Image.open(src).convert("RGB"), (w, h), Image.LANCZOS)
    np = _np()
    fld = np.asarray(Image.fromarray((np.clip(splash_field(ov["seed"]), 0, 1) * 255).astype(np.uint8)).resize((w, h)), np.float32) / 255.0
    gray = np.asarray(ImageOps.grayscale(past), np.float32) / 255.0
    dark, light = np.array([3, 26, 22], np.float32), np.array([40, 185, 150], np.float32)
    duo = dark[None, None, :] + (light - dark)[None, None, :] * np.clip(gray * 1.25, 0, 1)[..., None]
    tinted = Image.fromarray(np.clip(duo, 0, 255).astype(np.uint8), "RGB").convert("RGBA")
    yy, xx = np.mgrid[0:h, 0:w].astype(np.float32)
    ripple = 0.05 * np.sin(xx / 23 + yy / 41 + ov["seed"]) + 0.04 * np.sin(yy / 13 - xx / 57) + 0.03 * np.sin((xx + yy) / 7)
    rad = (((xx - w / 2) / (w / 2)) ** 4 + ((yy - h / 2) / (h / 2)) ** 4) ** 0.25 * 1.1 + ripple + (fld - fld.mean()) * 0.08   # ragged edge on all four sides

    def fn(tl, dur):
        a = np.clip((ease_out(prog(tl, 0.0, 0.9)) * 1.2 - rad) / 0.07, 0, 1)
        s_ = tinted.copy()
        s_.putalpha(Image.fromarray((a * 255).astype(np.uint8), "L").filter(ImageFilter.GaussianBlur(1.2)))
        return [It(s_, OX + int(0.035 * W), OY + int(0.17 * H), 1.0, True)]      # glued to the picture
    return fn


# ---------------------------------------------------------------- month / day / year counter ("3 MONTH")
def prep_month_slider(ov):
    """"1 MONTH" -> "3 MONTH": the number scrolls like a counter wheel, smoothly (new numbers come up from below, down from above for 'before');
    thin white outline, only a soft red glow. At the end the whole thing moves to the middle and grows."""
    p = ov["p"]
    n = max(1, min(60, int(p.get("n") or 1)))
    unit = str(p.get("unit") or "month").upper()
    back = str(p.get("direction") or "after") == "before"
    seq = [(n - 1 - i) % max(n, 12) + 1 for i in range(15, -1, -1)]      # a long wheel that stops at n

    def mk(text, size):
        return glow_text(text, "heavy", size, (255, 48, 48), glow=(255, 40, 40), blur=6, ga=0.30, stroke=1, stroke_fill=(255, 255, 255))
    dsp = {v: mk(str(v), 80) for v in set(seq)}
    unit_s = mk(unit, 80)
    big_d, big_u = mk(str(n), 124), mk(unit, 124)
    lh = max(s_.height for s_ in dsp.values())
    order = list(reversed(seq)) if back else seq
    colw = max(s_.width for s_ in dsp.values())
    col = fx_blank(colw, lh * len(order))
    for i, v in enumerate(order):
        col.alpha_composite(dsp[v], ((colw - dsp[v].width) // 2, i * lh))
    t_roll = 0.9
    xr, yc = 0.84 * W, 0.58 * H
    gap = 12
    steps = len(order) - 1

    def fn(tl, dur):
        out = []
        tot = colw + gap + unit_s.width
        x0 = xr - tot / 2
        out.append(It(unit_s, *C(x0 + colw + gap, yc - unit_s.height / 2), ease_out(prog(tl, 0.05, 0.4))))
        r = ease_settle(prog(tl, 0.15, 0.15 + t_roll)) if steps else 1.0
        off = (steps * (1 - r) if back else steps * r) * lh      # one smooth movement of the whole wheel
        win = col.crop((0, int(off), colw, int(off) + lh))
        out.append(It(win, *C(x0, yc - lh / 2), ease_out(prog(tl, 0.05, 0.4))))
        end_t = 0.15 + t_roll + 0.2
        if tl > end_t and dur > end_t + 0.9:
            k = ease_io(prog(tl, end_t, end_t + 0.6))
            sc = lerp(0.65, 1.0, k)
            d2, u2 = scale_spr(big_d, sc), scale_spr(big_u, sc)
            cx_, cy_ = lerp(xr, W / 2, k), lerp(yc, 0.47 * H, k)
            tw = d2.width + gap + u2.width
            out = [It(d2, *C(cx_ - tw / 2, cy_ - d2.height / 2), 1.0), It(u2, *C(cx_ - tw / 2 + d2.width + gap, cy_ - u2.height / 2), 1.0)]
        return out
    return fn




# =====================================================================================================================
# SOURCE CARDS: the words of the source appear when they are spoken and the evidence is underlined / marked while it is said
# =====================================================================================================================
def body_window(passage, quote, max_words=42):
    """(text, quote) : a window of the passage that contains the evidence quote exactly as written there."""
    words = str(passage or "").split()
    q = str(quote or "").split()

    def norm(s):
        return re.sub(r"[^\w]+", "", s.lower())
    qi = -1
    if q:
        nw = [norm(w) for w in words]
        nq = [norm(w) for w in q]
        for i in range(0, len(words) - len(q) + 1):
            if nw[i:i + len(q)] == nq:
                qi = i
                break
    if qi < 0:
        n = min(len(words), 24)
        q_text = " ".join(words[:n])
        return " ".join(words[:max_words]), q_text
    if len(q) >= max_words:
        return " ".join(words[qi:qi + len(q)]), " ".join(words[qi:qi + len(q)])
    pre = min(qi, max(0, (max_words - len(q)) // 4))
    s = qi - pre
    e = min(len(words), max(qi + len(q), s + max_words))
    return " ".join(words[s:e]), " ".join(words[qi:qi + len(q)])


def src_domain(url):
    try:
        from urllib.parse import urlparse
        return (urlparse(url).netloc or "").replace("m.", "", 1) if (urlparse(url).netloc or "").startswith("m.") else (urlparse(url).netloc or "")
    except Exception:
        return ""


def src_params(src, quote_text, extra=None):
    """The text of a source card from SRC_PARAS-like info: {"title","url","text"} and the evidence quote."""
    dom = src_domain(src.get("url") or "") or "source"
    body, q = body_window(src.get("text") or quote_text, quote_text)
    p = {"label": dom, "title": clean_short(src.get("title"), 90), "body": body, "quote": q}
    if extra:
        p.update(extra)
    return p


# One preset for every source-card timeline of the reference (s04 = the card at 02:48 ... s23 = the card at 26:02), plus the page cards and the small corner card.
SRC_STYLES = ["s04", "s05", "s06", "s07", "s08", "s09", "s10", "s11", "s12", "s13", "s14", "s15", "s16", "s17", "s18", "s19", "s20", "s21", "s22", "s23", "paper_full", "page_flip"]
SRC_ZONES = {"s04": {"br", "bottom"}, "s05": {"left"}, "s06": {"left"}, "s07": {"bl", "bottom"}, "s08": {"br", "bottom"}, "s09": {"bl", "bottom"}, "s10": {"bl", "bottom"},
             "s11": {"br", "bottom"}, "s12": {"bl", "bottom"}, "s13": {"bottom"}, "s14": {"left"}, "s15": {"bl", "bottom"}, "s16": {"br", "bottom"}, "s17": {"bottom"},
             "s18": {"full"}, "s19": {"full"}, "s20": {"bottom"}, "s21": {"bl", "bottom"}, "s22": {"br", "bottom"}, "s23": {"bottom"}, "card_tr": {"tr"},
             "paper_full": {"full"}, "page_flip": {"full"}}


def _sub(p):
    return p.get("sub") or p.get("label") or ""


def build_source(style, p, seed):
    """Everything a text source card needs: static sprites (with place), the text block, how the evidence is marked, fades. Sizes are 1280x720 units."""
    lab, title, body, quote = p.get("label") or "", p.get("title") or "", p.get("body") or "", p.get("quote") or ""
    st, fades = [], []
    anim = "type"
    WH = (255, 255, 255)

    def fb(side, w, h, strength, anchor):   # a black fade placed in a corner / side of the panel
        spr = fade_sprite(int(w * OW), int(h * OH), side, strength, 1.0)
        x = OW - spr.width if "r" in anchor else 0
        y = OH - spr.height if "b" in anchor else 0
        fades.append((spr, x, y))
    if style == "s04":      # 02:48 right aligned, bottom right, plain white
        tb = TB([{"t": f"Source: {title or lab}", "role": "pop_sb", "size": 20, "fill": WH, "align": "right"},
                 {"t": _sub(p), "role": "pop_sb", "size": 17, "fill": WH, "align": "right", "gap": 8},
                 {"t": body, "role": "pop_r", "size": 14.5, "fill": (235, 235, 235), "align": "right", "mark": True, "gap": 4}], int(0.5 * W), "right")
        x, y = 0.955 * W - tb.w, 0.955 * H - tb.h
        fb("br", 0.7, 0.5, 170, "br")
        mk = ("underline", (222, 30, 40), 2)
    elif style == "s05":    # 02:56 big, left, centred body, black fade from the left
        tb = TB([{"t": f"Source: {title or lab}", "role": "pop_sb", "size": 26, "fill": WH},
                 {"t": _sub(p), "role": "pop_sb", "size": 25, "fill": WH, "gap": 14},
                 {"t": body, "role": "pop_m", "size": 22, "fill": WH, "align": "center", "mark": True, "gap": 14}], int(0.37 * W), "left")
        x, y = 0.065 * W, (H - tb.h) / 2
        fb("l", 0.6, 1.0, 215, "tl")
        mk = ("underline", (222, 30, 40), 3)
    elif style == "s06":    # 03:43 yellow title, white sub, small body
        tb = TB([{"t": f"Source: {title or lab}", "role": "pop_sb", "size": 22, "fill": (255, 205, 40)},
                 {"t": _sub(p), "role": "pop_sb", "size": 19, "fill": WH, "gap": 12},
                 {"t": body, "role": "pop_r", "size": 17, "fill": WH, "mark": True, "gap": 8}], int(0.36 * W), "left")
        x, y = 0.055 * W, 0.9 * H - tb.h
        fb("l", 0.55, 1.0, 190, "tl")
        mk = ("underline", (222, 30, 40), 2)
    elif style == "s07":    # 04:43 SOURCE: DOMAIN, white bar, caps title, cyan marker
        tb = TB([{"t": f"SOURCE: {lab.upper()}", "role": "pop_sb", "size": 15, "fill": WH},
                 {"t": (title or lab).upper(), "role": "pop_b", "size": 15, "fill": WH, "gap": 9},
                 {"t": body, "role": "pop_m", "size": 16, "fill": WH, "mark": True, "gap": 3}], 780)
        x, y = 0.052 * W, 0.955 * H - tb.h
        bar = fx_blank(int(tb.w * 0.5), 6)
        ImageDraw.Draw(bar).rectangle([0, 2, bar.width, 3], fill=(255, 255, 255, 230))
        st.append((bar, x, y + 22))
        fb("b", 1.0, 0.4, 215, "b")
        mk = ("marker", (30, 120, 225), 0)
    elif style == "s08":    # 04:49 white tag SOURCE : DOMAIN, dark red line, bold title, red underline
        tag = txt(f"SOURCE : {lab.upper()}", "pop_b", 15, (15, 15, 15))
        tg = fx_blank(tag.width + 16, tag.height + 6)
        ImageDraw.Draw(tg).rectangle([0, 0, tg.width, tg.height], fill=(250, 250, 250, 255))
        tg.alpha_composite(tag, (8, 3))
        tb = TB([{"t": title or lab, "role": "pop_b", "size": 16, "fill": WH, "align": "right", "gap": 0},
                 {"t": body, "role": "pop_r", "size": 14, "fill": WH, "align": "right", "mark": True, "gap": 4}], int(0.62 * W), "right")
        x, y = 0.965 * W - tb.w, 0.955 * H - tb.h
        st.append((tg, 0.965 * W - tg.width, y - tg.height - 12))
        ln = fx_blank(tb.w, 6)
        ImageDraw.Draw(ln).rectangle([0, 1, tb.w, 4], fill=(120, 14, 26, 255))
        st.append((ln, x, y - 8))
        fb("b", 1.0, 0.36, 205, "b")
        mk = ("underline", (222, 30, 40), 2)
    elif style == "s09":    # 05:19 serif, red underline and a red ring around the key words
        tb = TB([{"t": f"Source: {lab}", "role": "serif_b", "size": 25, "fill": WH},
                 {"t": title, "role": "serif_b", "size": 19, "fill": WH, "gap": 2},
                 {"t": body, "role": "serif_r", "size": 18, "fill": WH, "mark": True, "gap": 4}], int(0.55 * W))
        x, y = 0.03 * W, 0.95 * H - tb.h
        fb("bl", 0.75, 0.42, 195, "bl")
        mk = ("underline", (222, 30, 40), 2)
    elif style == "s10":    # 05:47 wide torn paper card on the bottom edge, tan marker
        tb = TB([{"t": f"SOURCE: {lab.upper()}", "role": "serif_b", "size": 16, "fill": (20, 20, 20)},
                 {"t": (title or lab).upper(), "role": "serif_b", "size": 15, "fill": (20, 20, 20), "gap": 2},
                 {"t": body, "role": "serif_r", "size": 15, "fill": (30, 30, 30), "mark": True, "gap": 3}], int(0.64 * W))
        card, pad = paper_sprite(tb.w + 56, tb.h + 40, seed, amp=6)
        cx, cy = -14, H - card.height + 2 * pad + 6 - 0.0 * H
        st.append((card, cx - pad, cy - pad))
        x, y = cx + 42, cy + 20
        mk = ("marker", (226, 186, 166), 0)
        anim = "pop"
    elif style == "s11":    # 06:30 blue tag, right aligned text, yellow marker + red line, blue bar at the edge
        tag = txt(f"Source: {lab}", "pop_b", 20, WH)
        tg = fx_blank(tag.width + 22, tag.height + 8)
        ImageDraw.Draw(tg).rectangle([0, 0, tg.width, tg.height], fill=(20, 70, 235, 255))
        tg.alpha_composite(tag, (11, 4))
        tb = TB([{"t": title or lab, "role": "pop_sb", "size": 17, "fill": WH, "align": "right"},
                 {"t": body, "role": "pop_r", "size": 16, "fill": WH, "align": "right", "mark": True, "gap": 3}], int(0.40 * W), "right")
        x, y = 0.965 * W - tb.w, 0.95 * H - tb.h
        st.append((tg, 0.965 * W - tg.width, y - tg.height - 6))
        bar = fx_blank(8, int(tb.h + tg.height + 14))
        ImageDraw.Draw(bar).rectangle([0, 0, 8, bar.height], fill=(20, 70, 235, 255))
        st.append((bar, W - 18, y - tg.height - 8))
        fb("br", 0.6, 0.42, 190, "br")
        mk = ("mu", (255, 190, 0), 0)
    elif style == "s12":    # 06:58 orange bar, orange Source, yellow caps title, white small body
        tb = TB([{"t": f"Source: {lab}", "role": "pop_sb", "size": 14, "fill": (255, 170, 0)},
                 {"t": (title or lab).upper(), "role": "pop_b", "size": 14, "fill": (255, 205, 45), "gap": 2},
                 {"t": body, "role": "pop_m", "size": 14, "fill": WH, "mark": True, "gap": 3}], int(0.46 * W))
        x, y = 0.04 * W, 0.93 * H - tb.h
        bar = fx_blank(5, int(tb.h + 6))
        ImageDraw.Draw(bar).rectangle([0, 0, 5, bar.height], fill=(255, 170, 0, 255))
        st.append((bar, 0.025 * W, y - 2))
        fb("bl", 0.7, 0.4, 200, "bl")
        mk = ("underline", (255, 170, 0), 2)
    elif style == "s13":    # 08:37 centred, red marker, Source at the end
        tb = TB([{"t": title or lab, "role": "pop_b", "size": 21, "fill": WH, "align": "center", "shadow": (1, 2, 200)},
                 {"t": body, "role": "pop_sb", "size": 17, "fill": WH, "align": "center", "mark": True, "gap": 4, "shadow": (1, 2, 200)},
                 {"t": f"Source: {lab}", "role": "pop_b", "size": 17, "fill": WH, "align": "center", "gap": 3, "shadow": (1, 2, 200)}], int(0.62 * W), "center")
        x, y = (W - tb.w) / 2, 0.93 * H - tb.h
        fb("b", 1.0, 0.4, 215, "b")
        mk = ("marker", (225, 15, 45), 0)
    elif style == "s14":    # 09:00 big left, yellow condensed title, white rule, big body, orange marker
        tb = TB([{"t": f"SOURCE: {lab.upper()}", "role": "pop_r", "size": 14, "fill": WH},
                 {"t": title or lab, "role": "cond", "size": 44, "fill": (255, 185, 20), "gap": 3, "shadow": (1, 2, 200)},
                 {"t": body, "role": "pop_m", "size": 25, "fill": WH, "mark": True, "gap": 14}], int(0.43 * W))
        x, y = 0.05 * W, max(34, (H - tb.h) / 2 - 6)
        rule = fx_blank(int(tb.w * 0.5), 4)
        ImageDraw.Draw(rule).rectangle([0, 1, rule.width, 2], fill=(255, 255, 255, 220))
        st.append((rule, x, y + 22))
        fb("l", 0.66, 1.0, 225, "tl")
        mk = ("marker", (255, 150, 0), 0)
    elif style == "s15":    # 09:43 serif bottom left, red underline
        tb = TB([{"t": f"Source: {lab}", "role": "serif_b", "size": 24, "fill": WH},
                 {"t": title, "role": "serif_b", "size": 16, "fill": WH, "gap": 2},
                 {"t": body, "role": "serif_r", "size": 16, "fill": WH, "mark": True, "gap": 3}], int(0.43 * W))
        x, y = 0.03 * W, 0.97 * H - tb.h
        fb("bl", 0.65, 0.42, 185, "bl")
        mk = ("underline", (222, 30, 40), 2)
    elif style == "s16":    # 10:01 red torn banner over a white torn card, bottom right
        tb = TB([{"t": title or lab, "role": "serif_b", "size": 17, "fill": (15, 15, 15)},
                 {"t": body, "role": "serif_r", "size": 15, "fill": (25, 25, 25), "mark": True, "gap": 3}], int(0.42 * W))
        card, pad = paper_sprite(tb.w + 40, tb.h + 40, seed, amp=6)
        cx, cy = W - card.width + 2 * pad + 6, 0.955 * H - card.height + 2 * pad
        st.append((card, cx - pad, cy - pad))
        ban = patti(f"Source: {lab}", size=27, role="serif_b", pad_x=24, pad_y=7, seed=seed, grunge=False)
        st.append((ban, W - ban.width - 4, cy - ban.height * 0.62))
        x, y = cx + 22, cy + 22
        mk = ("underline", (30, 30, 30), 2)
        anim = "pop"
    elif style == "s17":    # 11:02 yellow Source, bold white title, thick red underline
        tb = TB([{"t": f"Source: {lab}", "role": "pop_b", "size": 19, "fill": (255, 235, 60)},
                 {"t": title or lab, "role": "pop_b", "size": 15, "fill": WH, "gap": 3},
                 {"t": body, "role": "pop_r", "size": 14, "fill": WH, "mark": True, "gap": 3}], int(0.88 * W))
        x, y = 0.04 * W, 0.93 * H - tb.h
        fb("b", 1.0, 0.36, 220, "b")
        mk = ("underline", (222, 24, 40), 3)
    elif style == "s18":    # 11:29 big serif on the darkened picture, red marker
        tb = TB([{"t": f"Source: {title or lab}", "role": "serif_b", "size": 38, "fill": WH},
                 {"t": _sub(p), "role": "serif_b", "size": 27, "fill": WH, "gap": 10},
                 {"t": body, "role": "serif_r", "size": 24, "fill": WH, "mark": True, "gap": 12}], int(0.63 * W))
        x, y = 0.28 * W, min(0.34 * H, H - tb.h - 20)
        fades.append((Image.new("RGBA", (OW, OH), (0, 8, 4, 170)), 0, 0))
        mk = ("marker", (192, 20, 52), 0)
    elif style == "s20":    # 15:31 centred, yellow brush marker
        tb = TB([{"t": f"Source: {lab}", "role": "pop_r", "size": 18, "fill": WH, "align": "center", "shadow": (1, 2, 200)},
                 {"t": title or lab, "role": "pop_b", "size": 20, "fill": WH, "align": "center", "gap": 2, "shadow": (1, 2, 200)},
                 {"t": body, "role": "pop_m", "size": 17, "fill": WH, "align": "center", "mark": True, "gap": 4, "shadow": (1, 2, 200)}], int(0.62 * W), "center")
        x, y = (W - tb.w) / 2, 0.92 * H - tb.h
        fb("b", 1.0, 0.36, 200, "b")
        mk = ("marker", (255, 214, 0), 0)
    elif style == "s21":    # 15:57 torn cream card, tan marker
        tb = TB([{"t": f"Source: {title or lab}", "role": "serif_b", "size": 17, "fill": (15, 15, 15)},
                 {"t": (lab or "").upper(), "role": "serif_b", "size": 15, "fill": (15, 15, 15), "gap": 1},
                 {"t": body, "role": "serif_r", "size": 15, "fill": (25, 25, 25), "mark": True, "gap": 3}], int(0.62 * W))
        card, pad = paper_sprite(tb.w + 48, tb.h + 34, seed, amp=7)
        cx, cy = -10, 0.97 * H - card.height + 2 * pad
        st.append((card, cx - pad, cy - pad))
        x, y = cx + 36, cy + 18
        mk = ("marker", (218, 172, 152), 0)
        anim = "pop"
    elif style == "s22":    # 16:20 small serif, bottom right, red underline
        tb = TB([{"t": f"Source: {title or lab}", "role": "serif_r", "size": 14, "fill": WH, "align": "right"},
                 {"t": _sub(p), "role": "serif_b", "size": 15, "fill": WH, "align": "right", "gap": 1},
                 {"t": body, "role": "serif_r", "size": 14, "fill": WH, "align": "right", "mark": True, "gap": 2}], int(0.40 * W), "right")
        x, y = 0.975 * W - tb.w, 0.965 * H - tb.h
        fb("br", 0.5, 0.35, 190, "br")
        mk = ("underline", (222, 30, 40), 2)
    elif style == "s23":    # 26:02 source line with a white bar under it, caps title, small body
        head = txt(f"source : {lab}", "pop_sb", 25, WH)
        tb = TB([{"t": (title or lab).upper(), "role": "pop_b", "size": 20, "fill": WH},
                 {"t": body, "role": "pop_r", "size": 19, "fill": WH, "mark": True, "gap": 8}], int(0.62 * W))
        x, y = 0.04 * W, 0.955 * H - tb.h
        st.append((head, x, y - head.height - 18))
        bar = fx_blank(head.width, 6)
        ImageDraw.Draw(bar).rectangle([0, 0, head.width, 4], fill=(255, 255, 255, 240))
        st.append((bar, x, y - 14))
        fb("b", 1.0, 0.45, 235, "b")
        mk = ("underline", (222, 30, 40), 2)
    else:  # card_tr: the small paper card in the top right corner (comes with a place name)
        tb = TB([{"t": f"Source: {title or lab}", "role": "serif_b", "size": 13, "fill": (20, 20, 20), "align": "right"},
                 {"t": body, "role": "serif_r", "size": 12, "fill": (30, 30, 30), "mark": True, "gap": 2, "align": "right"}], 400, "right")
        card, pad = paper_sprite(tb.w + 28, tb.h + 22, seed, amp=4)
        cx, cy = W - 18 - card.width + 2 * pad, 22
        st.append((card, cx - pad, cy - pad))
        x, y = cx + 14, cy + 10
        mk = ("underline", (200, 28, 44), 1)
        anim = "pop"
    return {"static": st, "tb": tb, "x": x, "y": y, "mark": mk, "fades": fades, "anim": anim}


SRC_PHOTO = os.environ.get("SRC_PHOTO", "all").strip().lower()   # all | wiki (only Wikipedia lead images) | off
SRC_IMG = {}


def source_photo(url):
    """The lead picture published on the source page itself (None when there is none). Never an AI picture."""
    if url in SRC_IMG:
        return SRC_IMG[url]
    SRC_IMG[url] = None
    try:
        import hashlib
        import html as _html
        if SRC_PHOTO == "off" or not url.startswith("http") or (SRC_PHOTO == "wiki" and "wikipedia.org" not in url):
            return None
        hdr = {"User-Agent": "Mozilla/5.0 (compatible; story-video-bot/1.0)"}
        h = requests.get(url, headers=hdr, timeout=20).text[:600_000]
        m = (re.search(r'<meta[^>]+property=["\']og:image["\'][^>]+content=["\']([^"\']+)', h, re.I)
             or re.search(r'<meta[^>]+content=["\']([^"\']+)["\'][^>]+property=["\']og:image["\']', h, re.I))
        if not m:
            return None
        src = requests.compat.urljoin(url, _html.unescape(m.group(1)))
        if "/wikipedia/commons/" not in src or not commons_credit(src):
            return None   # pictures of news sites are not free to use
        if re.search(r"logo|icon|default|placeholder|sprite|\.svg", src, re.I):
            return None
        im = Image.open(io.BytesIO(requests.get(src, headers=hdr, timeout=25).content)).convert("RGB")
        if im.width < 300 or im.height < 180:
            return None
        WORK.mkdir(parents=True, exist_ok=True)
        out = WORK / f"src_{hashlib.md5(url.encode()).hexdigest()[:10]}.jpg"
        im.save(out, quality=90)
        SRC_IMG[url] = str(out)
    except Exception as e:  # noqa
        log("  source photo failed:", type(e).__name__)
    return SRC_IMG[url]


def prep_source(ov):
    p = ov["p"]
    style = p.get("style") or "s04"
    seed = ov["seed"]
    if style == "paper_full":
        return prep_paper_full(ov)
    if style == "page_flip":
        return prep_page_flip(ov)
    if style == "s19":   # 12:15 the newspaper close up in perspective with BREAKING NEWS
        q = dict(p)
        q.update({"variant": "table", "tag": "BREAKING NEWS", "headline": p.get("title") or ""})
        ov2 = dict(ov)
        ov2["p"] = q
        return prep_media_report(ov2)
    b = build_source(style, p, seed)
    lift = float(p.get("lift") or 0)   # a year slider is under it: everything stands a little higher
    if lift:
        b["y"] -= lift
        b["static"] = [(s_, x_, y_ - lift) for (s_, x_, y_) in b["static"]]
    tb = b["tb"]
    if p.get("top"):   # a place name / name tag is at the bottom: the whole card goes to the top
        dy_ = 0.07 * H - min([b["y"]] + [y_ for (_s, _x, y_) in b["static"]])
        b["y"] += dy_
        b["static"] = [(s_, x_, y_ + dy_) for (s_, x_, y_) in b["static"]]
        side_ = "l" if b["x"] + tb.w / 2 < W / 2 else "r"
        fs_ = fade_sprite(int(0.6 * OW), OH, side_, 190, 1.0)
        b["fades"] = [(fs_, 0 if side_ == "l" else OW - fs_.width, 0)]
    photo = ov["assets"].get("pic")      # only when seeing it is needed to understand the sentence
    if photo:
        cap = ""
        pol = polaroid(photo, int(0.24 * W), 0.03, rot=0, caption=cap, cap_role="pop_b", cap_size=13, ratio=0.66)
        boxes = [(b["x"], b["y"], b["x"] + tb.w, b["y"] + tb.h)] + [(x_, y_, x_ + s_.width, y_ + s_.height) for (s_, x_, y_) in b["static"]]
        for px_, py_ in ((W - pol.width - 30, 30), (30, 30)):
            if not any(px_ < x1 and x0 < px_ + pol.width and py_ < y1 and y0 < py_ + pol.height for x0, y0, x1, y1 in boxes):
                b["static"].append((pol, px_, py_))
                break
    rng = tb.find(p.get("quote"))
    mk_style, mk_col, mk_th = b["mark"]
    box = tb.phrase_box(p.get("circle") or "") if style == "s09" else None
    cache = {}
    a_t, b_t = 0.9, max(2.0, ov["dur"] - 0.9)      # the highlight is complete well before the card goes out
    t_type = min(1.1, max(0.35, 0.011 * tb.total_chars))

    def fn(tl, dur):
        out = []
        a_in = ease_out(prog(tl, 0.0, 0.3))
        for spr, fx0, fy0 in b["fades"]:
            out.append(It(spr, fx0, fy0, a_in))
        if b["anim"] == "pop":     # paper cards: they are there with the picture (small flying-in)
            k = ease_out(prog(tl, 0.0, 0.3))
            dx, dy, ang = -0.06 * W * (1 - k), 0.0, -4 * (1 - k)
            ta = 1.0
            type_p = 1.0
        else:                       # text cards: the tag first, then the text is typed
            dx = dy = ang = 0
            ta = 1.0
            type_p = prog(tl, 0.12, 0.12 + t_type)
        for spr, sx, sy in b["static"]:
            s = rot_spr(spr, ang) if abs(ang) > 0.2 else spr
            s2 = wipe_x(s, ease_out(prog(tl, 0.0, 0.25))) if b["anim"] != "pop" else s
            if s2 is not None:
                out.append(It(s2, *C(sx + dx - (s.width - spr.width) / 2, sy + dy - (s.height - spr.height) / 2), a_in if b["anim"] == "pop" else 1.0))
        pp = round(prog(tl, a_t, b_t) * 240) / 240.0
        if pp not in cache:
            cache.clear()
            cache[pp] = tb.marks(rng, pp, mk_style, mk_col, mk_th)
        under, over = cache[pp]
        comp = fx_blank(tb.w, tb.h)
        comp.alpha_composite(under)
        comp.alpha_composite(tb.partial(type_p) if type_p < 0.999 else tb.sprite)
        comp.alpha_composite(over)
        if box is not None:   # the key words are ringed in red once they are said
            pc = prog(tl, b_t - 0.5, b_t + 0.2)
            if pc > 0:
                ed = ImageDraw.Draw(comp)
                x0, y0, x1, y1 = box
                ed.arc([x0 - 12, y0 - 7, x1 + 12, y1 + 7], -90, -90 + 360 * pc, fill=(222, 30, 40, 255), width=2)
        if abs(ang) > 0.2:
            comp = rot_spr(comp, ang)
        out.append(It(comp, *C(b["x"] + dx - (comp.width - tb.w) / 2, b["y"] + dy - (comp.height - tb.h) / 2), a_in if b["anim"] == "pop" else 1.0))
        return out
    return fn


# ---------------------------------------------------------------- full page of old paper with the picture pasted on it (black and white)
def ink_photo(img, w, h, seed=4):
    """The picture in black and white with a ragged ink edge (like pasted on the page)."""
    pic = ImageOps.fit(img, (w, h), Image.LANCZOS)
    g = ImageOps.autocontrast(ImageOps.grayscale(pic), 1)
    g = ImageEnhance.Contrast(g).enhance(1.15)
    sep = ImageOps.colorize(g, (30, 22, 18), (240, 228, 205)).convert("RGBA")
    m = torn_mask(w, h, amp=int(min(w, h) * 0.07), seed=seed, step=9).filter(ImageFilter.GaussianBlur(1.6))
    sep.putalpha(m)
    return sep


def story_print(first=""):
    """The small print of a page: this story's own researched text (this card's passage first, then the other passages). No dummy words."""
    out, seen = [], set()
    for t in [str(first or "")] + [v["text"] for v in SRC_PARAS.values()]:
        t = re.sub(r"\[[^\]]{0,20}\]", "", t).strip()
        # the print fonts are Latin: paragraphs in other scripts would show as empty boxes
        if t and t not in seen and sum(c < "\u0250" for c in t) > 0.8 * len(t):
            seen.add(t)
            out.append(t)
        if len(out) >= 40:
            break
    return " ".join(out)


def print_column(d, words, pos, x, y, width, bottom, ff, lh, fill, marked):
    """One column of small print; the first `marked` words of the text get a yellow marker behind them."""
    while y < bottom:
        line = [words[pos % len(words)]]
        start, pos = pos, pos + 1
        while d.textlength(" ".join(line + [words[pos % len(words)]]), font=ff) < width:
            line.append(words[pos % len(words)])
            pos += 1
        n = min(len(line), marked - start)
        if n > 0:
            d.rectangle([x - 2, y, x + d.textlength(" ".join(line[:n]), font=ff) + 2, y + lh - 2], fill=(255, 214, 40, 255))
        d.text((x, y), " ".join(line), font=ff, fill=fill)
        y += lh
    return pos


def marked_print(first, fallback):
    """(words, how many of the first words are highlighted: this card's own sentence)."""
    words = story_print(first).split() or str(fallback or "-").split() or ["-"]
    end = next((i + 1 for i, w in enumerate(words[:30]) if w.endswith((".", "?", "!", "।"))), min(24, len(words)))
    return words, end


def paper_page(label, title, body, quote, seed, img=None, filler=""):
    """A full page of parchment; returns (page RGBA OWxOH, TB, tb position (panel coords))."""
    pg = parchment(OW, OH, seed).convert("RGBA")
    d = ImageDraw.Draw(pg)
    ff = FX_F("serif_r", 19)
    words, marked = marked_print(filler or body, title or label)
    top_, bot_ = OY + 0.50 * H, OY + 0.95 * H
    pos = print_column(d, words, 0, OX + 0.03 * W, top_, 0.255 * W, bot_, ff, 25, (70, 60, 48, 255), marked)
    print_column(d, words, pos, OX + 0.72 * W, top_, 0.255 * W, bot_, ff, 25, (70, 60, 48, 255), marked)
    paras = [{"t": "Source:", "role": "serif_r", "size": 26, "fill": (50, 40, 32), "align": "center"},
             {"t": label, "role": "serif_r", "size": 26, "fill": (50, 40, 32), "align": "center"},
             {"t": title, "role": "pop_b", "size": 25, "fill": (25, 20, 16), "gap": 8, "align": "center"},
             {"t": body, "role": "serif_r", "size": 23, "fill": (45, 35, 28), "mark": True, "gap": 6, "align": "center"}]
    tb = TB(paras, int(0.74 * W), "center")
    tx, ty = OX + int((W - tb.w) / 2), OY + int(0.05 * H)
    if img is not None:
        ph = ink_photo(img, int(0.42 * W), int(0.30 * H), seed)
        pg.alpha_composite(ph, (OX + int(0.29 * W), OY + int(0.56 * H)))
    return pg, tb, (tx, ty)


def prep_paper_full(ov):
    p = ov["p"]
    pic = fx_panel(ov)
    pg, tb, (tx, ty) = paper_page(p.get("label") or "", p.get("title") or "", p.get("body") or "", p.get("quote") or "", ov["seed"], img=pic)
    rng = tb.find(p.get("quote"))
    cache = {}

    def fn(tl, dur):
        k = ease_out(prog(tl, 0.0, 0.5))
        off = int((1 - k) * 0.5 * OH)
        pp = round(prog(tl, 0.7, max(1.5, dur - 0.9)) * 240) / 240.0
        if pp not in cache:
            cache.clear()
            cache[pp] = tb.marks(rng, pp, "underline", (205, 30, 45), 3)
        under, over = cache[pp]
        comp = pg.copy()
        comp.alpha_composite(under, (tx, ty))
        comp.alpha_composite(tb.sprite, (tx, ty))
        comp.alpha_composite(over, (tx, ty))
        return [It(comp, 0, off, 1.0)]
    return fn


def prep_page_flip(ov):
    p = ov["p"]
    pic = fx_panel(ov)
    pa, tba, (xa, ya) = paper_page(p.get("label") or "", p.get("title") or "", p.get("body") or "", p.get("quote") or "", ov["seed"], img=None, filler=p.get("body"))
    q2 = p.get("quote2") or p.get("quote")
    pb, tbb, (xb, yb) = paper_page(p.get("label") or "", p.get("title2") or p.get("title") or "", p.get("body2") or p.get("body") or "", q2, ov["seed"] + 5, img=pic)
    ra, rb = tba.find(p.get("quote")), tbb.find(q2)
    flip_at = max(1.6, ov["dur"] * 0.52)
    cache = {}

    def page(pg, tb, xy, rng, pp):
        comp = pg.copy()
        un, ov_ = tb.marks(rng, pp, "underline", (205, 30, 45), 3)
        comp.alpha_composite(un, xy)
        comp.alpha_composite(tb.sprite, xy)
        comp.alpha_composite(ov_, xy)
        return comp

    def fn(tl, dur):
        k = ease_out(prog(tl, 0.0, 0.5))
        off = int((1 - k) * 0.5 * OH)
        f = ease_io(prog(tl, flip_at, flip_at + 0.7))
        pp = round(prog(tl, 0.6, flip_at) * 240) / 240.0
        pp2 = round(prog(tl, flip_at + 0.5, max(flip_at + 1.2, dur - 0.9)) * 240) / 240.0
        if f <= 0:
            return [It(page(pa, tba, (xa, ya), ra, pp), 0, off, 1.0)]
        base = page(pb, tbb, (xb, yb), rb, pp2)
        a = page(pa, tba, (xa, ya), ra, 1.0)
        wv = max(2, int(OW * (1 - f)))
        flipped = a.resize((wv, OH), Image.BILINEAR)
        sh = fade_sprite(max(2, int(0.16 * OW)), OH, "l", 150 * (1 - 0.4 * f), 1.0)
        base.alpha_composite(flipped, (0, 0))
        if wv < OW:
            base.alpha_composite(fade_sprite(max(2, min(int(0.18 * OW), OW - wv)), OH, "l", 130, 1.0), (wv, 0))
        return [It(base, 0, off, 1.0)]
    return fn


# ---------------------------------------------------------------- an open book / diary / file with the written words
def prep_diary_book(ov):
    p = ov["p"]
    pic_dark = fade_sprite(OW, OH, "b", 0, 1.0)
    title = str(p.get("source") or p.get("title") or "").upper()
    author = str(p.get("author") or "")
    body = p.get("body") or ""
    quote = p.get("quote") or ""
    paras_r = [{"t": f"SOURCE : {title}" + (f" (BY {author.upper()})" if author else ""), "role": "pop_b", "size": 19, "fill": (170, 20, 20)},
               {"t": body, "role": "pop_r", "size": 21, "fill": (20, 20, 20), "mark": True, "gap": 6}]
    tbr = TB(paras_r, 420)
    left_txt = " ".join((p.get("lefttext") or body).split()[:60])
    tbl = TB([{"t": left_txt, "role": "pop_r", "size": 13, "fill": (30, 30, 30)}], 300)
    bw, bh = max(900, tbr.w * 2 + 120), max(430, tbr.h + 100)
    book = fx_blank(bw + 60, bh + 60)
    d = ImageDraw.Draw(book)
    sh = Image.new("L", book.size, 0)
    ImageDraw.Draw(sh).rounded_rectangle([34, 40, bw + 30, bh + 44], radius=14, fill=170)
    sh = sh.filter(ImageFilter.GaussianBlur(14))
    sa = Image.new("RGBA", book.size, (0, 0, 0, 255))
    sa.putalpha(sh)
    book = Image.alpha_composite(book, sa)
    d = ImageDraw.Draw(book)
    d.rounded_rectangle([20, 20, bw + 40, bh + 40], radius=14, fill=(96, 66, 44, 255))
    d.rounded_rectangle([30, 30, bw // 2 + 30, bh + 32], radius=10, fill=(218, 214, 186, 255))
    d.rounded_rectangle([bw // 2 + 30, 30, bw + 30, bh + 32], radius=10, fill=(232, 229, 202, 255))
    d.line([(bw // 2 + 30, 34), (bw // 2 + 30, bh + 28)], fill=(120, 110, 90, 255), width=3)
    book.alpha_composite(fade_sprite(60, bh, "r", 70, 1.0), (bw // 2 - 28, 32))
    book.alpha_composite(tbl.sprite, (60, 60))
    px, py = bw // 2 + 62, 52
    pg = fx_blank(1, 1)
    d.text((bw + 8 - 100, bh + 6), f"Page:{p.get('page') or ''}", font=FX_F("pop_m", 16), fill=(30, 30, 30, 255)) if p.get("page") else None
    rng = tbr.find(quote)
    cache = {}
    bx, by = (W - book.width) / 2, (H - book.height) / 2

    def fn(tl, dur):
        k = ease_out(prog(tl, 0.0, 0.7))
        pp = round(prog(tl, 0.9, max(1.8, dur - 0.9)) * 240) / 240.0
        if pp not in cache:
            cache.clear()
            cache[pp] = tbr.marks(rng, pp, "marker", (255, 150, 0), 0)
        un, ov_ = cache[pp]
        comp = book.copy()
        comp.alpha_composite(un, (px, py))
        comp.alpha_composite(tbr.sprite, (px, py))
        comp.alpha_composite(ov_, (px, py))
        s = rot_spr(comp, -3.0 * (1 - k * 0.5))
        dim = fade_sprite(OW, OH, "b", 0, 1.0)
        shade = Image.new("RGBA", (OW, OH), (0, 0, 0, 120))
        return [It(shade, 0, 0, k), It(s, *C(bx + book.width / 2 - s.width / 2, by + book.height / 2 - s.height / 2 + (1 - k) * 0.6 * H), 1.0)]
    return fn


# ---------------------------------------------------------------- famous / notable person: portrait + small card
def half_portrait(path):
    """Head and chest of the one (largest) person."""
    im = Image.open(path).convert("RGB")
    try:
        import cv2
        gray = _np().asarray(ImageOps.grayscale(im))
        faces = cv2.CascadeClassifier(cv2.data.haarcascades + "haarcascade_frontalface_default.xml").detectMultiScale(gray, 1.1, 5, minSize=(60, 60))
        if len(faces):
            x, y, w, h = max(faces, key=lambda f: f[2] * f[3])
            cw, ch = w * 2.4, w * 3.1
            left, top = max(0, x + w / 2 - cw / 2), max(0, y - 0.6 * h)
            return im.crop((int(left), int(top), int(min(im.width, left + cw)), int(min(im.height, top + ch))))
    except Exception as e:  # noqa
        log("face could not be found, middle of the picture is used:", type(e).__name__)
    cw = min(im.width, int(im.height * 0.75 * 0.8))
    return im.crop(((im.width - cw) // 2, 0, (im.width + cw) // 2, int(im.height * 0.75)))


def prep_famous_person(ov):
    p = ov["p"]
    port = half_portrait(alt_img(ov))
    ph = polaroid(port, 300, 0.035, rot=-4, bw=False, ratio=1.28)
    paras = [{"t": f"SOURCE: {str(p.get('label') or '').upper()}", "role": "pop_b", "size": 11, "fill": (25, 25, 25)},
             {"t": p.get("title") or p.get("name") or "", "role": "pop_b", "size": 16, "fill": (25, 25, 25), "gap": 2, "mark": False},
             {"t": p.get("body") or "", "role": "pop_m", "size": 12, "fill": (35, 35, 35), "mark": True, "gap": 3}]
    tb = TB(paras, 330)
    card, pad = paper_sprite(tb.w + 30, tb.h + 24, ov["seed"], amp=5)
    cx, cy = W - 46 - card.width + 2 * pad, 0.085 * H
    rng = tb.find(p.get("quote"))
    cache = {}

    def fn(tl, dur):
        k = ease_out(prog(tl, 0.0, 0.5))
        dx = (1 - k) * 0.4 * W
        pp = round(prog(tl, 0.6, max(1.4, dur - 0.9)) * 240) / 240.0
        if pp not in cache:
            cache.clear()
            cache[pp] = tb.marks(rng, pp, "marker", (255, 190, 20), 0)
        un, ov_ = cache[pp]
        comp = fx_blank(tb.w, tb.h)
        comp.alpha_composite(un)
        comp.alpha_composite(tb.sprite)
        comp.alpha_composite(ov_)
        return [It(card, *C(cx - pad + dx, cy - pad), 1.0), It(comp, *C(cx + 14 + dx, cy + 10), 1.0),
                It(ph, *C(cx - ph.width + 34 + dx, cy - 14), 1.0)]
    return fn


# =====================================================================================================================
# MAPS: real places (OpenStreetMap names + satellite tiles) drawn on a tilted plane; a drawn map when the internet is not there
# =====================================================================================================================
GEO_CACHE = {}
FX_UA = {"User-Agent": "TrueStoryVideoBot/1.0 (educational documentary maker)"}
_GEO_LAST = [0.0]


def geo_lookup(name, want_poly=True):
    """{"lat","lon","bbox","polys":[[(lon,lat),..],..]} for a place name, or None."""
    key = (name, want_poly)
    if key in GEO_CACHE:
        return GEO_CACHE[key]
    res = None
    if FX_NET and name:
        try:
            dt = time.time() - _GEO_LAST[0]
            if dt < 1.1:
                time.sleep(1.1 - dt)
            _GEO_LAST[0] = time.time()
            r = requests.get("https://nominatim.openstreetmap.org/search", params={"q": name, "format": "jsonv2", "limit": 1, "polygon_geojson": 1 if want_poly else 0, "polygon_threshold": 0.004}, headers=FX_UA, timeout=20)
            j = r.json()
            if j:
                j = j[0]
                bb = [float(x) for x in j["boundingbox"]]   # south, north, west, east
                polys = []
                gj = j.get("geojson") or {}
                if gj.get("type") == "Polygon":
                    polys = [[(c[0], c[1]) for c in gj["coordinates"][0]]]
                elif gj.get("type") == "MultiPolygon":
                    polys = sorted([[(c[0], c[1]) for c in pl[0]] for pl in gj["coordinates"]], key=len, reverse=True)[:3]
                res = {"lat": float(j["lat"]), "lon": float(j["lon"]), "bbox": bb, "polys": polys}
        except Exception as e:  # noqa
            log("geo lookup failed:", name, type(e).__name__, str(e)[:60])
    GEO_CACHE[key] = res
    return res


def _tile_xy(lat, lon, z):
    n = 2 ** z
    x = (lon + 180.0) / 360.0 * n
    y = (1 - math.asinh(math.tan(math.radians(lat))) / math.pi) / 2 * n
    return x, y


def sat_base(south, north, west, east, out_w=2000):
    """Satellite picture of the box (Esri World Imagery tiles), graded dark and green like the reference. None when it cannot be fetched."""
    if not FX_NET:
        return None
    try:
        for z in range(14, 3, -1):
            x0, y1 = _tile_xy(south, west, z)
            x1, y0 = _tile_xy(north, east, z)
            if (math.ceil(x1) - math.floor(x0)) * (math.ceil(y1) - math.floor(y0)) <= (80 if out_w > 2500 else 20):   # a bigger frame needs more tiles to stay sharp
                break
        tx0, tx1, ty0, ty1 = int(math.floor(x0)), int(math.ceil(x1)), int(math.floor(y0)), int(math.ceil(y1))
        mos = Image.new("RGB", ((tx1 - tx0) * 256, (ty1 - ty0) * 256), (40, 48, 36))
        ok = 0
        for tx in range(tx0, tx1):
            for ty in range(ty0, ty1):
                u = f"https://server.arcgisonline.com/ArcGIS/rest/services/World_Imagery/MapServer/tile/{z}/{ty}/{tx}"
                r = requests.get(u, headers=FX_UA, timeout=20)
                if r.status_code == 200:
                    mos.paste(Image.open(io.BytesIO(r.content)).convert("RGB"), ((tx - tx0) * 256, (ty - ty0) * 256))
                    ok += 1
        if not ok:
            return None
        box = ((x0 - tx0) * 256, (y0 - ty0) * 256, (x1 - tx0) * 256, (y1 - ty0) * 256)
        im = mos.crop(tuple(int(v) for v in box))
        return ImageOps.fit(im, (out_w, int(out_w * (box[3] - box[1]) / max(1, box[2] - box[0]))), Image.LANCZOS)
    except Exception as e:  # noqa
        log("satellite tiles failed:", type(e).__name__, str(e)[:80])
        return None


def terrain_base(w, h, seed=7):
    """Drawn dark-green terrain when there is no satellite picture."""
    np = _np()
    rs = np.random.RandomState(seed)

    def nz(sc, amp):
        n = rs.rand(h // sc + 2, w // sc + 2).astype(np.float32)
        return np.asarray(Image.fromarray((n * 255).astype(np.uint8)).resize((w, h), Image.BICUBIC), np.float32) / 255.0 * amp
    g = nz(160, 0.5) + nz(50, 0.3) + nz(14, 0.15) + nz(4, 0.06)
    base = np.array([38, 58, 30], np.float32)[None, None, :] * (0.55 + g[..., None] * 0.9)
    base += (np.array([60, 50, 20], np.float32)[None, None, :]) * np.clip(nz(220, 1.0) - 0.45, 0, 1)[..., None]
    return Image.fromarray(np.clip(base, 0, 255).astype(np.uint8), "RGB")


AREA_COLS = [(176, 118, 34), (96, 168, 44), (62, 100, 160), (214, 98, 28), (200, 30, 66), (140, 70, 170)]


def persp_coeffs(src, dst):
    """PIL PERSPECTIVE coefficients mapping output points dst -> input points src (4 points each)."""
    np = _np()
    A, B = [], []
    for (x, y), (u, v) in zip(dst, src):
        A.append([x, y, 1, 0, 0, 0, -u * x, -u * y])
        B.append(u)
        A.append([0, 0, 0, x, y, 1, -v * x, -v * y])
        B.append(v)
    return tuple(np.linalg.solve(np.array(A, np.float64), np.array(B, np.float64)))


def build_map_plane(areas, points, arrows, tag_style="yellow", w=1800, show_big=True, margin=0.0):
    """areas: [{"name","poly":[(lon,lat)],"col"}], points: [{"name","lat","lon","col"}], arrows: [(i_from, i_to, km)].
    Returns (plane RGB, geo->plane function, labels RGBA overlay of the final state, arrow polyline list)."""
    lats = [pt["lat"] for pt in points] + [la for a in areas for (lo, la) in a["poly"]]
    lons = [pt["lon"] for pt in points] + [lo for a in areas for (lo, la) in a["poly"]]
    if not lats:
        return None
    s, n, wst, e = min(lats), max(lats), min(lons), max(lons)
    span = max(n - s, e - wst)
    pad = max(0.012, span * (1.0 if span < 0.1 else 0.45 if span < 1.0 else 0.18))   # near places = close zoom, far places = wide
    s, n, wst, e = s - pad * 0.8, n + pad * 0.8, wst - pad, e + pad
    aspect = (e - wst) * math.cos(math.radians((s + n) / 2)) / max(1e-6, (n - s))
    if aspect < 1.5:
        extra = (1.5 * (n - s) / math.cos(math.radians((s + n) / 2)) - (e - wst)) / 2
        wst, e = wst - extra, e + extra
    if margin:       # extra real map around the frame for the camera to move in
        dy, dx = (n - s) * margin, (e - wst) * margin
        s, n, wst, e = max(-84.0, s - dy), min(84.0, n + dy), wst - dx, e + dx
    base = sat_base(s, n, wst, e, w)
    ph = int(w * (n - s) / max(1e-6, (e - wst) * math.cos(math.radians((s + n) / 2))))
    if base is None:
        base = terrain_base(w, max(400, ph))
    base = base.resize((w, max(400, ph)), Image.LANCZOS)
    pw, phh = base.size
    np = _np()
    arr = np.asarray(base, np.float32)
    lum = arr.mean(axis=2, keepdims=True)
    arr = (arr * 0.55 + lum * 0.45) * np.array([0.82, 0.95, 0.72], np.float32) * 0.82
    base = Image.fromarray(np.clip(arr, 0, 255).astype(np.uint8), "RGB")

    def g2p(lon, lat):
        return (lon - wst) / (e - wst) * pw, (n - lat) / (n - s) * phh
    lay = fx_blank(pw, phh)
    ld = ImageDraw.Draw(lay)
    for i, a in enumerate(areas):
        pts = [g2p(lo, la) for lo, la in a["poly"]]
        if len(pts) > 2:
            col = a.get("col") or AREA_COLS[i % len(AREA_COLS)]
            ld.polygon(pts, fill=tuple(col) + (150,))
            ld.line(pts + [pts[0]], fill=(255, 255, 255, 230), width=4)
    base = Image.alpha_composite(base.convert("RGBA"), lay)
    return base, g2p, (pw, phh)


def label_plane_text(name, size=84, big=True):
    t = txt(name.upper(), "heavy", size, (255, 255, 255), stroke=0, shadow=(5, 7, 4, 0.7), extrude=(8, (190, 190, 190)) if big else None, spacing=0)
    return t


def tag_label(text, style="yellow", size=19):
    t = txt(text, "pop_sb", size, (25, 25, 25))
    if style == "white":
        bg = (250, 250, 250, 255)
    else:
        bg = (255, 214, 10, 255)
    tg = fx_blank(t.width + 22, t.height + 10)
    ImageDraw.Draw(tg).rectangle([0, 0, tg.width, tg.height], fill=bg)
    tg.alpha_composite(t, (11, 5))
    if style == "white":   # little pointer below
        out = fx_blank(tg.width, tg.height + 12)
        out.alpha_composite(tg)
        ImageDraw.Draw(out).polygon([(tg.width / 2 - 7, tg.height - 1), (tg.width / 2 + 7, tg.height - 1), (tg.width / 2, tg.height + 11)], fill=bg)
        return out
    return tg


def draw_arrow_plane(pw, ph, p0, p1, w=14):
    """Curved white arrow from p0 to p1 on the plane (RGBA same size as the plane, and the curve points)."""
    cx, cy = (p0[0] + p1[0]) / 2, (p0[1] + p1[1]) / 2
    dx, dy = p1[0] - p0[0], p1[1] - p0[1]
    L = math.hypot(dx, dy) or 1
    qx, qy = cx - dy / L * L * 0.22, cy + dx / L * L * 0.22
    pts = [((1 - t) ** 2 * p0[0] + 2 * (1 - t) * t * qx + t * t * p1[0], (1 - t) ** 2 * p0[1] + 2 * (1 - t) * t * qy + t * t * p1[1]) for t in [i / 60 for i in range(61)]]
    return pts


def render_arrow(pts, size, p, width=14):
    """RGBA sprite of the arrow polyline drawn up to p (0..1), with head."""
    out = fx_blank(*size)
    d = ImageDraw.Draw(out)
    k = max(2, int(len(pts) * _c01(p)))
    seg = pts[:k]
    sh = Image.new("L", size, 0)
    ImageDraw.Draw(sh).line(seg, fill=140, width=width + 8, joint="curve")
    sh = sh.filter(ImageFilter.GaussianBlur(6))
    sa = Image.new("RGBA", size, (0, 0, 0, 255))
    sa.putalpha(sh)
    out = Image.alpha_composite(out, sa)
    d = ImageDraw.Draw(out)
    d.line(seg, fill=(255, 255, 255, 255), width=width, joint="curve")
    if p > 0.98 and len(pts) > 4:
        (x1, y1), (x0, y0) = pts[-1], pts[-6]
        a = math.atan2(y1 - y0, x1 - x0)
        hl = width * 3.0
        d.polygon([(x1 + math.cos(a) * hl * 0.5, y1 + math.sin(a) * hl * 0.5), (x1 + math.cos(a + 2.5) * hl, y1 + math.sin(a + 2.5) * hl), (x1 + math.cos(a - 2.5) * hl, y1 + math.sin(a - 2.5) * hl)], fill=(255, 255, 255, 255))
    return out


def haversine(a, b):
    R = 6371.0
    p1, p2 = math.radians(a["lat"]), math.radians(b["lat"])
    dl = math.radians(b["lon"] - a["lon"])
    dp = p2 - p1
    h = math.sin(dp / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2) ** 2
    return 2 * R * math.asin(math.sqrt(h))


def fallback_geo(names, seed):
    """No internet: places at pleasing made-up positions (the map is then a drawn one)."""
    r = random.Random(seed)
    out = []
    for i, nm in enumerate(names):
        lat, lon = 27.0 + r.uniform(-0.25, 0.25) + 0.12 * (i % 2), 79.0 + 0.30 * i + r.uniform(-0.08, 0.08)
        poly = [(lon + 0.16 * math.cos(2 * math.pi * k / 11) * r.uniform(0.8, 1.1), lat + 0.11 * math.sin(2 * math.pi * k / 11) * r.uniform(0.8, 1.1)) for k in range(11)]
        out.append({"lat": lat, "lon": lon, "bbox": [lat - .1, lat + .1, lon - .15, lon + .15], "polys": [poly]})
    return out


def map_camera_quad(pw, ph, cx, cy, vw, tilt=0.30):
    """Source quad (in plane pixels) that, shown on the screen as a rectangle, looks like a tilted plane: far (top) edge is wider."""
    vh = vw * H / W
    top_w, bot_w = vw * (1 + tilt), vw * (1 - tilt * 0.35)
    return [(cx - top_w / 2, cy - vh * 0.62), (cx + top_w / 2, cy - vh * 0.62), (cx + bot_w / 2, cy + vh * 0.62), (cx - bot_w / 2, cy + vh * 0.62)]


def prep_map(ov, multi=False):
    p = ov["p"]
    names = [str(x) for x in (p.get("places") or [])][:6]
    country = str(p.get("country") or "")
    geos = []
    for i, nm in enumerate(names):
        g = geo_lookup((nm + (", " + country if country else "")), want_poly=(multi or p.get("kinds", [""] * 9)[i] in ("district", "state", "area", "country", "")))
        geos.append(g)
    real_places = all(geos)
    vague = any(re.search(r"\b(destination|source|unknown|origin|nearby|their|his|her|the village|some)\b", nm, re.I) for nm in names)
    if vague or (FX_NET and not real_places):      # a made-up position would be a false map
        log("map left out, a place could not be found:", ", ".join(names))
        return lambda tl, dur: []
    if not all(geos):
        fb = fallback_geo(names, ov["seed"])
        geos = [g or fb[i] for i, g in enumerate(geos)]
    kinds = p.get("kinds") or [""] * len(names)
    areas, points = [], []
    for i, (nm, g) in enumerate(zip(names, geos)):
        col = AREA_COLS[i % len(AREA_COLS)]
        if g["polys"] and kinds[i] in ("district", "state", "area", "country", "", None):
            areas.append({"name": nm, "poly": g["polys"][0], "col": col})
        points.append({"name": nm, "lat": g["lat"], "lon": g["lon"], "col": col, "kind": kinds[i]})
    built = build_map_plane(areas, points, [], w=3600, margin=0.6)
    if built is None:
        return lambda tl, dur: []
    plane0, g2p0, (pw0, ph0) = built
    np_ = _np()
    padx = pady = 0      # real map all around (nothing is mirrored)
    arr_ = np_.pad(np_.asarray(plane0.convert("RGB")), ((pady, pady), (padx, padx), (0, 0)), mode="reflect")
    plane = Image.fromarray(arr_, "RGB")
    pw, ph = plane.size
    U = pw0 / (1800.0 * 2.2)

    def g2p(lon, lat):
        x_, y_ = g2p0(lon, lat)
        return x_ + padx, y_ + pady
    # labels on the plane: area names (white, raised), village / city tags
    lab = fx_blank(pw, ph)
    pins = []
    for i, pt in enumerate(points):
        x, y = g2p(pt["lon"], pt["lat"])
        pins.append((x, y))
    area_lbl = []
    for i, a in enumerate(areas):
        xs_, ys_ = zip(*[g2p(lo, la) for lo, la in a["poly"]])
        cx, cy = sum(xs_) / len(xs_), sum(ys_) / len(ys_)
        if multi:
            t = tag_label(a["name"], "white", int(40 * U))
        else:
            t = label_plane_text(a["name"], int(130 * U), True)
            sc_ = min(1.0, 0.55 * (max(xs_) - min(xs_)) / max(1, t.width))
            t = scale_spr(t, sc_)
            t = rot_spr(t, -12)
        area_lbl.append((t, cx, cy))
    arrow_pts, km_txt = None, ""
    if not multi and len(points) >= 2:
        arrow_pts = draw_arrow_plane(pw, ph, pins[0], pins[1], 14)
        AW = int(24 * U)
        km = p.get("km")
        real_km = haversine(points[0], points[1]) if real_places else 0.0
        if km and real_km and not 0.5 <= float(km) / max(0.1, real_km) <= 2.0:
            km = None              # the told distance does not fit these two places
        d_km = float(km) if km else real_km
        km_txt = "" if not d_km else (f"{d_km:.1f} km away" if d_km < 10 else f"{int(round(d_km))} km away")
    back_pts = draw_arrow_plane(pw, ph, pins[1], pins[0], 14) if arrow_pts is not None and p.get("return") else None
    tag_pts = []
    for i, pt in enumerate(points):
        if not multi or not any(pt["name"] == a["name"] for a in areas):
            nm = pt["name"] + (" Village" if (pt.get("kind") == "village" and "village" not in pt["name"].lower()) else "")
            tag_pts.append((tag_label(f'"{nm}"' if not multi else nm, "yellow" if not multi else "white", int(34 * U)), pins[i], i))
    km_spr = rot_spr(txt(km_txt, "pop_b", int(66 * U), (255, 255, 255), shadow=(3, 4, 5, 0.8)), 38) if km_txt else None
    src_card = None
    if p.get("source_text"):
        paras = [{"t": "SOURCE: " + str(p.get("source_label") or "").upper(), "role": "pop_b", "size": 10, "fill": (30, 30, 30), "align": "center"},
                 {"t": str(p.get("source_title") or "").upper(), "role": "pop_b", "size": 11, "fill": (20, 20, 20), "align": "center", "gap": 2},
                 {"t": str(p.get("source_text")), "role": "pop_r", "size": 11, "fill": (30, 30, 30), "mark": True, "gap": 3}]
        tb = TB(paras, 250, "center")
        card, cpad = paper_sprite(tb.w + 24, tb.h + 20, ov["seed"], amp=3)
        src_card = (tb, card, cpad)
    xs0 = [pt[0] for pt in pins] or [pw / 2]
    ys0 = [pt[1] for pt in pins] or [ph / 2]
    gcx, gcy = (min(xs0) + max(xs0)) / 2, (min(ys0) + max(ys0)) / 2
    VIGN = vignette_sprite(OW, OH, 190)
    span = max(max(xs0) - min(xs0), (max(ys0) - min(ys0)) * 16 / 9, pw0 * 0.1)
    plane_rgb = plane.convert("RGB")

    def acomp(dst, spr, x, y):
        """alpha_composite that also takes places partly (or fully) outside of dst."""
        x, y = int(x), int(y)
        x0, y0 = max(0, x), max(0, y)
        x1, y1 = min(dst.width, x + spr.width), min(dst.height, y + spr.height)
        if x1 <= x0 or y1 <= y0:
            return
        dst.alpha_composite(spr.crop((x0 - x, y0 - y, x1 - x, y1 - y)), (x0, y0))

    def fn(tl, dur):
        k = ease_io(prog(tl, 0.0, max(2.0, dur - 0.8)))
        if multi:
            vw = lerp(span * 1.9, span * 1.5, k)
            cx, cy = gcx, gcy
        else:
            a0 = pins[0]
            a1 = pins[1] if len(pins) > 1 else pins[0]
            vw = lerp(span * 2.8, span * 2.0, k)   # both places and the whole arrow always stay in the picture
            cx, cy = (a0[0] + a1[0]) / 2, (a0[1] + a1[1]) / 2
        quad = [(min(max(x_, 0), pw - 1), min(max(y_, 0), ph - 1)) for x_, y_ in map_camera_quad(pw, ph, cx, cy, vw)]
        bx0, by0 = int(max(0, min(q[0] for q in quad) - 3)), int(max(0, min(q[1] for q in quad) - 3))
        bx1, by1 = int(min(pw, max(q[0] for q in quad) + 3)), int(min(ph, max(q[1] for q in quad) + 3))
        coeffs = persp_coeffs([(x_ - bx0, y_ - by0) for x_, y_ in quad], [(0, 0), (OW, 0), (OW, OH), (0, OH)])
        fr = plane_rgb.crop((bx0, by0, bx1, by1)).transform((OW, OH), Image.PERSPECTIVE, coeffs, Image.BICUBIC).convert("RGBA")
        layer = fx_blank(bx1 - bx0, by1 - by0)
        for i, (t, cx_, cy_) in enumerate(area_lbl):
            a = ease_out(prog(tl, 0.2 + 0.25 * i, 0.6 + 0.25 * i))
            s = fx_alpha(t, a)
            if s is not None:
                acomp(layer, s, cx_ - t.width / 2 - bx0, cy_ - t.height / 2 - by0)
        if arrow_pts is not None:
            sp = [(x_ - bx0, y_ - by0) for x_, y_ in arrow_pts]
            acomp(layer, render_arrow(sp, layer.size, ease_out(prog(tl, 0.8, 1.9)), AW), 0, 0)
            if back_pts is not None:
                acomp(layer, render_arrow([(x_ - bx0, y_ - by0) for x_, y_ in back_pts], layer.size, ease_out(prog(tl, 2.0, 3.1)), AW), 0, 0) if tl > 2.0 else None
            if km_spr is not None and tl > 1.5:
                mx, my = sp[len(sp) // 2]
                s = fx_alpha(km_spr, ease_out(prog(tl, 1.5, 1.9)))
                if s is not None:
                    acomp(layer, s, mx + 24 * U, my - km_spr.height / 2 - 10 * U)
        dd_ = ImageDraw.Draw(layer)
        for t, (x_, y_), i in tag_pts:
            a = ease_back(prog(tl, 0.35 + 0.3 * i, 0.75 + 0.3 * i)) if multi else ease_out(prog(tl, 0.3 + 0.7 * i, 0.7 + 0.7 * i))
            if a > 0.03:
                s = scale_spr(t, max(0.05, a))
                xx, yy = x_ - bx0, y_ - by0
                dd_.ellipse([xx - 10 * U, yy - 10 * U, xx + 10 * U, yy + 10 * U], fill=(220, 30, 30, 255), outline=(255, 255, 255, 255))
                acomp(layer, s, xx - s.width / 2, yy - 16 * U - s.height)
        lw = layer.transform((OW, OH), Image.PERSPECTIVE, coeffs, Image.BICUBIC)
        fr.alpha_composite(lw)
        fr.alpha_composite(VIGN)
        out = [It(fr, 0, 0, ease_out(prog(tl, 0.0, 0.35)))]
        if src_card:
            tb, card, cpad = src_card
            pp = round(prog(tl, 1.0, max(2.0, dur - 0.9)) * 240) / 240.0
            un, ov_ = tb.marks(tb.find(p.get("source_quote") or p.get("source_text")), pp, "marker", (255, 232, 0), 0)
            comp = card.copy()
            comp.alpha_composite(un, (cpad + 12, cpad + 10))
            comp.alpha_composite(tb.sprite, (cpad + 12, cpad + 10))
            comp.alpha_composite(ov_, (cpad + 12, cpad + 10))
            out.append(It(comp, *C(W - 36 - comp.width, H - 30 - comp.height), ease_out(prog(tl, 0.8, 1.3))))
        return out
    return fn


def prep_map_travel(ov):
    return prep_map(ov, multi=False)


def prep_multi_map(ov):
    return prep_map(ov, multi=True)


# =====================================================================================================================
# COLLAGES AND GRAPHICS
# =====================================================================================================================
def fx_pool_images(ov, n):
    """n pictures for a collage, from the overlay's own pictures only."""
    return [alt_img(ov, i) for i in range(n)]


def own_pictures(ov):
    return [v for k, v in sorted(ov["assets"].items()) if v and Path(v).exists() and str(v) != str(ov.get("img"))]


def alt_img(ov, i=0):
    """Only a picture made for this overlay; never a picture that is sliding behind it."""
    own = own_pictures(ov)
    if not own:
        raise LookupError("no own picture for this overlay")
    return own[i % len(own)]


def prep_enumerate(ov):
    """Things counted one by one: the picture slides in as a polaroid, then the card with the source text, then the next picture..."""
    items = (ov["p"].get("items") or [])[:4]
    n = len(items)
    ims = fx_pool_images(ov, n)
    bg = fx_dim()
    pols = [polaroid(ims[i], 660, 0.035, rot=(-3, 3, -2, 2)[i % 4], caption=None, ratio=0.78) for i in range(n)]
    cards = []
    for i, it in enumerate(items):
        credit = PHOTO_CREDIT.get(str(ims[i]), "")
        paras = [{"t": str(it.get("label") or ""), "role": "pop_b", "size": 19, "fill": (20, 20, 20), "align": "center"},

                 {"t": str(ov["p"].get("body") or ""), "role": "pop_m", "size": 15, "fill": (30, 30, 30), "align": "center", "mark": True, "gap": 4}]
        tb = TB(paras, 300, "center")
        c, pad = paper_sprite(tb.w + 28, tb.h + 28, ov["seed"] + i, amp=4)
        cards.append((tb, c, pad, str(it.get("label") or "")))
    per = max(1.2, (ov["dur"] - 0.3) / max(1, n))

    def fn(tl, dur):
        out = [It(bg, 0, 0, ease_out(prog(tl, 0, 0.3)))]
        idx = min(n - 1, int(tl / per)) if n else 0
        lt = tl - idx * per
        for j in range(idx + 1):
            if j < idx:
                continue
            pol = pols[j]
            k = ease_out(prog(lt, 0, 0.45))
            x0 = lerp(-0.5 * pol.width, 0.03 * W, k) if lt < 0.9 else 0.03 * W
            out.append(It(pol, *C(x0, 0.2 * H), 1.0))
            tb, c, pad, lab = cards[j]
            k2 = ease_out(prog(lt, 0.5, 0.95))
            rr = rot_spr(c, -3)
            cx_ = lerp(W * 1.0, 0.64 * W, k2)
            out.append(It(rr, *C(cx_, 0.18 * H), 1.0))
            pp = round(prog(lt, 0.9, per - 0.1) * 240) / 240.0
            un, ov_ = tb.marks(tb.find(ov["p"].get("quote") or ""), pp, "marker", (255, 190, 0), 0)
            comp = fx_blank(tb.w, tb.h)
            comp.alpha_composite(un)
            comp.alpha_composite(tb.sprite)
            comp.alpha_composite(ov_)
            comp = rot_spr(comp, -3)
            out.append(It(comp, *C(cx_ + pad + 6, 0.18 * H + pad + 14), 1.0))
            if lt > 1.0 and j >= 0:
                mk, _ = draw_mark("v", 80, prog(lt, 1.0, 1.35))
                out.append(It(mk, *C(0.04 * W + pol.width - 70, 0.2 * H - 30), 1.0))
        return out
    return fn


def prep_many_images(ov):
    """More than four pictures: they fall on a wooden board one after the other and make a grid; the source card slides in at the right."""
    n = max(5, min(9, int(ov["p"].get("count") or 8)))
    ims = fx_pool_images(ov, n)
    bg = fx_dim()
    cols, rows = 3, 3
    cw, ch = 0.205 * W, 0.215 * H
    pols = []
    for i in range(n):
        pol = polaroid(ims[i], int(cw), 0.03, rot=random.Random(ov["seed"] + i).uniform(-6, 6), bw=True, ratio=0.82)
        r_, c_ = divmod(i, cols)
        pols.append((pol, 0.03 * W + c_ * (cw + 0.012 * W), 0.10 * H + r_ * (ch + 0.035 * H)))
    paras = [{"t": "SOURCE:", "role": "pop_b", "size": 17, "fill": (255, 255, 255), "align": "center"},
             {"t": str(ov["p"].get("label") or "").upper(), "role": "pop_b", "size": 19, "fill": (255, 255, 255), "align": "center"},
             {"t": str(ov["p"].get("title") or ""), "role": "pop_b", "size": 16, "fill": (255, 255, 255), "gap": 8, "align": "center"},
             {"t": str(ov["p"].get("body") or ""), "role": "pop_m", "size": 15, "fill": (255, 255, 255), "mark": True, "gap": 4, "align": "center"}]
    tb = TB(paras, 300, "center")
    card, pad = paper_sprite(tb.w + 40, tb.h + 40, ov["seed"], fill=(46, 100, 118), amp=6)
    rng = tb.find(ov["p"].get("quote") or "")
    step = min(0.4, max(0.18, (ov["dur"] - 1.6) / max(1, n)))

    def fn(tl, dur):
        out = [It(bg, 0, 0, ease_out(prog(tl, 0, 0.25)))]
        for i, (pol, x, y) in enumerate(pols):
            k = ease_back(prog(tl, 0.2 + i * step, 0.55 + i * step))
            if k > 0.03:
                s = scale_spr(pol, max(0.05, k))
                out.append(It(s, *C(x + pol.width / 2 - s.width / 2, y + pol.height / 2 - s.height / 2 - (1 - ease_out(prog(tl, 0.2 + i * step, 0.5 + i * step))) * 60), 1.0))
        t0 = 0.5 + n * step
        k2 = ease_out(prog(tl, t0, t0 + 0.5))
        if k2 > 0:
            pp = round(prog(tl, t0 + 0.5, max(t0 + 1.2, dur - 0.9)) * 240) / 240.0
            un, ov_ = tb.marks(rng, pp, "marker", (60, 220, 205), 0)
            comp = card.copy()
            comp.alpha_composite(un, (pad + 20, pad + 20))
            comp.alpha_composite(tb.sprite, (pad + 20, pad + 20))
            comp.alpha_composite(ov_, (pad + 20, pad + 20))
            out.append(It(comp, *C(lerp(W, W - card.width + 2 * pad - 24, k2), 0.08 * H), 1.0))
        return out
    return fn


def prep_crowd_images(ov):
    """Heaps of pictures of people on a desk, a bar of source text at the bottom and a counting headline."""
    p = ov["p"]
    ims = fx_pool_images(ov, 24)
    bg = fx_dim()
    r = random.Random(ov["seed"])
    pile = []
    for i in range(18):
        pile.append((polaroid(ims[i % len(ims)], int(r.uniform(0.12, 0.17) * W), 0.03, rot=r.uniform(-28, 28), bw=True, ratio=0.8), r.uniform(0, 0.88) * W, r.uniform(0.0, 0.8) * H))
    top = []
    for i in range(6):
        top.append((polaroid(ims[(i + 6) % len(ims)], int(0.15 * W), 0.04, rot=r.uniform(-9, 9), ratio=0.8), (0.12 + 0.13 * i) * W, (0.25 + 0.22 * (i % 2) + r.uniform(-0.03, 0.03)) * H))
    bar = fade_sprite(OW, int(0.3 * OH), "b", 235, 1.0)
    paras = [{"t": f"source : {p.get('label') or ''}", "role": "pop_sb", "size": 15, "fill": (255, 255, 255)},
             {"t": str(p.get("title") or "").upper(), "role": "pop_b", "size": 14, "fill": (255, 255, 255), "gap": 3},
             {"t": str(p.get("body") or ""), "role": "pop_r", "size": 13, "fill": (255, 255, 255), "mark": True, "gap": 3}]
    tb = TB(paras, int(0.9 * W))
    rng = tb.find(p.get("quote") or "")
    head = str(p.get("headline") or "").upper()
    cnt = p.get("count")
    hd = None
    if head:
        a, b_ = (head.split(str(cnt), 1) + [""])[:2] if cnt and str(cnt) in head else (head, "")
        hd = (a, b_)

    def head_spr(val):
        t = f"{a}{val}{b_}" if cnt and str(cnt) in head else head
        return txt(t.replace(" ", "\n", 1) if "\n" not in t and len(t) > 12 else t, "heavy", 78, (255, 255, 255), stroke=3, stroke_fill=(10, 10, 10), shadow=(4, 6, 6, 0.8), align="center", spacing=-6)
    cache = {}

    def fn(tl, dur):
        out = [It(bg, 0, 0, ease_out(prog(tl, 0, 0.25)))]
        for i, (pl, x, y) in enumerate(pile):
            k = ease_out(prog(tl, 0.05 + i * 0.03, 0.3 + i * 0.03))
            if k > 0.02:
                out.append(It(pl, *C(x, y), k))
        for i, (pl, x, y) in enumerate(top):
            k = ease_back(prog(tl, 0.3 + i * 0.12, 0.6 + i * 0.12))
            if k > 0.03:
                s = scale_spr(pl, max(0.05, k))
                out.append(It(s, *C(x + pl.width / 2 - s.width / 2, y + pl.height / 2 - s.height / 2), 1.0))
        out.append(It(bar, 0, OH - bar.height, ease_out(prog(tl, 0.3, 0.7))))
        pp = round(prog(tl, 0.8, max(1.6, dur - 0.9)) * 240) / 240.0
        un, ov_ = tb.marks(rng, pp, "marker", (255, 190, 0), 0)
        comp = fx_blank(tb.w, tb.h)
        comp.alpha_composite(un)
        comp.alpha_composite(tb.sprite)
        comp.alpha_composite(ov_)
        out.append(It(comp, *C(0.045 * W, H - 36 - tb.h), ease_out(prog(tl, 0.4, 0.8))))
        if hd is not None:
            if cnt:
                v = int(round(float(cnt) * ease_out(prog(tl, 0.9, 1.9))))
                key = v
            else:
                key = -1
            if key not in cache:
                cache.clear()
                cache[key] = head_spr(key if key >= 0 else "")
            hs = cache[key]
            out.append(It(hs, *C(0.5 * W - hs.width / 2, 0.1 * H), ease_out(prog(tl, 0.8, 1.1))))
        return out
    return fn


def prep_connection(ov):
    """People or things joined by glowing lines (family tree): round pictures on a dark board with names and relation badges."""
    ppl = (ov["p"].get("people") or [])[:4]
    n = max(2, len(ppl))
    ims = [ov["assets"].get(f"i{i}") or alt_img(ov, i) for i in range(n)]
    np = _np()
    pan = fx_panel(ov)
    dark = Image.fromarray((np.asarray(pan, np.float32) * 0.22 * np.array([0.7, 0.9, 1.1], np.float32)).clip(0, 255).astype(np.uint8), "RGB").convert("RGBA")
    d = 210 if n <= 3 else 170
    xs = [(0.5 + (i - (n - 1) / 2) * (0.78 / max(1, n - 1)) * (1 if n > 1 else 0)) * W for i in range(n)]
    cy = 0.50 * H
    circs = [circle_photo(ims[i], d, (90, 230, 235), 4, glow=(40, 200, 220)) for i in range(n)]
    title = str(ov["p"].get("title") or "").upper()
    ts = txt(title, "cond", 40, (255, 255, 255), spacing=1) if title else None
    rel = [str((ppl[i + 1].get("relation") if i + 1 < len(ppl) else "") or "") for i in range(n - 1)]

    def fn(tl, dur):
        a = ease_out(prog(tl, 0, 0.4))
        out = [It(dark, 0, 0, a)]
        if ts is not None:
            out.append(It(wipe_x(ts, prog(tl, 0.1, 0.9)) or fx_blank(1, 1), *C(W / 2 - ts.width / 2, 0.12 * H), 1.0))
        for i in range(n - 1):
            k = ease_out(prog(tl, 0.5 + 0.5 * i, 1.0 + 0.5 * i))
            if k > 0:
                ln = fx_blank(OW, OH)
                dd = ImageDraw.Draw(ln)
                x0, x1 = xs[i] + d / 2, xs[i] + d / 2 + (xs[i + 1] - xs[i] - d) * k
                dd.line([C(x0, cy), C(x1, cy)], fill=(110, 235, 240, 255), width=4)
                gl = ln.filter(ImageFilter.GaussianBlur(5))
                out.append(It(gl, 0, 0, 0.9))
                out.append(It(ln, 0, 0, 1.0))
                if k > 0.95 and rel[i]:
                    bd = txt(rel[i].upper(), "cond", 24, (255, 255, 255))
                    pill_ = fx_blank(bd.width + 26, bd.height + 10)
                    ImageDraw.Draw(pill_).rounded_rectangle([0, 0, pill_.width - 1, pill_.height - 1], radius=pill_.height // 2, fill=(205, 28, 40, 255), outline=(255, 255, 255, 255), width=2)
                    pill_.alpha_composite(bd, (13, 5))
                    out.append(It(pill_, *C((xs[i] + xs[i + 1]) / 2 - pill_.width / 2, cy - pill_.height / 2), ease_out(prog(tl, 0.95 + 0.5 * i, 1.25 + 0.5 * i))))
        for i in range(n):
            k = ease_back(prog(tl, 0.2 + 0.5 * i, 0.6 + 0.5 * i))
            if k > 0.03:
                s = scale_spr(circs[i], max(0.05, k))
                out.append(It(s, *C(xs[i] - s.width / 2, cy - s.height / 2), 1.0))
                nm = str((ppl[i].get("name") if i < len(ppl) else "") or "").upper()
                if nm:
                    t = txt(nm, "cond", 30, (255, 255, 255))
                    out.append(It(t, *C(xs[i] - t.width / 2, cy + d / 2 + 14), ease_out(prog(tl, 0.5 + 0.5 * i, 0.9 + 0.5 * i))))
        return out
    return fn


def prep_attributes(ov):
    """Traits of one person: red outline glow, thin lines with small labels and green ticks."""
    p = ov["p"]
    items = (p.get("items") or [])[:6]
    pan = fx_panel(ov)
    np = _np()
    ys, xs = np.mgrid[0:OH, 0:OW].astype(np.float32)
    d = np.hypot((xs / OW - 0.5) / 0.6, (ys / OH - 0.5) / 0.6)
    arr = np.asarray(pan, np.float32) * 0.30 + np.array([95, 8, 12], np.float32)[None, None, :] * np.clip(1.1 - d, 0, 1)[..., None] * 0.7
    bg = Image.fromarray(np.clip(arr, 0, 255).astype(np.uint8), "RGB").convert("RGBA")
    mask = subject_mask(ov["img"], main=True)
    glow = None
    gx = gy = 0
    cut = None
    if mask is not None:
        full = outline_glow(mask, (255, 40, 40), 3, 26, 210)
        bb = full.getchannel("A").getbbox()
        if bb and one_person(ov["img"], mask):
            glow, gx, gy = full.crop(bb), bb[0], bb[1]
        cb = mask_bbox(mask)
        if cb:
            cut = (cutout_rgba(ov["img"], mask).crop(cb), cb[0], cb[1])
    else:
        cb = None
    cxm = ((cb[0] + cb[2]) / 2 - OX) if cb else W / 2
    top = (cb[1] - OY) if cb else 0.1 * H
    spots = [(0.27, 0.30, "l"), (0.27, 0.62, "l"), (0.73, 0.34, "r"), (0.73, 0.50, "r"), (0.73, 0.66, "r"), (0.27, 0.46, "l")]
    labels = []
    for i, it in enumerate(items):
        lab = txt(str(it.get("label") or "").upper(), "pop_m", 25, (255, 255, 255), shadow=(1, 2, 3, 0.9))
        sub = txt(str(it.get("sub") or "").upper(), "pop_m", 15, (110, 255, 140)) if it.get("sub") else None
        labels.append((lab, sub, spots[i % len(spots)], bool(it.get("ok", True))))
    per = max(0.5, min(0.9, (ov["dur"] - 1.2) / max(1, len(items))))

    def fn(tl, dur):
        a = ease_out(prog(tl, 0, 0.5))
        out = [It(bg, 0, 0, a, True)]
        if glow is not None:
            out.append(It(glow, gx, gy, a, True))
        if cut is not None:
            out.append(It(cut[0], cut[1], cut[2], a, True))
        for i, (lab, sub, (fx0, fy0, sd), ok) in enumerate(labels):
            t0 = 0.5 + i * per
            k = ease_out(prog(tl, t0, t0 + 0.4))
            if k <= 0:
                continue
            x = fx0 * W - (lab.width if sd == "r" else 0) * 0 - (lab.width if sd == "l" else 0) * 0
            ln = fx_blank(OW, OH)
            dd = ImageDraw.Draw(ln)
            ax, ay = (cxm + (-1 if sd == "l" else 1) * 0.10 * W), fy0 * H + 6
            bx, by = fx0 * W, fy0 * H + 6
            dd.line([C(lerp(bx, ax, k), by), C(bx, by)], fill=(235, 40, 40, 255), width=2)
            dd.ellipse([C(lerp(bx, ax, k) - 4, by - 4), C(lerp(bx, ax, k) + 4, by + 4)], fill=(255, 70, 70, 255))
            out.append(It(ln, 0, 0, 1.0, True))
            s = wipe_x(lab, prog(tl, t0 + 0.1, t0 + 0.5))
            if s is not None:
                out.append(It(s, *C(bx - (lab.width + 8 if sd == "l" else -8), by - lab.height - 2), 1.0, True))
            if sub is not None:
                out.append(It(sub, *C(bx - (sub.width + 8 if sd == "l" else -8), by + 2), k, True))
            if tl > 0.5 + len(labels) * per + 0.2 and ok:
                mk, _ = draw_mark("v", 28, prog(tl, 0.7 + len(labels) * per, 1.0 + len(labels) * per), width=4)
                out.append(It(mk, *C(bx + (-(lab.width + 8 + 34) if sd == "l" else lab.width + 14), by - 38), 1.0, True))
        return out
    return fn


def prep_right_wrong(ov):
    p = ov["p"]
    L, R = p.get("left") or {}, p.get("right") or {}
    il = ov["assets"].get("i0") or alt_img(ov, 0)
    ir = ov["assets"].get("i1") or alt_img(ov, 1)
    pl = polaroid(il, int(0.36 * W), 0.025, rot=-5, ratio=0.62)
    pr = polaroid(ir, int(0.36 * W), 0.025, rot=4, ratio=0.62)
    pan = fx_panel(ov)
    np = _np()
    dark = Image.fromarray((np.asarray(pan, np.float32) * 0.3).clip(0, 255).astype(np.uint8), "RGB").convert("RGBA")
    nl = glow_text(str(L.get("label") or "").upper(), "heavy", 64, (255, 255, 255), glow=(255, 255, 255), blur=3, ga=0.2)
    nr = glow_text(str(R.get("label") or "").upper(), "heavy", 64, (255, 255, 255), glow=(255, 255, 255), blur=3, ga=0.2)
    cap = None
    if p.get("caption"):
        cap = TB([{"t": str(p.get("caption")), "role": "pop_m", "size": 15, "fill": (255, 255, 255), "align": "center", "mark": True}], int(0.55 * W), "center")
    rng = cap.find(p.get("quote") or "") if cap else None
    pos = [(0.08 * W, 0.12 * H), (0.55 * W, 0.12 * H)]

    def fn(tl, dur):
        a = ease_out(prog(tl, 0, 0.4))
        out = [It(dark, 0, 0, a)]
        for i, (pol, nm, side) in enumerate(((pl, nl, L), (pr, nr, R))):
            k = ease_back(prog(tl, 0.2 + 0.35 * i, 0.65 + 0.35 * i))
            if k > 0.03:
                s = scale_spr(pol, max(0.05, k))
                x, y = pos[i]
                out.append(It(s, *C(x + pol.width / 2 - s.width / 2, y + pol.height / 2 - s.height / 2), 1.0))
                out.append(It(scale_spr(nm, max(0.05, k)), *C(x + pol.width / 2 - nm.width / 2, y + pol.height * 0.72), 1.0))
                m0 = 0.9 + 0.5 * i
                pm = prog(tl, m0, m0 + 0.35)
                if pm > 0:
                    mk, _ = draw_mark("v" if side.get("ok") else "x", pol.width * 0.45, pm)
                    out.append(It(mk, *C(x + pol.width * 0.28, y + pol.height * 0.12), 1.0))
        if cap:
            pp = round(prog(tl, 1.2, max(2.0, dur - 0.9)) * 240) / 240.0
            un, ov_ = cap.marks(rng, pp, "box", (255, 60, 110), 0)
            comp = fx_blank(cap.w, cap.h)
            comp.alpha_composite(un)
            comp.alpha_composite(cap.sprite)
            comp.alpha_composite(ov_)
            out.append(It(comp, *C(W / 2 - comp.width / 2, 0.80 * H), ease_out(prog(tl, 0.9, 1.3))))
        return out
    return fn


def prep_gather(ov):
    """Several kinds of evidence slide down from the top and all go into one folder ("REPORT"); a label sits at the people."""
    p = ov["p"]
    items = (p.get("items") or [])[:3]
    n = len(items)
    ims = fx_pool_images(ov, n)
    pols = [polaroid(ims[i], int(0.24 * W), 0.03, rot=(-3, 2, 3)[i], caption=str(items[i].get("label") or "").upper(), cap_role="type", cap_size=15, ratio=0.62) for i in range(n)]
    folder = fx_blank(230, 290)
    fd = ImageDraw.Draw(folder)
    fd.polygon([(0, 24), (100, 24), (116, 4), (230, 4), (230, 290), (0, 290)], fill=(220, 190, 130, 255))
    fd.rectangle([0, 34, 230, 290], fill=(236, 208, 150, 255))
    ft = txt(str(p.get("final") or "REPORT").upper(), "pop_b", 34, (40, 28, 20))
    folder.alpha_composite(ft, ((230 - ft.width) // 2, 120))
    folder, fpad = paper_sprite(230, 290, ov["seed"], fill=(232, 204, 146), amp=2, pad=12)[0], 12
    folder2 = folder.copy()
    folder2.alpha_composite(txt(str(p.get("final") or "REPORT").upper(), "pop_b", 34, (40, 28, 20)), (30, 110))
    lab = txt(str(p.get("people_label") or "").upper().replace(" & ", "\n& "), "pop_b", 34, (255, 255, 255), shadow=(2, 3, 5, 0.8), spacing=-2) if p.get("people_label") else None
    fade = fade_sprite(OW, int(0.3 * OH), "b", 200, 1.0)
    xs = [0.04 * W, 0.37 * W, 0.70 * W][:n]

    def fn(tl, dur):
        out = [It(fade, 0, OH - fade.height, ease_out(prog(tl, 0, 0.5)))]
        if lab is not None:
            s = wipe_x(lab, prog(tl, 0.1, 0.7))
            if s is not None:
                out.append(It(s, *C(0.06 * W, 0.62 * H), 1.0))
        t_go = max(2.0, dur * 0.62)
        for i, pol in enumerate(pols):
            k = ease_out(prog(tl, 0.5 + i * 0.35, 1.0 + i * 0.35))
            y = lerp(-pol.height, 0.04 * H, k)
            g = ease_io(prog(tl, t_go + i * 0.12, t_go + 0.5 + i * 0.12))
            x = lerp(xs[i], 0.86 * W, g)
            y = lerp(y, 0.30 * H, g)
            sc = lerp(1.0, 0.35, g)
            s = scale_spr(pol, max(0.05, sc))
            out.append(It(s, *C(x, y), 1.0 - 0.6 * g))
        kf = ease_out(prog(tl, t_go - 0.3, t_go + 0.4))
        if kf > 0:
            out.append(It(folder2, *C(lerp(W, 0.80 * W, kf), 0.20 * H), 1.0))
        return out
    return fn


def prep_research_center(ov):
    """Research / investigation: the picture of the person in the middle of a wooden desk, evidence medallions below."""
    p = ov["p"]
    bg = fx_dim()
    port = ov["assets"].get("portrait") or alt_img(ov)
    pol = polaroid(port, int(0.27 * W), 0.04, rot=0, bw=True, caption=str(p.get("caption") or "").upper(), cap_role="pop_b", cap_size=17, ratio=1.08)
    ev = (p.get("evidence") or [])[:3]
    meds = []
    for i, e in enumerate(ev):
        im = ov["assets"].get(f"e{i}") or (fx_pool_images(ov, 3)[i])
        c = circle_photo(im, int(0.15 * W), (255, 255, 255), 3, poly=12)
        lb = txt(str(e.get("label") or "").upper(), "pop_b", 14, (255, 255, 255), shadow=(1, 2, 3, 0.9))
        meds.append((c, lb))
    line = fx_blank(OW, OH)
    ImageDraw.Draw(line).line([C(0.62 * W, 0.2 * H), C(W, 0.28 * H)], fill=(230, 230, 230, 235), width=5)

    def fn(tl, dur):
        out = [It(bg, 0, 0, ease_out(prog(tl, 0, 0.35)))]
        k = ease_back(prog(tl, 0.15, 0.7))
        s = scale_spr(pol, max(0.05, k))
        out.append(It(s, *C(W / 2 - s.width / 2, 0.04 * H + (1 - k) * 0.1 * H), 1.0))
        for i, (c, lb) in enumerate(meds):
            a = ease_back(prog(tl, 0.6 + 0.25 * i, 1.0 + 0.25 * i))
            if a > 0.03:
                x = (0.18 + 0.32 * i) * W
                sc = scale_spr(c, max(0.05, a))
                out.append(It(sc, *C(x - sc.width / 2 + 0.07 * W, 0.62 * H), 1.0))
                out.append(It(lb, *C(x + 0.07 * W - lb.width / 2, 0.62 * H + c.height - 22), a))
        return out
    return fn


def paper_news(w, h, headline, body_tb=None, photo=None, seed=1, label="", filler="", mast=True, top=0):
    """A newspaper page (RGBA, w x h) with headline, photo and columns of small print; returns (sprite, (tbx, tby))."""
    pg = fx_blank(w, h)
    d = ImageDraw.Draw(pg)
    d.rectangle([0, 0, w, h], fill=(238, 232, 214, 255))
    d.rectangle([8, 8, w - 8, h - 8], outline=(60, 50, 40, 255), width=2)
    if mast:
        d.text((16, 12), f"VOL. {20 + seed % 9}, NO. {100 + seed % 90}", font=FX_F("serif_r", 11), fill=(60, 50, 40, 255))
        d.line([(12, 30), (w - 12, 30)], fill=(60, 50, 40, 255), width=2)
    ht = txt(headline.upper(), "heavy", max(34, int(w * 0.085)), (18, 18, 18), align="center", max_w=w - 40, spacing=-4)
    pg.alpha_composite(ht, ((w - ht.width) // 2, 38))
    y = 38 + ht.height + 8
    d.line([(14, y), (w - 14, y)], fill=(60, 50, 40, 255), width=2)
    y += 8
    y = max(y, top)   # columns start below whatever the caller puts at the top
    ff = FX_F("serif_r", 17)
    words, marked = marked_print(filler, headline)
    cols = 2
    cw = (w - 40) // cols
    pos = 0
    if photo is not None:
        ph = ImageOps.grayscale(ImageOps.fit(photo, (cw, int(h * 0.24)), Image.LANCZOS)).convert("RGBA")
        pg.alpha_composite(ph, ((w - ph.width) // 2, y))
        y += ph.height + 8
    for c in range(cols):
        pos = print_column(d, words, pos, 20 + c * (cw + 8), y, cw - 10, h - 30, ff, 22, (58, 52, 46, 255), marked)
    tbp = (20, y)
    return pg, tbp


def prep_media_report(ov):
    """A media report: the newspaper on a table under a lamp (a real article, the evidence marked) or held up in two hands."""
    p = ov["p"]
    variant = p.get("variant") or "table"
    pic = fx_panel(ov)
    body = p.get("body") or ""
    head = p.get("headline") or p.get("title") or ""
    if variant == "hands":
        pw_, ph_ = int(0.5 * W), int(0.86 * H)
        news, _ = paper_news(pw_, ph_, head, photo=ov["assets"].get("photo") and fx_load(ov["assets"]["photo"]) or pic, seed=ov["seed"], filler=p.get("filler") or body)
        bg = fx_dim(170)
        hands = ov["assets"].get("hands")
        shadow = Image.new("L", (pw_ + 60, ph_ + 60), 0)
        shadow.paste(180, (30, 30, pw_ + 30, ph_ + 30))
        shadow = shadow.filter(ImageFilter.GaussianBlur(18))
        sa = Image.new("RGBA", shadow.size, (0, 0, 0, 255))
        sa.putalpha(shadow)

        def fn(tl, dur):
            k = ease_out(prog(tl, 0.0, 0.6))
            y = lerp(H * 0.9, 0.08 * H, k)
            sway = math.sin(tl * 1.7) * 1.2
            out = [It(bg, 0, 0, ease_out(prog(tl, 0, 0.25))), It(sa, *C((W - pw_) / 2 - 30, y - 30), 1.0)]
            out.append(It(rot_spr(news, sway), *C((W - pw_) / 2, y), 1.0))
            # two thumbs holding the page
            for sx in ((W - pw_) / 2 - 18, (W + pw_) / 2 - 36):
                th = fx_blank(60, 150)
                ImageDraw.Draw(th).rounded_rectangle([6, 0, 54, 150], radius=26, fill=(150, 104, 78, 255))
                out.append(It(th, *C(sx, y + ph_ - 120), 1.0))
            return out
        return fn
    pw_, ph_ = int(0.78 * W), int(1.05 * H)
    tb = TB([{"t": f"SOURCE : {str(p.get('label') or '').upper()}", "role": "pop_b", "size": 15, "fill": (30, 24, 20)},
             {"t": body, "role": "serif_r", "size": 22, "fill": (30, 24, 20), "mark": True, "gap": 8}], int(0.7 * W))
    h2 = txt(str(p.get("headline") or p.get("title") or "").upper(), "heavy", 54, (18, 18, 18), max_w=int(0.7 * W), spacing=-3)
    ty = 44 + h2.height + 10
    news, _tp = paper_news(pw_, ph_, "", seed=ov["seed"], filler=p.get("filler") or body, mast=True, top=ty + tb.h + 22)
    # a clean band for the headline and the marked text, so the small print never runs under them
    ImageDraw.Draw(news).rectangle([14, 34, news.width - 14, ty + tb.h + 12], fill=(238, 232, 214, 255))
    news.alpha_composite(h2, (30, 44))
    news.alpha_composite(tb.sprite, (30, ty))
    rng = tb.find(p.get("quote") or "")
    bg = fx_dim()
    spot = Image.new("RGBA", (OW, OH), (0, 0, 0, 0))
    np = _np()
    ys, xs = np.mgrid[0:OH, 0:OW].astype(np.float32)
    dd = np.hypot((xs / OW - 0.5) / 0.55, (ys / OH - 0.55) / 0.5)
    la = (np.clip(1 - dd, 0, 1) ** 1.2 * 120).astype(np.uint8)
    spot = Image.fromarray(np.stack([np.full_like(la, 255), np.full_like(la, 236), np.full_like(la, 150), la], -1), "RGBA")
    cache = {}

    def fn(tl, dur):
        a = ease_out(prog(tl, 0, 0.5))
        k = ease_out(prog(tl, 0.0, dur))
        pp = round(prog(tl, 0.9, max(1.8, dur - 0.9)) * 240) / 240.0
        if pp not in cache:
            cache.clear()
            cache[pp] = tb.marks(rng, pp, "marker", (255, 232, 0), 0)
        un, ov_ = cache[pp]
        pg = news.copy()
        pg.alpha_composite(un, (30, ty))
        pg.alpha_composite(tb.sprite, (30, ty))
        pg.alpha_composite(ov_, (30, ty))
        # the page lies tilted on the table and drifts slowly
        s = rot_spr(pg, -9 + 2.5 * k)
        s = scale_spr(s, lerp(0.88, 1.0, k))
        return [It(bg, 0, 0, a), It(s, *C(W / 2 - s.width / 2 + 40, H / 2 - s.height / 2 + 0.18 * H - 60 * k), a), It(spot, 0, 0, a)]
    return fn


def prep_table_reports(ov):
    """Reports lying on a dark wooden table: the report pages, a few photos, the author's portrait with a blue name tag."""
    p = ov["p"]
    bg = fx_dim()
    title = p.get("title") or "REPORT"
    pw_, ph_ = int(0.30 * W), int(0.86 * H)

    def page(seed, with_title):
        pg = fx_blank(pw_ + 28, ph_ + 28)
        d = ImageDraw.Draw(pg)
        d.rectangle([14, 14, pw_ + 14, ph_ + 14], fill=(246, 245, 240, 255))
        ff = FX_F("serif_r", 9)
        y = 36
        if with_title:
            t = txt(str(title), "serif_b", 17, (20, 20, 20), align="center", max_w=pw_ - 50)
            pg.alpha_composite(t, (14 + (pw_ - t.width) // 2, y))
            y += t.height + 8
            a = txt(str(p.get("author") or ""), "serif_r", 11, (20, 20, 20), align="center", max_w=pw_ - 50)
            pg.alpha_composite(a, (14 + (pw_ - a.width) // 2, y))
            y += a.height + 8
        words = (story_print(p.get("filler") or p.get("body")).split() or ["-"])
        pos = seed
        while y < ph_ - 10:
            line = []
            while d.textlength(" ".join(line + [words[pos % len(words)]]), font=ff) < pw_ - 36:
                line.append(words[pos % len(words)])
                pos += 1
            d.text((28, y), " ".join(line), font=ff, fill=(40, 40, 40, 255))
            y += 11
        return pg
    p1, p2 = rot_spr(page(0, True), 2.5), rot_spr(page(7, False), -3)
    imgs = fx_pool_images(ov, 2)
    pols = [polaroid(imgs[0], int(0.16 * W), 0.04, rot=-8, ratio=0.72), polaroid(imgs[1], int(0.14 * W), 0.04, rot=6, ratio=0.72)]
    port = ov["assets"].get("portrait") or alt_img(ov)
    pt = ImageOps.fit(fx_load(port), (int(0.20 * W), int(0.27 * H)), Image.LANCZOS)
    ptc = pt.convert("RGBA")
    ptc.putalpha(torn_mask(ptc.width, ptc.height, 0, 1, sides=""))
    nm = txt(str(p.get("name") or "").title(), "pop_b", 25, (255, 215, 20))
    tag = fx_blank(nm.width + 34, nm.height + 14)
    ImageDraw.Draw(tag).rounded_rectangle([0, 0, tag.width - 1, tag.height - 1], radius=8, fill=(18, 40, 110, 255), outline=(60, 150, 255, 255), width=2)
    tag.alpha_composite(nm, (17, 7))

    def fn(tl, dur):
        out = [It(bg, 0, 0, ease_out(prog(tl, 0, 0.3)))]
        k1 = ease_out(prog(tl, 0.2, 0.8))
        out.append(It(p2, *C(lerp(0.42 * W, 0.36 * W, k1), lerp(-0.2 * H, 0.04 * H, k1)), 1.0))
        k2 = ease_out(prog(tl, 0.6, 1.3))
        out.append(It(p1, *C(lerp(0.62 * W, 0.46 * W, k2), lerp(1.1 * H, 0.1 * H, k2)), 1.0))
        for i, pol in enumerate(pols):
            k = ease_back(prog(tl, 0.9 + 0.3 * i, 1.3 + 0.3 * i))
            if k > 0.03:
                s = scale_spr(pol, max(0.05, k))
                out.append(It(s, *C((0.06 if i == 0 else 0.04) * W, (0.12 if i == 0 else 0.55) * H), 1.0))
        k3 = ease_out(prog(tl, 1.6, 2.2))
        if k3 > 0:
            out.append(It(ptc, *C(lerp(W, 0.76 * W, k3), 0.68 * H - ptc.height * 0.3), 1.0))
            out.append(It(tag, *C(lerp(W, 0.80 * W, k3), 0.88 * H), 1.0))
        return out
    return fn


def prep_char_reports(ov):
    """Report about a person: torn newsprint, a torn card with the text (key words circled), the person's photo; then the full report page."""
    p = ov["p"]
    bg = fx_dim()
    d = ImageDraw.Draw(Image.new("RGBA", (OW, OH)))
    ff = FX_F("serif_r", 12)
    words = (story_print(p.get("filler") or p.get("body")).split() or ["-"])
    for i in range(40):
        line, pos = [], i * 7
        while d.textlength(" ".join(line + [words[pos % len(words)]]), font=ff) < OW:
            line.append(words[pos % len(words)])
            pos += 1
        d.text((0, 6 + i * 22), " ".join(line), font=ff, fill=(120, 108, 90, 120))
    paras = [{"t": f"Source: {p.get('title') or p.get('label') or ''}", "role": "serif_b", "size": 24, "fill": (25, 20, 18)},
             {"t": p.get("body") or "", "role": "serif_r", "size": 22, "fill": (25, 20, 18), "mark": True, "gap": 12}]
    tb = TB(paras, int(0.40 * W))
    card, pad = paper_sprite(tb.w + 60, tb.h + 50, ov["seed"], amp=8)
    card = rot_spr(card, -2)
    port = ov["assets"].get("portrait") or alt_img(ov)
    pol = polaroid(port, int(0.24 * W), 0.04, rot=7, ratio=1.15)
    rng = tb.find(p.get("quote") or "")
    page = fx_blank(OW, OH)
    pd_ = ImageDraw.Draw(page)
    pd_.rectangle([OX + int(0.17 * W), 0, OX + int(0.83 * W), OH], fill=(250, 250, 248, 255))
    t1 = txt(str(p.get("report_title") or p.get("title") or ""), "serif_b", 26, (15, 15, 15), align="center", max_w=int(0.55 * W))
    page.alpha_composite(t1, (OX + int(0.5 * W - t1.width / 2), OY + int(0.08 * H)))
    a1 = txt(str(p.get("author") or ""), "serif_r", 17, (15, 15, 15), align="center", max_w=int(0.5 * W))
    page.alpha_composite(a1, (OX + int(0.5 * W - a1.width / 2), OY + int(0.08 * H) + t1.height + 12))
    yy = OY + int(0.08 * H) + t1.height + a1.height + 50
    fs = FX_F("serif_r", 14)
    pos = 3
    while yy < OH - 20:
        line = []
        while d.textlength(" ".join(line + [words[pos % len(words)]]), font=fs) < 0.56 * W:
            line.append(words[pos % len(words)])
            pos += 1
        pd_.text((OX + int(0.2 * W), yy), " ".join(line), font=fs, fill=(30, 30, 30, 255))
        yy += 19
    cache = {}

    def fn(tl, dur):
        a = ease_out(prog(tl, 0, 0.3))
        flip = max(2.0, dur * 0.55)
        out = [It(bg, 0, 0, a)]
        k = ease_out(prog(tl, 0.1, 0.7))
        pp = round(prog(tl, 0.7, flip - 0.2) * 240) / 240.0
        if pp not in cache:
            cache.clear()
            cache[pp] = tb.marks(rng, pp, "marker", (255, 232, 0), 0)
        un, ov_ = cache[pp]
        comp = card.copy()
        comp.alpha_composite(un, (pad + 30, pad + 25))
        comp.alpha_composite(tb.sprite, (pad + 30, pad + 25))
        comp.alpha_composite(ov_, (pad + 30, pad + 25))
        out.append(It(comp, *C(lerp(-0.5 * W, 0.03 * W, k), 0.10 * H), 1.0))
        out.append(It(pol, *C(lerp(W, 0.66 * W, k), 0.18 * H), 1.0))
        kf = ease_io(prog(tl, flip, flip + 0.7))
        if kf > 0:
            out.append(It(page, 0, int((1 - kf) * OH), 1.0))
            out.append(It(scale_spr(pol, 0.6), *C(0.02 * W, 0.62 * H), kf))
        return out
    return fn


def prep_person_fact(ov):
    """A precise fact about one person from a source (how long, how old, what condition): newsprint, a torn card with the text, the key words
    circled in red and the person's photo tilted beside it."""
    p = ov["p"]
    bg = fx_dim()
    d = ImageDraw.Draw(Image.new("RGBA", (OW, OH)))
    ff = FX_F("serif_r", 12)
    words = (story_print(p.get("filler") or p.get("body")).split() or ["-"])
    for i in range(44):
        line, pos = [], i * 5
        while d.textlength(" ".join(line + [words[pos % len(words)]]), font=ff) < OW:
            line.append(words[pos % len(words)])
            pos += 1
        d.text((0, 4 + i * 20), " ".join(line), font=ff, fill=(110, 98, 80, 110))
    paras = [{"t": str(p.get("title") or p.get("label") or ""), "role": "serif_b", "size": 25, "fill": (30, 24, 22), "align": "center"},
             {"t": str(p.get("sub") or ""), "role": "serif_b", "size": 21, "fill": (30, 24, 22), "gap": 12, "align": "left"} if p.get("sub") else None,
             {"t": p.get("body") or "", "role": "serif_r", "size": 22, "fill": (25, 20, 18), "mark": True, "gap": 8, "align": "left"}]
    tb = TB([x for x in paras if x], int(0.36 * W), "left")
    card, pad = paper_sprite(tb.w + 56, tb.h + 56, ov["seed"], amp=8)
    card = rot_spr(card, -1.5)
    rule = fx_blank(tb.w, 4)
    ImageDraw.Draw(rule).line([(0, 2), (tb.w, 2)], fill=(150, 40, 40, 255), width=2)
    port = ov["assets"].get("portrait") or alt_img(ov)
    pol = polaroid(port, int(0.23 * W), 0.04, rot=8, ratio=1.15)
    rng = tb.find(p.get("quote") or "")
    box = tb.phrase_box(p.get("circle") or "")
    cache = {}

    def fn(tl, dur):
        a = ease_out(prog(tl, 0, 0.3))
        out = [It(bg, 0, 0, a)]
        k = ease_out(prog(tl, 0.1, 0.65))
        pp = round(prog(tl, 0.7, max(1.8, dur - 0.9)) * 240) / 240.0
        if pp not in cache:
            cache.clear()
            cache[pp] = tb.marks(rng, pp, "marker", (255, 232, 0), 0)
        un, ov_ = cache[pp]
        comp = card.copy()
        ox_, oy_ = pad + 28, pad + 28
        comp.alpha_composite(un, (ox_, oy_))
        comp.alpha_composite(tb.sprite, (ox_, oy_))
        comp.alpha_composite(ov_, (ox_, oy_))
        if box is not None:   # the key words are circled in red once they have been said
            pc = prog(tl, 1.0 + 0.5 * (dur / 6.0), 1.5 + 0.5 * (dur / 6.0))
            if pc > 0:
                x0, y0, x1, y1 = box
                el = fx_blank(comp.width, comp.height)
                ed = ImageDraw.Draw(el)
                ed.arc([ox_ + x0 - 12, oy_ + y0 - 8, ox_ + x1 + 12, oy_ + y1 + 8], -90, -90 + 360 * pc, fill=(205, 28, 40, 255), width=3)
                comp.alpha_composite(el)
        out.append(It(comp, *C(lerp(-0.5 * W, 0.07 * W, k), 0.12 * H), 1.0))
        out.append(It(pol, *C(lerp(W, 0.64 * W, k), 0.14 * H), 1.0))
        return out
    return fn


# =====================================================================================================================
# NEW OVERLAYS DESIGNED BY THE BOT: when none of the techniques above fits a sentence, the AI composes a new overlay from the SAME building blocks
# (red brush patti, torn paper card, polaroid, round photo, glowing red text, yellow / blue tags, thin line with a dot, speech bubble, curved arrow,
# tick / cross / question mark) with the SAME in-animations (wipe, pop, slide, fly, fade, draw). Colours and fonts come from fixed palettes: the style never changes.
# =====================================================================================================================
FX_ANCH = {"tl": (0.06, 0.10), "tc": (0.5, 0.10), "tr": (0.94, 0.10), "ml": (0.06, 0.5), "mc": (0.5, 0.5), "mr": (0.94, 0.5),
           "bl": (0.06, 0.86), "bc": (0.5, 0.86), "br": (0.94, 0.86)}
FX_SZ = {"xl": 1.0, "l": 0.8, "m": 0.62, "s": 0.46}
FX_PAL = {"red": (222, 30, 40), "yellow": (255, 205, 40), "blue": (20, 70, 235), "orange": (255, 150, 0), "white": (255, 255, 255), "green": (60, 235, 90), "black": (15, 15, 15)}
FX_INS = ("wipe", "pop", "slide_l", "slide_r", "slide_u", "slide_d", "fade", "fly", "draw")



def _fx_anchor_pos(spr, at, dx=0.0, dy=0.0, lift=0.0):
    ax, ay = FX_ANCH.get(at, (0.5, 0.5))
    x, y = ax * W + dx * W, ay * H + dy * H - (lift if at.startswith("b") else 0.0)
    px = x if at.endswith("l") else (x - spr.width if at.endswith("r") else x - spr.width / 2)
    py = y if at.startswith("t") else (y - spr.height if at.startswith("b") else y - spr.height / 2)
    return min(max(px, 0.02 * W), max(0.02 * W, 0.98 * W - spr.width)), min(max(py, 0.03 * H), max(0.03 * H, 0.97 * H - spr.height))






# =====================================================================================================================
# THE PLANNER: which technique where.  Rule: when a situation of the list is in a sentence, its technique IS used there (strict).
# =====================================================================================================================
FX_PREP = {
    "name_patti": prep_name_patti, "spotlight": prep_spotlight, "relation_names": prep_relation_names, "year_slider": prep_year_slider,
    "place_corner": prep_place_corner, "talk_bubbles": prep_talk_bubbles, "question": prep_question, "insert": prep_insert, "red_cross": prep_red_cross, "tick_cross": prep_tick_cross,
    "new_old": prep_new_old, "split_ba": prep_split_ba, "split_compare": prep_split_compare, "past_green": prep_past_green,
    "month_slider": prep_month_slider, "source": prep_source, "diary_book": prep_diary_book, "famous_person": prep_famous_person,
    "media_report": prep_media_report, "table_reports": prep_table_reports, "char_reports": prep_char_reports,
    "map_travel": prep_map_travel, "multi_map": prep_multi_map, "enumerate": prep_enumerate, "many_images": prep_many_images,
    "crowd_images": prep_crowd_images, "connection": prep_connection, "attributes": prep_attributes, "right_wrong": prep_right_wrong,
    "gather": prep_gather, "research_center": prep_research_center, "person_fact": prep_person_fact,
}
FX_ZONES = {
    "name_patti": {"br"}, "relation_names": {"bottom", "right"}, "year_slider": {"slider"}, "place_corner": {"bl", "bottom"},
    "talk_bubbles": {"top"}, "question": {"center"}, "red_cross": {"center"}, "insert": {"right"}, "tick_cross": {"mid"}, "month_slider": {"right", "bottom"}, "famous_person": {"tr"},
    "past_green": {"left"}, "split_ba": {"full"}, "new_old": {"full"}, "split_compare": {"full"}, "diary_book": {"full"}, "media_report": {"full"},
    "table_reports": {"full"}, "char_reports": {"full"}, "map_travel": {"full"}, "multi_map": {"full"}, "enumerate": {"full"}, "many_images": {"full"},
    "crowd_images": {"full"}, "person_fact": {"full"}, "connection": {"full"}, "attributes": {"full"}, "right_wrong": {"full"}, "gather": {"full"}, "research_center": {"full"},
}
FX_PRIO = ["split_compare", "map_travel", "multi_map", "table_reports", "char_reports", "person_fact", "media_report", "crowd_images", "many_images", "enumerate", "connection",
           "attributes", "research_center", "right_wrong", "gather", "diary_book", "new_old", "split_ba", "past_green", "source", "relation_names",
           "name_patti", "famous_person", "talk_bubbles", "tick_cross", "place_corner", "month_slider", "year_slider", "question"]
FX_MIN_LEN = {"name_patti": 1.6, "year_slider": 1.8, "question": 1.2, "red_cross": 1.2, "insert": 1.5, "place_corner": 1.6, "talk_bubbles": 1.6, "tick_cross": 2.0}

# =====================================================================================================================
# OUT ANIMATIONS: like in the reference every overlay has its own way out and is completely gone 1 second before the glide starts
# =====================================================================================================================
FX_OUT = {   # kind: (style, seconds, length of the in-animation that is played backwards for style "reverse")
    "name_patti": ("fade_slide", 0.45, 0), "place_corner": ("fade_slide", 0.45, 0), "relation_names": ("fade_slide", 0.45, 0),
    "year_slider": ("slide_down", 0.5, 0), "month_slider": ("slide_down", 0.45, 0),
    "talk_bubbles": ("scale", 0.35, 0), "question": ("scale", 0.35, 0), "red_cross": ("scale", 0.35, 0), "insert": ("scale", 0.35, 0), "tick_cross": ("scale", 0.4, 0),
    "past_green": ("reverse", 0.8, 1.15), "split_ba": ("reverse", 0.55, 0.6), "split_compare": ("reverse", 0.8, 1.3),
    "new_old": ("scale_fade", 0.5, 0), "enumerate": ("scale_fade", 0.5, 0), "connection": ("scale_fade", 0.5, 0), "attributes": ("scale_fade", 0.5, 0),
    "right_wrong": ("scale_fade", 0.5, 0), "gather": ("scale_fade", 0.5, 0), "table_reports": ("scale_fade", 0.5, 0),
    "map_travel": ("glitch", 0.5, 0), "multi_map": ("glitch", 0.5, 0), "research_center": ("glitch", 0.5, 0), "media_report": ("glitch", 0.5, 0),
    "many_images": ("glitch", 0.5, 0), "crowd_images": ("glitch", 0.5, 0),
    "diary_book": ("curl", 0.65, 0), "char_reports": ("curl", 0.65, 0), "person_fact": ("curl", 0.65, 0),
    "famous_person": ("fly", 0.5, 0),
}
FX_SRC_OUT = {"br": ("slide_blur_r", 0.45), "tag_blue": ("slide_blur_r", 0.45), "bl_flush": ("slide_blur_l", 0.45), "bl_tag": ("slide_blur_l", 0.45),
              "bottom_center": ("slide_blur_l", 0.45), "big_left": ("slide_blur_l", 0.45), "center_big": ("scale_fade", 0.5),
              "paper_card_bl": ("fly", 0.5), "banner_red": ("fly", 0.5), "card_tr": ("fly", 0.5), "paper_full": ("curl", 0.65), "page_flip": ("curl", 0.65)}
FX_OUT_LEN = {k: v[1] for k, v in FX_OUT.items()}
FX_OUT_LEN["source"] = 0.5


def fx_out_for(o):
    if o["kind"] == "source":
        st, d = FX_SRC_OUT.get((o.get("p") or {}).get("style"), ("fade_slide", 0.45))
        return st, d, 0
    return FX_OUT.get(o["kind"], ("fade_slide", 0.45, 0))


def fx_canvas(items):
    """All items of an overlay drawn into one panel-sized picture."""
    cv = fx_blank(OW, OH)
    for it in items:
        s = it.s if it.a >= 0.999 else fx_alpha(it.s, it.a)
        if s is None:
            continue
        x, y = int(round(it.x)), int(round(it.y))
        x0, y0 = max(0, x), max(0, y)
        x1, y1 = min(OW, x + s.width), min(OH, y + s.height)
        if x1 > x0 and y1 > y0:
            cv.alpha_composite(s.crop((x0 - x, y0 - y, x1 - x, y1 - y)), (x0, y0))
    return cv


def fx_out_items(items, style, q, seed):
    """The items of an overlay on their way out (q 0..1)."""
    if style == "fade_slide":
        return [It(i.s, i.x, i.y + 18 * q, i.a * (1 - q)) for i in items]
    if style == "slide_down":
        return [It(i.s, i.x, i.y + q * 0.28 * H, i.a * (1 - q ** 1.6)) for i in items]
    if style == "scale":
        out = []
        for i in items:
            k = max(0.05, 1 - 0.7 * q)
            s = scale_spr(i.s, k)
            out.append(It(s, i.x + (i.s.width - s.width) / 2, i.y + (i.s.height - s.height) / 2, i.a * (1 - q ** 1.5)))
        return out
    if style == "scale_fade":
        k = 1 - 0.10 * q
        out = []
        for i in items:
            s = scale_spr(i.s, k)
            cx0, cy0 = i.x + i.s.width / 2, i.y + i.s.height / 2
            nx, ny = OW / 2 + (cx0 - OW / 2) * k, OH / 2 + (cy0 - OH / 2) * k
            out.append(It(s, nx - s.width / 2, ny - s.height / 2, i.a * (1 - q)))
        return out
    if style in ("slide_blur_l", "slide_blur_r"):
        dr = 1 if style.endswith("r") else -1
        out = []
        for i in items:
            s = i.s
            if q > 0.05 and s.width * s.height < 700000:
                s = s.filter(ImageFilter.GaussianBlur(min(14, q * 16)))
            out.append(It(s, i.x + dr * q * 0.5 * W, i.y, i.a * (1 - q ** 1.3)))
        return out
    if style == "fly":
        out = []
        for i in items:
            s = rot_spr(i.s, -14 * q)
            out.append(It(s, i.x + (i.s.width - s.width) / 2 - 0.18 * W * q, i.y + (i.s.height - s.height) / 2 - 0.10 * H * q, i.a * (1 - q ** 1.4)))
        return out
    np = _np()
    cv = fx_canvas(items)
    if style == "glitch":
        rs = np.random.RandomState(seed + int(q * 14))
        arr = np.array(cv, np.uint8)
        y = 0
        while y < OH:
            hh = int(rs.randint(8, 70))
            sh = int(rs.normal(0, 1) * q * 0.22 * OW)
            if hh > 0 and abs(sh) > 1:
                arr[y:y + hh] = np.roll(arr[y:y + hh], sh, axis=1)
            if rs.rand() < q * 0.35:
                arr[y:y + hh, :, 3] = 0
            y += hh
        sp = int(q * 18)
        if sp:
            arr[..., 0] = np.roll(arr[..., 0], sp, axis=1)
            arr[..., 2] = np.roll(arr[..., 2], -sp, axis=1)
        return [It(Image.fromarray(arr, "RGBA"), 0, 0, 1 - q ** 1.4)]
    if style == "curl":
        wv = max(2, int(OW * (1 - q)))
        sq = cv.resize((wv, OH), Image.BILINEAR)
        shade = fade_sprite(max(2, min(int(0.16 * OW), wv)), OH, "r", 170, 1.0)
        sq.alpha_composite(shade, (wv - shade.width, 0))
        out = fx_blank(OW, OH)
        out.paste(sq, (0, 0))
        return [It(out, 0, 0, 1.0 if q < 0.85 else (1 - q) / 0.15)]
    return [It(i.s, i.x, i.y, i.a * (1 - q)) for i in items]


HI_UNITS = {}
for _i, _w in enumerate("एक दो तीन चार पाँच छह सात आठ नौ दस ग्यारह बारह तेरह चौदह पंद्रह सोलह सत्रह अठारह उन्नीस बीस".split(), 1):
    HI_UNITS[_w] = _i
for _v, _ws in {5: "पांच", 6: "छः छ: छे", 15: "पन्द्रह", 19: "उन्नीस"}.items():
    for _w in _ws.split():
        HI_UNITS[_w] = _v
_HI_TENS = ("इक्कीस बाईस तेईस चौबीस पच्चीस छब्बीस सत्ताईस अट्ठाईस उनतीस तीस इकतीस बत्तीस तैंतीस चौंतीस पैंतीस छत्तीस सैंतीस अड़तीस उनतालीस चालीस "
            "इकतालीस बयालीस तैंतालीस चौवालीस पैंतालीस छियालीस सैंतालीस अड़तालीस उनचास पचास इक्यावन बावन तिरपन चौवन पचपन छप्पन सत्तावन अट्ठावन उनसठ साठ "
            "इकसठ बासठ तिरसठ चौंसठ पैंसठ छियासठ सड़सठ अड़सठ उनहत्तर सत्तर इकहत्तर बहत्तर तिहत्तर चौहत्तर पचहत्तर छिहत्तर सतहत्तर अठहत्तर उन्यासी अस्सी "
            "इक्यासी बयासी तिरासी चौरासी पचासी छियासी सत्तासी अट्ठासी नवासी नब्बे इक्यानवे बानवे तिरानवे चौरानवे पंचानवे छियानवे सत्तानवे अट्ठानवे निन्यानवे").split()
for _i, _w in enumerate(_HI_TENS, 21):
    HI_UNITS[_w] = _i
for _w, _v in {"तेंतीस": 33, "अठाईस": 28, "तिरेपन": 53, "सतहत्तर": 77, "सड़सठ": 67, "छिहत्तर": 76}.items():
    HI_UNITS[_w] = _v


def hi_numbers(text):
    """All numbers written in Hindi words (or digits) in the text: [(value, word index of its first word)]."""
    toks = re.findall(r"[\w\u0900-\u097F]+", text or "")
    out, cur, start, any_ = [], 0, None, False
    for i, w_ in enumerate(toks + ["#"]):
        if w_.isdigit():
            if any_:
                out.append((cur, start))
                cur, any_ = 0, False
            out.append((int(w_), i))
            continue
        if w_ in HI_UNITS:
            if not any_:
                start = i
            cur += HI_UNITS[w_]
            any_ = True
        elif w_ == "सौ" and any_:
            cur = (cur or 1) * 100 if cur < 100 else cur * 100
        elif w_ == "सौ":
            cur, start, any_ = 100, i, True
        elif w_ in ("हज़ार", "हजार") and any_:
            cur = (cur or 1) * 1000
        else:
            if any_:
                out.append((cur, start))
            cur, any_ = 0, False
    return out


UNIT_RE = {"day": r"दिन", "week": r"हफ़?्ते|सप्ताह|हफ्ता", "month": r"महीने|महीना|माह|मास", "year": r"साल|वर्ष|बरस"}


def backstop_flags(text):
    """Cheap sure-fire detectors (no AI): question, year, 'N months later'."""
    fl = {}
    if "?" in text or "？" in text:
        fl["question"] = True
    nums = hi_numbers(text)
    NOT_YEAR = ("रुपये", "रुपए", "रुपया", "लोग", "लोगों", "किलो", "मीटर", "किलोमीटर", "डॉलर", "पाउंड", "फीट", "एकड़", "सैनिक", "लाख", "करोड़", "हज़ार")
    for v, wi in nums:
        if 1500 <= v <= 2100:
            nxt = re.findall(r"[\w\u0900-\u097F]+", text)
            after = nxt[wi + 1] if wi + 1 < len(nxt) else ""
            if after in NOT_YEAR:
                continue
            fl.setdefault("time", {"year": v, "w": wi})
    toks = re.findall(r"[\w\u0900-\u097F]+", text)
    for v, wi in nums:
        if 1 <= v <= 60 and wi + 1 < len(toks):
            for unit, rx in UNIT_RE.items():
                if re.fullmatch(rx, toks[wi + 1]) or (wi + 2 < len(toks) and v and re.fullmatch(rx, toks[wi + 1])):
                    nxt = " ".join(toks[wi + 2:wi + 5])
                    if re.search(r"बाद|पहले|पूर्व|उपरांत", nxt):
                        fl.setdefault("span", {"n": v, "unit": unit, "direction": "before" if re.search(r"पहले|पूर्व", nxt) else "after", "w": wi})
    return fl


def fx_rows(scenes):
    rows, T = [], 0.0
    for i, sc in enumerate(scenes):
        slots = _shot_slots(sc)
        sent = sc.get("sent") or []
        wds = sc["narration_hi"].split()
        wt = sc.get("wt")
        for k, (sh, s0, s1) in enumerate(slots):
            if k < len(sent) and len(sent) == len(slots):
                a, b = sent[k][0], sent[k][1]
            elif wt and len(wt) >= len(wds) and len(slots) > 1:     # several pictures per sentence: only the words spoken over THIS picture
                mine = [j for j in range(len(wds)) if s0 <= (wt[j][0] + wt[j][1]) / 2 < (s1 if k < len(slots) - 1 else 1e9)]
                a, b = (mine[0], mine[-1] + 1) if mine else (0, 0)
            else:
                a, b = 0, len(wds)
            words = []
            for j in range(a, min(b, len(wds))):
                ws, we = (wt[j] if wt and j < len(wt) else (s0 + (s1 - s0) * (j - a) / max(1, b - a), s0 + (s1 - s0) * (j - a + 1) / max(1, b - a)))
                words.append((wds[j], T + ws, T + we))
            rows.append({"id": f"S{i}.{k}", "i": i, "k": k, "text": " ".join(w_[0] for w_ in words) or sh.get("text_hi") or "", "t0": T + s0, "t1": T + s1,
                         "words": words, "img": sh.get("image"), "src": str(sc.get("src") or "").strip()})
        T += sc["dur"]
    return rows


FX_CATALOG = """SITUATIONS (fill a key ONLY if the sentence itself clearly contains that situation; otherwise leave it out / null. Never invent. English only in values, names in English letters):
- "intro_person": {"name": "..."}   a NAMED person of the story is mentioned for the FIRST time in the video (names already introduced are listed below: do not repeat them).
- "compare": {"items": [{"label": "short caption <=5 words", "prompt": "what the picture shows"}]}   2 or 3 things (institutions, people, places, groups, reports) are put side by side.
- "past": {"prompt": "the past moment as a picture"}   the sentence tells about the person's EARLIER life / childhood / an earlier moment (a flashback).
- "source": {"prompt": "one photo showing exactly what THIS sentence talks about", "src": "passage id", "quote": "words copied EXACTLY, letter for letter, from that passage"}   the sentence states a fact that is written in one of the REAL PASSAGES (use the id of that passage; quote at most 30 words, the part that says that fact).
- "travel": {"places": ["from", "to"], "kinds": ["village|city|district|state|country", ...], "km": null, "country": "India"}   ONLY when the sentence says a journey HAPPENS from one named place to a DIFFERENT named place (went, reached, was taken, came back), or a distance is told. NOT for someone getting ready, boarding or sitting in a bus / train, planning or wishing to go, living somewhere, or a place that is only named. Add "return": true when the same sentence also tells the coming back, or when this sentence IS the journey back.
- "relation": {"names": ["A", "B"]}   2 or more NAMED people and their relationship (husband, wife, mother, brother ...) is told. Order: as they would stand left to right.
- "time": {"year": 1984, "month": null, "day": null, "year2": null, "month2": null, "backward": false}   a year, month or date is spoken (the narration writes numbers in Hindi words). "backward": true when the sentence jumps back to an earlier time than the story had reached.
- "place": {"name": "Rampur", "admin": "UTTAR PRADESH"}   a country / state / district / city / village is NAMED as the place of the events (name in English letters, admin = the bigger areas).
- "report": {"title": "...", "author": "...", "name": "...", "portrait": "an elderly professor ... (no real person)"}   an expert / researcher / institution published, wrote or presented a report, paper, study or book about the subject.
- "dialogue": [{"who": "man|woman|boy|girl (gender of the SPEAKER)", "side": "left|center|right", "text": "what is said, English, max 9 words"}]   people speak to each other (direct speech, or told as a conversation).
- "before_after": {"prompt": "the 'now' picture"}   what was BEFORE is set against what is NOW, or a sudden change happens.
- "yes_no": {"items": [{"label": "...", "ok": false, "prompt": "picture of that thing"}]}   2 to 4 things are told as done / not done, allowed / not allowed, true / not true.
- "report_person": {"title": "...", "author": "...", "portrait": true}   a report / record / file describes a SPECIFIC person's condition or case.
- "new_old": {"label_new": "NEW STYLE", "label_old": "OLD STYLE", "prompt": "the old look / old habit as a picture"}   the new look / habit / behaviour of a person is set against the old one.
- "span": {"n": 3, "unit": "day|week|month|year", "direction": "after|before"}   "N days / weeks / months / years later / earlier".
- "question": true   the sentence asks a question or states a puzzle / doubt.
- "list": {"items": [{"label": "A yellow sari", "prompt": "picture"}]}   2 to 4 things are named / counted one after the other.
- "many": {"count": 8, "prompt": "picture of one of them"}   five or more photos / things / people are meant as a group.
- "media": {"outlet": "...", "headline": "...", "kind": "table"}   a newspaper / TV / magazine / news channel reported it ("kind": table or hands).
- "notable": {"name": "...", "title": "his role", "prompt": "portrait of ... (no real person)", "label": "website of the source if known"}   an important / famous person connected to the story (scientist, officer, author ...) is named; NOT the main characters of the story.
- "places3": {"places": ["A", "B", "C"], "kinds": ["district", ...], "country": "India"}   THREE or more places are listed / visited.
- "crowd": {"count": 53, "headline": "INTERVIEWED 53 PEOPLE"}   ten or more people (witnesses, villagers, informants) are counted or met.
- "family": {"people": [{"name": "...", "relation": "relation to the previous one", "prompt": "portrait"}]}   3 or more members of a family / group and how they are connected.
- "traits": {"items": [{"label": "MARRIED WOMAN", "sub": "", "ok": true}]}   2 to 5 characteristics of one person are listed.
- "research": {"caption": "ORIGINAL IMAGE OF NAME", "evidence": [{"label": "YELLOW SAREE", "prompt": "picture"}]}   an investigation / research / inquiry starts or goes on about a person.
- "right_wrong": {"left": {"label": "...", "ok": false, "prompt": "picture"}, "right": {"label": "...", "ok": true, "prompt": "picture"}}   one side is told as right / true / confirmed and the other as wrong / false / disproved.
- "gather": {"items": [{"label": "INTERVIEWS", "prompt": "picture"}], "final": "REPORT", "people_label": "RESEARCHER & SCIENTIST"}   different evidence / sources / people are brought together into ONE final record, file or report.
- "person_fact": {"src": "passage id", "quote": "exact words from the passage that state the fact", "circle": "the key words inside the quote (a number, a duration, an age, a condition) copied exactly"}   the sentence tells ONE precise fact about a specific person (how long it lasted, how old, what happened to the body, what condition) and it is written in a passage.
- "written": {"kind": "diary|book|letter|file", "title": "...", "author": "...", "page": null, "quote": "exact words if one of the passages has them"}   the words of a diary / book / letter / important file are quoted.
For every filled situation also give "w": the index (0-based, inside THIS sentence) of the word where the sentence starts to talk about it."""


def _fx_items(out):
    """The list of per-sentence dicts, whatever shape the model answered in ({"s": [...]}, another key, or a bare list)."""
    if isinstance(out, list):
        return [c for c in out if isinstance(c, dict)]
    if isinstance(out, dict):
        for k in ("s", "sentences", "items", "result", "results", "data"):
            if isinstance(out.get(k), list):
                return [c for c in out[k] if isinstance(c, dict)]
        for v in out.values():
            if isinstance(v, list) and v and isinstance(v[0], dict) and "id" in v[0]:
                return v
        if out.get("id"):
            return [out]
    return []


def fx_annotate(rows, seen_names, force=None, cover=False):
    """One Gemini pass over all sentences (8 at a time): the situations of the catalogue that are present."""
    ann = {}
    ok = True
    for a in range(0, len(rows), 8):
        part = rows[a:a + 8]
        ids = {r["src"] for r in part if r["src"] in SRC_PARAS}
        ptxt = "\n".join(f'[{i}] {trim_words(SRC_PARAS[i]["text"], 110)}' for i in sorted(ids))
        sents = "\n".join(f'{r["id"]} (passage {r["src"] or "none"}): {r["text"]}' + (f'   >>> A second editor found these situations here, so fill them: {", ".join(force[r["id"]])}' if force and r["id"] in force else "") for r in part)
        cover_note = ("COVERAGE MODE: none of the sentences below matched a situation yet. EVERY sentence must get at least one key of the catalogue above: pick the closest one that "
                      "is true to the sentence (source, question, past, before_after, time, place, list, traits, person_fact are often possible). Use ONLY the catalogue keys, never invent facts.\n") if cover else ""
        prompt = f"""You are the editor of a Hindi true-story documentary. For EACH sentence below decide which editing situations it contains.
Story characters: {', '.join(sorted(seen_names["known"])) or 'none'}. Already introduced in earlier sentences (never flag them again as intro_person): {', '.join(sorted(seen_names["intro"])) or 'none'}.
{FX_CATALOG}
{cover_note}REAL PASSAGES (for "source" and "written"):
{ptxt or '(none)'}
SENTENCES (Hindi):
{sents}
Return ONLY JSON: {{"s": [{{"id": "S0.1", "w": 0, "intro_person": null, ... only the keys that apply}}]}}  (give an entry for every sentence, an empty object when nothing applies)."""
        try:
            out = gemini_json(prompt, 0.1)
        except Exception as e:  # noqa
            log("fx annotate failed:", type(e).__name__, str(e)[:100])
            ok = False
            continue
        for c in _fx_items(out):
            if isinstance(c, dict) and c.get("id"):
                if str(c["id"]) in ann:
                    ann[str(c["id"])].update({k_: v_ for k_, v_ in c.items() if v_ not in (None, "", [], {}) and k_ != "id"})
                else:
                    ann[str(c["id"])] = c
                ip = c.get("intro_person")
                if isinstance(ip, dict) and ip.get("name"):
                    seen_names["intro"].add(str(ip["name"]).strip())
    return ann, ok


def _fnum(v, d=None):
    try:
        return float(v)
    except Exception:
        return d


def _lst(v):
    return v if isinstance(v, list) else ([] if v in (None, False, "") else [v])


FX_SPEC_BUILDERS = {}   # key -> fn(row, a, w0) -> [(kind, params, assets_requests, anchor word)]


def fx_specs(row, a, last):
    """The overlays this sentence needs: [(kind, params, assets_requests{name: prompt}, anchor word)]. a = annotation dict (+ backstops)."""
    out = []
    w0 = int(_fnum(a.get("w"), 0) or 0)

    def aw(d):
        try:
            return int(d.get("w", w0)) if isinstance(d, dict) else w0
        except Exception:
            return w0
    if a.get("intro_person"):
        d = a["intro_person"] if isinstance(a["intro_person"], dict) else {"name": str(a["intro_person"])}
        nm = str(d.get("name") or "").strip()
        if nm:
            out.append(("name_patti", {"name": nm}, {}, aw(a)))
    if a.get("compare"):
        its = [x for x in _lst((a["compare"] or {}).get("items")) if isinstance(x, dict)][:3]
        if len(its) >= 2:
            out.append(("split_compare", {"items": [{"label": str(x.get("label") or "")} for x in its]}, {f"i{j}": x.get("prompt") or x.get("label") for j, x in enumerate(its)}, aw(a["compare"])))
    if a.get("past"):
        out.append(("past_green", {}, {"past": (a["past"] or {}).get("prompt") or "the same person earlier in life, in the same village"}, aw(a["past"])))
    if a.get("travel"):
        d = a["travel"]
        pl = [str(x) for x in _lst(d.get("places")) if str(x).strip()][:4]
        if len(pl) >= 2:
            out.append(("map_travel", {"places": pl[:2], "kinds": [str(x) for x in _lst(d.get("kinds"))][:2] + [""] * 2, "km": _fnum(d.get("km")), "country": d.get("country") or "", "return": bool(d.get("return"))}, {}, aw(d)))
    if a.get("relation"):
        nm = [str(x) for x in _lst((a["relation"] or {}).get("names")) if str(x).strip()][:3]
        if len(nm) >= 2:
            out.append(("relation_names", {"names": nm}, {}, aw(a["relation"])))
    if a.get("time"):
        d = a["time"]
        y = int(_fnum(d.get("year"), 0) or 0)
        if 1000 <= y <= 2100:
            back = bool(d.get("backward"))
            if last.get("year") is not None:
                back = y < last["year"]
            last["year"] = y
            out.append(("year_slider", {"year": y, "month": d.get("month"), "day": d.get("day"), "year2": d.get("year2"), "month2": d.get("month2"), "backward": back}, {}, aw(d)))
    if a.get("place"):
        d = a["place"]
        if str(d.get("name") or "").strip():
            out.append(("place_corner", {"name": str(d["name"]), "admin": str(d.get("admin") or "")}, {}, aw(d)))
    if a.get("report"):
        d = a["report"]
        out.append(("table_reports", {"title": str(d.get("title") or ""), "author": str(d.get("author") or ""), "name": str(d.get("name") or d.get("author") or "")},
                    {"portrait": d.get("portrait") or "portrait of an elderly professor with glasses, grey hair, tweed jacket, plain background"}, aw(d)))
    if a.get("dialogue"):
        ls = [{"who": str(x.get("who") or ""), "side": str(x.get("side") or "center"), "text": str(x.get("text") or "")} for x in _lst(a["dialogue"]) if isinstance(x, dict) and str(x.get("text") or "").strip()][:4]
        if ls:
            out.append(("talk_bubbles", {"lines": ls}, {}, w0))
    if a.get("before_after"):
        out.append(("split_ba", {}, {"other": (a["before_after"] or {}).get("prompt") or "the same place now, later in time"}, aw(a["before_after"])))
    if a.get("yes_no"):
        its = [x for x in _lst((a["yes_no"] or {}).get("items")) if isinstance(x, dict)][:4]
        if len(its) >= 2:
            out.append(("tick_cross", {"items": [{"label": str(x.get("label") or ""), "ok": bool(x.get("ok"))} for x in its]}, {f"i{j}": x.get("prompt") or x.get("label") for j, x in enumerate(its)}, aw(a["yes_no"])))
    if a.get("report_person"):
        d = a["report_person"] if isinstance(a["report_person"], dict) else {}
        out.append(("char_reports", {"report_title": str(d.get("title") or ""), "author": str(d.get("author") or "")}, {}, aw(d)))
    if a.get("new_old"):
        d = a["new_old"]
        out.append(("new_old", {"label_new": d.get("label_new") or "NEW STYLE", "label_old": d.get("label_old") or "OLD STYLE"}, {"old": d.get("prompt") or "the same person in the old way"}, aw(d)))
    if a.get("span"):
        d = a["span"]
        n = int(_fnum(d.get("n"), 0) or 0)
        if n >= 1:
            out.append(("month_slider", {"n": n, "unit": str(d.get("unit") or "month"), "direction": str(d.get("direction") or "after")}, {}, aw(d)))
    if a.get("question") and "?" in str(row.get("text") or ""):
        out.append(("question", {}, {}, w0))
    if a.get("list"):
        its = [x for x in _lst((a["list"] or {}).get("items")) if isinstance(x, dict)][:4]
        if len(its) >= 2:
            out.append(("enumerate", {"items": [{"label": str(x.get("label") or "")} for x in its]}, {f"i{j}": x.get("prompt") or x.get("label") for j, x in enumerate(its)}, aw(a["list"])))
    if a.get("many"):
        d = a["many"]
        out.append(("many_images", {"count": int(_fnum(d.get("count"), 8) or 8)}, {f"i{j}": d.get("prompt") or "a portrait photo of an ordinary person" for j in range(5)}, aw(d)))
    if a.get("media"):
        d = a["media"]
        out.append(("media_report", {"headline": str(d.get("headline") or ""), "label": str(d.get("outlet") or ""), "variant": "hands" if str(d.get("kind")) == "hands" else "table"}, {}, aw(d)))
    if a.get("notable"):
        d = a["notable"]
        if str(d.get("name") or "").strip():
            out.append(("famous_person", {"name": str(d["name"]), "title": str(d.get("title") or d["name"]), "label": str(d.get("label") or "")}, {"portrait": d.get("prompt") or "portrait of a serious middle-aged professional, plain background"}, aw(d)))
    if a.get("places3"):
        d = a["places3"]
        pl = [str(x) for x in _lst(d.get("places")) if str(x).strip()][:6]
        if len(pl) >= 3:
            out.append(("multi_map", {"places": pl, "kinds": [str(x) for x in _lst(d.get("kinds"))] + [""] * 6, "country": d.get("country") or ""}, {}, aw(d)))
    if a.get("crowd"):
        d = a["crowd"]
        out.append(("crowd_images", {"count": int(_fnum(d.get("count"), 0) or 0) or None, "headline": str(d.get("headline") or "")}, {"i0": "portrait photo of an ordinary villager being interviewed with a microphone", "i1": "portrait photo of a young man talking to the camera, village background", "i2": "portrait photo of an elderly woman, village"}, aw(d)))
    if a.get("family"):
        ppl = [x for x in _lst((a["family"] or {}).get("people")) if isinstance(x, dict)][:4]
        if len(ppl) >= 3:
            out.append(("connection", {"people": [{"name": str(x.get("name") or ""), "relation": str(x.get("relation") or "")} for x in ppl]}, {f"i{j}": x.get("prompt") or "portrait photo of an ordinary Indian family member" for j, x in enumerate(ppl)}, aw(a["family"])))
    if a.get("traits"):
        its = [x for x in _lst((a["traits"] or {}).get("items")) if isinstance(x, dict)][:5]
        if len(its) >= 2:
            out.append(("attributes", {"items": [{"label": str(x.get("label") or ""), "sub": str(x.get("sub") or ""), "ok": x.get("ok", True) is not False} for x in its]}, {}, aw(a["traits"])))
    if a.get("research"):
        d = a["research"]
        ev = [x for x in _lst(d.get("evidence")) if isinstance(x, dict)][:3]
        out.append(("research_center", {"caption": str(d.get("caption") or ""), "evidence": [{"label": str(x.get("label") or "")} for x in ev]}, {f"e{j}": x.get("prompt") or x.get("label") for j, x in enumerate(ev)}, aw(d)))
    if a.get("right_wrong"):
        d = a["right_wrong"]
        L, R = d.get("left") or {}, d.get("right") or {}
        out.append(("right_wrong", {"left": {"label": str(L.get("label") or ""), "ok": bool(L.get("ok"))}, "right": {"label": str(R.get("label") or ""), "ok": bool(R.get("ok"))}},
                    {"i0": L.get("prompt") or L.get("label") or "picture", "i1": R.get("prompt") or R.get("label") or "picture"}, aw(d)))
    if a.get("gather"):
        d = a["gather"]
        its = [x for x in _lst(d.get("items")) if isinstance(x, dict)][:3]
        if len(its) >= 2:
            out.append(("gather", {"items": [{"label": str(x.get("label") or "")} for x in its], "final": str(d.get("final") or "REPORT"), "people_label": str(d.get("people_label") or "")}, {f"i{j}": x.get("prompt") or x.get("label") for j, x in enumerate(its)}, aw(d)))
    for key_, builder_ in FX_SPEC_BUILDERS.items():      # techniques added later with register_fx()
        if a.get(key_):
            try:
                out.extend(builder_(row, a, w0) or [])
            except Exception as e:  # noqa
                log(f"edit fx: builder of '{key_}' failed:", type(e).__name__, str(e)[:100])
    if a.get("written"):
        d = a["written"]
        out.append(("diary_book", {"title": str(d.get("title") or ""), "author": str(d.get("author") or ""), "page": d.get("page"), "quote": str(d.get("quote") or ""), "kind": d.get("kind")}, {}, aw(d)))
    return out


def fx_person_fact_spec(row, a):
    d = a.get("person_fact")
    if not isinstance(d, dict):
        return None
    sid = str(d.get("src") or row["src"] or "").strip()
    if sid not in SRC_PARAS:
        sid = row["src"] if row["src"] in SRC_PARAS else ""
    if not sid:
        return None
    p = src_params(SRC_PARAS[sid], str(d.get("quote") or ""))
    p["circle"] = str(d.get("circle") or "")
    p["filler"] = SRC_PARAS[sid]["text"]
    return ("person_fact", p, {}, int(_fnum(d.get("w"), 0) or 0))


def fx_source_spec(row, a, style_hist, taken_zones, rng):
    """The text source card of a sentence (words copied from the real passage)."""
    d = a.get("source")
    if not isinstance(d, dict):
        return None
    sid = str(d.get("src") or row["src"] or "").strip()
    if sid not in SRC_PARAS:
        sid = row["src"] if row["src"] in SRC_PARAS else ""
    if not sid:
        return None
    src = SRC_PARAS[sid]
    q = str(d.get("quote") or "")
    p = src_params(src, q)
    # the quote must really be in the passage (never invent a source text)
    if " ".join(q.split()).lower() not in " ".join(src["text"].split()).lower():
        words = src["text"].split()
        p["quote"] = " ".join(words[:min(len(words), 24)])
        p["body"] = " ".join(words[:42])
    long_ok = (row["t1"] - row["t0"]) >= 3.6
    cands = [s for s in SRC_STYLES + ["card_tr"] if not (SRC_ZONES.get(s, {"tr"}) & taken_zones) and not ("full" in SRC_ZONES.get(s, set()) and taken_zones)]
    if not long_ok:
        cands = [s for s in cands if s not in ("paper_full", "page_flip", "s18", "s19")]
    cands = [s for s in cands if s not in style_hist[-2:]] or cands
    if not cands:
        return None
    wts = [0.5 if s in ("paper_full", "page_flip", "card_tr") else 1.0 for s in cands]
    st = rng.choices(cands, weights=wts)[0]
    style_hist.append(st)
    p["style"] = st
    return ("source", p, {"pic": str(d.get("prompt") or "")}, int(_fnum(d.get("w"), 0) or 0))


# what shape every situation of the catalogue must have: key -> field that holds the value when the model answers with a bare list / text / number
FX_FIELD = {"intro_person": "name", "compare": "items", "past": "prompt", "source": "prompt", "travel": "places", "relation": "names", "time": "year", "place": "name",
            "report": "title", "before_after": "prompt", "yes_no": "items", "report_person": "title", "new_old": "prompt", "span": "n", "list": "items",
            "many": "prompt", "media": "headline", "notable": "name", "places3": "places", "crowd": "headline", "family": "people", "traits": "items",
            "research": "evidence", "right_wrong": None, "gather": "items", "person_fact": "quote", "written": "quote"}
FX_LIST_FIELDS = ("items", "places", "names", "people", "evidence")


def fx_clean(a):
    """One sentence's tags from Gemini in the shape the builders expect. Gemini often answers with a list where one object is wanted (or the other way round)."""
    if not isinstance(a, dict):
        return {}
    out = dict(a)
    for key, field in FX_FIELD.items():
        v = out.get(key)
        if v in (None, False, "", [], {}):
            out.pop(key, None)
            continue
        if isinstance(v, list):
            if field in FX_LIST_FIELDS and not (isinstance(v[0], dict) and field in v[0]):
                v = {field: v}
            else:
                v = next((x for x in v if isinstance(x, dict)), None)
        elif not isinstance(v, dict):
            v = {field: v} if field and field not in FX_LIST_FIELDS and v is not True else ({} if v is True and key == "report_person" else None)
        if v is None or (key == "right_wrong" and not (isinstance(v.get("left"), dict) and isinstance(v.get("right"), dict))):
            out.pop(key, None)
        else:
            out[key] = v
    d = out.get("dialogue")
    if d is not None:
        d = d.get("lines", [d]) if isinstance(d, dict) else d
        out["dialogue"] = d if isinstance(d, list) else []
    return out


def fx_plan(rows, ann, seed=0):
    """Overlay list. Anchor = the spoken word; window = until the end of the sentence; conflicts are shared out in time (never dropped silently)."""
    rng = random.Random(seed)
    plan, style_hist, last, audit = [], [], {"year": None}, []
    for rid in list(ann):     # cleaned in place: the later steps read the same tags
        ann[rid] = fx_clean(ann[rid])
    known = set()
    for c in ann.values():
        for key, field in (("intro_person", "name"), ("relation", "names")):
            v = c.get(key) if isinstance(c, dict) else None
            if isinstance(v, dict):
                known.update(str(x).split()[0] for x in _lst(v.get(field)) if str(x).strip())
    for row in rows:
        a = dict(ann.get(row["id"]) or {})
        for kf, v in backstop_flags(row["text"]).items():   # sure-fire detectors fill what the AI missed
            if not a.get(kf):
                a[kf] = v
        a = fx_clean(a)
        try:
            specs = fx_specs(row, a, last)
        except Exception as e:  # noqa
            log(f"edit fx: tags of sentence {row['id']} unusable: {type(e).__name__}: {str(e)[:100]}")
            specs = []
        kinds = {x[0] for x in specs}
        if "famous_person" in kinds:                       # that card writes the name itself
            specs = [x for x in specs if x[0] not in ("name_patti", "relation_names")]
        elif {"name_patti", "relation_names"} <= kinds:    # one name overlay per sentence; the picture decides its style later
            specs = [x for x in specs if x[0] != "name_patti"]
        taken = set()
        # big pictures first (they decide which zones are taken), then the small ones
        specs.sort(key=lambda s: FX_PRIO.index(s[0]) if s[0] in FX_PRIO else 99)
        for s in specs:
            taken |= FX_ZONES.get(s[0], {"full"})
        pf = fx_person_fact_spec(row, a)
        if pf:   # its own card carries the source text, so the plain source card is not added again
            specs.append(pf)
            taken |= {"full"}
        src = None if pf else fx_source_spec(row, a, style_hist, taken, rng)
        if src:
            specs.append(src)
        if not specs:
            continue
        items = []
        for kind, p, assets, w in specs:
            w = max(0, min(len(row["words"]) - 1, int(w))) if row["words"] else 0
            t0 = row["words"][w][1] if row["words"] else row["t0"]
            zones = SRC_ZONES.get(p.get("style"), {"tr"}) if kind == "source" else FX_ZONES.get(kind, {"full"})
            if kind == "source" and p.get("style") == "card_tr":
                zones = {"tr"}
            t_start = max(row["t0"], t0)
            t_end = row["t1"]   # fx_setup stops every overlay (exit finished) exactly 1 s before its picture starts to glide
            items.append({"kind": kind, "p": p, "assets_req": assets, "t0": t_start, "t1": t_end, "rt0": row["t0"], "rt1": row["t1"], "zones": zones, "row": row["id"], "w": w})
        # share the time of the sentence between overlays that need the same place
        items.sort(key=lambda o: (o["t0"], FX_PRIO.index(o["kind"]) if o["kind"] in FX_PRIO else 99))
        placed = []
        for o in items:
            clash = [q for q in placed if (("full" in q["zones"] or "full" in o["zones"] or (q["zones"] & o["zones"])) and q["t1"] > o["t0"] + 0.05)]
            if clash:
                q = clash[-1]
                mid = max(o["t0"], q["t0"] + 3.5)
                if o["t1"] - mid >= 3.5:
                    q["t1"] = min(q["t1"], mid)
                    o["t0"], o["split"] = mid, True
                else:
                    audit.append(f'{row["id"]}: {o["kind"]} has no room next to {q["kind"]}')
                    o["dropped"] = True
            if not o.get("dropped"):
                placed.append(o)
        for o in placed:   # a year slider at the bottom: the bottom texts of the same moment stand a little higher
            if "slider" in o["zones"]:
                for q in placed:
                    if q is not o and (q["zones"] & {"bottom", "bl", "br"}) and q["t0"] < o["t1"] and o["t0"] < q["t1"]:
                        q["p"]["lift"] = 132      # nothing below the year slider: everything at the bottom stands above its date box
        for o in placed:   # the name tag keeps to the right while a text / place name stands in the lower left
            if o["kind"] == "name_patti":
                for q in placed:
                    if q is not o and ("bl" in q["zones"]) and q["t0"] < o["t1"] and o["t0"] < q["t1"]:
                        o["p"]["avoid_left"] = True
        for o in placed:   # source card never on top of a place name / name tag: the card moves up
            if o["kind"] == "source" and any(q["kind"] in ("place_corner", "name_patti", "relation_names", "year_slider") or (q is not o and q["zones"] & {"bl", "bottom"}) for q in placed if q is not o):
                o["p"]["top"] = True
                o["p"].pop("lift", None)
        plan.extend(placed)
    return plan, audit


def fx_review(rows, ann, seen):
    """Second opinion: an independent look at every sentence (only the names of the situations). Whatever the first pass missed is filled in again."""
    keys = list(FX_KEY_KIND.keys())
    miss = {}
    for a in range(0, len(rows), 14):
        part = rows[a:a + 14]
        sents = "\n".join(f'{r["id"]}: {r["text"]}' for r in part)
        prompt = f"""{FX_CATALOG}
Look at each Hindi sentence below. Reply ONLY with the keys (from this list: {', '.join(keys)}) whose situation is CLEARLY in that sentence (be strict, never guess).
{sents}
Return ONLY JSON: {{"s": [{{"id": "S0.1", "keys": ["time", "place"]}}]}}"""
        try:
            out = gemini_json(prompt, 0.0)
        except Exception as e:  # noqa
            log("fx review failed:", type(e).__name__, str(e)[:100])
            return ann
        for c in _fx_items(out):
            rid = str((c or {}).get("id") or "")
            ks = [k for k in _lst((c or {}).get("keys")) if isinstance(k, str) and k in FX_KEY_KIND and not (ann.get(rid) or {}).get(k)]
            if rid and ks:
                miss[rid] = ks
    if miss:
        log(f"edit fx review: {sum(len(v) for v in miss.values())} situations the first pass missed in {len(miss)} sentences")
        sub = [r for r in rows if r["id"] in miss]
        ann2, _ok = fx_annotate(sub, seen, force=miss)
        for rid, a in ann2.items():
            if rid in ann:
                ann[rid].update({k_: v_ for k_, v_ in a.items() if v_ not in (None, "", [], {}) and k_ != "id"})
            else:
                ann[rid] = a
    return ann


def fx_passage_sentences(sid):
    txt_ = " ".join(str((SRC_PARAS.get(sid) or {}).get("text") or "").split())
    return [s_.strip() for s_ in re.split(r"(?<=[.!?])\s+", txt_) if len(s_.split()) >= 5]




# =====================================================================================================================
# EXTRA PICTURES, PREPARATION AND THE RENDER ENGINE
# =====================================================================================================================
FX_STATE = {"plan": []}
FX_KEY_KIND = {"intro_person": {"name_patti"}, "compare": {"split_compare"}, "past": {"past_green"}, "source": {"source", "person_fact"}, "person_fact": {"person_fact"}, "travel": {"map_travel"},
               "relation": {"relation_names"}, "time": {"year_slider"}, "place": {"place_corner"}, "report": {"table_reports"}, "dialogue": {"talk_bubbles"},
               "before_after": {"split_ba"}, "yes_no": {"tick_cross"}, "report_person": {"char_reports"}, "new_old": {"new_old"}, "span": {"month_slider"},
               "question": {"question"}, "list": {"enumerate"}, "many": {"many_images"}, "media": {"media_report"}, "notable": {"famous_person"},
               "places3": {"multi_map"}, "crowd": {"crowd_images"}, "family": {"connection"}, "traits": {"attributes"}, "research": {"research_center"},
               "right_wrong": {"right_wrong"}, "gather": {"gather"}, "written": {"diary_book"}}


def fx_gen(prompt, out):
    """One extra picture (AI only, never a stock photo of a stranger)."""
    pr = clean_short(str(prompt), 420)
    if not pr:
        return False
    try:
        if CAST.get("on"):
            return gen_image_cast(pr + ", " + CAST.get("style", ""), out)
        return bool(gen_image(pr + ", no text, no letters", out, "photo", ai_only=True))
    except Exception as e:  # noqa
        log("fx picture failed:", type(e).__name__, str(e)[:90])
        return False


PEOPLE_RE = re.compile(r"\b(person|people|portrait|man|men|woman|women|girl|boy|child|children|family|villagers?|witness\w*|professor|doctor|officer|police|accused|victim|couple|mother|father|wife|husband)\b", re.I)


def photo_queries(prompts):
    """Picture descriptions -> short search words for a real photo (one Gemini call)."""
    prompts = list(dict.fromkeys(str(p) for p in prompts))
    try:
        out = gemini_json("For each description: if its main subject is a SPECIFIC NAMED place, monument, institution or object, give that full proper name (in English) to search its photo; otherwise give \"\". Return ONLY JSON {\"q\": [...]} in the same order.\n"
                          + json.dumps(prompts, ensure_ascii=False), 0.1)
        return {p: clean_short(q, 50) for p, q in zip(prompts, out["q"])}
    except Exception as e:  # noqa
        log("photo search words failed:", str(e)[:90])
        return {}


def fx_make_assets(plan, imgdir):
    from concurrent.futures import ThreadPoolExecutor
    jobs = []
    for idx, o in enumerate(plan):
        o["assets"] = {}
        for name, prompt in (o.get("assets_req") or {}).items():
            if prompt:
                jobs.append((o, name, prompt, imgdir / f"fx_{idx}_{name}.png"))
    jobs = jobs[:FX_IMG_MAX]
    if not jobs:
        return 0

    jobs.sort(key=lambda j: j[1] not in ("pic", "past"))
    queries = photo_queries([j[2] for j in jobs])

    def one(j):
        o, name, prompt, out = j
        who = str(o["p"].get("name") or "") if name == "portrait" else ""
        if len(who.split()) >= 2:
            found = free_photo(who, out, person=True)
            if not found and o["kind"] == "famous_person":
                return 0      # an invented face must not stand for a real person
        elif name == "portrait" or PEOPLE_RE.search(str(prompt)):
            found = ""   # a stranger's photo must not stand for a person of the story
        else:
            named = queries.get(str(prompt))
            found = free_photo(named, out) if named else ""
        if (found or fx_gen(prompt, out)) and out.exists():
            o["assets"][name] = str(out)
            return 1
        return 0
    with ThreadPoolExecutor(max_workers=3) as ex:
        n = sum(ex.map(one, jobs))
    log(f"edit fx: {n}/{len(jobs)} extra pictures made")
    return n


FX_COVER = os.environ.get("FX_COVER", "1") != "0"   # 1 = every sentence gets an overlay (the closest technique), 0 = only where a situation matches
FX_NOTE = [""]   # a short warning that goes to Telegram when the editing overlays could not be made / drawn


def fx_fill_bare(rows, plan):
    """Last guarantee: a sentence that still has no overlay gets one from the library (a question mark for a question, otherwise a source card
    with the passage of this sentence or of the nearest sentence that has one)."""
    have = {o["row"] for o in plan}
    with_src = [i for i, r in enumerate(rows) if r["src"] in SRC_PARAS]
    hist, added, rng = [], 0, random.Random(len(rows))
    for i, row in enumerate(rows):
        if row["id"] in have:
            continue
        if row["text"].strip().endswith("?"):
            spec = ("question", {}, {}, 0)
        elif with_src or SRC_PARAS:
            sid = rows[min(with_src, key=lambda j: abs(j - i))]["src"] if with_src else next(iter(SRC_PARAS))
            quote = " ".join(SRC_PARAS[sid]["text"].split()[:22])
            spec = fx_source_spec(row, {"source": {"src": sid, "quote": quote}}, hist, set(), rng)
        else:
            spec = None
        if not spec:
            continue
        kind, p, assets, _w = spec
        zones = SRC_ZONES.get(p.get("style"), {"tr"}) if kind == "source" else FX_ZONES.get(kind, {"full"})
        plan.append({"kind": kind, "p": p, "assets_req": assets, "t0": row["t0"], "t1": row["t1"], "rt0": row["t0"], "rt1": row["t1"], "zones": zones, "row": row["id"], "w": 0})
        added += 1
    plan.sort(key=lambda o: o["t0"])
    return added


def fx_prepare(scenes, topic, imgdir):
    """Plans (and prepares the pictures of) every editing technique of the video. Returns the overlay list for build_video.
    Every stage can fail on its own: what fails is logged loudly and the stages that still work are used (never a silent plain video)."""
    FX_NOTE[0] = ""
    if not FX_ON:
        log("edit fx: EDIT_FX=0, the overlays are switched off")
        return []
    MULTI_PEOPLE.clear()
    for sc in scenes:
        for sh in sc.get("shots") or []:
            pr = str(sh.get("prompt_en") or "")
            if sh.get("image") and (len(sh.get("cast_ids") or []) > 1 or "loose group" in pr or re.search(
                    r"\b(group|two|three|four|five|six|people|villagers|family|crowd|men|women|children|couple|witnesses)\b", pr.split(".")[0], re.I)):
                MULTI_PEOPLE.add(str(sh["image"]))
    rows = fx_rows(scenes)
    seen = {"known": set(), "intro": set()}
    try:
        seen["known"] = {str(c.get("name", "")) for c in (CAST.get("chars") or {}).values() if isinstance(c, dict)}
    except Exception:  # noqa
        pass
    ann, ok = ({}, False)
    if GEMINI_KEY:
        try:
            ann, ok = fx_annotate(rows, seen)
            if ok and os.environ.get("FX_REVIEW", "1") != "0":
                ann = fx_review(rows, ann, seen)
        except Exception as e:  # noqa
            log("edit fx: Gemini tagging failed:", type(e).__name__, str(e)[:140])
            traceback.print_exc()
    else:
        log("edit fx: no Gemini key, only the sure-fire detectors are used")
    log(f"edit fx: Gemini tagged {len(ann)}/{len(rows)} sentences (ok={ok})")
    plan, audit = fx_plan(rows, ann, seed=sum(ord(c) for c in str(topic)) % 9973)
    if FX_COVER:   # EVERY sentence gets an overlay: the ones that matched no situation get the closest technique of the library
        bare = [r for r in rows if r["id"] not in {o["row"] for o in plan}]
        if bare and GEMINI_KEY:
            try:
                a2, _ok2 = fx_annotate(bare, seen, cover=True)
                for rid, a_ in a2.items():
                    if rid in ann:
                        ann[rid].update({k_: v_ for k_, v_ in a_.items() if v_ not in (None, "", [], {}) and k_ != "id"})
                    else:
                        ann[rid] = a_
                plan, audit = fx_plan(rows, ann, seed=sum(ord(c) for c in str(topic)) % 9973)
            except Exception as e:  # noqa
                log("edit fx: coverage pass failed:", type(e).__name__, str(e)[:120])
        n_fb = fx_fill_bare(rows, plan)
        left = len(rows) - len({o["row"] for o in plan})
        log(f"edit fx coverage: {len(rows) - left}/{len(rows)} sentences have an overlay ({n_fb} by the passage fallback, {left} without)")
    prompts = {str(sh.get("image")): str(sh.get("prompt_en") or "") for sc in scenes for sh in sc.get("shots") or []}
    for step, args in ((check_journeys, (rows, plan)), (place_questions, (rows, plan, ann)), (add_spotlights, (plan, rows, prompts)), (anchor_words, (rows, plan)),
                       (match_sources, (rows, plan)), (fill_diaries, (rows, plan)), (join_repeats, (plan,)), (card_pictures, (rows, plan))):
        try:
            step(*args)
        except Exception as e:  # noqa
            log(f"edit fx: step {step.__name__} failed: {type(e).__name__}: {str(e)[:120]}")
            traceback.print_exc()
    pics = {r["id"]: r["img"] for r in rows}
    for o in [x for x in plan if x["kind"] in ("name_patti", "relation_names")]:
        nm = [str(o["p"].get("name") or "")] if o["kind"] == "name_patti" else [str(x) for x in o["p"].get("names") or []][:3]
        nm = [x for x in nm if x.strip()]
        img = pics.get(o["row"])
        seen_at = [(n, p) for n, p in zip(nm, locate_names(img, nm)) if p]
        if not seen_at:            # the person is not in this picture: better no name than a name on somebody else
            plan.remove(o)
            continue
        said = dict(named_in(next((r["text"] for r in rows if r["id"] == o["row"]), "")))
        if len(seen_at) == 1 and PEOPLE_COUNT.get(str(img)) == 1:
            o["kind"], o["p"] = "name_patti", {"name": seen_at[0][0], "pos": [seen_at[0][1]]}
        else:
            o["kind"], o["p"] = "relation_names", {"names": [n for n, _ in seen_at], "pos": [p for _, p in seen_at]}
            o["p"]["at"] = [next((v for k, v in said.items() if k.split()[:1] == n.split()[:1]), None) for n, _ in seen_at]
        if any(q["kind"] in ("year_slider", "month_slider") and q["row"] == o["row"] for q in plan):
            o["p"]["ymax"] = 0.6
    for o in [x for x in plan if x["kind"] == "talk_bubbles"]:
        for line in o["p"]["lines"]:
            line["pos"] = locate_speaker(pics.get(o["row"]), line.get("who", "")) if pics.get(o["row"]) else None
        if not any(line["pos"] for line in o["p"]["lines"]):
            plan.remove(o)
    placed = {}
    for o in plan:
        placed.setdefault(o["row"], set()).add(o["kind"])
    for rid, a in ann.items():
        for key, kinds in FX_KEY_KIND.items():
            if a.get(key) and not (placed.get(rid, set()) & kinds):
                audit.append(f"{rid}: situation '{key}' found but no technique placed")
    try:
        fx_make_assets(plan, imgdir)
    except Exception as e:  # noqa
        log("edit fx: extra pictures failed:", type(e).__name__, str(e)[:140])
    cnt = {}
    for o in plan:
        cnt[o["kind"]] = cnt.get(o["kind"], 0) + 1
    log(f"edit fx: {len(plan)} overlays in {len(rows)} sentences {cnt}")
    for line in audit[:40]:
        log("edit fx AUDIT:", line)
    try:
        save_json(WORK / "fx_plan.json", {"overlays": [{k: v for k, v in o.items() if k in ("kind", "t0", "t1", "row")} for o in plan], "audit": audit, "annotated": ok})
    except Exception:  # noqa
        pass
    if not plan:
        FX_NOTE[0] = "⚠️ Edit overlays: is video ke liye koi overlay plan nahi bana (Gemini tagging khali / fail). Log mein 'edit fx' lines dekho.\n"
    return plan


def fx_report(fxs):
    """After the render: how many overlays were really drawn. A plan that draws nothing is reported (log + Telegram note)."""
    if not fxs:
        return
    drawn = sum(1 for o in fxs if o.get("drawn", 0) > 0)
    dead = [o for o in fxs if o.get("dead") and not o.get("skipped")]
    skipped = [o for o in fxs if o.get("skipped")]
    log(f"edit fx: {drawn}/{len(fxs)} overlays were drawn in the video, {len(dead)} failed ({', '.join(sorted({o['kind'] for o in dead})) or 'none'}), {len(skipped)} had no time")
    if drawn == 0:
        FX_NOTE[0] = "⚠️ Edit overlays: plan bana lekin video mein ek bhi overlay draw nahi hua. Log mein 'edit fx' errors dekho.\n"
    elif dead:
        FX_NOTE[0] = f"⚠️ Edit overlays: {len(dead)}/{len(fxs)} overlay fail hue ({', '.join(sorted({o['kind'] for o in dead}))}).\n"


# ---- how every overlay goes out BEFORE its picture starts to glide.
# From the reference video: the text cards slide out to the left with motion blur, full pages curl away, maps break into glitch slices, speech bubbles
# shrink. Everything else has no separate exit in the reference (it stays until the cut), so it goes out the way it came in: its own in-animation played backwards.
FX_OUT = {   # kind: (style, length of the in-animation that is played backwards, seconds of the exit)
    "name_patti": ("rev", 0.95, 0.40), "relation_names": ("rev", 1.2, 0.40), "year_slider": ("slide_down", 0, 0.40), "place_corner": ("rev", 1.0, 0.40),
    "talk_bubbles": ("shrink", 0, 0.30), "question": ("shrink", 0, 0.30), "red_cross": ("shrink", 0, 0.30), "insert": ("shrink", 0, 0.30), "tick_cross": ("shrink", 0, 0.35), "month_slider": ("fade_up", 0, 0.35),
    "split_compare": ("rev", 1.4, 0.50), "split_ba": ("rev", 0.7, 0.45), "new_old": ("rev", 1.1, 0.45), "past_green": ("rev", 1.2, 0.50),
    "map_travel": ("glitch", 0, 0.35), "multi_map": ("glitch", 0, 0.35), "famous_person": ("rev", 0.6, 0.40),
    "char_reports": ("slide_page", 0, 0.45), "person_fact": ("slide_page", 0, 0.45),
}
FX_GONE_BEFORE = 1.0   # seconds: an overlay has completely gone this long before its picture starts to glide
FX_SRC_OUT = {"s10": "fly_out", "s16": "fly_out", "s21": "fly_out", "card_tr": "fly_out", "s18": "fade", "s19": "fade", "paper_full": "curl", "page_flip": "curl"}
# every other source card (s04 s05 s06 s07 s08 s09 s11 s12 s13 s14 s15 s17 s20 s22 s23) goes out sliding to the left with motion blur


def fx_out_for(ov):
    if ov["kind"] == "source":
        return FX_SRC_OUT.get(ov["p"].get("style"), "slide_blur"), 0, 0.40
    return FX_OUT.get(ov["kind"], ("fade", 0, 0.40))


def _bg_item(it):
    return it.s.width >= OW * 0.9


def fx_exit_items(items, style, xo, seed):
    """The items of an overlay at exit progress xo (0..1), for the styles that are made from the finished picture of the overlay."""
    e = ease_io(xo)
    out = []
    for it in items:
        s, x, y, a = it.s, it.x, it.y, it.a
        if style == "fade":
            out.append(It(s, x, y, a * (1 - e)))
        elif style == "slide_down":
            out.append(It(s, x, y + e * 0.22 * H, a * (1 - e)))
        elif style == "fade_up":
            out.append(It(s, x, y - e * 40, a * (1 - e)))
        elif style == "slide_blur":      # the card flies to the left with motion blur (reference 9:03)
            if _bg_item(it):
                out.append(It(s, x, y, a * (1 - e)))
            else:
                bs = s.filter(ImageFilter.GaussianBlur(1 + 9 * e)) if e > 0.04 else s
                out.append(It(bs, x - (xo ** 2.0) * 0.62 * W, y, a * (1 - 0.5 * e)))
        elif style == "fly_out":         # the torn card flies back out the way it came in
            if _bg_item(it):
                out.append(It(s, x, y, a * (1 - e)))
            else:
                r = rot_spr(s, -12 * e) if e > 0.03 else s
                out.append(It(r, x - 0.16 * W * e - (r.width - s.width) / 2, y - 0.05 * H * e - (r.height - s.height) / 2, a * (1 - e)))
        elif style == "slide_page":      # a whole page / document slides away to the left, blurred (reference 11:22)
            bs = s.filter(ImageFilter.GaussianBlur(1 + 7 * e)) if e > 0.04 else s
            out.append(It(bs, x - (xo ** 1.6) * 1.0 * s.width * 0.9, y, a * (1 - 0.3 * e)))
        elif style == "shrink":
            if _bg_item(it):
                out.append(It(s, x, y, a * (1 - e)))
            else:
                k = max(0.03, 1 - e)
                ss = scale_spr(s, k)
                out.append(It(ss, x + (s.width - ss.width) / 2, y + (s.height - ss.height) / 2, a * (1 - 0.6 * e)))
        elif style == "curl":            # a page is turned away to the left
            if it.s.height >= OH * 0.9 and it.s.width >= OW * 0.9:
                wv = max(2, int(s.width * (1 - e)))
                sq = s.resize((wv, s.height), Image.BILINEAR)
                edge = fade_sprite(min(wv, int(0.22 * OW)), s.height, "r", int(170 * e), 1.0)
                sq.alpha_composite(edge, (wv - edge.width, 0))
                out.append(It(sq, x, y, a))
            else:
                out.append(It(s, x, y, a * (1 - e)))
        elif style == "glitch":          # map: horizontal slices jump apart and the picture breaks up (reference 3:21)
            if _bg_item(it) and it.s.height >= OH * 0.5:
                rr = random.Random(seed * 31 + int(xo * 9))
                gl = fx_blank(s.width, s.height)
                nb = 16
                bh = s.height // nb + 1
                for b_ in range(nb):
                    dx = int(rr.uniform(-1, 1) * (0.05 + 0.3 * e) * s.width) if rr.random() < 0.4 + 0.5 * e else 0
                    band = s.crop((0, b_ * bh, s.width, min(s.height, (b_ + 1) * bh)))
                    gl.paste(band, (dx, b_ * bh))
                out.append(It(gl, x, y, a * (1 - 0.8 * e * e)))
            else:
                out.append(It(s, x, y, a * (1 - e)))
        else:
            out.append(It(s, x, y, a * (1 - e)))
    return out


FX_MIN_SHOW = {"map_travel": 5.5, "multi_map": 5.5, "many_images": 5.5, "crowd_images": 5.0, "gather": 5.5, "enumerate": 5.5, "attributes": 5.5, "connection": 5.0, "research_center": 4.5,
               "tick_cross": 5.0, "table_reports": 5.5, "char_reports": 5.5, "person_fact": 5.0, "media_report": 4.5, "right_wrong": 5.0, "year_slider": 4.2, "month_slider": 4.2,
               "diary_book": 4.5, "split_compare": 4.5, "new_old": 4.0, "past_green": 4.0, "split_ba": 3.5, "question": 3.0, "red_cross": 3.0, "talk_bubbles": 3.2, "place_corner": 3.5, "name_patti": 3.5,
               "relation_names": 4.0, "famous_person": 4.5, "source": 5.0}
FX_MIN_SHOW_DEFAULT = 4.0   # seconds an overlay is on the screen at least (coming in + staying + going out): it must not vanish the moment it has come


FX_HOLD_SEC = float(os.environ.get("FX_HOLD_SEC") or "3")   # an overlay stays at least this long, so it can be read


SERIOUS_RE = re.compile(r"(गायब|मौत|जान |पुलिस|हमला|धोखा|अपराध|गिरफ्तार|खतर|डर|चीख|झगड़|धमकी|आरोप|कोर्ट|सज़ा|सजा|राज़|शक)")


def named_in(text):
    """Story characters named in this sentence, in the order spoken: [(English name, share of the sentence where it is said)]."""
    found = []
    for c in (CAST.get("chars") or {}).values():
        hi = str(c.get("name_hi") or "").split()
        i = text.find(hi[0]) if hi else -1
        if i >= 0:
            found.append((i / max(1, len(text)), str(c.get("name") or "")))
    return [(n, at) for at, n in sorted(found)]


def add_spotlights(plan, rows, prompts):
    """The person who is named (or alone in the picture) gets a glowing outline; serious sentences get the red one."""
    for r in rows:
        img = r.get("img")
        if not img:
            continue
        names = named_in(r.get("text", ""))
        if not names and not PEOPLE_RE.search(prompts.get(str(img), "")):
            continue
        mask = subject_mask(img)
        if mask is None:
            continue
        here = [o for o in plan if o["row"] == r["id"]]
        alone = one_person(img, mask)
        if alone and any(o["kind"] in ("name_patti", "relation_names") for o in here):   # the name card outlines this person itself
            continue
        pos = None
        if not alone:
            pos = locate_names(img, [names[0][0]])[0] if names else None
            if not pos:
                continue
        start, end = r["t0"], r["t1"]
        full = [o for o in here if o["kind"] not in ("name_patti", "relation_names", "year_slider", "month_slider", "place_corner", "question", "red_cross", "talk_bubbles")
                and (o["kind"] != "source" or "full" in (o.get("zones") or {"full"}))]
        if full:        # nothing is removed: first the outlined person, then the card
            if not names or end - start < 4.0:
                continue
            end = start + min(2.6, (end - start) / 2)
            for o in full:
                o["t0"], o["split"] = max(o["t0"], end), True
        plan.append({"kind": "spotlight", "p": {"red": bool(SERIOUS_RE.search(r.get("text", ""))), "pos": pos}, "assets": {}, "t0": start, "t1": end,
                     "rt0": start, "rt1": end, "zones": {"person"}, "row": r["id"], "w": 0})
    log(f"character highlights: {sum(o['kind'] == 'spotlight' for o in plan)}")


ASKS_RE = re.compile(r"(\?|आखिर (क्यों|कैसे|कौन|क्या|कहाँ)|क्या वाकई|क्या सच|कौन था|कौन थी|कैसे हुआ|सवाल|पता नहीं (था )?(कि )?(क्यों|कैसे|कौन|कहाँ))")
SAYS_NO_RE = re.compile(r"(?<![\u0900-\u097f])(नहीं|ना|न|मना|इनकार)(?![\u0900-\u097f])")
ANCHOR_RE = {"question": ASKS_RE, "red_cross": SAYS_NO_RE, "year_slider": re.compile(r"(साल|सन्|सन |हज़ार|हजार|उन्नीस)"),
             "month_slider": re.compile(r"(साल|महीन|हफ्त|हफ़्त|दिन)")}


def spoken_at(row, kind):
    """The second at which the asking word / the "no" is spoken in this sentence."""
    words = row.get("words") or []
    if not words:
        return row["t0"] + 0.4 * (row["t1"] - row["t0"])
    text = " ".join(w[0] for w in words)
    rx = re.compile(r"(क्यों|कैसे|कौन|क्या|कहाँ|आखिर|सवाल)") if kind == "question" else SAYS_NO_RE
    m = rx.search(text)
    i = text[:m.start()].count(" ") if m else len(words) // 2
    return words[min(i, len(words) - 1)][1]


def real_questions(rows):
    """The ids of the lines that really ask something (to the viewer or between characters). Judged by the AI; by the "?" without it."""
    plain = {r["id"] for r in rows if "?" in r.get("text", "")}
    if not GEMINI_KEY:
        return plain
    try:
        out = gemini_json("These are consecutive lines of one Hindi story (a sentence may run over two lines). Give the ids of the lines where a real QUESTION is asked: "
                          "the narrator asks the viewer, or a person asks somebody. Include such questions even without a \"?\". Do NOT include statements that merely contain "
                          "words like क्या, क्यों, कैसे, कौन, जो, सवाल or पता नहीं (for example \"उसने बताया कि कैसे...\"). For a question split over lines give only its last line. "
                          'Return ONLY JSON {"ids": [...]}.\n' + json.dumps({r["id"]: r.get("text", "") for r in rows}, ensure_ascii=False), 0.0)
        ids = {str(i) for i in out["ids"]}
        return {r["id"] for r in rows if str(r["id"]) in ids}
    except Exception as e:  # noqa
        log("questions could not be judged, only lines with ? are marked:", str(e)[:90])
        return plain


def place_questions(rows, plan, ann=None):
    """A question gets the big "?", a "no" the big red cross, in the same place. Each waits 6 s before it comes again. Cards are kept."""
    plan[:] = [o for o in plan if o["kind"] not in ("question", "red_cross")]
    asked = real_questions(rows)
    last = {"question": -99.0, "red_cross": -99.0}
    for r in rows:
        t = r.get("text", "")
        if r["id"] in asked:
            kind = "question"
        elif SAYS_NO_RE.search(t):
            kind = "red_cross"
        else:
            continue
        if r["t0"] - last[kind] < 6.0:
            continue
        at = spoken_at(r, kind)
        for o in [o for o in plan if o["row"] == r["id"] and o["kind"] not in ("spotlight", "year_slider", "place_corner", "month_slider")]:
            if at - r["t0"] < 1.5:           # the word comes at once: the card follows the sign
                o["t0"], o["split"] = max(o["t0"], at + 2.5), True
        plan.append({"kind": kind, "p": {}, "assets": {}, "t0": at, "t1": min(r["t1"], at + 2.5), "rt0": r["t0"], "rt1": r["t1"], "zones": {"center"},
                     "row": r["id"], "w": 0})
        last[kind] = r["t0"]
    plan.sort(key=lambda o: o["t0"])
    log(f"question marks: {sum(o['kind'] == 'question' for o in plan)}, red crosses: {sum(o['kind'] == 'red_cross' for o in plan)}")


MOVED_RE = re.compile(r"(गया|गई|गए|गयी|गये|पहुँच|पहुंच|लौट|वापस|वापिस|आया|आई|आए|आयी|आये|भेज|ले जा|भाग|निकल पड़)")
NOT_YET_RE = re.compile(r"(के लिए (बस|ट्रेन|गाड़ी)|जाने के लिए|बैठा|बैठी|बैठे|सोच|चाहता|चाहती|तैयारी|प्लान)")
BACK_RE = re.compile(r"(लौट|वापस|वापिस|चला आया|चली आई)")


def check_journeys(rows, plan):
    """Keeps a map only where the journey really happens; a way back (now or later) draws both arrows."""
    text = {r["id"]: r.get("text", "") for r in rows}
    done = []
    for o in sorted((x for x in plan if x["kind"] == "map_travel"), key=lambda x: x["t0"]):
        t, pl = text.get(o["row"], ""), [str(x).strip().lower() for x in o["p"]["places"]]
        km = o["p"].get("km")
        if len(set(pl)) < 2 or (not km and (not MOVED_RE.search(t) or (NOT_YET_RE.search(t) and not re.search(r"(पहुँच|पहुंच|चला गया|चली गई)", t)))):
            plan.remove(o)
            continue
        back = bool(o["p"].get("return")) or bool(BACK_RE.search(t))
        if tuple(pl) in done and not back:          # the same trip was already drawn
            plan.remove(o)
            continue
        if tuple(reversed(pl)) in done:              # the way back of an earlier trip: show going and coming
            o["p"]["places"], back = list(reversed(o["p"]["places"])), True
        o["p"]["return"] = back
        done.append(tuple(str(x).strip().lower() for x in o["p"]["places"]))


LONG_PICTURE_SEC = float(os.environ.get("MAX_PICTURE_SEC") or "6.5")


def place_inserts(rows, plan):
    """Short sentences can keep one picture on screen for long: a small picture card of what is being told comes on top."""
    groups = []
    for r in rows:
        if groups and r.get("img") and same_picture(r["img"], groups[-1][0].get("img")):
            groups[-1].append(r)
        else:
            groups.append([r])
    added = 0
    for g in groups:
        if g[-1]["t1"] - g[0]["t0"] <= LONG_PICTURE_SEC:
            continue
        last = g[0]["t0"]
        for r in g:
            if r["t0"] - last < 4.0 and not (r is g[-1] and r["t1"] - g[0]["t0"] > LONG_PICTURE_SEC and last == g[0]["t0"]):
                continue
            here = [o for o in plan if o["row"] == r["id"]]
            zones = set().union(*[o.get("zones") or {"full"} for o in here if o["kind"] != "spotlight"])
            if "full" in zones or any(o["kind"] in ("name_patti", "relation_names", "talk_bubbles", "question", "red_cross") for o in here):
                continue
            t0 = max(r["t0"], g[0]["t0"] + 3.0)
            if r["t1"] - t0 < 1.5:
                continue
            side = "left" if zones & {"tr", "right"} else "right"
            plan.append({"kind": "insert", "p": {"side": side}, "assets": {}, "t0": t0, "t1": r["t1"], "rt0": r["t0"], "rt1": r["t1"],
                         "zones": {side}, "row": r["id"], "w": 0})
            last, added = r["t0"], added + 1
    plan.sort(key=lambda o: o["t0"])
    log(f"picture cards for long stays on one picture: {added}")


def match_sources(rows, plan):
    """For every source card: the passage and the exact words in it that say what is being spoken right then. No such words = no card."""
    cards = [o for o in plan if o["kind"] in ("source", "person_fact")]
    if not (cards and SRC_PARAS and GEMINI_KEY):
        return
    text = {r["id"]: r["text"] for r in rows}
    ids = list(dict.fromkeys(o["row"] for o in cards))
    listing = "\n".join(f"[{k}] {v['text'][:420]}" for k, v in SRC_PARAS.items())[:90000]
    found = {}
    for a in range(0, len(ids), 30):
        try:
            out = gemini_json("Below are passages from real articles, then lines of a Hindi story. For each line find the passage that states THAT SAME fact and copy from it, "
                              "word for word, the 6 to 22 English words that say it. Use different passages and different words for different lines. Leave a line out "
                              'if no passage says it. Return ONLY JSON {"<line id>": {"src": "passage id", "quote": "..."}}\n' + f"PASSAGES:\n{listing}\nLINES:\n"
                              + json.dumps({i: text.get(i, "") for i in ids[a:a + 30]}, ensure_ascii=False), 0.0)
            found.update({str(k): v for k, v in out.items() if isinstance(v, dict)})
        except Exception as e:  # noqa
            log("sources could not be matched to the lines:", str(e)[:90])
            return
    used = set()
    for o in cards:
        v = found.get(str(o["row"])) or {}
        sid, q = str(v.get("src") or ""), " ".join(str(v.get("quote") or "").split())
        if sid not in SRC_PARAS or len(q) < 12 or q.lower() not in " ".join(SRC_PARAS[sid]["text"].split()).lower() or q.lower() in used:
            plan.remove(o)
            continue
        used.add(q.lower())
        keep = {k: o["p"][k] for k in ("style",) if k in o["p"]}
        o["p"].update(src_params(SRC_PARAS[sid], q), **keep)
        o["p"]["quote"] = q
        if o["kind"] == "person_fact":
            o["p"]["circle"] = o["p"].get("circle") if str(o["p"].get("circle") or "") in q else q.split()[0]
    log(f"source cards with words matching the line: {len(used)} of {len(cards)}")


def fill_diaries(rows, plan):
    """A diary / book card gets its source and text from the passage that supports its sentence; without one there is no card."""
    src = {r["id"]: r.get("src") for r in rows}
    for o in [x for x in plan if x["kind"] == "diary_book"]:
        p = o["p"]
        quote = str(p.get("quote") or "")
        sid = next((k for k, v in SRC_PARAS.items() if quote and quote in v["text"]), src.get(o["row"]))
        if sid not in SRC_PARAS:
            plan.remove(o)
            continue
        got = src_params(SRC_PARAS[sid], quote if quote in SRC_PARAS[sid]["text"] else "")
        p.update(source=f"{got['label']} - {got['title']}".strip(" -"), body=got["body"], quote=got["quote"], author="", page=None)


def join_repeats(plan):
    """The same overlay again on the next picture is one overlay that simply stays while the picture glides."""
    glued = {"spotlight", "name_patti", "relation_names", "talk_bubbles"}
    last, out = {}, []
    for o in sorted(plan, key=lambda x: x["t0"]):
        p = o.get("p") or {}
        key = (o["kind"], str(p.get("name") or p.get("names") or p.get("quote") or p.get("year") or p.get("n") or p.get("places") or p.get("lines") or ""))
        prev = last.get(key)
        if prev is not None and o["t0"] - prev["t1"] < (3.0 if o["kind"] in glued else 1.5):
            if o["kind"] not in glued:
                prev["t1"] = prev["rt1"] = max(prev["t1"], o["t1"])
            continue
        last[key] = o
        out.append(o)
    plan[:] = out


def shows_pictures(kind):
    """True for the techniques that have an inserted picture."""
    try:
        import inspect
        src = inspect.getsource(FX_PREP[kind])
        return "alt_img(" in src or "fx_pool_images(" in src
    except Exception:  # noqa
        return False


def card_pictures(rows, plan):
    """For every card that has a picture in it: a description of exactly what ITS sentence says (one Gemini call)."""
    cards = [o for o in plan if o["kind"] in ("source", "past_green", "insert") or (shows_pictures(o["kind"]) and not o.get("assets_req") and o["kind"] != "famous_person")]
    text = {r["id"]: r["text"] for r in rows}
    ids = list(dict.fromkeys(o["row"] for o in cards))
    past = {o["row"] for o in cards if o["kind"] == "past_green"}
    must = {o["row"] for o in cards if o["kind"] != "past_green"}
    if not (ids and GEMINI_KEY):
        return
    who = "\n".join(f"{c['name']}: {c['desc']}" for c in (CAST.get("chars") or {}).values())
    got = {}
    for a in range(0, len(ids), 30):
        part = {i: text.get(i, "") + (" [show the EARLIER moment this sentence recalls]" if i in past else "") + (" [a photo IS needed here]" if i in must else "") for i in ids[a:a + 30]}
        try:
            out = gemini_json("For each Hindi story sentence describe the small extra photo shown in a card next to it (a particular object, document, place or piece of evidence that must be seen). "
                              "If not needed, return \"\" for it - most sentences need none; a sentence marked [a photo IS needed here] always gets one. If needed, write one photo description in English (max 35 words) of exactly that thing. "
                              "When it names a character, show that character using this description:\n" + who + "\nSetting: " + str(STORY_CTX.get("text", ""))
                              + "\nIf people are visible, begin with \"Exactly these people: <each with gender and age>;\". Always state every person with gender and age in words (मां = an adult woman, पिता = an adult man, बेटा = a boy or son of the fitting age, बेटी = a girl or daughter, पत्नी = woman, पति = man), also people who have no name. No text in the picture, no gore. Return ONLY JSON with the same keys.\n" + json.dumps(part, ensure_ascii=False), 0.2)
            got.update({k: clean_short(v, 300) for k, v in out.items() if k in part})
        except Exception as e:  # noqa
            log("card pictures could not be described:", str(e)[:80])
    for o in cards:
        o["assets_req"] = {k: v for k, v in (o.get("assets_req") or {}).items() if k != "pic"}
        if got.get(o["row"]):
            o["assets_req"] = dict(o.get("assets_req") or {}, **{("past" if o["kind"] == "past_green" else "pic"): got[o["row"]]})


def fx_setup(plan, segs, tb, h, imgs, pos, seed):
    """Overlay timing: every overlay comes in WITH its sentence and stays for it (longer when nothing follows). The next one is never delayed:
    the earlier one simply goes out when the next one comes. A very short sentence keeps the earlier overlay."""
    n, total = len(segs), segs[-1]["t1"]
    brk = FX_STATE.get("break_at") or 0.0
    pool = list(dict.fromkeys(imgs))
    live = []
    for o in sorted((x for x in plan if x["kind"] != "spotlight"), key=lambda x: x["t0"]):
        rt0, rt1 = o.get("rt0", o["t0"]), o.get("rt1", o["t1"])
        sign = o["kind"] in ("question", "red_cross")
        t0 = o["t0"] if o.get("split") or sign else max(0.0, o["t0"] - 0.1)      # the spoken moment of its words
        if o["kind"] == "month_slider":
            t0 = max(0.0, rt0 - 1.0)          # slides in before; stands in the middle while the sentence is spoken
        if not (o.get("split") or sign or o["kind"] == "month_slider") and rt1 - t0 < 2.2:
            t0 = max(rt0, rt1 - 2.2)
        if brk and rt0 >= brk - 0.05:
            t0 = max(t0, brk)
        if live and live[-1][0].get("row") != o.get("row") and rt1 - rt0 < 1.8:
            continue
        live.append((o, t0, rt1))
    out = []
    for idx, (o, t0, rt1) in enumerate(live):
        need = FX_HOLD_SEC
        zones = o.get("zones") or {"full"}
        end = max(o["t1"] + 0.2, t0 + need)      # its sentence, then it leaves
        for q, qt0, _r in live[idx + 1:]:
            qz = q.get("zones") or {"full"}
            if qt0 > t0 + 0.05 and (q.get("row") != o.get("row") or "full" in zones or "full" in qz or zones & qz):
                end = min(end, qt0)
                break
        end = min(end, brk - 0.05 if brk and t0 < brk - 0.05 else total)
        if o["kind"] in ("question", "red_cross"):
            j = bisect.bisect_right(tb, t0 + 0.05)
            end = min(end, t0 + 2.5, tb[j] - 0.05 if j < len(tb) else total)
        k = min(bisect.bisect_right(tb, t0 + 0.2), n - 1)
        ov = dict(o)
        ov["t0"] = t0
        ov.update({"k": k, "img": imgs[k], "pool": list(dict.fromkeys(imgs[max(0, k - 1):k + 2])), "seed": (idx * 977 + int(seed or 0)) % 100000 + 3, "glide": False,
                   "lock": threading.Lock(), "fn": None, "dead": end - t0 < (0.35 if o["kind"] in ("question", "red_cross") else 0.8), "assets": o.get("assets") or {}})
        if ov["dead"]:
            ov["skipped"] = True
        style, el, ol = fx_out_for(ov)
        ol = max(0.15, min(ol, 0.2 * max(0.6, end - t0)))
        ov.update({"out_style": style, "out_el": el, "out_len": ol, "out_t": end - ol, "vis_end": end, "dur": max(1.5, end - t0 - ol + 0.3)})
        out.append(ov)
    for idx, o in enumerate(x for x in plan if x["kind"] == "spotlight"):
        t0 = max(o["t0"], brk if brk and o["t0"] >= brk - 0.05 else 0.0)
        end = min(o["t1"], brk - 0.05 if brk and t0 < brk - 0.05 else total)
        k = min(bisect.bisect_right(tb, t0 + 0.2), n - 1)
        ov = dict(o, t0=t0, k=k, img=imgs[k], pool=[], seed=idx + 3, glide=False, lock=threading.Lock(), fn=None, dead=end - t0 < 0.8)
        style, el, ol = fx_out_for(ov)
        ol = max(0.15, min(ol, 0.2 * max(0.6, end - t0)))
        ov.update({"out_style": style, "out_el": el, "out_len": ol, "out_t": end - ol, "vis_end": end, "dur": max(1.5, end - t0 - ol + 0.3)})
        out.append(ov)
    out.sort(key=lambda x: (x["kind"] != "spotlight", x["t0"]))   # the outline lies under the cards and texts
    return out


def fx_fn(ov):
    if ov["fn"] is None:
        with ov["lock"]:
            if ov["fn"] is None:
                try:
                    _USED.paths = []
                    made = FX_PREP[ov["kind"]](ov)
                    ov["fn"] = made if ov["kind"] == "enumerate" else with_credit(made, _USED.paths)
                except Exception as e:  # noqa
                    log(f"edit fx {ov['kind']} could not be prepared: {type(e).__name__}: {str(e)[:120]}")
                    traceback.print_exc()
                    ov["dead"] = True
                    ov["fn"] = lambda tl, dur: []
                finally:
                    _USED.paths = None
    return ov["fn"]


def fx_apply(fr, ovs, t, ux, uy, pos):
    """Draw every overlay that is on screen now on the frame (glued to its picture; it has gone out before the picture glides away)."""
    S = W / (0.84 * _PW)
    for ov in ovs:
        if t < ov["t0"] or t > ov["vis_end"] or ov["dead"]:
            continue
        fn = fx_fn(ov)
        try:
            if t < ov["out_t"]:
                items = fn(t - ov["t0"], ov["dur"])
            else:
                xo = _c01((t - ov["out_t"]) / max(1e-3, ov["out_len"]))
                if ov["out_style"] == "rev":      # the in-animation backwards
                    tt = max(0.0, ov["out_el"] * (1 - ease_io(xo)))
                    items = [It(i_.s, i_.x, i_.y, i_.a * (1 - 0.85 * ease_io(max(0.0, xo - 0.65) / 0.35)), i_.f) for i_ in fn(tt, ov["dur"])]
                else:
                    src_items = fn(max(0.0, ov["out_t"] - ov["t0"]), ov["dur"])
                    items = fx_exit_items(src_items, ov["out_style"], xo, ov["seed"])
                    if len(items) == len(src_items):
                        for o_, i_ in zip(items, src_items):
                            o_.f = i_.f
        except Exception as e:  # noqa
            log(f"edit fx {ov['kind']} failed at {t:.1f}s: {type(e).__name__}: {str(e)[:120]}")
            ov["dead"] = True
            continue
        ov["drawn"] = ov.get("drawn", 0) + 1
        k = ov["k"]
        fx_ = W / 2 - OW / 2      # fixed on the screen: the slow drift of the picture behind does not move a plain overlay
        fy_ = H / 2 - OH / 2
        mx_ = W / 2 + (pos[k][0] - ux) * S - OW / 2      # where the picture itself is now: outlines, tags and bubbles of a PERSON go with it
        my_ = H / 2 + (pos[k][1] - uy) * S - OH / 2
        for it in items:
            a = it.a
            s = it.s if a >= 0.999 else fx_alpha(it.s, a)
            if s is None:
                continue
            bx, by = (mx_, my_) if it.f else (fx_, fy_)
            fr.paste(s, (int(round(bx + it.x)), int(round(by + it.y))), s)
    return fr


def register_fx(key, kind, prep, zones, catalog, builder, out=("fade", 0, 0.40), before="question"):
    """ADD A NEW OVERLAY TECHNIQUE in one place; the planner then uses it by itself:
        key      the situation name the AI tags sentences with (e.g. "stat")
        kind     the name of the technique
        prep     prep(ov) -> fn(tl, dur) -> [It, ...]    (like every prep_* above: ov["p"] params, ov["assets"], ov["img"], ov["dur"])
        zones    where it sits on the screen: {"full"} | {"bottom"} | {"bl"} | {"br"} | {"top"} | {"center"} | {"right"} | ...
        catalog  one line for the AI: '- "stat": {...}   when this situation is in the sentence'
        builder  builder(row, a, w0) -> [(kind, params, {asset name: picture prompt}, anchor word)]  (a = the AI's answer for the sentence)
        out      how it goes out: ("fade"|"rev"|"slide_blur"|"shrink"|..., length of its in-animation, seconds)
    """
    global FX_CATALOG
    FX_PREP[kind] = prep
    FX_ZONES[kind] = set(zones)
    if kind not in FX_PRIO:
        FX_PRIO.insert(FX_PRIO.index(before) if before in FX_PRIO else len(FX_PRIO), kind)
    FX_KEY_KIND[key] = {kind}
    FX_SPEC_BUILDERS[key] = builder
    FX_OUT[kind] = out
    marker = "For every filled situation also give"
    if marker in FX_CATALOG:
        FX_CATALOG = FX_CATALOG.replace(marker, catalog.rstrip("\n") + "\n" + marker, 1)


def fx_selftest():
    """Offline test of the editing overlays: fake voice, fake pictures, a plan with many techniques; checks that they are drawn and glide away with their pictures."""
    global FX_NET
    FX_NET = False
    np = _np()
    t0 = WORK / "fxtest"
    if t0.exists():
        shutil.rmtree(t0)
    t0.mkdir(parents=True)

    def fake_synth(text, out):
        sents = [s for s in re.split(r"(?<=[।?!\.])\s+", text) if s.strip()]
        parts = [np.zeros(int(0.12 * SR), np.float32)]
        for s in sents:
            n = int(max(1.6, 0.34 * len(s.split())) * SR)
            tt = np.arange(n) / SR
            parts.append((0.4 * np.sin(2 * np.pi * (140 + 20 * np.sin(tt * 3)) * tt) * np.minimum(1, np.minimum(tt / 0.03, (n / SR - tt) / 0.03))).astype(np.float32))
            parts.append(np.zeros(int(0.3 * SR), np.float32))
        write_wav(out, np.concatenate(parts))
    texts = ["सुमित्रा एक छोटे गाँव में रहती थी। उसकी शादी उन्नीस सौ इक्यासी में जगदीश से हुई। फिर तीन महीने बाद कुछ अजीब हुआ।",
             "डॉक्टर ने कहा कि यह एक बीमारी है। लेकिन गाँव वालों ने कुछ और देखा। क्या यह सच था?",
             "उसने कहा कि मुझे कुछ याद नहीं। पुलिस ने जाँच शुरू की। रिपोर्ट छपी और सबने पढ़ी।"]
    scenes = [{"narration_hi": t, "type": "photo", "shots": [], "src": "1.1"} for t in texts]
    voice = make_voice(scenes, t0 / "voice", synth=fake_synth, chunk_words=14, post_tempo=1.0)
    total = ffprobe_dur(voice)
    base = Path(__file__).resolve().parent
    pics = sorted(glob.glob(str(base / "fxtest_pics" / "*.png"))) if (base / "fxtest_pics").exists() else []
    cols = [(200, 60, 60), (60, 160, 90), (60, 90, 200), (210, 170, 40)]
    n = 0
    for sc in scenes:
        sc["shots"] = []
        for k, (a, b, s0, s1) in enumerate(sc["sent"]):
            p = t0 / f"img{n}.png"
            if pics:
                ImageOps.fit(Image.open(pics[n % len(pics)]).convert("RGB"), (1920, 1080), Image.LANCZOS).save(p)
            else:
                im = Image.new("RGB", (1920, 1080), cols[n % 4])
                dr = ImageDraw.Draw(im)
                dr.ellipse([700, 200, 1200, 1000], fill=(235, 200, 170))
                dr.ellipse([830, 120, 1070, 400], fill=(60, 40, 30))
                im.save(p)
            sc["shots"].append({"text_hi": " ".join(sc["narration_hi"].split()[a:b]), "prompt_en": "x", "image": p})
            n += 1
    SRC_PARAS.clear()
    SRC_PARAS["1.1"] = {"title": "A Case of the Possession Type in India", "url": "https://www.example.org/paper", "text": "Sumitra was born in 1968 in a small village of the Etawah district. She was married at the age of sixteen and after three months she began to have fits in which her eyes rolled upwards. The family thought that she was ill and took her to several healers."}
    rows = fx_rows(scenes)
    ann = {rows[0]["id"]: {"intro_person": {"name": "Sumitra"}, "place": {"name": "Sharifpura", "admin": "MAINPURI, UTTAR PRADESH"}, "w": 0},
           rows[1]["id"]: {"relation": {"names": ["Sumitra", "Jagdish Singh"]}},
           rows[2]["id"]: {"span": {"n": 3, "unit": "month", "direction": "after"}},
           rows[3]["id"]: {"source": {"src": "1.1", "quote": "she began to have fits in which her eyes rolled upwards"}},
           rows[4]["id"]: {"travel": {"places": ["Birpur", "Sharifpura"], "kinds": ["village", "village"], "km": 15}},
           rows[6]["id"]: {"dialogue": [{"side": "left", "text": "What happened to you?"}, {"side": "right", "text": "I don't remember anything."}]},
           rows[7]["id"]: {"yes_no": {"items": [{"label": "cook", "ok": False}, {"label": "fire", "ok": False}]}},
           rows[8]["id"]: {"media": {"outlet": "The Indian Express", "headline": "Mystery deepens", "kind": "hands"}}}
    plan, audit = fx_plan(rows, ann, 1)
    for o in plan:
        o["assets"] = {}
    kinds = sorted({o["kind"] for o in plan})
    log(f"fx selftest: {len(plan)} overlays {kinds}, audit {audit}")
    assert {"name_patti", "year_slider", "question"} <= set(kinds), "the sure-fire detectors / planner did not make the expected overlays"
    FX_STATE["plan"] = []
    plain = build_video(scenes, t0 / "plain", seed=1)
    FX_STATE["plan"] = plan
    fxv = build_video(scenes, t0 / "fx", seed=1)
    assert abs(ffprobe_dur(plain) - ffprobe_dur(fxv)) < 0.1, "the overlays changed the length of the video"
    ra = subprocess.run(["ffmpeg", "-v", "error", "-i", str(plain), "-vf", "fps=4,scale=320:180", "-f", "rawvideo", "-pix_fmt", "rgb24", "-"], capture_output=True).stdout
    rb = subprocess.run(["ffmpeg", "-v", "error", "-i", str(fxv), "-vf", "fps=4,scale=320:180", "-f", "rawvideo", "-pix_fmt", "rgb24", "-"], capture_output=True).stdout
    fa = np.frombuffer(ra, np.uint8).reshape(-1, 180, 320, 3).astype(np.float32)
    fb = np.frombuffer(rb, np.uint8).reshape(-1, 180, 320, 3).astype(np.float32)
    m = min(len(fa), len(fb))
    d = np.abs(fa[:m] - fb[:m]).mean(axis=(1, 2, 3))
    shown = int((d > 1.5).sum())
    log(f"fx selftest: overlays visible in {shown}/{m} sampled frames")
    assert shown >= 6, "the overlays are (almost) not visible in the video"
    # the same moments as pictures, for a look
    for i, tt in enumerate([o["t0"] + 1.2 for o in plan[:8]]):
        subprocess.run(["ffmpeg", "-v", "error", "-y", "-ss", f"{tt:.2f}", "-i", str(fxv), "-frames:v", "1", str(t0 / f"look_{i}.png")])
    # music (dramatic) + sound effects + the final mix
    mus = t0 / "music.wav"
    make_music(total, mus, "calm")
    assert MUSIC_USED[0] in DRAMATIC_STYLES, "the music style is not a dramatic one"
    sfx = make_sfx(FX_STATE.get("fxs"), total, t0 / "sfx.wav")
    assert sfx is not None and Path(sfx).exists(), "no sound effects were made"
    fin = t0 / "final.mp4"
    mux_final(fxv, voice, mus, fin, sfx=sfx)
    import wave
    def peak_of(p):
        with wave.open(str(p), "rb") as w_:
            a_ = np.frombuffer(w_.readframes(w_.getnframes()), np.int16).astype(np.float32) / 32768
        return float(np.max(np.abs(a_)))
    pm, ps = audio_peak(mus), audio_peak(sfx)
    sv = sfx_volume(mus, sfx)
    lv_m, lv_s = pm * MUSIC_VOLUME, ps * sv
    log(f"levels in the mix: music peak {lv_m:.4f}, sfx peak {lv_s:.4f} (sfx/music = {lv_s / lv_m:.3f})")
    assert abs(lv_s / lv_m - SFX_RATIO) < 0.02, "the sound effects are not 5% above the music"
    assert ffprobe_dur(fin) > 5, "final video missing"
    log(f"FX SELFTEST OK: {fxv}")


# =====================================================================================================================
# SOUND EFFECTS for the overlays (original, synthesized by the bot: nothing recorded, nothing downloaded, so no copyright problem)
# Every effect sits with its overlay (comes in, goes out). Volume: exactly 5% above the background music (SFX_RATIO), never louder than that.
# =====================================================================================================================
SFX_RATIO = 1.05      # the effects are 5% louder than the background music (both are scaled from their own peak by the same base volume)


def _sfx_clip(x, peak=0.9):
    np = _np()
    m = float(np.max(np.abs(x))) or 1.0
    return (x / m * peak).astype(np.float32)


def _noise(n):
    np = _np()
    return np.random.randn(n).astype(np.float32)


def sfx_synth(name, arg=0.0):
    """One effect as mono float32 (peak 0.9)."""
    np = _np()
    rs = np.random.RandomState(abs(hash(name)) % 9973)
    if name in ("whoosh", "swish"):
        dur = 0.42 if name == "whoosh" else 0.5
        n = int(dur * SR)
        lo_, hi_ = (_filt(_noise(n), "bp", (250, 900)), _filt(_noise(n), "bp", (1500, 5000))) if name == "whoosh" else (_filt(_noise(n), "bp", (800, 2500)), _filt(_noise(n), "bp", (3000, 7000)))
        t = np.linspace(0, 1, n, dtype=np.float32)
        x = lo_ * (1 - t) + hi_ * t
        env = np.abs(np.sin(np.pi * np.clip(t, 0, 1))) ** 1.6
        return _sfx_clip(x * env)
    if name == "pop":
        n = int(0.16 * SR)
        t = np.arange(n, dtype=np.float32) / SR
        f = 260 + 700 * np.exp(-t * 55)
        x = np.sin(2 * np.pi * np.cumsum(f) / SR) * np.exp(-t * 32)
        x += _filt(_noise(n), "highpass", 3500) * np.exp(-t * 180) * 0.35
        return _sfx_clip(x)
    if name == "tick":
        n = int(0.03 * SR)
        t = np.arange(n, dtype=np.float32) / SR
        return _sfx_clip(np.sin(2 * np.pi * 1900 * t) * np.exp(-t * 140) + _filt(_noise(n), "highpass", 4000) * np.exp(-t * 200) * 0.4)
    if name == "type":       # one key of a typewriter
        n = int(0.025 * SR)
        t = np.arange(n, dtype=np.float32) / SR
        return _sfx_clip(_filt(_noise(n), "bp", (1500, 6000)) * np.exp(-t * 150) + np.sin(2 * np.pi * 700 * t) * np.exp(-t * 120) * 0.3)
    if name == "paper":
        n = int(0.36 * SR)
        t = np.arange(n, dtype=np.float32) / SR
        env = (np.exp(-((t - 0.07) / 0.05) ** 2) + 0.7 * np.exp(-((t - 0.17) / 0.06) ** 2) + 0.5 * np.exp(-((t - 0.27) / 0.04) ** 2))
        return _sfx_clip(_filt(_noise(n), "bp", (700, 7000)) * env)
    if name == "flip":
        n = int(0.5 * SR)
        t = np.linspace(0, 1, n, dtype=np.float32)
        x = _filt(_noise(n), "bp", (500, 4500)) * np.abs(np.sin(np.pi * np.clip(t * 1.1, 0, 1))) ** 2
        x[int(0.42 * SR):] += _filt(_noise(n), "highpass", 2500)[int(0.42 * SR):] * np.exp(-np.arange(n - int(0.42 * SR)) / SR * 70) * 0.8
        return _sfx_clip(x)
    if name == "thud":
        return _sfx_clip(sfx_impact(0.8, 0.5))
    if name == "stamp":
        n = int(0.3 * SR)
        t = np.arange(n, dtype=np.float32) / SR
        x = sfx_impact(0.6, 0.3)[:n] + _filt(_noise(n), "bp", (800, 3500)) * np.exp(-t * 70) * 0.5
        return _sfx_clip(x)
    if name == "ding":
        n = int(0.9 * SR)
        t = np.arange(n, dtype=np.float32) / SR
        return _sfx_clip((np.sin(2 * np.pi * 1318 * t) + 0.45 * np.sin(2 * np.pi * 2637 * t) + 0.2 * np.sin(2 * np.pi * 3951 * t)) * np.exp(-t * 5.5) * np.minimum(1, t / 0.004))
    if name == "buzz":
        n = int(0.26 * SR)
        t = np.arange(n, dtype=np.float32) / SR
        x = _filt(np.sign(np.sin(2 * np.pi * 135 * t)).astype(np.float32), "lowpass", 1100)
        return _sfx_clip(x * np.minimum(1, t / 0.01) * np.exp(-t * 6))
    if name == "chime":
        n = int(1.2 * SR)
        t = np.arange(n, dtype=np.float32) / SR
        return _sfx_clip((np.sin(2 * np.pi * 988 * t) + 0.5 * np.sin(2 * np.pi * 1480 * t)) * np.exp(-t * 3.2) * np.minimum(1, t / 0.01))
    if name == "shutter":
        n = int(0.16 * SR)
        x = np.zeros(n, np.float32)
        for off, g in ((0.0, 1.0), (0.07, 0.8)):
            k = int(off * SR)
            m = int(0.03 * SR)
            tt = np.arange(m, dtype=np.float32) / SR
            x[k:k + m] += (_filt(_noise(m), "highpass", 2500) * np.exp(-tt * 110) + np.sin(2 * np.pi * 1100 * tt) * np.exp(-tt * 90) * 0.5) * g
        return _sfx_clip(x)
    if name == "glitch":
        n = int(0.34 * SR)
        x = np.zeros(n, np.float32)
        pos = 0
        while pos < n:
            ln = int(rs.uniform(0.01, 0.05) * SR)
            blk = _filt(_noise(ln), "bp", (400, 7000)) * rs.uniform(0.3, 1.0)
            if rs.rand() < 0.5:
                blk = np.repeat(blk[::6], 6)[:ln]
            x[pos:pos + ln] += blk[:max(0, min(ln, n - pos))]
            pos += ln + int(rs.uniform(0.0, 0.03) * SR)
        return _sfx_clip(x)
    return np.zeros(int(0.05 * SR), np.float32)


FX_SFX_CACHE = {}


def _sfx_get(name):
    if name not in FX_SFX_CACHE:
        FX_SFX_CACHE[name] = sfx_synth(name)
    return FX_SFX_CACHE[name]


# what every overlay sounds like: (seconds after its start, effect, strength 0..1)
FX_SFX_IN = {
    "name_patti": [(0.45, "stamp", 0.8), (0.45, "whoosh", 0.4)], "relation_names": [(0.35, "whoosh", 0.5), (0.8, "whoosh", 0.4)],
    "year_slider": [(0.1, "whoosh", 0.5), (0.5, "tick", 0.5), (0.75, "tick", 0.5), (1.0, "tick", 0.5), (1.45, "thud", 0.7)],
    "place_corner": [(0.25, "type", 0.7), (0.4, "type", 0.7), (0.55, "type", 0.7), (0.7, "type", 0.7), (0.85, "type", 0.7), (0.7, "whoosh", 0.3)],
    "talk_bubbles": [(0.05, "pop", 0.9)], "question": [(0.1, "chime", 0.8)], "red_cross": [(0.1, "buzz", 0.6)], "spotlight": [(0.0, "ding", 0.4)], "insert": [(0.1, "pop", 0.7)], "month_slider": [(0.2, "tick", 0.5), (0.4, "tick", 0.5), (0.6, "tick", 0.5), (1.0, "thud", 0.6)],
    "split_compare": [(0.0, "whoosh", 0.7), (0.3, "whoosh", 0.7), (0.6, "stamp", 0.4)], "split_ba": [(0.0, "whoosh", 0.8)], "new_old": [(0.05, "whoosh", 0.6), (0.5, "stamp", 0.5), (0.8, "stamp", 0.5)],
    "past_green": [(0.0, "whoosh", 0.8)], "map_travel": [(0.1, "whoosh", 0.5), (0.9, "swish", 0.7), (1.6, "pop", 0.5)], "multi_map": [(0.1, "whoosh", 0.5), (0.4, "pop", 0.5), (0.8, "pop", 0.5), (1.1, "pop", 0.5), (1.4, "pop", 0.5)],
    "tick_cross": [(0.25, "pop", 0.8), (0.65, "buzz", 0.5), (1.05, "pop", 0.8), (1.45, "buzz", 0.5), (1.85, "pop", 0.8), (2.25, "ding", 0.6)],
    "enumerate": [(0.0, "whoosh", 0.7), (0.55, "paper", 0.6), (1.1, "ding", 0.6)], "many_images": [(0.2 + 0.25 * i, "shutter", 0.6) for i in range(8)],
    "crowd_images": [(0.1 + 0.18 * i, "paper", 0.35) for i in range(8)] + [(0.9, "stamp", 0.6)],
    "connection": [(0.2, "pop", 0.7), (0.7, "tick", 0.6), (0.9, "pop", 0.7), (1.3, "ding", 0.5)], "attributes": [(0.5 + 0.55 * i, "tick", 0.6) for i in range(4)] + [(3.0, "ding", 0.6)],
    "research_center": [(0.15, "stamp", 0.7), (0.65, "shutter", 0.6), (0.95, "shutter", 0.6)], "right_wrong": [(0.2, "whoosh", 0.6), (0.9, "buzz", 0.6), (1.4, "ding", 0.7)],
    "gather": [(0.5, "whoosh", 0.6), (0.85, "whoosh", 0.6), (1.2, "whoosh", 0.6), (2.6, "stamp", 0.8)], "diary_book": [(0.0, "flip", 0.8), (0.5, "paper", 0.5)],
    "media_report": [(0.0, "paper", 0.8), (0.1, "whoosh", 0.5)], "table_reports": [(0.2, "paper", 0.7), (0.6, "paper", 0.7), (0.9, "shutter", 0.5), (1.6, "whoosh", 0.5)],
    "char_reports": [(0.1, "paper", 0.8), (0.1, "whoosh", 0.4)], "person_fact": [(0.1, "paper", 0.8), (0.1, "whoosh", 0.4)], "famous_person": [(0.0, "whoosh", 0.6), (0.4, "paper", 0.5)],
}
FX_SFX_SRC = {"paper": [(0.0, "paper", 0.7)], "type": [(0.12 + 0.045 * i, "type", 0.55) for i in range(16)]}
FX_SFX_OUT = {"slide_blur": ("whoosh", 0.5), "fly_out": ("paper", 0.45), "curl": ("flip", 0.7), "glitch": ("glitch", 0.8), "shrink": ("pop", 0.5), "slide_page": ("whoosh", 0.55), "rev": ("whoosh", 0.35)}


def fx_sfx_events(fxs):
    """[(time, effect, strength)] for the whole video, from the finished overlay list (start of each overlay, its pieces and its way out)."""
    ev = []
    for ov in fxs or []:
        if ov.get("dead"):
            continue
        t0, k = ov["t0"], ov["kind"]
        if k == "source":
            st = (ov["p"].get("style") or "")
            lst = FX_SFX_SRC["paper"] if st in ("s10", "s16", "s21", "card_tr", "paper_full", "page_flip", "s19") else FX_SFX_SRC["type"]
        elif k == "relation_names" and ov["p"].get("at") is not None:      # one sound each time a name appears
            n_ = len(ov["p"].get("names") or [])
            lst = [(name_turn_at(ov["p"]["at"], n_, x_, ov["dur"])[1] + 0.1, "whoosh", 0.5)
                   for x_ in sorted({0.0 if i == 0 else (ov["p"]["at"][i] if ov["p"]["at"][i] is not None else i / n_) * ov["dur"] for i in range(n_)})]
        else:
            lst = FX_SFX_IN.get(k, [(0.0, "whoosh", 0.5)])
            if k == "map_travel" and ov["p"].get("return"):
                lst = lst + [(2.0, "swish", 0.7)]
        for off, name, g in lst:
            if off < ov["dur"]:
                ev.append((t0 + off, name, g))
        ex = FX_SFX_OUT.get(ov.get("out_style"))
        if ex:
            ev.append((ov["out_t"] + 0.03, ex[0], ex[1]))
    ev.sort()
    return ev


def make_sfx(fxs, total, out):
    """The sound-effect track (wav) for all overlays; None when there is nothing to put in. Peak of the track 0.9; the mix gives it 1.05 x the music's volume."""
    ev = fx_sfx_events(fxs)
    if not ev:
        return None
    np = _np()
    n = int((total + 1) * SR)
    buf = np.zeros(n, np.float32)
    last = {}
    for t, name, g in ev:
        if t < 0 or t > total:
            continue
        if t - last.get(name, -9) < 0.05 and name not in ("type", "tick"):   # the same effect twice at once would be doubled in loudness
            continue
        last[name] = t
        x = _sfx_get(name) * g
        a = int(t * SR)
        m = min(len(x), n - a)
        if m > 0:
            buf[a:a + m] += x[:m]
    pk = float(np.max(np.abs(buf))) or 1.0
    if pk > 0.9:
        buf = buf / pk * 0.9
    write_wav(out, buf)
    log(f"sfx: {len(ev)} sound effects for the overlays (volume = music x {SFX_RATIO})")
    return Path(out)


def audio_peak(path):
    """Highest sample of an audio file as a linear value (0..1), measured with ffmpeg."""
    r = subprocess.run(["ffmpeg", "-hide_banner", "-i", str(path), "-af", "volumedetect", "-f", "null", "-"], capture_output=True, text=True)
    m = re.search(r"max_volume:\s*(-?[\d.]+) dB", r.stderr or "")
    return 10 ** (float(m.group(1)) / 20.0) if m else 0.0


def sfx_volume(music, sfx):
    """The volume of the sound-effect track in the mix: its loudest effect is exactly SFX_RATIO (1.05 = 5% more) times the loudest point of the music."""
    pm, ps = audio_peak(music), audio_peak(sfx)
    if pm <= 0 or ps <= 0:
        return MUSIC_VOLUME * SFX_RATIO
    return MUSIC_VOLUME * SFX_RATIO * pm / ps


def same_picture(a, b):
    """The same file, or two files with the same content (a copy): shown as one, without a glide between them."""
    if str(a) == str(b):
        return True
    try:
        return Path(a).stat().st_size == Path(b).stat().st_size and Path(a).read_bytes() == Path(b).read_bytes()
    except OSError:
        return False


def ai_tag():
    """The small "AI Image" text, sized and placed like the usual "Generative AI" mark: 2.4% from the left, near the bottom."""
    font = load_font(max(14, int(H * 0.026)), "pop_m")
    box = font.getbbox("AI Image")
    im = Image.new("RGBA", (box[2] + 8, box[3] + 8), (0, 0, 0, 0))
    d = ImageDraw.Draw(im)
    d.text((3, 3), "AI Image", font=font, fill=(0, 0, 0, 170))
    d.text((2, 2), "AI Image", font=font, fill=(255, 255, 255, 225))
    return im


def is_ai_picture(path):
    """Everything that was not recorded as a real photo of a picture source is AI made."""
    return PHOTO_CREDIT.get(str(path), AI_CREDIT) == AI_CREDIT


TRANS_SEC = float(os.environ.get("TRANS_SEC") or "0.5")  # length of one transition (seconds)
PAPER = ("paper_tear", "paper_fold", "paper_unfold", "page_turn")   # these are longer: the paper has to be seen
TRANSITIONS = PAPER + ("zoom", "whip_left", "flash", "slide_up", "glitch", "whip_right", "dip")


def zoom_frame(fr, z):
    """The frame enlarged z times around its middle (z >= 1)."""
    if z <= 1.0005:
        return fr
    w, h = W / z, H / z
    return fr.resize((W, H), Image.BICUBIC, box=((W - w) / 2, (H - h) / 2, (W + w) / 2, (H + h) / 2))


def _smear(fr, px):
    """Horizontal motion blur."""
    if px < 3:
        return fr
    return fr.resize((max(8, int(W / (px / 3.0))), H), Image.BOX).resize((W, H), Image.BILINEAR)


def _warp(dst, src, quad, shade=1.0):
    """Paste the picture `src` onto `dst` as a sheet whose corners (top left, top right, bottom right, bottom left) are `quad`."""
    np = _np()
    w, h = src.size
    xs, ys = [q[0] for q in quad], [q[1] for q in quad]
    x0, y0 = int(math.floor(min(xs))), int(math.floor(min(ys)))
    bw, bh = int(math.ceil(max(xs))) - x0, int(math.ceil(max(ys))) - y0
    if bw < 2 or bh < 2:
        return
    m, v = [], []
    for (X, Y), (x, y) in zip(quad, ((0, 0), (w, 0), (w, h), (0, h))):
        X, Y = X - x0, Y - y0
        m += [[X, Y, 1, 0, 0, 0, -x * X, -x * Y], [0, 0, 0, X, Y, 1, -y * X, -y * Y]]
        v += [x, y]
    c = np.linalg.solve(np.array(m, float), np.array(v, float))
    if abs(shade - 1.0) > 0.01:
        src = ImageEnhance.Brightness(src).enhance(shade)
    lay = src.convert("RGBA").transform((bw, bh), Image.PERSPECTIVE, tuple(c), Image.BILINEAR)
    dst.paste(lay, (x0, y0), lay)


@lru_cache(maxsize=1)
def _tear_line():
    """The jagged line down the middle (always the same, so it does not jump from frame to frame)."""
    rnd = random.Random(11)
    pts, x = [], W / 2
    for i in range(0, H + 24, 24):
        x = min(W * 0.56, max(W * 0.44, x + rnd.uniform(-26, 26)))
        pts.append((x + rnd.uniform(-9, 9), i))
    return tuple(pts)


def _paper_tear(A, B, p):
    line = list(_tear_line())
    if p < 0.25:                                     # the rip runs from the top to the bottom
        out = A.copy()
        n = max(2, int(len(line) * p / 0.25))
        d = ImageDraw.Draw(out)
        d.line(line[:n], fill=(40, 30, 25), width=12)
        d.line(line[:n], fill=(245, 240, 228), width=6)
        return out
    q = (p - 0.25) / 0.75
    e = q * q
    out = zoom_frame(B, 1.12 - 0.12 * q).copy()
    for side in (-1, 1):                             # the two halves fall apart
        edge = 0 if side < 0 else W
        mask = Image.new("L", (W, H), 0)
        ImageDraw.Draw(mask).polygon([(edge, 0)] + line + [(edge, H + 24)], fill=255)
        half = A.copy()
        ImageDraw.Draw(half).line(line, fill=(245, 240, 228), width=22)
        dx, ang = int(side * W * 0.75 * e), -side * 11 * e
        m = mask.rotate(ang, resample=Image.BILINEAR, center=(W / 2, H), translate=(dx, 0))
        half = half.rotate(ang, resample=Image.BILINEAR, center=(W / 2, H), translate=(dx, 0))
        out.paste((0, 0, 0), (side * 14, 16), m.point(lambda a: a * 0.4))      # shadow on the picture below
        out.paste(half, (0, 0), m)
    return out


def _paper_fold(A, B, p):
    """A folds up like a concertina to the left and uncovers B."""
    e = p * p * (3 - 2 * p)
    if e <= 0.001:
        return A.copy()
    out = B.copy()
    n, pw = 4, W // 4
    ang = e * math.pi / 2 * 0.985
    w, lift = pw * math.cos(ang), H * 0.09 * math.sin(ang)
    off = -n * w * _c01((e - 0.8) / 0.2)             # the folded packet leaves the screen
    for i in range(n):
        l, r = off + i * w, off + (i + 1) * w
        a, b = (0, lift) if i % 2 == 0 else (lift, 0)
        _warp(out, A.crop((i * pw, 0, (i + 1) * pw, H)), [(l, a), (r, b), (r, H - b), (l, H - a)],
              1.0 - (0.5 if i % 2 else 0.1) * math.sin(ang))
    return out


def _paper_unfold(A, B, p):
    """B comes as a folded sheet and opens downward, one third after the other, over A."""
    ph = H // 3
    out = ImageEnhance.Brightness(A).enhance(1.0 - 0.45 * _c01(p * 2))
    top = int(-ph * (1 - ease_out(p / 0.22)))
    out.paste(B.crop((0, 0, W, ph)), (0, top))
    for i, (a, b) in ((1, (0.2, 0.62)), (2, (0.58, 1.0))):
        if p <= a:
            break
        q = ease_io(_c01((p - a) / (b - a)))
        hinge = i * ph
        ang = math.pi * (1 - q)                      # 180 degrees = lying on the third above, 0 = open
        y = hinge + ph * math.cos(ang)
        bulge = W * 0.07 * math.sin(ang)
        piece = B.crop((0, i * ph, W, (i + 1) * ph))
        if math.cos(ang) >= 0:
            _warp(out, piece, [(0, hinge), (W, hinge), (W + bulge, y), (-bulge, y)], 1.0 - 0.45 * math.sin(ang))
        else:                                        # we still see the back of the paper
            back = Image.new("RGB", (W, ph), (232, 226, 212))
            _warp(out, back, [(-bulge, y), (W + bulge, y), (W, hinge), (0, hinge)], 1.0 - 0.35 * math.sin(ang))
    return out


def _page_turn(A, B, p):
    """The page A is turned over from right to left."""
    e = p * p * (3 - 2 * p)
    x = W * (1 - e)                                  # the fold line
    flap = min(W - x, x + 1) * 0.55 + 2 if e > 0 else 0
    out = B.copy()
    if x > 1:
        out.paste(A.crop((0, 0, int(x), H)), (0, 0))
    if flap:
        shadow = Image.linear_gradient("L").rotate(90).resize((150, H))      # soft shadow right of the fold
        out.paste((0, 0, 0), (int(x), 0), shadow.point(lambda a: int(a * 0.55)))
        back = Image.blend(A.crop((max(0, int(x - flap)), 0, max(1, int(x)), H)).transpose(Image.FLIP_LEFT_RIGHT),
                           Image.new("RGB", (max(1, int(x) - max(0, int(x - flap))), H), (240, 234, 220)), 0.82)
        curl = H * 0.05 * math.sin(math.pi * e)
        _warp(out, back, [(x - flap, curl), (x, 0), (x, H), (x - flap, H - curl)], 1.0)
        ImageDraw.Draw(out).line([(x, 0), (x, H)], fill=(150, 140, 125), width=3)
    return out


def transition(kind, A, B, p):
    """The frame at progress p (0..1) of the change from picture A to picture B."""
    paper = {"paper_tear": _paper_tear, "paper_fold": _paper_fold, "paper_unfold": _paper_unfold, "page_turn": _page_turn}
    if kind in paper:
        return paper[kind](A, B, p)
    e = p * p * (3 - 2 * p)
    mid = math.sin(math.pi * p)          # 0 at both ends, 1 in the middle
    if kind == "zoom":                   # punch in through A, B settles back
        return Image.blend(zoom_frame(A, 1 + 0.45 * e), zoom_frame(B, 1 + 0.45 * (1 - e)), _c01((p - 0.3) / 0.4))
    if kind in ("whip_left", "whip_right", "slide_up"):
        out = Image.new("RGB", (W, H))
        if kind == "slide_up":           # B comes up over A
            out.paste(A, (0, int(-0.25 * H * e)))
            out.paste(B, (0, int(round(H * (1 - e)))))
            return out
        d = 1 if kind == "whip_left" else -1
        out.paste(A, (int(round(-d * W * e)), 0))
        out.paste(B, (int(round(d * W * (1 - e))), 0))
        return _smear(out, 110 * mid)
    if kind == "flash":
        return Image.blend(A if p < 0.5 else B, Image.new("RGB", (W, H), (255, 255, 255)), 0.9 * mid ** 3)
    if kind == "dip":
        return Image.blend(A if p < 0.5 else B, Image.new("RGB", (W, H), (0, 0, 0)), min(1.0, 1.25 * mid ** 2))
    base = A if p < 0.5 else B           # glitch: colour split and shifted slices
    r, g, b = base.split()
    off = int(28 * mid)
    out = Image.merge("RGB", (ImageChops.offset(r, off, 0), g, ImageChops.offset(b, -off, 0)))
    rnd = random.Random(int(p * 40) + 7)
    for _ in range(int(9 * mid)):
        y, hh = rnd.randrange(0, H - 40), rnd.randrange(8, 40)
        out.paste(ImageChops.offset(out.crop((0, y, W, y + hh)), rnd.randrange(-90, 90), 0), (0, y))
    return out


def build_video(scenes, tdir, seed=None):
    """Every picture fills the screen with a slow zoom (in, then out on the next one, by turns). At the end of its sentence it changes to the next one with a
    short transition (zoom punch, whip, flash, slide, glitch, dip; never the same twice in a row), half before and half after the sentence end."""
    import bisect
    tdir.mkdir(parents=True, exist_ok=True)
    segs, T = [], 0.0
    for sc in scenes:
        for sh, _s0, s1 in _shot_slots(sc):
            img = sh.get("image")  # (a stock clip is shown by its first picture)
            if segs and (not img or same_picture(img, segs[-1]["img"])):
                segs[-1]["t1"] = T + s1
            elif img:
                segs.append({"img": str(img), "t1": T + s1})
        T += sc["dur"]
    if not segs:
        raise RuntimeError("no picture to fly over")
    n = len(segs)
    imgs = [s["img"] for s in segs]
    rnd = random.Random(seed)
    dirs = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, 1), (1, -1), (-1, -1)]  # every side and every corner
    pos, used, cell, last = [(0.0, 0.0)], {(0, 0)}, (0, 0), None
    for k in range(n - 1):  # the next picture lies on some side of the last one, never on top of an old one and not straight back
        free = [d for d in dirs if (cell[0] + d[0], cell[1] + d[1]) not in used]
        cand = [d for d in free if last is None or (d != last and d != (-last[0], -last[1]))] or free or dirs
        d = rnd.choice(cand)
        cell, last = (cell[0] + d[0], cell[1] + d[1]), d
        used.add(cell)
        pos.append((cell[0] * PITCH_X, cell[1] * PITCH_Y))
    ex, ey = [], []  # unit vector of the move from picture k to k+1
    for k in range(n - 1):
        dx, dy = pos[k + 1][0] - pos[k][0], pos[k + 1][1] - pos[k][1]
        L = math.hypot(dx, dy)
        ex.append(dx / L)
        ey.append(dy / L)
    ex.append(ex[-1] if ex else 1.0)
    ey.append(ey[-1] if ey else 0.0)
    m = 0.036 * W  # the slow drift while resting on a picture (pixels each way)
    tb = [s["t1"] for s in segs[:-1]]  # the end of every picture's sentence
    kinds, last_kind = [], None
    for k in range(n - 1):   # every second change is a paper one
        group = PAPER if k % 2 == 0 else [x for x in TRANSITIONS if x not in PAPER]
        last_kind = rnd.choice([x for x in group if x != last_kind])
        kinds.append(last_kind)
    h = []
    for k, bt in enumerate(tb):  # half length of the glide: a little different every time, never more than a third of the shorter neighbouring sentence
        lo, hi = (tb[k - 1] if k else 0.0), (tb[k + 1] if k + 1 < len(tb) else T)
        h.append(max(0.05, min(TRANS_SEC / 2 * (2.0 if kinds[k] in PAPER else 1.0), 0.33 * min(bt - lo, hi - bt))))
    a = [0.0] + [tb[k] + h[k] for k in range(n - 1)]  # when the camera arrives at picture k
    d_ = [tb[k] - h[k] for k in range(n - 1)] + [T]   # when it leaves picture k
    vk = [2 * m / max(d_[k] - a[k], 1e-3) for k in range(n)]

    def pos_rest(k, t):  # resting on picture k: a slow drift in the direction of the next move
        s = (t - a[k]) / max(d_[k] - a[k], 1e-3)
        return pos[k][0] + ex[k] * (-m + 2 * m * s), pos[k][1] + ey[k] * (-m + 2 * m * s)

    fxs = fx_setup(FX_STATE.get("plan") or [], segs, tb, h, imgs, pos, seed) if FX_ON else []
    FX_STATE["fxs"] = fxs
    if fxs:
        log(f"edit fx: {len(fxs)} overlays are glued to their pictures")
    N = int(round(T * FPS))
    mark = ai_tag()
    CH_ = 240  # the video is rendered in pieces of 8 seconds, several at the same time

    def render_chunk(c):
        cache = {}

        def canvas_for(k):  # the sheet around picture k (used from the middle of the glide before k to the middle of the glide after k)
            if k not in cache:
                for old in [x for x in cache if abs(x - k) > 2]:
                    del cache[old]
                cache[k] = _world_canvas(k, imgs, pos)
            return cache[k]

        def scene(k, t):  # picture k at time t with its slow zoom and the overlays that belong to it or started before it
            cv, cx0, cy0 = canvas_for(k)
            fr = _flat_frame(cv, cx0, cy0, pos[k][0], pos[k][1])
            if fxs:
                fr = fx_apply(fr, [o for o in fxs if o["k"] <= k], t, pos[k][0], pos[k][1], pos)
            lo = tb[k - 1] - h[k - 1] if k else 0.0
            hi = tb[k] + h[k] if k < n - 1 else T
            q = _c01((t - lo) / max(hi - lo, 1e-3))
            return zoom_frame(fr, 1.0 + 0.07 * (q if k % 2 == 0 else 1 - q))

        def frames():
            for i in range(c * CH_, min(N, (c + 1) * CH_)):
                t = (i + 0.5) / FPS
                bi = bisect.bisect_left(tb, t)
                b = next((x for x in (bi - 1, bi) if 0 <= x < n - 1 and tb[x] - h[x] <= t <= tb[x] + h[x]), None)
                if b is not None:
                    fr_ = transition(kinds[b], scene(b, t), scene(b + 1, t), _c01((t - tb[b] + h[b]) / (2 * h[b])))
                else:
                    fr_ = scene(min(max(bisect.bisect_right(a, t) - 1, 0), n - 1), t)
                if is_ai_picture(imgs[min(bisect.bisect_right(tb, t), n - 1)]):
                    fr_.paste(mark, (int(W * 0.024), int(H * 0.952) - mark.height // 2), mark)
                yield fr_
        part = tdir / f"glide_{c:04d}.mp4"
        _pipe_encode(part, frames())
        for ov_ in fxs:  # the sprites of overlays that are long over are not needed any more
            if ov_["fn"] is not None and ov_["vis_end"] < c * CH_ / FPS - 14:
                ov_["fn"] = None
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
    log(f"video built: transitions, {n} pictures, {N / FPS:.1f}s, {max(0, n - 1)} transitions")
    try:
        fx_report(fxs)
    except Exception as e:  # noqa
        log("edit fx report failed:", str(e)[:80])
    return silent


def selftest():
    """Offline build test: fake voice (tone bursts with pauses), fake pictures. Checks the voice timeline, the flat glide, the music and the final mix."""
    np = _np()
    t0 = WORK / "selftest"
    if t0.exists():
        shutil.rmtree(t0)
    t0.mkdir(parents=True)

    def fake_synth(text, out):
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
    cols = [(200, 60, 60), (60, 160, 90), (60, 90, 200), (210, 170, 40)]  # one fake picture per sentence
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
    silent = build_video(scenes, t0 / "build", seed=1)
    r = subprocess.run(["ffmpeg", "-v", "error", "-i", str(silent), "-vf", "scale=160:90,format=gray", "-f", "rawvideo", "-"], capture_output=True)
    fr = np.frombuffer(r.stdout, np.uint8).reshape(-1, 90, 160).astype(np.float32)
    dif = np.abs(np.diff(fr, axis=0)).mean(axis=(1, 2))
    jump = max(dif[i] / max(dif[i - 1], dif[i + 1], 0.8) for i in range(1, len(dif) - 1))
    log(f"frames {len(fr)}, frame-to-frame change: median {np.median(dif):.2f}, biggest {dif.max():.2f}, sharpest jump ratio {jump:.1f}")
    assert abs(ffprobe_dur(silent) - total) < 0.1, "the video has the wrong length"
    assert jump < 3.0, f"a sudden jump in the video (ratio {jump:.1f}): the glide is not smooth"
    assert (dif < 0.02).sum() == 0, "the picture stands completely still somewhere"
    music = t0 / "music.wav"
    make_music(total, music, "mystery")
    final = t0 / "video.mp4"
    mux_final(silent, voice, music, final)
    vd = ffprobe_dur(silent)
    assert abs(vd - total) < 0.1, f"video {vd:.2f}s and voice {total:.2f}s differ"
    log(f"SELFTEST OK: {final} {ffprobe_dur(final):.1f}s (voice {total:.1f}s, video {vd:.1f}s) {final.stat().st_size / 1e6:.2f}MB, {n} sentence pictures")


if __name__ == "__main__":
    try:
        if "--fxtest" in sys.argv:
            fx_selftest()
        elif "--selftest" in sys.argv:
            selftest()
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
        if "--selftest" not in sys.argv and "--fxtest" not in sys.argv:
            notify(f"❌ Video banane mein error aaya:\n{type(exc).__name__}: {str(exc)[:700]}\n\n"
                   "GitHub → Actions mein us run ka log dekh sakte hain. Agle schedule par bot dobara koshish karega.")
        sys.exit(1)
