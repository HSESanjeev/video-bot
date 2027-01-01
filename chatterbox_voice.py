"""Chatterbox Multilingual V3 (Hindi) - audio GitHub runner (CPU) par hi banta hai.

make_wavs(texts, outdir) -> har text ki ek wav file.
Chatterbox alag environment (/tmp/cb) mein chalta hai, taaki bot ki libraries na bigdein.
Awaaz: env VOICE_URL (apna sample) ya repo ka voice.wav ho to wahi; warna env CB_VOICE:
  default = Chatterbox ki apni built-in awaaz
  male    = Hindi male (sample Edge "Madhur" se banta hai, bolta Chatterbox hi hai)
"""
import json
import os
import re
import subprocess
import sys
import tempfile
import urllib.request
from pathlib import Path

ENV = Path("/tmp/cb")
PY = ENV / "bin" / "python"

SPEAK = r'''
import json, re, sys, time
import torch
_load = torch.load
def _cpu_load(*a, **k):
    k.setdefault("map_location", "cpu")
    return _load(*a, **k)
torch.load = _cpu_load
import torchaudio
from chatterbox.mtl_tts import ChatterboxMultilingualTTS

job = json.load(open(sys.argv[1], encoding="utf-8"))
model = ChatterboxMultilingualTTS.from_pretrained(device="cpu", t3_model="v3")
if job["voice"]:
    model.prepare_conditionals(job["voice"], exaggeration=0.5)


def split(text, limit=300):
    """Model ek baar mein lagbhag 40 second hi bol sakta hai: lambi script andar hi andar poore vaakyon par bat-ti hai."""
    out, cur = [], ""
    for s in re.split(r"(?<=[।?!.,])\s+", text.strip()):
        for w in s.split():
            if cur and len(cur) + len(w) >= limit:
                out.append(cur)
                cur = ""
            cur = (cur + " " + w).strip()
        if len(cur) > limit * 0.6:
            out.append(cur)
            cur = ""
    return out + ([cur] if cur else [])


def say(text, exag, cfg):
    """Atka / kata hua audio dobara banta hai (3 koshish, sabse theek wala rakha jata hai)."""
    words, best = max(1, len(text.split())), None
    for attempt in range(3):
        torch.manual_seed(7 + 31 * attempt)
        wav = model.generate(text, language_id="hi", exaggeration=exag, cfg_weight=cfg)
        spw = wav.shape[1] / model.sr / words
        score = abs(spw - 0.45)
        if best is None or score < best[0]:
            best = (score, wav)
        if 0.25 <= spw <= 0.9:
            break
    return best[1]


pause = torch.zeros(1, int(model.sr * 0.2))
for text, out, exag, cfg, name in job["items"]:
    pieces, parts, t0 = split(text), [], time.time()
    for n, piece in enumerate(pieces, 1):
        parts += [say(piece, exag, cfg), pause]
        print(f"chatterbox {name} {n}/{len(pieces)} ({time.time() - t0:.0f}s)", flush=True)
    torchaudio.save(out, torch.cat(parts[:-1], dim=1), model.sr)
'''


# ---------------- ank -> Hindi shabd (sirf awaaz ke liye; screen / subtitle mein ank hi rehte hain) ----------------
_ONES = (
    "शून्य एक दो तीन चार पाँच छह सात आठ नौ दस ग्यारह बारह तेरह चौदह पंद्रह सोलह सत्रह अठारह उन्नीस "
    "बीस इक्कीस बाईस तेईस चौबीस पच्चीस छब्बीस सत्ताईस अट्ठाईस उनतीस तीस इकतीस बत्तीस तैंतीस चौंतीस पैंतीस छत्तीस सैंतीस अड़तीस उनतालीस "
    "चालीस इकतालीस बयालीस तैंतालीस चवालीस पैंतालीस छियालीस सैंतालीस अड़तालीस उनचास पचास इक्यावन बावन तिरपन चौवन पचपन छप्पन सत्तावन अट्ठावन उनसठ "
    "साठ इकसठ बासठ तिरसठ चौंसठ पैंसठ छियासठ सड़सठ अड़सठ उनहत्तर सत्तर इकहत्तर बहत्तर तिहत्तर चौहत्तर पचहत्तर छिहत्तर सतहत्तर अठहत्तर उन्यासी "
    "अस्सी इक्यासी बयासी तिरासी चौरासी पचासी छियासी सत्तासी अट्ठासी नवासी नब्बे इक्यानवे बानवे तिरानवे चौरानवे पंचानवे छियानवे सत्तानवे अट्ठानवे निन्यानवे"
).split()


def _words(n):
    if n < 100:
        return _ONES[n]
    for size, name in ((10**7, "करोड़"), (10**5, "लाख"), (1000, "हजार"), (100, "सौ")):
        if n >= size:
            head, rest = divmod(n, size)
            return f"{_words(head)} {name}" + (f" {_words(rest)}" if rest else "")


def _number(s):
    if len(s) > 9 or (len(s) > 1 and int(s[0]) == 0):  # phone / code number: ek-ek ank
        return " ".join(_ONES[int(c)] for c in s)
    n = int(s)
    if len(s) == 4 and 1100 <= n <= 1999:  # 1992 = उन्नीस सौ बानवे
        return f"{_ONES[n // 100]} सौ" + (f" {_ONES[n % 100]}" if n % 100 else "")
    return _words(n)


def _ordinal(m):
    n, end = int(m.group(1)), m.group(2)  # end: वाँ / वां / वीं / वें
    v = {"वीं": "ी", "वें": "े"}.get(end, "ा")
    special = {1: "पहल", 2: "दूसर", 3: "तीसर", 4: "चौथ", 6: "छठ"}
    return special[n] + v if n in special else _number(m.group(1)) + end


def hindi_numbers(text):
    """'2026' -> 'दो हजार छब्बीस', '2002' -> 'दो हजार दो'."""
    t = re.sub(r"(?<=\d),(?=\d{2,3}(?!\d))", "", text)  # 1,50,000 -> 150000
    t = re.sub(r"(?:₹|\bRs\.?)\s*(\d+(?:\.\d+)?)(\s*(?:हज़ार|हजार|लाख|करोड़|अरब))?", r"\1\2 रुपये", t)
    t = re.sub(r"(\d+)\s*(वीं|वें|वां|वाँ)", _ordinal, t)
    t = re.sub(r"(\d{1,2}):00(?!\d)", r"\1", t)
    t = re.sub(r"(?<!\d)(\d{4})\s*[\-–]\s*(\d{4})(?!\d)", r"\1 से \2", t)  # 2010-2015 = ... से ...
    t = re.sub(r"(?<=\d)[:/\-–](?=\d)", " ", t)  # 26/11, 10:30, 2002-2005
    t = re.sub(r"(\d)\s*%", r"\1 प्रतिशत", t)
    t = re.sub(r"(\d{2,4})s\b", r"\1", t)  # 1990s
    t = re.sub(r"(\d+)\.(\d+)", lambda m: f" {_number(m.group(1))} दशमलव " + " ".join(_ONES[int(c)] for c in m.group(2)) + " ", t)
    t = re.sub(r"\d+", lambda m: f" {_number(m.group())} ", t)
    t = re.sub(r"\s+([।?!.,])", r"\1", t)
    return " ".join(t.split())


def _sh(*args):
    subprocess.run([str(a) for a in args], check=True)


def _setup():
    if (ENV / "ready").exists():
        return
    _sh(sys.executable, "-m", "pip", "install", "-q", "uv")
    _sh("uv", "venv", "--clear", "--seed", "-p", "3.11", ENV)
    _sh("uv", "pip", "install", "-q", "-p", PY, "numpy<1.26", "setuptools<81", "wheel")
    _sh("uv", "pip", "install", "-q", "-p", PY, "--torch-backend", "cpu", "--no-build-isolation-package", "pkuseg",
        "git+https://github.com/resemble-ai/chatterbox.git")
    (ENV / "ready").touch()


MALE_TEXT = ("नमस्ते दोस्तों, आज मैं आपको एक सच्ची कहानी सुनाने जा रहा हूँ। "
             "इसे ध्यान से सुनिए, क्योंकि आगे जो हुआ, उसने सबको हैरान कर दिया।")


def _male_sample(tmp):
    import asyncio
    import edge_tts
    p = Path(tmp, "male.mp3")
    asyncio.run(edge_tts.Communicate(MALE_TEXT, "hi-IN-MadhurNeural").save(str(p)))
    return p


def _voice(tmp, choice):
    """Sample ko 24 kHz mono wav banata hai (phone ki m4a / mp3 bhi chalegi)."""
    url = os.environ.get("VOICE_URL", "").strip()
    if url:
        m = re.search(r"drive\.google\.com/(?:file/d/|open\?id=|uc\?(?:[^ ]*&)?id=)([\w-]+)", url)
        if m:
            url = f"https://drive.google.com/uc?export=download&id={m.group(1)}"
        src = Path(tmp, "voice.src")
        try:
            urllib.request.urlretrieve(url, src)
        except Exception as e:  # noqa  (link log mein na chhape)
            raise RuntimeError(f"VOICE_URL se sample download nahi hua ({type(e).__name__})") from None
    elif Path("voice.wav").exists():
        src = Path("voice.wav")
    elif choice == "male":
        src = _male_sample(tmp)
    else:
        return None  # Chatterbox ki built-in awaaz
    out = Path(tmp, "voice.wav")
    r = subprocess.run(["ffmpeg", "-v", "error", "-y", "-i", str(src), "-ac", "1", "-ar", "24000", "-t", "20", str(out)])
    if r.returncode != 0:
        raise RuntimeError("Sample audio file nahi hai: Drive link 'Anyone with the link' par hona chahiye")
    return out


def _num(name, default):
    return float(os.environ.get(name) or default)


def make_wavs(texts, outdir, log=print, choice=None, hooks=0):
    """Pehle `hooks` texts energetic andaaz mein bole jaate hain, baaki story ke andaaz mein."""
    texts = [hindi_numbers(t) for t in texts]  # model ko ank nahi, shabd milte hain
    outdir = Path(outdir)
    outdir.mkdir(parents=True, exist_ok=True)
    paths = [outdir / f"p{i:03d}.wav" for i in range(len(texts))]
    with tempfile.TemporaryDirectory() as tmp:
        choice = (choice or os.environ.get("CB_VOICE") or "default").strip().lower()
        voice = _voice(tmp, choice)
        log("Chatterbox setup (GitHub CPU)...")
        _setup()
        script, job = Path(tmp, "speak.py"), Path(tmp, "job.json")
        script.write_text(SPEAK, encoding="utf-8")
        job.write_text(json.dumps({
            "voice": str(voice) if voice else "",
            "items": [[t, str(p.resolve()),
                       _num("CB_HOOK_EXAGGERATION", 0.7) if n < hooks else _num("CB_EXAGGERATION", 0.5),
                       _num("CB_HOOK_CFG", 0.3) if n < hooks else _num("CB_CFG", 0.4),
                       "hook" if n < hooks else "story"] for n, (t, p) in enumerate(zip(texts, paths))],
        }), encoding="utf-8")
        _sh(PY, script, job)
    missing = [p.name for p in paths if not p.exists()]
    if missing:
        raise RuntimeError(f"Chatterbox audio nahi bana: {missing[:5]}")
    return paths
