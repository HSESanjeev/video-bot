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
