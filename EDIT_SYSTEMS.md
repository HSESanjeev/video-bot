# Edit systems of bot.py (catalog + how to add a new one)

Every editing effect of the video is ONE "edit system" registered in `bot.py` (section **EDIT SYSTEMS REGISTRY**, just above `build_video_scroll`).
`python3 bot.py --systems` prints the live catalog. Overlay systems run in ORDER (lower = drawn first) on every frame.

## Layers (ORDER numbers)
10 picture motion · 20 characters · 30 camera / transitions · 40 colour & light · 50 information overlays (year slider, date) · 60 text call-outs (source cards, labels, speech bubbles) · 70 branding

## Catalog
| order | name | layer | when it shows | switch |
|---|---|---|---|---|
| 10 | flat_scroll (built-in) | motion | every change of picture | ES_FLAT_SCROLL |
| 20 | characters (built-in) | characters | every sentence whose picture has a main character with cut-outs (Gemini plans poses, move, size, depth, appear / leave) | ES_CHARACTERS |
| 50 | year_slider | overlay | a spoken sentence contains a year 1500-2049 (+ day / month if said); ~4-6 s from the sentence start; min ES_YEAR_GAP s apart (12); max ES_YEAR_MAX per video (8) | ES_YEAR_SLIDER |
| 60 | name_tag | callout | a spoken sentence says the name of a cast character (Devanagari or Latin, full or first name): first time ever, and again after ES_NAME_AGAIN s (45); ~3.4 s from the moment the name is said; min 2.5 s apart; max ES_NAME_MAX (12) | ES_NAME_TAG |

### year_slider (reference c43090fe, ~362 s "19 JULY 1985", ~390 s)
Dark gradient strip at the bottom -> white line draws itself from the left -> decade ticks (1970s 1980s 1990s ...) fade in and the scale scrolls from the previous year (or 42 years earlier) until a white dot stops on the exact year -> label ("19 JULY 1985") pops over the dot on a stem -> fade out.

### name_tag (reference c43090fe, ~63-68 s 'JAGDISH SINGH', 'SUMITRA'; ~189 s 'Dr. Stevenson' badge)
Big bold white capitals with an orange edge and shadow on two lines (first name / surname); type-on reveal left to right while it slides in; placed beside the character (the side where the character is not) at face height, or low-left when no cut-out is on the picture; fades out. Needs the cast list (name_en / name_hi from the visual bible).

## Protocol for a future chat ("add the X system of this reference video")
1. Look at the reference video (contact sheets, then dense 4-5 fps frames around the moment). Describe how it appears, animates, stays and leaves.
2. Choose NAME (snake_case), ORDER/LAYER and a WHEN rule in plain words (what in the script or timeline triggers it).
3. Write a class with `plan(ctx)` (events from the script; ctx = sents [(t0, t1, text)], dur, rnd) and `draw(fr, t, ev)`, decorate with `@edit_system(name, order, layer, when, desc, source)`.
4. Add `ES_<NAME>` to daily.yml, add a row here, run `python3 bot.py --selftest` (it plans and draws every system once), make a preview mp4.
5. Do not edit build_video_scroll: it already calls `es_plan()` once and `es_apply()` per frame.

Switch off: `ES_<NAME>=0`, `EDIT_SYSTEMS_OFF=a,b`, or `EDIT_SYSTEMS=0` (all overlay systems).

## Built (all registered with @edit_system; `python3 bot.py --systems` prints the truthful catalog)
| order | name | when it shows |
|---|---|---|
| 30 | desk_collage | photo / evidence words -> dark wooden desk with a document page and torn photos |
| 30 | map_route | distance (km) or place words -> realistic 3-D tilted satellite map (AI satellite picture on server, procedural fallback); the talked-about area in full colour, the rest dark grey; 3-D place name, portrait pin, yellow tag, curved arrow |
| 12 | picture_wipe | every ~4th picture change, 3 kinds in turn: wooden post crossing the screen, page curl, grey torn paper sheet sweeping across (all from the reference) |
| 30 | newspaper_headline | newspaper / news words -> spinning newspaper with headline |
| 40 | colour_mood | always; grade chosen from the story's mood words (horror / tense / sad / happy / neutral, flashback sepia, death word = B&W flash then colour) |
| 41 | horror_fx | only horror / tense stories: fear words -> red pulse, fog, shake, glitch |
| 50 | person_badge | named person (डॉक्टर अनिल वर्मा...) -> AI-made real portrait photo (ES_PERSON_PORTRAIT=0 for silhouette) + blue name label |
| 60 | source_card, document_highlight, speech_bubble, impact_text, caption_strip | source / document (full-screen page + yellow highlighter) / short quote / shock word or "!" / long quote or "लिखा" |
Overlays share screen regions (bottom, top, mid, right, full) via ctx["busy"]: two never overlap in the same region. Backup before this step: /home/claude/bot_before_14sys.py.

Camera moves (push-in, close-up push, dutch, hand-held, whip, glitch cut, paper-tear / page-flip wipes ...) were built once and removed on request; the code is kept in /home/claude/bot_with_camfx.py of that session.


All overlay looks were matched against frames of c43090fe (source card = grey strip + white torn piece with red underline; caption = no box, blue progress line + blue word highlight; impact = black brush band; bubble = small cream comic bubble). Backup before this match: /home/claude/bot_before_refmatch.py

social_branding (subscribe / follow stickers) was REMOVED on the user's request. source_card now has 3 looks that rotate: two torn pieces bottom-left, tilted note top-right with yellow highlighter, orange label + white text on a dark fade.


## Round 3 (all remaining overlays of the reference) + the DIRECTOR
To add a new overlay later: add it with @edit_system, give it plan/draw/sample, register its regions with _free/_take, and put it into _FULL_SYS or _CALL_PRIO so the director controls it.

| 58 | quote_big | dramatic short quote (death / days count) -> huge white caps on the free side of the picture, numbers in orange; other quotes stay speech_bubble |
| 56 | double_exposure | past life / soul / possession words -> a ghostly mirrored second face fades in over the picture (teal, screen blend) |
| 57 | selective_colour | feeling words (रोई, घबरा, सहम, हैरान ...) -> picture goes black-and-white, only the person stays in colour |
| 58 | red_poster | violent / horror words -> posterised black-and-white subject with a deep red glow behind |
| 59 | circle_gallery | "पहले ... अब नहीं", "कभी नहीं" -> three round photos with glowing red X on a darkened right side |
| 56 | newspaper_collage | study / research / book words -> old-newspaper collage: torn page with Source heading + highlighter and a tilted photo |
| 61 | halftone_vignette | memory / dream words -> halftone dots, melted blurred edges, faded warm colour |
| 60 | speech_bubble | every 2nd bubble is the big hand-drawn one (broken outline) |
| 60 | source_card | 7 looks now: + tall tilted note on the right, cream torn strip along the bottom, orange bar on the left |

Picture realism: all AI pictures get the "real smartphone photo" prompt and, after generation, a phone-camera finish (sensor grain, mild oversharpening, tiny vignette, JPEG softness) - PHONE_LOOK=0 turns the finish off.
Character cut-outs are bigger now: sizes tiny 0.62 / small 0.68 / medium 0.76 / large 0.84 / huge 0.90 of the screen height (CHAR_HEIGHT default 0.76).
