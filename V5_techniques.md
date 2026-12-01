# V5 techniques (learned from the 40-minute Eli Cohen reference)

Nothing old was removed or replaced. Everything below is added next to the existing techniques.
Switch all of it off with the Variable `V5_TECH=0`.

## 12 new overlay techniques (and the words that bring them)
| Technique | What the viewer sees | Brought by (Hindi words) / Gemini rule |
|---|---|---|
| stamp | big stamp slams on (REJECTED / SELECTED / TOP SECRET / CAUGHT / GUILTY / FAKE) | ठुकरा, खारिज, चुना, गुप्त, सीक्रेट, गिरफ्तार, पकड़ा, दोषी, नकली, फर्जी |
| clock | clock hands spin to the spoken time | "साढ़े आठ बजे", "8 बजे", घड़ी |
| counter | number counts up with its label | number >= 3 + संदेश, टेलीग्राम, बार, जासूस, सैनिक, हमले, गिरफ्तारियां ... |
| thought | thought cloud above the person | सोचा, सोचने, योजना, प्लान, तरकीब |
| hud | camera view: REC, FPS, timecode, frame corners | कैमरा, रिकॉर्डर, निगरानी, माइक्रोफोन, ट्रैकिंग |
| morse | dots and dashes that turn into the message | मोर्स, सिग्नल, ट्रांसमिशन, टेलीग्राम, रेडियो + संदेश |
| network | centre node with connected nodes, a dot flows on each line | नेटवर्क, गिरोह, संपर्क (Gemini adds the real names) |
| callout | box + arrow + name on objects in the picture | Gemini: narrator lists visible objects |
| xlist | list of things NOT done, each crossed with a red X | Gemini: "न ... न ..." sentences |
| board | pinned tags joined by a red string (clues) | Gemini: clues are collected |
| dossier | file card whose fields are typed, then stamped | Gemini: an ID / file / passport is shown |
| social | rotating subscribe / WhatsApp / Instagram / X / Facebook badge | every ~55 s, only if `SOCIAL_BADGES=1` |

Rate limits: one new device per ~8 s at most, and each kind has a minimum word gap
(stamp 150, counter 170, thought 210, clock 220, hud 260, morse 300, network 340).

## 8 new transitions (chosen from the first words of the next scene)
- clockwipe: अगले दिन, कुछ दिन बाद, साल बाद, उसी रात ...
- newsframe: अखबार, खबर, रिपोर्ट, दस्तावेज, किताब ...
- glitchtear: पकड़, गिरफ्तार, धोखा, खतरा, डर, मौत, हमला ...
- smoke: गुप्त, रात, अंधेर, खुफिया, जासूस, रहस्य ...
- diagpanels: लेकिन, मगर, दूसरी तरफ, वहीं, जबकि ...
- mosaic: सैकड़ों, हजारों, तस्वीरें, भीड़ ...
- dipwhite: बचपन, याद, सपना, अतीत ...
- bands: देश, सरकार, सेना, झंडा, राजदूत, उड़ान, जहाज ...
`V5_TRANS_SHARE` (0 to 1) = how many scene changes may use them.

## 4 new colour looks (chosen from the scene's words, ~1 scene in 4, never two in a row)
sepia (बचपन, साल पहले, years 18xx/19xx), duoteal (रात, खुफिया, निगरानी, रेडियो), duoyellow (दस्तावेज, रिपोर्ट, फाइल, बैठक), duoorange (युद्ध, हमला, सेना, विस्फोट).

## Test
`SELFTEST_V5=1 python bot.py --selftest` renders one scene per new technique, every new transition and every new look.
