# Custom-question input format

Mohamed, 2026-12-18: radical generalization — the engine accepts
ANY external question/test with a known correct answer and
converts it to a symbol-drawing task. Words, full texts, and
multi-part answers (parts with relations) are all supported, not
only a single letter/word. The seeded random generators are
unchanged; this is the external-input door.

Implementation: `engine/custom.py`
(`generate_custom_task`, `generate_custom_tasks`,
`load_custom_task`, `load_custom_tasks`, `validate_custom_spec`).
Proofs: `lean/CustomQuestions.lean`. Tests:
`tests/test_custom.py`.

## Single-answer spec

```json
{
  "question": "What is 47 + 58?",
  "answer": "105",
  "answer_type": "number",
  "candidates": ["104", "106"],
  "symbol": "+",
  "public_count": true
}
```

| key | type | required | meaning |
|---|---|---|---|
| `question` | string | yes | Asked verbatim. Must not contain the answer (leak rule below). |
| `answer` | string (or int for `number`) | yes, unless `parts` | The known correct answer. Engine-private; never in the prompt. |
| `parts` | list of part objects | alternative to `answer` | Multi-part answer, see below. Exactly one of `answer`/`parts`. |
| `answer_type` | `number` \| `word` \| `letter` \| `free_text` | yes with `answer`; default `free_text` for `parts` | Shape of the answer. `word` = one token, no spaces. `free_text` = space-separated words and/or explicit newlines (lines). |
| `width`, `height` | int 1..1000 | no | Grid size. Omitted dimension is auto-sized to the composition (answer and candidates) plus padding. Height 200 works (see scale). |
| `symbol` | single non-alphanumeric char, not `.` | no, default `+` | Body ink character in the plain grid (e.g. `=`, `#`, `*`). |
| `dot_symbol` | single char, or `null` | no, default `-` | Arabic dot ink. Must be set and distinct from `symbol` when the answer or any candidate has dotted Arabic letters, else dotted/undotted letters (ث vs س) would encode identically. It is stated in the prompt only when the answer or a candidate actually has dot ink. |
| `scale` | int 1..100 | no | Glyph scale. Default: 2 when no grid size is given; otherwise the largest scale (≤64) whose composition (answer and all candidates) fits the given dimension(s), wrapping free text at word boundaries when both dimensions are given. Explicit `height: 200` therefore gives large glyphs automatically; `height: 200, scale: 27` also works. |
| `candidates` | list | no | Alternative answers, same shape as `answer`, used for semantic classification (wrong-perfect vs correct-imperfect). Defaults: number → nearby values (±12); letter → same-script letters; word/free_text/multi-part → only the answer (wrong-perfect then cannot be distinguished — supply candidates to enable it). |
| `public_count` | bool, default `true` | no | State the exact filled-cell count in the prompt. |
| `allow_answer_in_question` | bool, default `false` | no | Explicitly permit the answer inside the question (e.g. multiple-choice recognition). The task is flagged `leak_allowed` and its uniqueness detail carries a warning: recognition, not recall/reasoning, a weaker measurement. |
| `connect` | bool, default `false` | no, parts only | Draw a straight connector segment through the gap between consecutive parts. |

Unknown keys are rejected. Missing/empty fields, wrong types
(including booleans where ints belong), and out-of-range values
are rejected with every problem listed
(`CustomSpecError.errors`).

## Multi-part answers

```json
{
  "question": "Give the capital and its country.",
  "parts": [
    {"answer": "CAIRO", "answer_type": "word", "role": "capital"},
    {"answer": "EGYPT", "answer_type": "word",
     "relation": "below", "role": "country"}
  ],
  "candidates": [["CAIRO", "SUDAN"], ["LUXOR", "EGYPT"]]
}
```

Part object keys: `answer` or `text` (exactly one),
`answer_type` (default: top-level `answer_type`, else
`free_text`; each part may differ — e.g. a number part and a
word part), `relation`, `role`.

- `relation` is the **spatial** relation to the previous part:
  `below` (default), `above`, `right`, `left`. The first part
  takes no relation. Below/above align to the previous part's
  left edge (right edge for an Arabic-first part); right/left
  align to its top edge. Parts are separated by a fixed blank
  gap (2 glyph pixels × scale), or joined by a connector with
  `"connect": true`.
- `role` is a free semantic label (e.g. `"capital"`,
  `"country"`, a causal/structural relation name). It is
  engine-private metadata, never shown to the model; the
  question text itself must make the parts' meanings clear.
  A semantic relation string in `relation` is rejected with a
  pointer to `role`.
- At least 2 parts, at most 16. Each part may itself be free
  text with spaces/newlines.
- **Joint verification of the whole**: parts are composed into
  ONE grid with one bounding box, one filled count, one private
  constraint set, and one binary verdict — never separate
  tasks. `verify_custom_answer` additionally reports per-part
  exact/cell-match diagnostics so a wrong part is located, but
  diagnostics never replace the joint verdict.
- Candidates for a multi-part answer are lists of parts with
  the **same count and relations** as the answer (candidate
  parts may be bare strings/ints, inheriting structure, or
  part objects). A candidate differing in one part, drawn
  perfectly, classifies `wrong-perfect`.
- The prompt states the layout generically ("The answer has 2
  parts composed jointly in one grid: part 2 below part 1, in
  that order") without stating any part's text.

## Free text, scripts, glyphs

- `free_text` supports space-separated words and explicit
  newlines as lines. Lines wrap at word boundaries when an
  explicit width requires it. Empty lines are rejected.
- Glyphs: digits, Latin A–Z, the Arabic isolated starter set
  (ا ب ت ث ج ح د ر س ش ص ط ع ف ق ك ل م ن ه و ي, body + dot ink),
  space, and `- + . , : ; ? ! ' " ( ) / % = < >` (punctuation
  extends the semantic table inside `custom.py` only;
  `semantic.py` is untouched). Any other character — including
  Arabic letters outside the starter set (خ ذ ز ض ظ غ ة ى …),
  diacritics, emoji — is **rejected and listed**, never
  substituted.
- Arabic tokens are laid out right-to-left internally (isolated
  forms, never mirrored). A token mixing Arabic with Latin
  letters or digits is rejected as direction-ambiguous:
  separate with spaces, a newline, or parts. A mixed line lays
  its tokens left-to-right in logical order (no full bidi
  algorithm); separate Arabic and Latin by line or part for
  clean layout. An Arabic-first line is right-aligned in the
  composition block, other lines left-aligned.
- Mixed example that works: `"سلام\nHELLO 2026"`.

## Normalization (injective on normalized forms)

Encoding is injective on normalized answers; anything that
collides after normalization is rejected as ambiguous.

- Latin letters are upper-cased (glyph table is uppercase):
  `cat` and `CAT` are the same answer; a candidate `cat` for
  answer `CAT` is rejected as duplicating the answer.
- Numbers lose a leading `+`, leading zeros, and trailing
  fractional zeros; `-0` becomes `0`. `007` vs candidate `7`
  is a duplicate. Decimals and negatives work (`-2.5`).
- Free text collapses runs of spaces/tabs to one space per
  line; newlines are kept. `A B` vs candidate `A  B` is a
  duplicate.
- Duplicate candidates, a candidate equal to the answer, and
  any answer/candidate pair whose **rendered drawings are
  identical** in the task grid are all rejected at input
  (ambiguous encoding).

## Leak rule (enforced, documented)

The answer must not appear in the question, unless
`allow_answer_in_question: true`:

- `word` / `free_text` (each part, and each line): case-
  insensitive **substring**. Answer `CAT` in "concatenate"
  leaks and is rejected.
- `number`: answer digits as a **standalone token**
  (`(?<!\d)58(?!\d)`). `58` inside `1580` is not a leak;
  `58` as an operand is.
- `letter`: standalone token (quoted counts); the letter
  inside other words is not a leak.

The generated prompt boilerplate is audited with the same rule.
If the answer collides with the instruction wording (answer
`DRAW`, `THE`, …) or with small metadata numbers, alternative
boilerplate forms are used automatically (compact/coded
prompt, lettered part names, spelled part count, no
"from 0" range; auto grid padding/offset adjusted) — the task
records `prompt_style`. What cannot be avoided is rejected
with an actionable error: an explicit grid dimension equal to
a numeric answer, or a filled count equal to the answer with
`public_count` on (change width/height/scale, or set
`public_count: false`). No ideal grid row may appear in the
prompt either. `custom_leak_check(task)` re-audits any built
task.

## Grid, prompt, scoring

- The prompt states: the question, grid width/height, allowed
  symbol(s), the exact composition bounding box, the exact
  filled count (unless `public_count: false`), the multi-part
  layout if any, and the output format (exactly `height` lines
  of exactly `width` characters, filled symbol / `.` empty).
  It never states the answer. The bounding box is the
  composition block, which may include blank glyph columns
  (e.g. trailing punctuation).
- Candidate ideals render at the answer composition's origin
  (the stated bounding box), so a wrong answer drawn perfectly
  where the prompt directs classifies `wrong-perfect` even
  when its size differs from the answer's.
- Scoring reuses `engine.verify` (binary verdict, content/form
  scores, error rates, closeness) plus semantic classification
  against candidate ideals: `correct-perfect`,
  `correct-imperfect`, `wrong-perfect`, `wrong-imperfect`,
  `undecodable`. `CustomTask` is a `SemanticTask` with
  `kind="custom"`; `task.task` is the engine `Task`.
- A finite test file is one spec object, a list of specs, or
  `{"items": [...]}` (`load_custom_tasks`); a repeated
  question with two different answers in one test is rejected.

## Uniqueness, stated exactly

Same ladder as `engine.semantic`, never claimed beyond
certification:

1. **Semantic uniqueness**: the caller asserts exactly one
   correct answer (that correctness itself is a caller premise,
   not engine-proven); glyph composition is injective on
   normalized answers and ambiguous encodings are rejected, so
   exactly one drawing is the semantically correct answer.
2. **Private-constraint uniqueness**: `Task.rules` holds the
   engine-private constraint set (exclusion cover of every
   empty cell + exact counts + minority-symbol pinning, never
   shown to the model — it would spell out the answer),
   certified per task by `propagate.prove_unique`;
   `unique=True` only when certification ran and passed.
3. **Public conditions alone** (count + bounding box + symbol)
   do **not** uniquely determine the drawing and are never
   claimed to: witness in `tests/test_custom.py`, refutation
   in `lean/CustomQuestions.lean` §4(b).

Lean (`lean/CustomQuestions.lean`) proves: any finite custom
test converts preserving the correct-answer set under injective
encoding; unique answer ⇒ unique correct drawing;
wrong-perfect ≠ correct; multi-part joint encoding injective
with relations preserved and joint correctness = partwise
correctness; private-constraint uniqueness. Refuted with
witnesses: ambiguous encoding destroys meaning; public
count+bbox insufficient; answer-in-question leak lets a copy
solver succeed (leak-freedom is what separates measurement
from copying).

## Limits

- Caller-asserted answer correctness; one correct answer per
  question (synonyms/alternative correct answers are not
  modelled — pick the canonical form, put near-misses in
  `candidates` only if they are wrong).
- Glyph coverage above; no lowercase distinction, no Arabic
  joining/shaping beyond isolated forms, no full bidi.
- Grid ≤ 1000×1000 and ≤ 1,000,000 cells; answer ≤ 500
  chars; ≤ 64 candidates; ≤ 16 parts. Certification
  (`prove_unique`) is the scaling cost at large grids;
  `certify=False` builds uncertified tasks (`unique=False`,
  never claimed certified).
