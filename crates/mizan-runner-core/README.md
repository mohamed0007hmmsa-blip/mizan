# mizan-runner-core

Living pure rules extracted from the historical Python measurement
drivers that used to live in `runs/*.py` and `research/*.py`
(provider-failure classification, seed-selection policy, stratified
order, colour-letter permutation, plain-grid extraction/scoring,
semantic-spec CLI args, atlas precision/recall + excluded-dir walk).
The dated drivers themselves are archived outside the shipped tree
with a SHA-256 manifest; the evidence JSONL/JSON/logs stay in
`runs/` and `research/`. Differential evidence: 930/930 generated
cases matched the original Python functions before archiving.
Std-only; no provider calls and no evidence mutation. A future
measurement runner should be written fresh on these rules.
