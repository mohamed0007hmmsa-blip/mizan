# Research note — PCG/IRT concepts mapped to Mizan (2026-12-18)

Mohamed asked to learn from the internet and incorporate established
concepts. Each concept below is mapped to a concrete Mizan
feature or proof; nothing is claimed beyond what is implemented
or measured.

## PCG benchmark triad: quality / diversity / controllability

The Procedural Content Generation Benchmark evaluates generators
on quality (is the content functional?), diversity (how unique is
the output?) and controllability (does it follow user-defined
constraints?), and distinguishes the **content space** (what can
be built) from the **control space** (what parameters can be
tuned) [1][2].

| Concept | Mizan mapping |
|---|---|
| Quality | Proven-unique ideal constructed with the task; a headline task is issued only when uniqueness is certified (`unique:true`), never on hope. |
| Diversity | Seed distinctness measured and reported per battery (`distinct_ideals`, `collisions`); parameter-grid coverage proven surjective in `lean/SeedCoverage.lean`. |
| Controllability | `battery` profile config: families, sizes, contents, symbol alphabets, permutation, seed range/count, difficulty presets; unknown keys rejected loudly. |
| Content space | All drawings/tasks the generators can emit (propagation, semantic, compositional, custom). |
| Control space | The declared parameter grid (family x size x content x symbol); cardinality is the product formula, proven in Lean. |
| Exhaustive design-space enumeration | Rotation visits every covered combination within the first `|grid|` slots (proven); unhonourable combinations are excluded and listed exactly. |

## Coverage vs saturation

A benchmark saturates when its items no longer instantiate the
intended difficulty for current models; the response is a harder
successor set, not a conclusion about intelligence [3]. Mizan's
countermeasure is structural: fresh seeds make the item set
unbounded, and difficulty presets (easy/medium/hard/extreme,
monotone in size/coupling/content/permutation) let the same
fixed ruler move its operating point without changing the ruler.

## IRT difficulty + discrimination calibration

Item Response Theory separates model ability from item difficulty
`b` and discrimination `a`; a Bernoulli item carries Fisher
information `p(1-p)`, maximal at `p = 0.5` — items measure most
near the ability midpoint, and items near the ceiling/floor
resolve almost nothing [3][4]. Mizan mapping: presets are the
coarse difficulty placement; measured pass-rate bands per family
(from retest batteries) are the empirical calibration input.
Honest limit: Mizan does not yet fit IRT parameters per item;
presets + measured bands are placement, not a fitted IRT model.

## Stratified sampling for partial completion

If execution order is family-major, a partial run (quota,
outage) is a biased easy slice — observed live 2026-12-18 when
Astra's quota stopped it inside the classic families. Mizan now
interleaves the parameter grid and execution order round-robin
across families, so any prefix is a fair stratified sample.

## Contamination as hidden difficulty deflation

Contaminated items behave exactly like unrecorded difficulty
decreases; fresh mirrors/mutations expose the gap [4]. Mizan's
countermeasure: tasks are generated fresh from seeds at
measurement time, so there is no fixed item set to memorize;
symbol-permutation variants additionally break surface-form
memorization while preserving structure.

## Sources

[1] Khalifa et al., "The Procedural Content Generation
Benchmark: An Open-source Testbed for Generative Challenges in
Games", FDG 2025. https://dl.acm.org/doi/10.1145/3723498.3723794
[2] Same, open-access PDF (Univ. of Malta):
https://www.um.edu.mt/library/oar/bitstream/123456789/135741/1/the_procedural_content_generation_benchmark_an_open-source_testbed_for_generative_challenges_in_games.pdf
[3] Benchmark design / IRT calibration / saturation lifecycle:
https://github.com/abuabdurahman82/llm-systems-wiki/blob/HEAD/Evaluation-Engineering/Benchmark-Design.md
[4] Difficulty calibration, Fisher information p(1-p),
contamination as difficulty deflation:
https://scixa.com/en/article/difficulty-calibration-benchmark-design
