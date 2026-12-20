# engine-extensions

Extension contract, registry and complexity extensions
(noisy-channel, mixed-language, glyph-drawing) for the Mizan
engine.

An extension plugs a new complexity feature into the engine
without touching seed generation, battery fairness or the
unique-solution guarantee: it implements `TaskExtension`
(`generate(seed, params) -> task + ideal`, `score(task, answer)`,
a stated uniqueness obligation), and the `Registry` validates
the contract invariants (determinism, ideal passes, mutations
fail, probe-seed distinctness, `unique = true`) before the
extension may enter a strict-distinct battery. See
`../../ARCHITECTURE.md`, "Extension contract".

Extensions: `noise-channel` (obfuscated question, answer
re-encoded in the same noise pattern), `mixed-language`
(each question word from a different language — Arabic,
English, German — letters interleaved with separator glyph
patterns, over a built-in dataset of 1638 distinct entries
plus optional user data files), `glyph-drawing` (draw a
letter such as ي with symbols only or inside a distracting
mixed composition verified as a whole).

Std only; depends on `engine-core` (RNG + JSON helpers) and
`engine-text` (canonical glyph tables + JSON parser, reused).

Runtime std only -- proptest is the workspace's sole *direct*
external dependency, a dev-dependency of engine-verify's property
tests, never linked into the engine. Its authors offer it under
either MIT or Apache-2.0; that choice applies to proptest only,
and Mizan itself is Apache-2.0 only.
