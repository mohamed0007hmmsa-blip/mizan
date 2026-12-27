//! Extension contract, registry and complexity extensions
//! (noisy-channel, mixed-language, glyph-drawing) for the
//! Mizan engine.
//!
//! **Responsibility.** Let future complexity features plug into
//! the engine without touching seed generation, battery fairness
//! or the unique-solution guarantee. An extension implements
//! [`extension::TaskExtension`]; the [`extension::Registry`]
//! validates the contract invariants before accepting it into a
//! strict-distinct battery. Extension batteries enforce
//! pairwise-distinct prompt+ideal **pairs only** -- weaker
//! than the core battery's separate prompt / non-empty
//! symbol-prompt / ideal / actual-seed contract within one
//! battery, so the same prompt with two ideals (or the same
//! ideal under two prompts) is not refused here. [`noise::NoiseChannel`] is the first
//! extension and the worked example of the contract;
//! [`mixed::MixedLanguage`] adds mixed-language questions with
//! separator-glyph patterns over a built-in dataset of over
//! 1000 entries plus user data files ([`dataset`]),
//! [`mosaic::Mosaic`] is the universal constructive generation
//! core (eight diverse mechanism families; noise, relational
//! and glyph/word problems mount on it),
//! [`general`] is the modality-agnostic witness-first kernel
//! future image / 3D / Blender / interactive adapters mount on,
//! [`glyph::GlyphDrawing`] adds letter-drawing compositions,
//! [`crosslingual::Crosslingual`] adds cross-lingual
//! invariance pairs: one underlying question and ideal rendered
//! as Arabic, English and German variants sharing a `pair_id`,
//! [`distort`] adds one-letter-distortion sentences,
//! [`nested`] nested-depth relational tasks, and
//! [`drawing_anticheat`] the red/blue multiplicity-floor,
//! over-budget-refusal and composed-baseline certificate
//! bounds for the drawing branches, [`relational`] dynamic
//! relational-rule tasks including
//! `break_report` ceiling analysis, and [`chained`]
//! chained-nested-v5 prototype/diagnostic layers (depth 3-6,
//! per-task random derivation coefficients, headline=false
//! until real-model evidence), and [`lang_v2`] the redesigned
//! language branches (noise/mixed/crosslingual/distort v2,
//! diagnostic/headline=false, shortcut-gated; the old language
//! families keep their names and stay labelled not-gated), and [`lang_v4`]
//! the red/blue cycle-2 language redesigns (fresh 24-entry
//! lexicon, 24 parameterized operators, 3 composed ops,
//! partial-ignore ablation gate; diagnostic/headline=false,
//! narrowed claim: binding+composition, not comprehension).
//! (The crate has 14 public modules.)
//!
//! **Depends on.** `engine-core` (the CPython-exact RNG and
//! JSON helpers) and `engine-text` (the semantic layer's
//! canonical glyph tables and JSON parser, reused — never
//! duplicated — by the glyph and dataset machinery; nothing in
//! `engine-text` depends back). Extensions are leaf machinery:
//! they receive a seed and parameters and return a task plus its
//! proven ideal; they never reach into generation, uniqueness or
//! scoring internals, so adding one cannot perturb existing
//! families, seeds or verdicts.
//!
//! **Must not.** Change existing task families or the fixed
//! ruler; an extension that cannot state and meet its uniqueness
//! obligation is rejected by registry validation, loudly.
//!
//! See `../../ARCHITECTURE.md` ("Extension contract") for the
//! full contract and `lean/NoiseChannel.lean` (under the
//! workspace root) for the proofs. Std only.
//!
//! **Empty evidence (audit 2026-12-20).**
//! `relational::break_report` on zero attempts is `no_data`
//! with NaN score/interval, never "not broken"; the fields
//! stay `f64`, and NaN is weaker than `Option` -- check
//! `status`/`attempted` before reading the score. Direct
//! callers of an extension also bypass registry validation:
//! "proven ideal" holds for tasks admitted through the
//! registry/certificate re-verification, not for any task
//! struct a caller assembles or mutates.
//!
//! **Trust boundary (audit 2026-12-20).** Extension tasks,
//! scores and certificate reports are plain data with public
//! fields (`unique`, `ideal`, `seed`, ...): a caller can
//! forge them by literal. Registry validation / certificate
//! re-verification at admission is the gate, not the flags.

#![warn(missing_docs)]

pub mod chained;
pub mod crosslingual;
pub mod dataset;
pub mod distort;
pub mod drawing_anticheat;
pub mod extension;
pub mod extension_gate;
pub mod fairness;
pub mod general;
pub mod glyph;
pub mod lang_v2;
pub mod lang_v4;
pub mod mixed;
pub mod mosaic;
pub mod nested;
pub mod noise;
pub mod relational;
