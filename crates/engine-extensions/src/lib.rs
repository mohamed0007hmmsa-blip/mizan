//! Extension contract, registry and complexity extensions
//! (noisy-channel, mixed-language, glyph-drawing) for the
//! Mizan engine.
//!
//! **Responsibility.** Let future complexity features plug into
//! the engine without touching seed generation, battery fairness
//! or the unique-solution guarantee. An extension implements
//! [`extension::TaskExtension`]; the [`extension::Registry`]
//! validates the contract invariants before accepting it into a
//! strict-distinct battery. [`noise::NoiseChannel`] is the first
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
//! and [`crosslingual::Crosslingual`] adds cross-lingual
//! invariance pairs: one underlying question and ideal rendered
//! as Arabic, English and German variants sharing a `pair_id`.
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
//! full contract and `lean/NoiseChannel.lean` for the proofs.
//! Std only.

#![warn(missing_docs)]

pub mod crosslingual;
pub mod dataset;
pub mod distort;
pub mod extension;
pub mod general;
pub mod glyph;
pub mod mixed;
pub mod mosaic;
pub mod nested;
pub mod noise;
pub mod relational;
