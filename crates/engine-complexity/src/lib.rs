//! Complexity, held-out measurement, inference, levels and planning.
//!
//! **Responsibility.** The measurement-design layer: `complexity` (creative-complexity mechanisms with measured parameters), `held_out` (specification gap as a measured number), `inference` (reverse-inference tasks), `levels` (difficulty ladder + per-model level; the ladder calls `generate_task`), `diversity` (generator entropy/coverage/concentration, duplicates/rejection, structural similarity, held-out combinations, stratified diverse batches), `planning` (non-spatial planning: text maze, blocksworld-lite), `error_patterns` (open-ended ceiling escalation past 100% + error-pattern attack design + two-model pattern comparison), `manual_tests` (user-authored tests with separate user criteria: ideal/possible answers, rubric points, score threshold bands, error-pattern comparison -- never headline), `shortcut_gate` (anti-shortcut admission gate over named cheap baselines + variant-drop audit with re-proven uniqueness), `syndrome_witness` (prime-field witness generation: unit-triangular pinning certifying a unique witness + Vandermonde syndrome checks with exact unique decoding up to floor(r/2) errors, puncture counts and weakening probes; `Puzzle` is scorer-private -- `a`/`b`/`checks` private, redacted in `Debug` -- and only `PresentedPuzzle` (`n`/`q`/`r`) is presentable, an interface split not a cryptographic boundary; K2a kill stands), `dual_witness` (dual cycle-regret witness), `unified_witness` (merged syndrome + dual cycle-regret over one witness permutation: free zeroth moment, one-check-fewer decoding, mutual puncture protection), `pcas_lc` (locked-hypothesis confirmation: commitment fingerprint, confirmation seeds provably disjoint from discovery seeds, exact-budget confirm/kill with tamper and seed-reuse rejection; versioned `LockContext` bound lock additionally binds engine/generator/family-mix/size-difficulty/seed-derivation context and rejects post-lock context substitution, legacy path legacy/unbound, no in-repo caller migrated; K6d killed literal -- pre-lock grinding is not prevented, K6a untested, K6b split verdict (literal form untestable, conditional-null simulation survived, adaptive targeting killed), K6c survived its clause), `adaptive` (dynamic difficulty staircases / ceiling finding), `adversarial` (adversarial inference-breaking search), `diagnostic` (weakness-point diagnostics), `thinking_trace` (premise-DAG / first-error / effort analysis of reasoning traces), `bayes_select` (deviation-outcome Bayesian diagnostic probe ordering behind a fail-closed kill gate; DISABLED by measured evidence, optional-experimental diagnostic mode only, headline/locked-confirmation forbidden), `infer_select` (v2 feature-conditional robust weakness inference, same kill gate, diagnostic only), `infer_kernel` (v3 compositional program-hypothesis inference with exact canonical-key row merging, disabled behind kill gate, diagnostic only), `hybrid_deviation` (41-feature penalized log-linear deviation predictor vs optimal-credit B3-fixed, behind a diagnostic gate with headline/locked-confirmation rejected unconditionally; diagnostic only, never headline). (The crate has 36 public modules; count corrected 2026-12-28 when difficulty_asymmetry was integrated, +2 in difficulty v3.)
//!
//! **Depends on.** `engine-core`, `engine-rules`, `engine-verify`, `engine-uniqueness`, `engine-text`, `engine-generation`, `engine-audit`. It sits on top of the stack by design: it composes generators (`engine-generation`, `engine-text`), proofs (`engine-uniqueness`), scoring (`engine-verify`), rule text (`engine-rules`), the audit (`engine-audit`) and core vocabulary into measurement instruments.
//!
//! **Must not.** Must NOT be depended on by anything except the CLI facade; new low-level machinery belongs in the lower crate that owns it, not here.
//!
//! See `../../ARCHITECTURE.md` for the workspace dependency
//! graph and module map. Std only.
//!
//! **Trust boundary (audit 2026-12-20, post-fixes).** Gate
//! reports, witness certificates and confirmation outcomes
//! here are plain data with public fields: a caller can
//! literal-forge `admitted`, a certificate or a confirmation
//! verdict. One exception: `syndrome_witness::Puzzle` keeps
//! `a`/`b`/`checks` private (only `PresentedPuzzle` is
//! presentable), but that is an interface split, not a
//! cryptographic boundary -- whoever holds a `Puzzle`, seed
//! or scorer-side JSON holds the witness.
//! They are evidence only when produced by the gate/witness/
//! confirmation code for that exact input; admission must
//! re-run the check, never trust a supplied report. The
//! `no_data` flags below are public fields too and equally
//! forgeable.
//!
//! **Empty evidence (audit 2026-12-20).** Empty-input reports
//! in `diversity` (distribution statistics, batch rates,
//! held-out-combination leakage) are `no_data` with NaN
//! statistics, never numeric defaults that read as measured
//! zeros; `*_opt` accessors expose the same absence as
//! `Option`. The raw fields stay `f64` for existing callers,
//! and NaN is weaker than `Option`: nothing at compile time
//! stops a consumer from averaging or comparing the NaN, so
//! check `no_data` (or use `*_opt`) before reading a number.

#![warn(missing_docs)]

pub mod adaptive;
pub mod adversarial;
pub mod agi_budget;
pub mod agi_composite;
pub mod agi_coupled;
pub mod agi_coupled2;
pub mod agi_coupled3;
pub mod agi_coupled4;
pub mod agi_coupled5;
pub mod agi_fullwork;
pub mod agi_graded;
pub mod agi_mitm;
pub mod agi_necessity;
pub mod agi_parsework;
pub mod agi_thinwork;
pub mod agi_thinwork2;
pub mod algebraic_cert_v11;
pub mod bayes_select;
pub mod complexity;
pub mod composite_lock_v10;
pub mod diagnostic;
pub mod difficulty_asymmetry;
pub mod difficulty_floor_v3;
pub mod diversity;
pub mod dual_witness;
pub mod error_patterns;
pub mod exact_cover_planning;
pub mod graph_iso_v8;
pub mod held_out;
pub mod hybrid_deviation;
pub mod infer_kernel;
pub mod infer_select;
pub mod inference;
pub mod levels;
pub mod manual_tests;
pub mod mq_hfe_v12;
pub mod mq_hfe_v13;
pub mod pcas_lc;
pub mod planning;
pub mod rule_induct_v7;
pub mod seq_erase_v4;
pub mod shortcut_gate;
pub mod syndrome_decoding_v9;
pub mod syndrome_witness;
pub mod thinking_trace;
pub mod unified_witness;
