//! Customizable task/difficulty profiles and stratified battery
//! generation (Mohamed order 2026-12-18).
//!
//! The user declares the desired task kinds and difficulty; the
//! engine rotates deterministically through **every** combination
//! of the declared parameter grid (family x size x content x
//! symbol alphabet), assigning fresh seeds, so all possibilities
//! inside the chosen question format are hosted by the engine and
//! visited in turn. Execution order is stratified (round-robin
//! across families) so any partial run is a fair sample.
//!
//! Coverage boundary, stated exactly: combinations the engine
//! cannot honour (irregular+multi, combined-family+single) are
//! excluded from the grid by construction and reported in
//! `excluded_combinations`; every remaining combination is
//! generated when `count >= grid size` (proven in
//! `lean/SeedCoverage.lean` for the rotation model; generation
//! itself can still fail to certify a seed, in which case the
//! slot is retried with offset seeds and the actual seed is
//! recorded — see the certificate gate below).
//!
//! Distinctness guarantee (Mohamed order 2026-12-18): strict
//! mode is the default. A candidate task is accepted only when
//! its prompt, its non-empty symbol prompt, its ideal rows and
//! its actual seed are each, separately, new — so the same
//! prompt with a different ideal and the same ideal under a
//! different prompt are both duplicates (2026-12-20 audit: the
//! prompt half was previously checked only inside the combined
//! prompt+ideal key, which let an identical prompt with a
//! different ideal through). Duplicates advance the seed
//! deterministically (`seed+1, seed+2, ...`) and are counted in
//! `seeds_skipped`. Therefore an emitted strict battery is
//! pairwise distinct in prompt and in ideal by construction, at
//! any size. With `strict_distinct: false` (profile key or
//! `--allow-collisions`) there is no distinctness guarantee at
//! all; the output JSON says so in `distinctness_guarantee` and
//! counts the duplicates (`collisions`, `prompt_collisions`)
//! instead of hiding them. The honest boundary is exhaustion:
//! a finite task space cannot supply more distinct tasks than it
//! contains (pigeonhole), so after `max_attempts_per_slot`
//! rejected candidates the battery fails loudly instead of
//! emitting a collision. Proven in `lean/SeedDistinctness.lean`.
//! The optional `grid_index` seed encoding additionally derives
//! the parameter combination from the seed itself
//! (`grid[seed % grid_size]`); with `count <= grid_size` distinct
//! consecutive seeds then give distinct parameter combinations
//! by construction.
//!
//! Cross-battery distinctness (2026-12-20): the guarantee
//! above is within one emitted battery. Two separately
//! generated batteries from the same or overlapping seed range
//! repeat tasks task-for-task (reproduced: 6/6 identical
//! prompt+ideal at the same seed_start, 4/6 shared at an
//! overlapping one) — train/test leakage strict mode alone
//! cannot see. The opt-in `seen_set_file` profile key closes
//! it: prior task fingerprints (SHA-256 over prompt, symbol
//! prompt and ideal, each also hashed separately so the same
//! prompt with a different ideal and the same ideal under a
//! different prompt are both refused, exactly as in strict
//! mode) are loaded before generation, matching candidates
//! are rejected and the seed advances, and the emitted
//! battery's fingerprints are appended only after every gate
//! passes. A corrupted seen file fails loudly before any
//! generation and is never rewritten; a missing or empty file
//! is an empty prior set (created on success), and the output
//! JSON always states the prior/rejected/appended counts —
//! or, with no seen file, that cross-battery dedup is absent.
//! Single-writer assumption: concurrent runs sharing one seen
//! file are not locked against each other.
//!
//! Unique-ideal certificate gate (Mohamed order 2026-12-19, no
//! exceptions): a battery **never** emits an entry that is not
//! generated and whose retained core task does not re-prove its
//! unique-ideal certificate from its own rules and ideal
//! (`engine_uniqueness::uniqueness::verify_task_certificate`).
//! The `unique` flag and method label are claims checked
//! against that re-proof, never evidence by themselves; a bare
//! flag, an empty/construction-only method, a missing retained
//! task, or a prompt/method that does not bind to the retained
//! task is rejected. This holds in
//! strict and non-strict mode alike: `strict_distinct` relaxes
//! only distinctness, never certification. A non-certified
//! candidate is retried with offset seeds where the seed can
//! change the task (propagation, semantic, compositional; any
//! family under `grid_index`, where the seed also moves the
//! combination); where it cannot (a `custom` spec under slot
//! encoding — the seed does not change the spec), generation
//! fails with a loud `Err` instead of emitting the uncertified
//! task or silently substituting another spec. Exhausting the
//! bounded retries is likewise a loud `Err`. Admission is
//! re-checked on every entry at emission, so no code path can
//! smuggle an uncertified entry into an emitted battery.
//!
//! Shortcut gate (2026-12-21, mandatory, no opt-out): admission
//! additionally requires resisting the named cheap baselines
//! (`engine_complexity::shortcut_gate`). Propagation families,
//! whose rules are printed in the prompt and correspondence-
//! checked, must pass the full 13-baseline gate; a cheap-solved
//! candidate advances the seed deterministically like an
//! uncertified one and is counted in `gate_rejected_shortcut`.
//! Semantic/compositional/custom entries carry PRIVATE
//! constraints as their retained rules (never printed), so the
//! nine rule-reading baselines would have privileged access
//! (measured: `greedy` solves 30/30 semantic and 30/30
//! compositional tasks by reading private pins); those families
//! are gated only by the four prompt-visible fill baselines and
//! labelled partial in every entry's `shortcut_gate` field and
//! in `gate_issued_partial`. Exhausting attempts is a loud
//! shortfall error, never ungated filling. The gate bounds only
//! the named cheap class; it is not a difficulty or validity
//! proof.

use engine_complexity::complexity::permute_task;
use engine_complexity::shortcut_gate::{fill_baseline_violations, gate_task};
use engine_core::blocks::is_valid_token;
use engine_core::json_str;
use engine_generation::drawing::{
    generate_propagation_task, PropagationOptions, PROPAGATION_FAMILIES,
};
use engine_text::compositional::{generate_compositional_task, CompositionalOptions};
use engine_text::custom::{generate_custom_task, JsonValue};
use engine_text::prompt_ast::check_correspondence;
use engine_text::semantic::{
    arabic_glyphs, generate_arithmetic_task, generate_glyph_task, generate_word_task, plain_rows,
    SemanticOptions, SemanticTask,
};
use engine_text::textgen;
use engine_uniqueness::uniqueness::{verify_task_certificate, CONFIRMED_UNIQUENESS_METHODS};
use std::collections::{HashMap, HashSet};

/// Families beyond the propagation set that a profile may name.
pub const EXTRA_FAMILIES: [&str; 3] = ["semantic", "compositional", "custom"];

/// A user-declared task/difficulty profile.
#[derive(Debug, Clone)]
pub struct BatteryProfile {
    /// Preset name the profile came from, if any.
    pub preset: Option<String>,
    /// Task families to rotate through.
    pub families: Vec<String>,
    /// Grid sizes (square) to rotate through.
    pub sizes: Vec<usize>,
    /// Content modes: any of "single", "multi".
    pub contents: Vec<String>,
    /// Symbol alphabets (single drawing symbols) to rotate through.
    pub symbols: Vec<String>,
    /// Apply symbol/colour permutation variants to propagation tasks.
    pub permutation: bool,
    /// First seed; slot `i` starts from `seed_start + i`.
    pub seed_start: u64,
    /// Number of tasks in the battery.
    pub count: usize,
    /// Custom-question specs, rotated when family "custom" is used.
    pub custom_specs: Vec<JsonValue>,
    /// Strict-distinct mode (default true): reject any candidate
    /// whose prompt, non-empty symbol prompt, ideal rows or
    /// actual seed duplicates an accepted entry (each checked
    /// separately), advancing the seed deterministically.
    /// Emitted batteries are then pairwise distinct in prompt
    /// and in ideal by construction; exhaustion is a loud
    /// error, never a silently emitted collision. Setting this
    /// false removes the guarantee entirely; the output JSON
    /// then carries `distinctness_guarantee: "none: ..."` plus
    /// duplicate counts.
    pub strict_distinct: bool,
    /// Seed encoding: "slot" (combo rotates by slot, seed =
    /// seed_start+slot) or "grid_index" (combo = grid[seed %
    /// grid_size], so distinct seeds give distinct parameter
    /// combinations when count <= grid_size).
    pub seed_encoding: String,
    /// Bounded candidate attempts per slot before declaring the
    /// slot exhausted: in strict mode the distinct-task space,
    /// in either mode the search for a certified-unique task.
    pub max_attempts_per_slot: usize,
    /// Opt-in cross-battery seen-set file (profile key
    /// `seen_set_file`). When set, fingerprints of tasks
    /// emitted by earlier batteries are loaded from this file
    /// before generation; a candidate whose prompt, non-empty
    /// symbol prompt, ideal, or combined prompt+ideal
    /// fingerprint matches a prior entry is rejected (seed
    /// advances, counted in `cross_battery_rejected`), and the
    /// emitted battery's fingerprints are appended after all
    /// gates pass. This applies in strict and non-strict mode
    /// alike: opting in is an explicit leakage guard, and
    /// `strict_distinct: false` relaxes only within-battery
    /// distinctness. `None` (the default) is the historical
    /// behaviour — no cross-battery dedup — and the output
    /// JSON says so in `distinctness_guarantee`.
    pub seen_set_file: Option<String>,
    /// Headline mode (2026-12-22 fairness fix, gap 3): a
    /// headline battery may not use the public default seed
    /// stream. Requires a secret large `seed_start`
    /// (>= 2^63, supplied out-of-band, never the default 1),
    /// a mandatory `seen_set_file`, and strict distinctness.
    /// Slot seeds are derived by SHA-256 from the secret, and
    /// the emitted battery carries a hash commitment and a
    /// canary (manifest only, never in a prompt) so the secret
    /// can be revealed after the run and checked against the
    /// commitment published before it. Default false:
    /// diagnostic batteries keep the historical stream and
    /// are labelled non-headline in the output.
    pub headline: bool,
}

impl Default for BatteryProfile {
    fn default() -> Self {
        BatteryProfile {
            preset: None,
            families: vec!["symmetry".into(), "tiling".into(), "irregular".into()],
            sizes: vec![25],
            contents: vec!["single".into()],
            symbols: vec!["+".into()],
            permutation: false,
            seed_start: 1,
            count: 12,
            custom_specs: Vec::new(),
            strict_distinct: true,
            seed_encoding: "slot".into(),
            max_attempts_per_slot: 4096,
            seen_set_file: None,
            headline: false,
        }
    }
}

impl BatteryProfile {
    /// Difficulty presets, monotone in size, coupling and content.
    pub fn preset(name: &str) -> Result<BatteryProfile, String> {
        let mut p = BatteryProfile {
            preset: Some(name.to_string()),
            ..Default::default()
        };
        match name {
            "easy" => {
                p.families = vec![
                    "symmetry".into(),
                    "tiling".into(),
                    "pyramid".into(),
                    "irregular".into(),
                ];
                p.sizes = vec![13, 17];
                p.contents = vec!["single".into()];
            }
            "medium" => {
                p.families = vec![
                    "symmetry".into(),
                    "tiling".into(),
                    "pyramid".into(),
                    "irregular".into(),
                    "semantic".into(),
                ];
                p.sizes = vec![25, 33];
                p.contents = vec!["single".into(), "multi".into()];
                p.symbols = vec!["+".into(), "#".into()];
            }
            "hard" => {
                p.families = PROPAGATION_FAMILIES
                    .iter()
                    .map(|s| s.to_string())
                    .chain(["semantic".into(), "compositional".into()])
                    .collect();
                p.sizes = vec![33, 41];
                p.contents = vec!["multi".into()];
                // NOTE: "=" is a canonical-text delimiter, not a valid
                // propagation block token (semantic/compositional map
                // it to internal "eq"); presets use "%" instead.
                p.symbols = vec!["+".into(), "#".into(), "%".into()];
                p.permutation = true;
            }
            "extreme" => {
                p.families = PROPAGATION_FAMILIES
                    .iter()
                    .map(|s| s.to_string())
                    .chain(["semantic".into(), "compositional".into()])
                    .collect();
                p.sizes = vec![41, 50];
                p.contents = vec!["multi".into()];
                p.symbols = vec!["+".into(), "#".into(), "%".into(), "-".into()];
                p.permutation = true;
            }
            other => {
                return Err(format!(
                    "unknown preset {other:?} (easy|medium|hard|extreme)"
                ))
            }
        }
        Ok(p)
    }

    /// Parse a profile from JSON text. Unknown keys are rejected:
    /// a mistyped difficulty field must never silently fall back.
    pub fn from_json(text: &str) -> Result<BatteryProfile, String> {
        let v = JsonValue::parse(text).map_err(|e| format!("invalid profile JSON: {e}"))?;
        let pairs = match &v {
            JsonValue::Obj(pairs) => pairs.clone(),
            _ => return Err("profile must be a JSON object".into()),
        };
        let mut p = match v.get("preset").and_then(|x| x.as_str()) {
            Some(name) => BatteryProfile::preset(name)?,
            None => BatteryProfile::default(),
        };
        for (k, val) in &pairs {
            match k.as_str() {
                "preset" => {}
                "families" => p.families = str_list(val, k)?,
                "sizes" => {
                    p.sizes = int_list(val, k)?
                        .into_iter()
                        .map(|n| {
                            usize::try_from(n).map_err(|_| "sizes must be positive".to_string())
                        })
                        .collect::<Result<_, _>>()?
                }
                "contents" => p.contents = str_list(val, k)?,
                "symbols" => p.symbols = str_list(val, k)?,
                "permutation" => {
                    p.permutation = match val {
                        JsonValue::Bool(b) => *b,
                        _ => return Err("permutation must be a boolean".into()),
                    }
                }
                "seed_start" => p.seed_start = uint(val, k)?,
                "count" => {
                    p.count =
                        usize::try_from(uint(val, k)?).map_err(|_| "count too large".to_string())?
                }
                "custom_specs" => match val {
                    JsonValue::Arr(items) => p.custom_specs = items.clone(),
                    _ => return Err("custom_specs must be an array".into()),
                },
                "strict_distinct" => {
                    p.strict_distinct = match val {
                        JsonValue::Bool(b) => *b,
                        _ => return Err("strict_distinct must be a boolean".into()),
                    }
                }
                "seed_encoding" => {
                    p.seed_encoding = val
                        .as_str()
                        .ok_or("seed_encoding must be a string")?
                        .to_string()
                }
                "max_attempts_per_slot" => {
                    p.max_attempts_per_slot = usize::try_from(uint(val, k)?)
                        .map_err(|_| "max_attempts_per_slot too large".to_string())?
                }
                "seen_set_file" => {
                    p.seen_set_file = match val {
                        JsonValue::Null => None,
                        JsonValue::Str(s) => Some(s.clone()),
                        _ => return Err("seen_set_file must be a string path or null".into()),
                    }
                }
                "headline" => {
                    p.headline = match val {
                        JsonValue::Bool(b) => *b,
                        _ => return Err("headline must be a boolean".into()),
                    }
                }
                other => return Err(format!("unknown profile key {other:?}")),
            }
        }
        p.validate()?;
        Ok(p)
    }

    /// Validate the declared parameter space.
    pub fn validate(&self) -> Result<(), String> {
        if self.families.is_empty()
            || self.sizes.is_empty()
            || self.contents.is_empty()
            || self.symbols.is_empty()
        {
            return Err("families/sizes/contents/symbols must be non-empty".into());
        }
        for f in &self.families {
            if !PROPAGATION_FAMILIES.contains(&f.as_str()) && !EXTRA_FAMILIES.contains(&f.as_str())
            {
                return Err(format!("unknown family {f:?}"));
            }
        }
        for c in &self.contents {
            if c != "single" && c != "multi" {
                return Err(format!("unknown content {c:?} (single|multi)"));
            }
        }
        // Symbol alphabets: one non-'.' character each. Canonical
        // delimiters (= , : ; |) are plain-grid symbols only:
        // semantic/compositional map them to internal tokens
        // ("eq", "comma", ...), but propagation blocks reject them
        // (Block token validation), so a profile mixing them with
        // propagation families is an explicit error, never a panic.
        let has_propagation = self
            .families
            .iter()
            .any(|f| PROPAGATION_FAMILIES.contains(&f.as_str()));
        for s in &self.symbols {
            if s.chars().count() != 1 || s == "." || s.chars().any(char::is_whitespace) {
                return Err(format!(
                    "symbol {s:?} must be one non-'.' non-whitespace character"
                ));
            }
            if !is_valid_token(s) {
                if has_propagation {
                    return Err(format!(
                        "symbol {s:?} is a canonical-text delimiter and cannot be a propagation block token; delimiter symbols are only supported for semantic/compositional families"
                    ));
                }
                if !matches!(s.as_str(), "=" | "," | ":" | ";" | "|") {
                    return Err(format!("symbol {s:?} cannot be an engine token"));
                }
            }
        }
        if self.sizes.iter().any(|&s| s < 3) {
            return Err("sizes must be >= 3".into());
        }
        if self.count == 0 {
            return Err("count must be >= 1".into());
        }
        if self.seed_encoding != "slot" && self.seed_encoding != "grid_index" {
            return Err(format!(
                "unknown seed_encoding {:?} (slot|grid_index)",
                self.seed_encoding
            ));
        }
        if self.max_attempts_per_slot == 0 {
            return Err("max_attempts_per_slot must be >= 1".into());
        }
        if let Some(path) = &self.seen_set_file {
            if path.is_empty() {
                return Err("seen_set_file must be a non-empty path".into());
            }
        }
        if self.headline {
            if self.seed_start < (1u64 << 63) {
                return Err(
                    "headline battery requires a secret large seed_start >= 2^63 \
                     supplied out-of-band; the public default seed stream is \
                     diagnostic-only and publicly reproducible before the run"
                        .into(),
                );
            }
            if self.seen_set_file.is_none() {
                return Err("headline battery requires seen_set_file (mandatory \
                     cross-battery seen-set); without it separately generated \
                     batteries may repeat tasks"
                    .into());
            }
            if !self.strict_distinct {
                return Err("headline battery requires strict_distinct".into());
            }
            // Gap 4: partially-gated families (semantic/
            // compositional/custom, 4 of 13 baselines) are
            // excluded from headline, labelled partial in
            // diagnostic output, never merged into a full claim.
            if let Some(f) = self
                .families
                .iter()
                .find(|f| EXTRA_FAMILIES.contains(&f.as_str()))
            {
                return Err(format!(
                    "headline battery excludes partially-gated family {f:?} \
                     (4 of 13 cheap baselines); run it diagnostic-labelled \
                     partial, never as headline"
                ));
            }
        }
        if self.families.iter().any(|f| f == "custom") && self.custom_specs.is_empty() {
            return Err("family 'custom' requires custom_specs".into());
        }
        Ok(())
    }

    /// The full declared parameter grid minus combinations the
    /// engine cannot honour. Returns (covered, excluded).
    pub fn parameter_grid(&self) -> (Vec<ParamCombo>, Vec<String>) {
        let mut covered = Vec::new();
        let mut excluded = Vec::new();
        for family in &self.families {
            for &size in &self.sizes {
                for content in &self.contents {
                    for symbol in &self.symbols {
                        let combo = ParamCombo {
                            family: family.clone(),
                            size,
                            content: content.clone(),
                            symbol: symbol.clone(),
                        };
                        if combo.is_honourable() {
                            covered.push(combo);
                        } else {
                            excluded.push(combo.describe());
                        }
                    }
                }
            }
        }
        (covered, excluded)
    }

    /// Difficulty score of the declared parameters (for preset
    /// monotonicity checks): size, coupling, content, permutation.
    pub fn difficulty_score(&self) -> usize {
        let combined = self
            .families
            .iter()
            .filter(|f| f.contains('_') || *f == "semantic" || *f == "compositional")
            .count();
        self.sizes.iter().max().copied().unwrap_or(0)
            + 10 * combined
            + if self.contents.iter().any(|c| c == "multi") {
                15
            } else {
                0
            }
            + if self.permutation { 10 } else { 0 }
            + self.symbols.len()
    }
}

fn str_list(v: &JsonValue, key: &str) -> Result<Vec<String>, String> {
    match v {
        JsonValue::Arr(items) => items
            .iter()
            .map(|i| {
                i.as_str()
                    .map(|s| s.to_string())
                    .ok_or_else(|| format!("{key} must be an array of strings"))
            })
            .collect(),
        _ => Err(format!("{key} must be an array of strings")),
    }
}

fn int_list(v: &JsonValue, key: &str) -> Result<Vec<i64>, String> {
    match v {
        JsonValue::Arr(items) => items
            .iter()
            .map(|i| match i {
                JsonValue::Int(s) => s
                    .parse::<i64>()
                    .map_err(|_| format!("{key} entries must be integers")),
                _ => Err(format!("{key} entries must be integers")),
            })
            .collect(),
        _ => Err(format!("{key} must be an array of integers")),
    }
}

fn uint(v: &JsonValue, key: &str) -> Result<u64, String> {
    match v {
        JsonValue::Int(s) => s
            .parse::<u64>()
            .map_err(|_| format!("{key} must be a non-negative integer")),
        _ => Err(format!("{key} must be a non-negative integer")),
    }
}

/// One point in the declared parameter grid.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ParamCombo {
    /// Task family.
    pub family: String,
    /// Square grid size.
    pub size: usize,
    /// Content mode.
    pub content: String,
    /// Drawing symbol.
    pub symbol: String,
}

impl ParamCombo {
    /// Whether the engine can honour this combination.
    pub fn is_honourable(&self) -> bool {
        !(self.family == "irregular" && self.content == "multi")
            && !(matches!(
                self.family.as_str(),
                "symmetry_tiling" | "symmetry_irregular"
            ) && self.content == "single")
    }

    fn describe(&self) -> String {
        format!(
            "{}/{}/{}/{}",
            self.family, self.size, self.content, self.symbol
        )
    }
}

/// One generated battery entry, in stratified execution order.
#[derive(Debug, Clone)]
pub struct BatteryEntry {
    /// Execution order index (stratified).
    pub order: usize,
    /// Slot index before stratification.
    pub slot: usize,
    /// Actual seed used (after any uniqueness retries).
    pub seed: u64,
    /// Parameter combination this slot covers.
    pub combo: ParamCombo,
    /// Whether a task was generated. Always true in an emitted
    /// battery (certificate gate); false only on a rejected
    /// candidate inside generation.
    pub generated: bool,
    /// Proven-unique flag of the issued task. Always true in an
    /// emitted battery (certificate gate, no exceptions).
    pub unique: bool,
    /// Certificate method under which uniqueness was proven
    /// (the task's `uniqueness_method`): one of `propagation`,
    /// `exhaustive`, `propagation(private-constraints)` in any
    /// emitted battery; empty only on a rejected candidate.
    pub certificate_method: String,
    /// Prompt sent to the model.
    pub prompt: String,
    /// Symbol-format prompt when applicable.
    pub prompt_symbol: String,
    /// Ideal rows (engine-private).
    pub ideal_rows: Vec<String>,
    /// Index of this entry's combination in the stratified grid.
    pub combo_index: usize,
    /// Seed originally requested for this slot.
    pub requested_seed: u64,
    /// Candidate seeds rejected before this entry was accepted
    /// (duplicates in strict mode; uncertified candidates in
    /// either mode).
    pub seeds_skipped: usize,
    /// Deterministic FNV-1a hash of prompt + ideal rows.
    pub task_hash: String,
    /// Retained core task whose rules+ideal carry the
    /// certificate. Admission re-proves uniqueness from this
    /// task; `None` only on a rejected/ungenerated candidate.
    /// Never serialized (it contains the ideal and private
    /// constraints).
    pub certificate_task: Option<engine_core::program::Task>,
}

impl BatteryEntry {
    fn to_json(&self) -> String {
        let rows: Vec<String> = self.ideal_rows.iter().map(|r| json_str(r)).collect();
        format!(
            "{{\"schema_version\": 2, \"order\": {}, \"slot\": {}, \"seed\": {}, \"requested_seed\": {}, \"seeds_skipped\": {}, \"combo_index\": {}, \"task_hash\": {}, \"family\": {}, \"size\": {}, \"content\": {}, \"symbol\": {}, \"generated\": {}, \"unique\": {}, \"certificate_method\": {}, \"certificate_kind\": {}, \"checker_id\": \"engine-uniqueness-v1\", \"answer_domain\": \"grid-rows\", \"equivalence\": \"exact-ideal\", \"prompt\": {}, \"prompt_symbol\": {}, \"ideal_rows\": [{}], \"shortcut_gate\": {}}}",
            self.order, self.slot, self.seed, self.requested_seed, self.seeds_skipped,
            self.combo_index, json_str(&self.task_hash), json_str(&self.combo.family),
            self.combo.size,
            json_str(&self.combo.content), json_str(&self.combo.symbol), self.generated,
            self.unique, json_str(&self.certificate_method),
            json_str(if self.certificate_method == "exhaustive" {
                "exhaustive"
            } else {
                "propagation"
            }),
            json_str(&self.prompt), json_str(&self.prompt_symbol), rows.join(", "),
            json_str(if EXTRA_FAMILIES.contains(&self.combo.family.as_str()) {
                "partial:4-prompt-visible-fill-baselines-admitted;rule-reading-baselines-not-applicable-private-constraints"
            } else {
                "full:13-cheap-baselines-admitted"
            })
        )
    }
}

/// A generated battery plus its coverage/distinctness accounting.
#[derive(Debug)]
pub struct Battery {
    /// Entries in stratified execution order.
    pub entries: Vec<BatteryEntry>,
    /// Covered parameter-grid size.
    pub grid_size: usize,
    /// Excluded (unhonourable) combinations.
    pub excluded: Vec<String>,
    /// Distinct ideal drawings among generated entries.
    pub distinct_ideals: usize,
    /// Generated entries whose ideal duplicates an earlier one.
    pub collisions: usize,
    /// Whether strict-distinct mode produced this battery.
    pub strict_distinct: bool,
    /// Seed encoding used ("slot" or "grid_index").
    pub seed_encoding: String,
    /// Candidate seeds examined in total (accepted + skipped).
    pub seeds_consumed: usize,
    /// Candidate seeds rejected as duplicates, ungenerated, or
    /// without a proven-unique certificate.
    pub seeds_skipped: usize,
    /// Distinct prompt+ideal tasks among generated entries.
    pub distinct_tasks: usize,
    /// Distinct prompts among generated entries. Equals the
    /// entry count in strict mode; below it exactly when a
    /// prompt was emitted more than once (non-strict only).
    pub distinct_prompts: usize,
    /// Generated entries whose prompt duplicates an earlier one.
    pub prompt_collisions: usize,
    /// Distinct non-empty symbol prompts among generated
    /// entries (families without a symbol prompt contribute
    /// none; the empty string is not a prompt).
    pub distinct_prompt_symbols: usize,
    /// Generated entries whose non-empty symbol prompt
    /// duplicates an earlier one.
    pub prompt_symbol_collisions: usize,
    /// Cross-battery seen-set file used, if opted in.
    pub cross_battery_seen_file: Option<String>,
    /// Distinct prior task fingerprints loaded from the seen
    /// file (0 when no file was opted into, or it was
    /// missing/empty).
    pub cross_battery_prior: usize,
    /// Candidates rejected because their prompt, symbol
    /// prompt, ideal or combined fingerprint matched a prior
    /// battery's task in the seen file.
    pub cross_battery_rejected: usize,
    /// New fingerprint lines appended to the seen file for
    /// this battery (distinct within the battery and against
    /// the prior set; 0 when not opted in).
    pub cross_battery_appended: usize,
    /// Candidates examined by the shortcut/certificate gates
    /// (internal propagation offset attempts included).
    /// Identity: `gate_candidates == entries.len() +
    /// gate_rejected_shortcut + gate_rejected_other`.
    pub gate_candidates: usize,
    /// Candidates rejected because a cheap baseline solved
    /// them exactly (full gate, or fill gate for extra
    /// families).
    pub gate_rejected_shortcut: usize,
    /// Candidates rejected for every other reason
    /// (ungenerated, uncertified, duplicate, cross-battery,
    /// reserved combination/seed).
    pub gate_rejected_other: usize,
    /// Issued entries that passed the full 13-baseline gate
    /// (propagation families).
    pub gate_issued_full: usize,
    /// Issued entries gated only by the four prompt-visible
    /// fill baselines (semantic/compositional/custom; their
    /// retained rules are private constraints).
    pub gate_issued_partial: usize,
    /// Headline mode produced this battery (gap-3 protocol).
    pub headline: bool,
    /// SHA-256 commitment to the secret seed stream, published
    /// before the run and checked against the revealed secret
    /// after it. `None` for diagnostic batteries.
    pub seed_commitment: Option<String>,
    /// Canary string for the manifest only (never in a prompt):
    /// if it ever appears in training data or a reply, the
    /// battery leaked. `None` for diagnostic batteries.
    pub canary: Option<String>,
}

impl Battery {
    /// Serialize the battery as one JSON object. Additive
    /// fields (2026-12-20): `distinct_prompts`,
    /// `prompt_collisions`, `distinct_prompt_symbols`,
    /// `prompt_symbol_collisions`, and `distinctness_guarantee`,
    /// which states in words whether pairwise prompt/ideal
    /// distinctness is guaranteed (strict) or absent
    /// (`strict_distinct: false`), so a disabled guarantee is
    /// loud in the output, not just a boolean a reader can miss.
    /// Cross-battery fields (2026-12-20, additive, schema stays
    /// 2): `cross_battery_seen_file`, `cross_battery_prior`,
    /// `cross_battery_rejected`, `cross_battery_appended`, and
    /// the guarantee text now also states whether cross-battery
    /// dedup ran or is absent.
    pub fn to_json(&self, profile: &BatteryProfile) -> String {
        let entries: Vec<String> = self.entries.iter().map(|e| e.to_json()).collect();
        let excluded: Vec<String> = self.excluded.iter().map(|e| json_str(e)).collect();
        let within = if self.strict_distinct {
            "strict: prompts, non-empty prompt_symbols, ideals and actual seeds are pairwise distinct"
        } else {
            "none: strict_distinct=false, duplicate prompts and ideals are allowed and only counted in collisions/prompt_collisions"
        };
        let guarantee = match &self.cross_battery_seen_file {
            Some(path) => format!(
                "{within}; cross-battery: candidates matching a prior prompt, \
                 prompt_symbol, ideal or combined prompt+ideal fingerprint in \
                 seen_set_file {path:?} were rejected (prior={}, rejected={}, \
                 appended={})",
                self.cross_battery_prior, self.cross_battery_rejected, self.cross_battery_appended
            ),
            None => format!(
                "{within}; cross-battery: none (no seen_set_file; separately \
                 generated batteries may share identical prompt+ideal tasks)"
            ),
        };
        format!(
            "{{\"schema_version\": 2, \"preset\": {}, \"count\": {}, \"grid_size\": {}, \"excluded_combinations\": [{}], \"strict_distinct\": {}, \"distinctness_guarantee\": {}, \"cross_battery_seen_file\": {}, \"cross_battery_prior\": {}, \"cross_battery_rejected\": {}, \"cross_battery_appended\": {}, \"seed_encoding\": {}, \"seeds_consumed\": {}, \"seeds_skipped\": {}, \"distinct_tasks\": {}, \"distinct_prompts\": {}, \"prompt_collisions\": {}, \"distinct_prompt_symbols\": {}, \"prompt_symbol_collisions\": {}, \"distinct_ideals\": {}, \"collisions\": {}, \"gate_candidates\": {}, \"gate_rejected_shortcut\": {}, \"gate_rejected_other\": {}, \"gate_issued_full\": {}, \"gate_issued_partial\": {}, \"headline\": {}, \"seed_commitment\": {}, \"canary\": {}, \"shortcut_gate_guarantee\": {}, \"entries\": [{}]}}",
            profile.preset.as_deref().map(json_str).unwrap_or_else(|| "null".into()),
            self.entries.len(), self.grid_size, excluded.join(", "),
            self.strict_distinct, json_str(&guarantee),
            self.cross_battery_seen_file.as_deref().map(json_str).unwrap_or_else(|| "null".into()),
            self.cross_battery_prior, self.cross_battery_rejected,
            self.cross_battery_appended,
            json_str(&self.seed_encoding),
            self.seeds_consumed, self.seeds_skipped, self.distinct_tasks,
            self.distinct_prompts, self.prompt_collisions,
            self.distinct_prompt_symbols, self.prompt_symbol_collisions,
            self.distinct_ideals, self.collisions,
            self.gate_candidates, self.gate_rejected_shortcut,
            self.gate_rejected_other, self.gate_issued_full,
            self.gate_issued_partial,
            self.headline,
            self.seed_commitment.as_deref().map(json_str).unwrap_or_else(|| "null".into()),
            self.canary.as_deref().map(json_str).unwrap_or_else(|| "null".into()),
            json_str("mandatory: propagation entries passed the full 13-cheap-baseline shortcut gate at candidate admission and again at emission; semantic/compositional/custom entries passed only the 4 prompt-visible fill baselines because their retained rules are private constraints (rule-reading baselines not applicable); cheap-solved candidates advanced the seed and are counted in gate_rejected_shortcut; shortfall is a loud error, never ungated filling"),
            entries.join(", ")
        )
    }
}

/// Stratified execution order: round-robin across families so any
/// prefix is a fair sample of families/difficulties.
pub fn stratified_order<T: Clone>(items: &[T], family_of: impl Fn(&T) -> &str) -> Vec<T> {
    let mut families: Vec<&str> = Vec::new();
    for it in items {
        let f = family_of(it);
        if !families.contains(&f) {
            families.push(f);
        }
    }
    let mut out = Vec::with_capacity(items.len());
    let mut taken = vec![false; items.len()];
    let mut round = 0usize;
    while out.len() < items.len() {
        for fam in &families {
            let mut seen = 0usize;
            for (i, it) in items.iter().enumerate() {
                if family_of(it) == *fam {
                    if seen == round && !taken[i] {
                        taken[i] = true;
                        out.push(it.clone());
                    }
                    seen += 1;
                }
            }
        }
        round += 1;
    }
    out
}

/// Certificate methods under which a battery family may issue
/// a proven-unique verdict: propagation families prove by
/// forced propagation or exhaustive counting
/// (`engine-uniqueness` report methods); semantic,
/// compositional, and custom tasks prove by forced propagation
/// over the private constraints that pin the ideal. Any other
/// method string (`""`, `"unproven"`, `"not-unique"`,
/// `"*-construction"`, …) accompanies `unique == false` in the
/// generators, so a `unique == true` entry carrying one is a
/// forged or corrupted claim, not a certificate.
pub const CERTIFICATE_METHODS: [&str; 3] = CONFIRMED_UNIQUENESS_METHODS;

/// The hard admission gate, applied to every candidate and
/// re-applied to every entry at emission: generated, proven
/// unique, and carrying a recognised certificate method.
/// There is no mode, family, or profile flag that bypasses it.
fn admit_entry(e: &BatteryEntry) -> Result<(), String> {
    if !e.generated {
        return Err(format!(
            "certificate gate: slot {} family {:?} seed {} was not generated; \
             a battery emits only generated, proven-unique tasks",
            e.slot, e.combo.family, e.seed
        ));
    }
    if !e.unique {
        return Err(format!(
            "certificate gate: slot {} family {:?} seed {} is not proven unique \
             (unique=false, certificate_method={:?}); refusing to emit an \
             uncertified measurement task",
            e.slot, e.combo.family, e.seed, e.certificate_method
        ));
    }
    if !CERTIFICATE_METHODS.contains(&e.certificate_method.as_str()) {
        return Err(format!(
            "certificate gate: slot {} family {:?} seed {} claims unique=true \
             under unrecognised certificate_method={:?} (recognised: {}); \
             a unique flag without a certificate is not admitted",
            e.slot,
            e.combo.family,
            e.seed,
            e.certificate_method,
            CERTIFICATE_METHODS.join(", ")
        ));
    }
    let Some(task) = &e.certificate_task else {
        return Err(format!(
            "certificate gate: slot {} family {:?} seed {} carries no retained              certificate task; a flag/method claim alone is not admitted",
            e.slot, e.combo.family, e.seed
        ));
    };
    if task.unique != e.unique
        || task.uniqueness_method != e.certificate_method
        || task.prompt != e.prompt
    {
        return Err(format!(
            "certificate gate: slot {} family {:?} seed {} entry does not bind              to its retained certificate task (unique/method/prompt mismatch)",
            e.slot, e.combo.family, e.seed
        ));
    }
    verify_task_certificate(task).map_err(|err| {
        format!(
            "certificate gate: slot {} family {:?} seed {} certificate              re-verification failed: {err}",
            e.slot, e.combo.family, e.seed
        )
    })?;
    // Audit 2026-12-20: the gate bound unique/method/prompt to
    // the certificate task but not the other model-facing /
    // scored fields. An entry whose `ideal_rows` diverged from
    // the certified ideal (scoring against a different answer
    // than the one proven unique), whose `prompt_symbol`
    // stated anything at all (wrong form, TASK/SEED leak), or
    // whose prompt was empty (correspondence treats a stored
    // empty prompt as vacuously equal) passed admission.
    // Bind every emitted field to the retained task.
    let bind_err = |what: &str| {
        format!(
            "certificate gate: slot {} family {:?} seed {} entry does not bind              to its retained certificate task ({what})",
            e.slot, e.combo.family, e.seed
        )
    };
    if e.prompt.trim().is_empty() {
        return Err(bind_err("empty prompt"));
    }
    for text in [&e.prompt, &e.prompt_symbol] {
        let lowered = text.to_lowercase();
        if text.contains("TASK ")
            || text.contains("SEED ")
            || lowered.contains("seed:")
            || lowered.contains("seed =")
            || (task.task_id.len() >= 8 && text.contains(&task.task_id))
        {
            return Err(bind_err("prompt leaks TASK/SEED bookkeeping"));
        }
    }
    if EXTRA_FAMILIES.contains(&e.combo.family.as_str()) {
        if !e.prompt_symbol.is_empty() {
            return Err(bind_err(
                "extra-family entry carries an unbound prompt_symbol",
            ));
        }
    } else if e.prompt_symbol != textgen::prompt_symbol(task) {
        return Err(bind_err("prompt_symbol mismatch"));
    }
    if matches!(e.combo.family.as_str(), "semantic" | "compositional") {
        // Plain-symbol rows: the internal symbol mapping is
        // not retained in the certificate task, so bind shape
        // and filled positions exactly (the ink pattern is
        // the certified ideal's; symbols are display-mapped).
        let shape_ok = e.ideal_rows.len() == task.height
            && e.ideal_rows
                .iter()
                .all(|row| row.chars().count() == task.width);
        let ink_ok = shape_ok
            && e.ideal_rows.iter().enumerate().all(|(y, row)| {
                row.chars().enumerate().all(|(x, ch)| {
                    let filled = task
                        .ideal
                        .cells
                        .get(y)
                        .and_then(|r| r.get(x))
                        .is_some_and(|c| c.is_some());
                    (ch != '.') == filled
                })
            });
        if !ink_ok || task.ideal.n_filled() == 0 {
            return Err(bind_err("ideal_rows ink pattern mismatch"));
        }
    } else if e.ideal_rows != task.ideal.rows_as_text() {
        return Err(bind_err("ideal_rows mismatch"));
    }
    if !EXTRA_FAMILIES.contains(&e.combo.family.as_str()) {
        let correspondence = check_correspondence(task);
        if !correspondence.passed() {
            return Err(format!(
                "prompt correspondence gate: slot {} family {:?} seed {} printed prompt does not exactly state scored rules: mismatches={:?} gaps={:?}",
                e.slot,
                e.combo.family,
                e.seed,
                correspondence.mismatches,
                correspondence.gaps.iter().map(|g| g.label()).collect::<Vec<_>>()
            ));
        }
        // Mandatory shortcut gate (2026-12-21): the printed
        // prompt states these rules, so every cheap baseline is
        // prompt-visible information only. A candidate any of
        // the 13 named baselines solves exactly is rejected;
        // the caller advances the seed deterministically and
        // counts it. No profile flag disables this.
        let gate = gate_task(task);
        if !gate.admitted {
            return Err(format!(
                "shortcut gate: slot {} family {:?} seed {} rejected by the mandatory 13-cheap-baseline gate (violations={:?}, uniqueness_broken_by={:?}, no_data={}); refusing to emit a cheap-solved measurement task",
                e.slot, e.combo.family, e.seed, gate.violations,
                gate.uniqueness_broken_by, gate.no_data
            ));
        }
    } else {
        // Extra families: retained rules are private
        // constraints, never printed, so rule-reading baselines
        // would be privileged (greedy solves 30/30 semantic and
        // 30/30 compositional tasks from private pins,
        // measured 2026-12-21). Only the four prompt-visible
        // fill baselines gate these entries; the partial label
        // is carried in the entry JSON and gate_issued_partial.
        let violations = fill_baseline_violations(task);
        if !violations.is_empty() {
            return Err(format!(
                "shortcut gate (partial, fill baselines): slot {} family {:?} seed {} ideal is reproduced by prompt-visible fill baseline(s) {:?}; refusing to emit a degenerate measurement task",
                e.slot, e.combo.family, e.seed, violations
            ));
        }
    }
    Ok(())
}

/// SplitMix64 stream: a good 64-bit mix, so consecutive seeds
/// give decorrelated draws. The old semantic branch switched on
/// `seed % 3` and indexed the word pool by the same `seed % 3`,
/// which made the glyph branch always 'ي' and the word branch
/// always "PROOF" (K4 enumeration, 2026-12-20: 36 semantic
/// tasks, 16 distinct prompts, 60 exact-duplicate pairs). Every
/// semantic choice below is an independent draw from this
/// stream instead of a correlated residue.
///
/// FAIRNESS NOTE: this changes which semantic task a given
/// battery seed produces versus the uploaded version, so old
/// semantic scores are not directly comparable seed-for-seed
/// with new ones. That is intended (the old mapping was the
/// bug); other families are untouched.
struct SemanticRng(u64);

impl SemanticRng {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// Uniform draw in `0..n` (multiply-high, no modulo bias).
    fn below(&mut self, n: usize) -> usize {
        debug_assert!(n > 0);
        ((self.next_u64() as u128 * n as u128) >> 64) as usize
    }
}

/// Word pool for semantic word tasks: Latin words of 3-8
/// letters and Arabic words of 3-5 letters, every character in
/// the generator's glyph tables (checked by test). Selection is
/// banded by composed pixel width against the combo size (see
/// `semantic_task_for_combo`), so larger combos draw longer
/// words. 203 words in total; each size band holds >= 50.
const SEMANTIC_WORD_POOL: &[&str] = &[
    // Latin, 3 letters.
    "SUN",
    "MAP",
    "KEY",
    "ARC",
    "DOT",
    "ROW",
    "SUM",
    "SET",
    "ORB",
    "FOX",
    "ELM",
    "OAK",
    "OWL",
    // Latin, 4 letters.
    "GRID",
    "RULE",
    "OPAL",
    "JADE",
    "ONYX",
    "RUBY",
    "SAGE",
    "MINT",
    "FERN",
    "PINE",
    "WAVE",
    "TIDE",
    "DUNE",
    "CAVE",
    "LAKE",
    "STAR",
    "MOON",
    "WIND",
    "RAIN",
    "SNOW",
    "LEAF",
    "HAWK",
    "LYNX",
    "WOLF",
    "BEAR",
    "LION",
    // Latin, 5 letters.
    "MIZAN",
    "PROOF",
    "LOGIC",
    "RIVER",
    "OCEAN",
    "COMET",
    "ORBIT",
    "LUNAR",
    "SOLAR",
    "TULIP",
    "LOTUS",
    "MAPLE",
    "CEDAR",
    "BIRCH",
    "ASPEN",
    "HAZEL",
    "AMBER",
    "CORAL",
    "PEARL",
    "STONE",
    "CLOUD",
    "FLAME",
    "FROST",
    "EMBER",
    "THORN",
    "BLOOM",
    "GROVE",
    "CLIFF",
    "SHORE",
    "COAST",
    "FIELD",
    "LIGHT",
    "SHADE",
    "PRISM",
    "AXIOM",
    "LEMMA",
    "TIGER",
    "ZEBRA",
    "HORSE",
    "CAMEL",
    "LLAMA",
    "EAGLE",
    "QUILL",
    // Latin, 6 letters.
    "SYMBOL",
    "ENGINE",
    "VECTOR",
    "MATRIX",
    "LETTER",
    "NUMBER",
    "SIGNAL",
    "PUZZLE",
    "RHYTHM",
    "CIPHER",
    "ORACLE",
    "SQUARE",
    "CIRCLE",
    "SPIRAL",
    "BRIDGE",
    "CASTLE",
    "HARBOR",
    "MEADOW",
    "FOREST",
    "DESERT",
    "ISLAND",
    "PLANET",
    "ZENITH",
    "QUARTZ",
    "VELVET",
    "WILLOW",
    "BAMBOO",
    "CACTUS",
    "INDIGO",
    "VIOLET",
    "ALPACA",
    "FALCON",
    // Latin, 7 letters.
    "PATTERN",
    "MIRROR",
    "FRACTAL",
    "PYRAMID",
    "LANTERN",
    "COMPASS",
    "DIAMOND",
    "CRYSTAL",
    "JOURNEY",
    "MYSTERY",
    "BALANCE",
    "HARMONY",
    "ECLIPSE",
    "HORIZON",
    "VALLEY",
    "BUFFALO",
    "GAZELLE",
    "DOLPHIN",
    "PENGUIN",
    "OCTOPUS",
    "GIRAFFE",
    "LEOPARD",
    "CHEETAH",
    "PANTHER",
    "THEOREM",
    "RAINBOW",
    "THUNDER",
    "FIREFLY",
    // Latin, 8 letters.
    "GEOMETRY",
    "SYMMETRY",
    "SEQUENCE",
    "INFINITE",
    "RELATION",
    "CONSTANT",
    "VARIABLE",
    "FUNCTION",
    "TRIANGLE",
    "MOUNTAIN",
    "NOTEBOOK",
    "DAYLIGHT",
    "MIDNIGHT",
    "UMBRELLA",
    "ELEPHANT",
    "KANGAROO",
    "ANTELOPE",
    "TORTOISE",
    "SEAHORSE",
    "STARFISH",
    "SEASHELL",
    // Arabic, 3 letters (isolated forms from the glyph table).
    "نور",
    "قلم",
    "شمس",
    "بحر",
    "علم",
    "فكر",
    "حلم",
    "رسم",
    "درس",
    "وقت",
    "ليل",
    "نهر",
    "جبل",
    "صبر",
    "قمر",
    "بيت",
    "باب",
    "دار",
    "نار",
    "حجر",
    "شجر",
    "ورق",
    "سيف",
    "لون",
    "صوت",
    "سفر",
    "كتب",
    // Arabic, 4 letters.
    "سلام",
    "كتاب",
    "كلام",
    "مجلس",
    "مسجد",
    "معبد",
    "مكتب",
    // Arabic, 5 letters.
    "حكايه",
    "روايه",
    "بدايه",
    "نهايه",
    "كتابه",
    "مدرسه",
];

/// Composed pixel size of `text` at scale 1 with the semantic
/// generator's spacing of 1: Arabic glyphs are 7x9, Latin and
/// digit glyphs 5x7 (see `engine_text::semantic` tables).
fn semantic_text_px_dims(text: &str) -> (usize, usize) {
    let arabic = arabic_glyphs();
    let mut width = 0usize;
    let mut height = 0usize;
    for (i, ch) in text.chars().enumerate() {
        let (w, h) = if arabic.iter().any(|a| a.starts_with(ch)) {
            (7, 9)
        } else {
            (5, 7)
        };
        width += w + usize::from(i > 0);
        height = height.max(h);
    }
    (width, height)
}

/// Scale and grid for a semantic answer text under a combo
/// size. `SemanticOptions` supports symbol, scale, width and
/// height (it has no content field, so combo content does not
/// enter semantic generation). The grid is exactly
/// `size x size` whenever the composed text fits at some scale
/// in 1..=3 with the default padding of 2, choosing the
/// largest such scale; when the text is too wide/tall even at
/// scale 1 (a long word or a 4-digit product at a small size,
/// which the generator would otherwise reject rather than
/// clip), that dimension grows to fit and the other stays at
/// `size`. The grid never shrinks below the declared size.
fn semantic_scale_and_grid(text: &str, size: usize) -> (usize, usize, usize) {
    let (px_w, px_h) = semantic_text_px_dims(text);
    let scale = (1..=3)
        .rev()
        .find(|s| px_w * s + 4 <= size && px_h * s + 4 <= size)
        .unwrap_or(1);
    (
        scale,
        size.max(px_w * scale + 4),
        size.max(px_h * scale + 4),
    )
}

/// One semantic battery task, diversified by seed.
///
/// The stream is seeded from the seed mixed with the honoured
/// combo parameters (size, symbol), so the same seed under a
/// different size/symbol is a different draw, and the same
/// (seed, size, symbol) always reproduces the same task.
/// Kind (arithmetic / glyph / word) and every parameter are
/// independent draws:
/// - arithmetic: operator from {+, -, *}, operands 10..=99
///   (subtraction ordered so the result is non-negative, as
///   the generator requires): 20295 distinct prompts.
/// - glyph: the generator's alphabetic glyph pool, Arabic
///   isolated forms (22) + Latin A-Z (26) = 48. Digits and
///   '+'/'-' have glyphs but are not letters; the generator
///   names non-Arabic glyphs "the letter ..." and candidates
///   them against A-Z, so they are not drawn here.
/// - word: `SEMANTIC_WORD_POOL` (203), banded by composed
///   pixel width against the combo size so word length grows
///   with the declared size.
///
/// The prompt and ideal are the generator's own (prompt/ideal
/// correspondence and the unique-ideal certificate flow are
/// unchanged). A generated candidate can still be rejected by
/// the generator's leak check (an arithmetic result that
/// coincides with a grid dimension, bounding-box coordinate or
/// filled-cell count stated in the prompt); that rejection
/// advances the same deterministic stream, bounded, instead of
/// failing the whole battery.
fn semantic_task_for_combo(combo: &ParamCombo, seed: u64) -> Result<SemanticTask, String> {
    let mut rng = SemanticRng(seed ^ 0x6d69_7a61_6e2d_7365); // "mizan-se"
    rng.0 ^= (combo.size as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    for b in combo.symbol.bytes() {
        rng.0 = rng.next_u64() ^ u64::from(b);
    }
    // Content has no SemanticOptions field, but it must still enter
    // the draw: otherwise single/multi slots at the same seed, size
    // and symbol generate the identical semantic task (K4 post-fix
    // rerun: exactly 1 duplicate pair in 240, from this cause).
    for b in combo.content.bytes() {
        rng.0 = rng.next_u64() ^ u64::from(b).wrapping_mul(0x0101_0101_0101_0101);
    }
    let glyph_pool: Vec<String> = arabic_glyphs()
        .iter()
        .map(|s| s.to_string())
        .chain(('A'..='Z').map(|c| c.to_string()))
        .collect();
    // Word-length band by composed pixel width for this size.
    let (word_px_lo, word_px_hi) = match combo.size {
        0..=17 => (0, 23),
        18..=25 => (24, 31),
        26..=33 => (29, 37),
        34..=41 => (35, 43),
        _ => (39, 47),
    };
    let word_pool: Vec<&str> = SEMANTIC_WORD_POOL
        .iter()
        .copied()
        .filter(|w| {
            let px = semantic_text_px_dims(w).0;
            (word_px_lo..=word_px_hi).contains(&px)
        })
        .collect();
    debug_assert!(!word_pool.is_empty());
    let mut last_err = String::new();
    for _attempt in 0..64 {
        let (answer_text, make): (String, SemanticMake) = match rng.below(3) {
            0 => {
                let op = ["+", "-", "*"][rng.below(3)];
                let mut a = 10 + rng.below(90) as i64;
                let mut b = 10 + rng.below(90) as i64;
                if op == "-" && b > a {
                    std::mem::swap(&mut a, &mut b);
                }
                let result = match op {
                    "+" => a + b,
                    "-" => a - b,
                    _ => a * b,
                };
                (result.to_string(), SemanticMake::Arithmetic(a, b, op))
            }
            1 => {
                let ch = glyph_pool[rng.below(glyph_pool.len())].clone();
                (ch.clone(), SemanticMake::Glyph(ch))
            }
            _ => {
                let word = word_pool[rng.below(word_pool.len())];
                (word.to_string(), SemanticMake::Word(word))
            }
        };
        let (scale, width, height) = semantic_scale_and_grid(&answer_text, combo.size);
        // Glyph tasks default to dot symbol "-"; when the combo
        // symbol is itself "-" (the extreme preset includes it),
        // body and dots would be indistinguishable in both the
        // prompt and the ideal, so the dot symbol moves to "+".
        // Semantic audit 2026-12-20: 118 of 1440 sampled tasks
        // (every glyph task drawn under symbol "-") collided.
        let dot_symbol = match &make {
            SemanticMake::Glyph(_) if combo.symbol == "-" => Some(Some("+".to_string())),
            _ => None,
        };
        let opts = SemanticOptions {
            symbol: Some(combo.symbol.clone()),
            dot_symbol,
            seed,
            scale: Some(scale),
            width: Some(width),
            height: Some(height),
            ..Default::default()
        };
        let made = match &make {
            SemanticMake::Arithmetic(a, b, op) => generate_arithmetic_task(*a, *b, op, &opts),
            SemanticMake::Glyph(ch) => generate_glyph_task(ch, &opts),
            SemanticMake::Word(word) => generate_word_task(word, &opts),
        };
        match made {
            Ok(sem) => return Ok(sem),
            Err(e) => last_err = e,
        }
    }
    Err(format!(
        "semantic generation failed for seed {seed} after 64 deterministic draws: {last_err}"
    ))
}

/// Which semantic generator to call, with its drawn parameters.
enum SemanticMake {
    Arithmetic(i64, i64, &'static str),
    Glyph(String),
    Word(&'static str),
}

/// Internal candidate accounting from one `generate_slot`
/// call: every internal propagation offset attempt is a
/// candidate, classified shortcut/other when rejected.
/// `returned_counted` is true only when the returned entry is
/// the exhausted ungenerated base whose attempts are already
/// fully counted here, so the caller must not count it again.
#[derive(Default)]
struct SlotGateStats {
    candidates: usize,
    rejected_shortcut: usize,
    rejected_other: usize,
    returned_counted: bool,
    /// Returned entry was already admitted inside the slot
    /// (propagation success): the caller need not re-run the
    /// certificate+shortcut gates on it. Emission still
    /// re-admits every entry, so no safety is lost.
    returned_admitted: bool,
}

fn generate_slot(
    profile: &BatteryProfile,
    combo: &ParamCombo,
    seed: u64,
    slot: usize,
) -> Result<(BatteryEntry, SlotGateStats), String> {
    let base = BatteryEntry {
        order: 0,
        slot,
        seed,
        combo: combo.clone(),
        generated: false,
        unique: false,
        certificate_method: String::new(),
        prompt: String::new(),
        prompt_symbol: String::new(),
        ideal_rows: Vec::new(),
        combo_index: 0,
        requested_seed: seed,
        seeds_skipped: 0,
        task_hash: String::new(),
        certificate_task: None,
    };
    match combo.family.as_str() {
        "semantic" => {
            // Seed-diversified kind/parameters, size and symbol
            // honoured; see `semantic_task_for_combo` (including
            // the fairness note: semantic prompts for a given
            // seed change versus the uploaded version).
            let sem = semantic_task_for_combo(combo, seed)?;
            Ok((
                BatteryEntry {
                    generated: true,
                    unique: sem.task.unique,
                    certificate_method: sem.task.uniqueness_method.clone(),
                    prompt: sem.prompt().to_string(),
                    ideal_rows: plain_rows(&sem),
                    certificate_task: Some(sem.task.clone()),
                    ..base
                },
                SlotGateStats::default(),
            ))
        }
        "compositional" => {
            let opts = CompositionalOptions {
                symbols: Some(vec![combo.symbol.clone()]),
                ..Default::default()
            };
            let comp = generate_compositional_task(seed, &opts)?;
            Ok((
                BatteryEntry {
                    generated: true,
                    unique: comp.task.unique,
                    certificate_method: comp.task.uniqueness_method.clone(),
                    prompt: comp.prompt().to_string(),
                    ideal_rows: comp.plain_rows(),
                    certificate_task: Some(comp.task.clone()),
                    ..base
                },
                SlotGateStats::default(),
            ))
        }
        "custom" => {
            let spec = &profile.custom_specs[slot % profile.custom_specs.len()];
            let custom = generate_custom_task(spec, true, 2)
                .map_err(|e| format!("custom spec error: {e:?}"))?;
            Ok((
                BatteryEntry {
                    generated: true,
                    unique: custom.task.unique,
                    certificate_method: custom.task.uniqueness_method.clone(),
                    prompt: custom.task.prompt.clone(),
                    ideal_rows: custom.task.ideal.rows_as_text(),
                    certificate_task: Some(custom.task.clone()),
                    ..base
                },
                SlotGateStats::default(),
            ))
        }
        family => {
            // Retry offset seeds until a certified-unique task
            // closes (bounded). A generated but uncertified task
            // (unique=false, or a unique claim without a
            // recognised certificate method — including after
            // permutation) is a rejected candidate, never an
            // emitted entry; exhausting the offsets returns the
            // ungenerated base candidate for the caller's own
            // seed retry / loud error.
            let mut stats = SlotGateStats::default();
            for attempt in 0..8u64 {
                stats.candidates += 1;
                let s = seed.wrapping_add(attempt.wrapping_mul(1_000_003));
                let opts = PropagationOptions {
                    seed: Some(s),
                    width: Some(combo.size),
                    height: Some(combo.size),
                    family: Some(family.to_string()),
                    symbols: Some(profile.symbols.clone()),
                    content: Some(combo.content.clone()),
                    ..Default::default()
                };
                let generated = generate_propagation_task(&opts)?;
                if generated.is_none() {
                    stats.rejected_other += 1;
                }
                if let Some(task) = generated {
                    let task = if profile.permutation {
                        permute_task(&task, s as i64)?.task
                    } else {
                        task
                    };
                    let entry = BatteryEntry {
                        seed: s,
                        generated: true,
                        unique: task.unique,
                        certificate_method: task.uniqueness_method.clone(),
                        prompt: task.prompt.clone(),
                        prompt_symbol: textgen::prompt_symbol(&task),
                        ideal_rows: task.ideal.rows_as_text(),
                        certificate_task: Some(task.clone()),
                        ..base.clone()
                    };
                    match admit_entry(&entry) {
                        Ok(()) => {
                            stats.returned_admitted = true;
                            return Ok((entry, stats));
                        }
                        Err(e) if e.starts_with("shortcut gate") => {
                            // Do NOT absorb a shortcut rejection
                            // into the internal offset-seed loop:
                            // return the entry so the caller
                            // advances the seed deterministically
                            // (+1, recorded in seeds_skipped) and
                            // counts the rejection. Offset jumps
                            // would scramble seed locality and
                            // inflate duplicate rejections.
                            return Ok((entry, stats));
                        }
                        Err(_) => stats.rejected_other += 1,
                    }
                    // Uncertified or cheap-solved: fall through
                    // to the next offset seed instead of
                    // emitting it.
                }
            }
            stats.returned_counted = true;
            Ok((base, stats))
        }
    }
}

/// Exact identity key of a task: prompt + symbol prompt + ideal.
/// Two entries with the same key are the same task; strict mode
/// accepts an entry only when its key is new, which is exactly
/// pairwise distinctness of the emitted battery.
fn task_key(e: &BatteryEntry) -> String {
    format!(
        "{}\u{1}{}\u{1}{}",
        e.prompt,
        e.prompt_symbol,
        e.ideal_rows.join("\n")
    )
}

/// Deterministic FNV-1a 64-bit hash of the task key, hex.
/// Reporting fingerprint only; acceptance uses the full key.
fn task_hash(e: &BatteryEntry) -> String {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in task_key(e).bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    format!("{h:016x}")
}

/// SHA-256, std only (no new dependency; engine-cli's
/// Cargo.toml is outside this change). The cross-battery
/// fingerprint needs a collision-resistant hash, not the
/// 64-bit FNV reporting hash above: a fingerprint collision
/// across batteries would silently drop or admit a task.
/// Derive one headline slot seed from the secret master seed
/// (gap-3 protocol): SHA-256 over a domain separator, the
/// secret and the slot, first 8 bytes big-endian. Without the
/// secret the stream is not reproducible; after reveal anyone
/// can recompute it and check the commitment.
pub fn derive_secret_seed(secret: u64, slot: u64) -> u64 {
    let mut data = Vec::with_capacity(48);
    data.extend_from_slice(b"mizan-headline-seed-v1");
    data.extend_from_slice(&secret.to_be_bytes());
    data.extend_from_slice(&slot.to_be_bytes());
    let hex = sha256_hex(&data);
    u64::from_str_radix(&hex[..16], 16).unwrap_or(0)
}

/// Hash commitment published before a headline run: binds the
/// secret and the battery size without revealing either seed.
pub fn seed_commitment(secret: u64, count: usize) -> String {
    let mut data = Vec::with_capacity(48);
    data.extend_from_slice(b"mizan-seed-commitment-v1");
    data.extend_from_slice(&secret.to_be_bytes());
    data.extend_from_slice(&(count as u64).to_be_bytes());
    sha256_hex(&data)
}

/// Verify a revealed secret against a published commitment.
pub fn verify_seed_commitment(secret: u64, count: usize, commitment: &str) -> bool {
    seed_commitment(secret, count) == commitment
}

/// Manifest canary derived from the secret (never in a prompt).
pub fn battery_canary(secret: u64, count: usize) -> String {
    let mut data = Vec::with_capacity(48);
    data.extend_from_slice(b"mizan-canary-v1");
    data.extend_from_slice(&secret.to_be_bytes());
    data.extend_from_slice(&(count as u64).to_be_bytes());
    format!("mizan-canary-{}", &sha256_hex(&data)[..32])
}

/// Cross-battery task fingerprint for seen-set files
/// (prompt + ideal, domain separated).
pub fn task_fingerprint(prompt: &str, ideal: &str) -> String {
    let mut data = Vec::with_capacity(prompt.len() + ideal.len() + 32);
    data.extend_from_slice(b"mizan-task-fingerprint-v1");
    data.extend_from_slice(prompt.as_bytes());
    data.push(0xff);
    data.extend_from_slice(ideal.as_bytes());
    sha256_hex(&data)
}

fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a_2f98,
        0x7137_4491,
        0xb5c0_fbcf,
        0xe9b5_dba5,
        0x3956_c25b,
        0x59f1_11f1,
        0x923f_82a4,
        0xab1c_5ed5,
        0xd807_aa98,
        0x1283_5b01,
        0x2431_85be,
        0x550c_7dc3,
        0x72be_5d74,
        0x80de_b1fe,
        0x9bdc_06a7,
        0xc19b_f174,
        0xe49b_69c1,
        0xefbe_4786,
        0x0fc1_9dc6,
        0x240c_a1cc,
        0x2de9_2c6f,
        0x4a74_84aa,
        0x5cb0_a9dc,
        0x76f9_88da,
        0x983e_5152,
        0xa831_c66d,
        0xb003_27c8,
        0xbf59_7fc7,
        0xc6e0_0bf3,
        0xd5a7_9147,
        0x06ca_6351,
        0x1429_2967,
        0x27b7_0a85,
        0x2e1b_2138,
        0x4d2c_6dfc,
        0x5338_0d13,
        0x650a_7354,
        0x766a_0abb,
        0x81c2_c92e,
        0x9272_2c85,
        0xa2bf_e8a1,
        0xa81a_664b,
        0xc24b_8b70,
        0xc76c_51a3,
        0xd192_e819,
        0xd699_0624,
        0xf40e_3585,
        0x106a_a070,
        0x19a4_c116,
        0x1e37_6c08,
        0x2748_774c,
        0x34b0_bcb5,
        0x391c_0cb3,
        0x4ed8_aa4a,
        0x5b9c_ca4f,
        0x682e_6ff3,
        0x748f_82ee,
        0x78a5_636f,
        0x84c8_7814,
        0x8cc7_0208,
        0x90be_fffa,
        0xa450_6ceb,
        0xbef9_a3f7,
        0xc671_78f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09_e667,
        0xbb67_ae85,
        0x3c6e_f372,
        0xa54f_f53a,
        0x510e_527f,
        0x9b05_688c,
        0x1f83_d9ab,
        0x5be0_cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut msg = data.to_vec();
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in msg.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let (mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh) =
            (h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7]);
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ (!e & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        for (slot, v) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *slot = slot.wrapping_add(v);
        }
    }
    h.iter().map(|v| format!("{v:08x}")).collect()
}

/// Domain-separated, length-prefixed field hash: field
/// boundaries can never be smuggled across fields (a prompt
/// ending where an ideal begins hashes differently).
fn seen_field_hash(domain: &str, fields: &[&str]) -> String {
    let mut data = Vec::new();
    data.extend_from_slice(domain.as_bytes());
    for field in fields {
        data.push(0);
        data.extend_from_slice(&(field.len() as u64).to_be_bytes());
        data.extend_from_slice(field.as_bytes());
    }
    sha256_hex(&data)
}

/// One task's cross-battery fingerprint: the combined
/// prompt+symbol-prompt+ideal hash, plus each component
/// separately. The seed is deliberately not an input — the
/// same task reached from a different seed is still leakage,
/// and a different task from the same seed is not.
#[derive(Debug, Clone, PartialEq, Eq)]
struct SeenFingerprint {
    combined: String,
    prompt: String,
    prompt_symbol: Option<String>,
    ideal: String,
}

fn seen_fingerprint(e: &BatteryEntry) -> SeenFingerprint {
    let ideal = e.ideal_rows.join("\n");
    SeenFingerprint {
        combined: seen_field_hash("mizan-seen-v1/task", &[&e.prompt, &e.prompt_symbol, &ideal]),
        prompt: seen_field_hash("mizan-seen-v1/prompt", &[&e.prompt]),
        prompt_symbol: if e.prompt_symbol.is_empty() {
            None
        } else {
            Some(seen_field_hash(
                "mizan-seen-v1/prompt-symbol",
                &[&e.prompt_symbol],
            ))
        },
        ideal: seen_field_hash("mizan-seen-v1/ideal", &[&ideal]),
    }
}

impl SeenFingerprint {
    /// One seen-file line: `v1 <combined> <prompt>
    /// <prompt_symbol|-> <ideal>`, hashes lowercase hex.
    fn to_line(&self) -> String {
        format!(
            "v1 {} {} {} {}",
            self.combined,
            self.prompt,
            self.prompt_symbol.as_deref().unwrap_or("-"),
            self.ideal
        )
    }
}

/// Prior fingerprints loaded from a seen-set file, indexed by
/// component so each collision shape is checked separately.
#[derive(Debug, Default)]
struct SeenSet {
    combined: HashSet<String>,
    prompts: HashSet<String>,
    prompt_symbols: HashSet<String>,
    ideals: HashSet<String>,
}

impl SeenSet {
    fn prior_count(&self) -> usize {
        self.combined.len()
    }

    /// Which component collides with a prior battery, if any.
    /// Mirrors strict within-battery distinctness: same prompt
    /// with a different ideal and same ideal under a different
    /// prompt are both cross-battery duplicates.
    fn collision(&self, fp: &SeenFingerprint) -> Option<&'static str> {
        if self.combined.contains(&fp.combined) {
            Some("identical prompt+ideal")
        } else if self.prompts.contains(&fp.prompt) {
            Some("identical prompt with a different ideal")
        } else if fp
            .prompt_symbol
            .as_ref()
            .is_some_and(|s| self.prompt_symbols.contains(s))
        {
            Some("identical prompt_symbol")
        } else if self.ideals.contains(&fp.ideal) {
            Some("identical ideal under a different prompt")
        } else {
            None
        }
    }

    fn insert(&mut self, fp: &SeenFingerprint) {
        self.combined.insert(fp.combined.clone());
        self.prompts.insert(fp.prompt.clone());
        if let Some(s) = &fp.prompt_symbol {
            self.prompt_symbols.insert(s.clone());
        }
        self.ideals.insert(fp.ideal.clone());
    }
}

fn is_seen_hash(s: &str) -> bool {
    s.len() == 64
        && s.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// Load a seen-set file. Missing or empty file = empty prior
/// set (first use; the output JSON states `prior=0`, so a
/// mistyped path is visible, not silent). Anything else that
/// does not parse exactly — wrong version, truncated or
/// non-hex hash, extra fields, invalid UTF-8 — is a loud
/// error before generation, and the file is left untouched:
/// a corrupted seen set must never degrade into "no prior
/// tasks" and re-admit leaked tasks. Blank lines are ignored
/// (trailing newline); duplicate lines collapse.
fn load_seen_set(path: &str) -> Result<SeenSet, String> {
    let text = match std::fs::read_to_string(path) {
        Ok(text) => text,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(SeenSet::default()),
        Err(e) => {
            return Err(format!(
                "seen_set_file {path:?}: cannot read prior fingerprints: {e}; \
                 refusing to generate without cross-battery dedup"
            ))
        }
    };
    let mut set = SeenSet::default();
    for (i, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let corrupt = |why: &str| {
            format!(
                "seen_set_file {path:?} is corrupted at line {}: {why}; \
                 refusing to generate (fix or remove the file explicitly — \
                 it is never silently reset)",
                i + 1
            )
        };
        let fields: Vec<&str> = line.split_whitespace().collect();
        if fields.len() != 5 {
            return Err(corrupt(&format!(
                "expected 5 fields (v1 combined prompt prompt_symbol ideal), got {}",
                fields.len()
            )));
        }
        if fields[0] != "v1" {
            return Err(corrupt(&format!(
                "unknown fingerprint version {:?} (expected \"v1\")",
                fields[0]
            )));
        }
        for (name, hash) in [
            ("combined", fields[1]),
            ("prompt", fields[2]),
            ("ideal", fields[4]),
        ] {
            if !is_seen_hash(hash) {
                return Err(corrupt(&format!(
                    "{name} fingerprint is not 64 lowercase hex chars"
                )));
            }
        }
        if fields[3] != "-" && !is_seen_hash(fields[3]) {
            return Err(corrupt(
                "prompt_symbol fingerprint is neither \"-\" nor 64 lowercase hex chars",
            ));
        }
        set.insert(&SeenFingerprint {
            combined: fields[1].to_string(),
            prompt: fields[2].to_string(),
            prompt_symbol: if fields[3] == "-" {
                None
            } else {
                Some(fields[3].to_string())
            },
            ideal: fields[4].to_string(),
        });
    }
    Ok(set)
}

/// Append new fingerprint lines in one write. Called only
/// after every emission gate passes; on failure the caller
/// returns the error and emits no battery, so an unrecorded
/// battery is never handed out. A torn write leaves a
/// malformed last line, which the next load rejects loudly
/// (fail-closed) instead of silently losing dedup state.
fn append_seen_set(path: &str, lines: &[String]) -> Result<(), String> {
    use std::io::Write;
    if lines.is_empty() {
        return Ok(());
    }
    let mut file = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
        .map_err(|e| {
            format!(
                "seen_set_file {path:?}: cannot append fingerprints: {e}; \
                 battery not emitted (an unrecorded battery would leak \
                 into future batteries)"
            )
        })?;
    let mut buf = String::new();
    for line in lines {
        buf.push_str(line);
        buf.push('\n');
    }
    file.write_all(buf.as_bytes())
        .and_then(|_| file.sync_all())
        .map_err(|e| {
            format!(
                "seen_set_file {path:?}: append failed: {e}; battery not emitted \
             (an unrecorded battery would leak into future batteries)"
            )
        })
}

/// Generate a battery from a profile: rotate through the whole
/// covered parameter grid with fresh seeds, then stratify the
/// execution order across families.
///
/// Certificate gate (both modes, no exceptions): a candidate
/// is accepted only if `admit_entry` passes — generated,
/// recognised certificate method, and the retained core task
/// re-proves uniqueness from its own rules+ideal. An
/// uncertified candidate advances the seed deterministically
/// where the seed can change the task; a `custom` candidate
/// under slot encoding cannot be certified by any seed (the
/// spec is fixed for the slot), so it fails loudly at once
/// rather than emitting uncertified or substituting a spec.
///
/// Strict mode (default): each slot additionally examines
/// candidate seeds `seed, seed+1, seed+2, ...` deterministically
/// and accepts the first certified task whose prompt, non-empty
/// symbol prompt, ideal rows and actual seed are each
/// separately new (and, under `grid_index` encoding, whose
/// parameter combination is also new). Same prompt/different
/// ideal and same ideal/different prompt are both rejected.
/// Rejected candidates are counted in `seeds_skipped`. If
/// `max_attempts_per_slot` candidates are all rejected,
/// generation fails with an exact exhaustion error: a finite
/// task space cannot supply more distinct certified tasks than
/// it contains, and no mode ever emits a collision (strict) or
/// an uncertified task (either mode) instead. Non-strict mode
/// relaxes only the distinctness checks, never the gate.
///
/// Cross-battery (`seen_set_file`, opt-in): prior fingerprints
/// are loaded before generation (corruption is a loud error,
/// never a silent reset); a candidate colliding with a prior
/// prompt/symbol-prompt/ideal/combined fingerprint is rejected
/// and counted in `cross_battery_rejected`, in strict and
/// non-strict mode alike. The emitted entries' fingerprints
/// are appended only after the final emission gate; if the
/// append fails, no battery is emitted.
pub fn generate_battery(profile: &BatteryProfile) -> Result<Battery, String> {
    profile.validate()?;
    // Load cross-battery state before any generation, so a
    // corrupted/unreadable seen file fails before work is done
    // and can never degrade into "no prior tasks".
    let prior_seen = match &profile.seen_set_file {
        Some(path) => load_seen_set(path)?,
        None => SeenSet::default(),
    };
    let cross_battery_prior = prior_seen.prior_count();
    let mut cross_battery_rejected = 0usize;
    let mut last_cross_collision: Option<&'static str> = None;
    let (grid, excluded) = profile.parameter_grid();
    // Interleave the grid itself across families: even a battery
    // smaller than the grid spans every family/difficulty stratum.
    let grid = stratified_order(&grid, |c| c.family.as_str());
    if grid.is_empty() {
        return Err("parameter grid is empty after excluding unhonourable combinations".into());
    }
    let grid_index = profile.seed_encoding == "grid_index";
    if grid_index && profile.count > grid.len() {
        return Err(format!(
            "seed_encoding grid_index requires count <= grid_size for injective seed->combination encoding (count={}, grid_size={}); distinct seeds cannot give distinct parameter combinations beyond the grid (pigeonhole)",
            profile.count,
            grid.len()
        ));
    }
    let mut entries: Vec<BatteryEntry> = Vec::with_capacity(profile.count);
    let mut seen_keys: HashSet<String> = HashSet::new();
    let mut seen_prompts: HashSet<String> = HashSet::new();
    let mut seen_prompt_symbols: HashSet<String> = HashSet::new();
    let mut seen_ideal_keys: HashSet<String> = HashSet::new();
    let mut seen_seeds: HashSet<u64> = HashSet::new();
    let mut seen_combos: HashSet<usize> = HashSet::new();
    // Cross-battery rejections already proven for a
    // (combination, candidate seed): generation is deterministic
    // in those inputs for every family except custom (whose
    // spec also depends on the slot, and which fails loudly on
    // first collision anyway), so a repeat candidate in a later
    // slot is rejected from cache instead of regenerated and
    // re-certified. Without this, repeating a profile rescans
    // the whole prior set per slot at full generation cost.
    let mut cross_rejected_cache: HashMap<(usize, u64), &'static str> = HashMap::new();
    // Gate-rejection cache (2026-12-21): admission outcome is
    // deterministic in (combination, candidate seed) for every
    // family except custom (spec depends on slot), and later
    // slots rescan earlier seeds. Without this, a high-rejection
    // cell (tiling 25 single: 785 shortcut rejections for 40
    // issued) regenerates and re-gates the same seeds
    // quadratically. Cached rejections count exactly as fresh
    // ones; only the recomputation is skipped.
    let mut gate_rejected_cache: HashMap<(usize, u64), bool> = HashMap::new();
    let (mut seeds_consumed, mut seeds_skipped) = (0usize, 0usize);
    // Mandatory shortcut-gate accounting (2026-12-21): every
    // candidate examined is issued, shortcut-rejected, or
    // other-rejected; the identity is checked before emission.
    let (mut gate_candidates, mut gate_rejected_shortcut, mut gate_rejected_other) =
        (0usize, 0usize, 0usize);
    let (mut gate_issued_full, mut gate_issued_partial) = (0usize, 0usize);
    for slot in 0..profile.count {
        let requested_seed = if profile.headline {
            derive_secret_seed(profile.seed_start, slot as u64)
        } else {
            profile.seed_start.wrapping_add(slot as u64)
        };
        let mut accepted = None;
        let mut last_gate_error: Option<String> = None;
        // Cross-battery rejections do not consume the
        // max_attempts_per_slot budget (a large prior set must
        // not exhaust a slot before fresh seeds are reached),
        // but total candidates per slot stay bounded by
        // budget + prior + count, so a task space wholly
        // covered by prior batteries still fails loudly in
        // finite time instead of searching forever.
        let candidate_limit = profile
            .max_attempts_per_slot
            .saturating_add(cross_battery_prior)
            .saturating_add(profile.count);
        let mut cross_rejected_slot = 0usize;
        let mut examined_slot = 0usize;
        for attempt in 0..candidate_limit {
            if attempt - cross_rejected_slot >= profile.max_attempts_per_slot {
                break;
            }
            examined_slot += 1;
            let candidate_seed = requested_seed.wrapping_add(attempt as u64);
            let combo_index = if grid_index {
                (candidate_seed % grid.len() as u64) as usize
            } else {
                slot % grid.len()
            };
            seeds_consumed += 1;
            if profile.strict_distinct && grid_index && seen_combos.contains(&combo_index) {
                seeds_skipped += 1;
                gate_candidates += 1;
                gate_rejected_other += 1;
                continue;
            }
            if profile.seen_set_file.is_some() && grid[combo_index].family != "custom" {
                if let Some(shape) = cross_rejected_cache.get(&(combo_index, candidate_seed)) {
                    cross_battery_rejected += 1;
                    cross_rejected_slot += 1;
                    last_cross_collision = Some(shape);
                    seeds_skipped += 1;
                    gate_candidates += 1;
                    gate_rejected_other += 1;
                    continue;
                }
            }
            if grid[combo_index].family != "custom" {
                if let Some(is_shortcut) = gate_rejected_cache.get(&(combo_index, candidate_seed)) {
                    gate_candidates += 1;
                    if *is_shortcut {
                        gate_rejected_shortcut += 1;
                    } else {
                        gate_rejected_other += 1;
                    }
                    seeds_skipped += 1;
                    continue;
                }
            }
            let (mut e, slot_stats) =
                generate_slot(profile, &grid[combo_index], candidate_seed, slot)?;
            gate_candidates += slot_stats.candidates;
            gate_rejected_shortcut += slot_stats.rejected_shortcut;
            gate_rejected_other += slot_stats.rejected_other;
            if slot_stats.candidates == 0 {
                // Extra-family candidate: counted here, its fate
                // classified below.
                gate_candidates += 1;
            }
            e.combo_index = combo_index;
            e.requested_seed = requested_seed;
            e.seeds_skipped = attempt;
            e.task_hash = task_hash(&e);
            // Hard certificate gate first, in both modes: an
            // ungenerated, non-unique, or certificate-less
            // candidate is never accepted, however distinct.
            let admission = if slot_stats.returned_admitted {
                Ok(())
            } else {
                admit_entry(&e)
            };
            if let Err(gate_error) = admission {
                if e.combo.family != "custom" && !slot_stats.returned_counted {
                    gate_rejected_cache.insert(
                        (combo_index, candidate_seed),
                        gate_error.starts_with("shortcut gate"),
                    );
                }
                if !slot_stats.returned_counted {
                    if gate_error.starts_with("shortcut gate") {
                        gate_rejected_shortcut += 1;
                    } else {
                        gate_rejected_other += 1;
                    }
                }
                if e.combo.family == "custom" && !grid_index {
                    // The seed cannot change a custom spec under
                    // slot encoding, so retrying seeds can never
                    // certify this slot. Fail loudly now instead
                    // of emitting it uncertified or silently
                    // substituting another spec.
                    return Err(format!(
                        "{gate_error}; seed retry cannot certify a custom spec                          (the spec is fixed for slot {slot} under slot encoding)                          — fix or replace that custom spec"
                    ));
                }
                last_gate_error = Some(gate_error);
                seeds_skipped += 1;
                continue;
            }
            // Cross-battery gate (opt-in seen_set_file, both
            // modes): a candidate matching a prior battery's
            // prompt, symbol prompt, ideal or combined
            // prompt+ideal fingerprint is leakage and is
            // rejected, whatever the seed. Checked after the
            // certificate gate so only certified tasks are
            // ever fingerprinted or counted here.
            if profile.seen_set_file.is_some() {
                if let Some(shape) = prior_seen.collision(&seen_fingerprint(&e)) {
                    cross_battery_rejected += 1;
                    cross_rejected_slot += 1;
                    last_cross_collision = Some(shape);
                    if e.combo.family != "custom" {
                        cross_rejected_cache.insert((combo_index, candidate_seed), shape);
                    }
                    if e.combo.family == "custom" && !grid_index {
                        // Seed retry cannot change a custom spec
                        // under slot encoding, so this slot can
                        // never escape the prior battery. Fail
                        // loudly now instead of exhausting
                        // attempts on the identical task.
                        return Err(format!(
                            "cross-battery exhaustion at slot {slot}: the custom \
                             spec fixed for this slot under slot encoding matches \
                             a prior battery in seen_set_file {:?} ({shape}) under \
                             every seed; add distinct custom_specs, reduce count, \
                             or start a new seen_set_file explicitly",
                            profile.seen_set_file.as_deref().unwrap_or_default()
                        ));
                    }
                    seeds_skipped += 1;
                    gate_rejected_other += 1;
                    continue;
                }
            }
            // Prompt, symbol prompt and ideal are checked
            // separately, not only as one combined key: an
            // identical prompt carrying a different ideal (or a
            // different prompt carrying the identical ideal) is
            // a duplicate question/answer pair and is rejected.
            // The empty symbol prompt is absence, not a prompt,
            // so families without one never collide on it.
            if profile.strict_distinct
                && (seen_seeds.contains(&e.seed)
                    || seen_keys.contains(&task_key(&e))
                    || seen_prompts.contains(&e.prompt)
                    || (!e.prompt_symbol.is_empty()
                        && seen_prompt_symbols.contains(&e.prompt_symbol))
                    || seen_ideal_keys.contains(&e.ideal_rows.join("\n")))
            {
                if e.combo.family == "custom" && !grid_index {
                    // Same futility as the certificate case: the
                    // spec fixed for this slot reproduces the
                    // duplicate under every seed, so exhausting
                    // thousands of attempts would only repeat
                    // the identical task. Fail loudly now.
                    return Err(format!(
                        "strict-distinct exhaustion at slot {slot}: the custom spec \
                         fixed for this slot under slot encoding duplicates an \
                         earlier certified task under every seed; the declared \
                         task space cannot supply {} pairwise-distinct certified \
                         tasks (finite space, pigeonhole) — add distinct \
                         custom_specs or reduce count",
                        profile.count
                    ));
                }
                seeds_skipped += 1;
                gate_rejected_other += 1;
                // Duplicate rejection is monotone (the seen set
                // only grows), so this (combination, seed) can
                // be cached as other-rejected for later slots.
                if e.combo.family != "custom" {
                    gate_rejected_cache.insert((combo_index, candidate_seed), false);
                }
                continue;
            }
            if EXTRA_FAMILIES.contains(&e.combo.family.as_str()) {
                gate_issued_partial += 1;
            } else {
                gate_issued_full += 1;
            }
            seen_keys.insert(task_key(&e));
            if profile.strict_distinct {
                seen_prompts.insert(e.prompt.clone());
                if !e.prompt_symbol.is_empty() {
                    seen_prompt_symbols.insert(e.prompt_symbol.clone());
                }
                seen_ideal_keys.insert(e.ideal_rows.join("\n"));
                seen_seeds.insert(e.seed);
                seen_combos.insert(combo_index);
            }
            accepted = Some(e);
            break;
        }
        let cross_note = match (&profile.seen_set_file, last_cross_collision) {
            (Some(path), Some(shape)) => format!(
                " (cross-battery: {cross_battery_rejected} candidate(s) rejected \
                 against {cross_battery_prior} prior fingerprint(s) in \
                 seen_set_file {path:?}, last: {shape})"
            ),
            _ => String::new(),
        };
        match accepted {
            Some(e) => entries.push(e),
            None if profile.strict_distinct => {
                return Err(format!(
                    "strict-distinct exhaustion at slot {slot}: {} candidate seeds examined from requested seed {requested_seed}, all duplicate, ungenerated, without a proven-unique certificate, or cheap-solved (shortcut gate: {gate_rejected_shortcut} rejected of {gate_candidates} candidates examined so far; shortfall is explicit, never ungated filling){}{cross_note}; the declared task space cannot supply {} pairwise-distinct certified tasks (finite space, pigeonhole) — enlarge sizes/families/symbols or reduce count",
                    examined_slot,
                    last_gate_error
                        .as_deref()
                        .map(|g| format!(" (last gate rejection: {g})"))
                        .unwrap_or_default(),
                    profile.count
                ));
            }
            None => {
                return Err(format!(
                    "certificate-gate exhaustion at slot {slot}: {} candidate seeds examined from requested seed {requested_seed}, all ungenerated, without a proven-unique certificate, cheap-solved, or cross-battery duplicates (shortcut gate: {gate_rejected_shortcut} rejected of {gate_candidates} candidates examined so far; shortfall is explicit, never ungated filling){}{cross_note}; refusing to emit an uncertified, cheap-solved, or leaked measurement task — enlarge sizes/families/symbols or raise max_attempts_per_slot",
                    examined_slot,
                    last_gate_error
                        .as_deref()
                        .map(|g| format!(" (last gate rejection: {g})"))
                        .unwrap_or_default()
                ));
            }
        }
    }
    let mut ordered = stratified_order(&entries, |e| e.combo.family.as_str());
    for (i, e) in ordered.iter_mut().enumerate() {
        e.order = i;
    }
    // Duplicate accounting in both modes, counted from the
    // emitted entries themselves (not from acceptance state),
    // separately for prompt, symbol prompt and ideal.
    let mut seen_ideals: HashSet<String> = HashSet::new();
    let mut collisions = 0usize;
    let mut emitted_prompts: HashSet<&str> = HashSet::new();
    let mut prompt_collisions = 0usize;
    let mut emitted_prompt_symbols: HashSet<&str> = HashSet::new();
    let mut prompt_symbol_collisions = 0usize;
    for e in &ordered {
        if e.generated && !seen_ideals.insert(e.ideal_rows.join("\n")) {
            collisions += 1;
        }
        if e.generated && !emitted_prompts.insert(e.prompt.as_str()) {
            prompt_collisions += 1;
        }
        if e.generated
            && !e.prompt_symbol.is_empty()
            && !emitted_prompt_symbols.insert(e.prompt_symbol.as_str())
        {
            prompt_symbol_collisions += 1;
        }
    }
    // Final emission gate, unconditional: every emitted entry
    // is re-admitted here, so no present or future code path
    // can emit an ungenerated, non-unique, or certificate-less
    // entry. A failure is a loud error, never a partial battery.
    for e in &ordered {
        admit_entry(e)?;
    }
    if profile.strict_distinct
        && (collisions != 0
            || prompt_collisions != 0
            || prompt_symbol_collisions != 0
            || seen_keys.len() != ordered.len()
            || seen_seeds.len() != ordered.len())
    {
        // By construction this cannot fire; it is a real check,
        // not a debug assertion, so a future edit cannot
        // silently reintroduce collisions in a release build.
        return Err(format!(
            "strict-distinct emission gate: duplicate prompt/ideal/seed in a strict battery (prompt_collisions={prompt_collisions}, prompt_symbol_collisions={prompt_symbol_collisions}, collisions={collisions}, distinct_tasks={}/{}, distinct_seeds={}/{})",
            seen_keys.len(),
            ordered.len(),
            seen_seeds.len(),
            ordered.len()
        ));
    }
    // Cross-battery emission gate + append, after every other
    // gate: re-check each emitted entry against the prior set
    // (by construction none collides; a future edit must not
    // silently reintroduce leakage), then append this
    // battery's new fingerprint lines. Append failure is a
    // loud error and no battery is emitted.
    let mut cross_battery_appended = 0usize;
    if let Some(path) = &profile.seen_set_file {
        let mut new_lines: Vec<String> = Vec::new();
        for e in &ordered {
            let fp = seen_fingerprint(e);
            if let Some(shape) = prior_seen.collision(&fp) {
                return Err(format!(
                    "cross-battery emission gate: slot {} family {:?} seed {} \
                     matches a prior battery in seen_set_file {path:?} ({shape}); \
                     refusing to emit a leaked task",
                    e.slot, e.combo.family, e.seed
                ));
            }
            // Record every distinct task in this battery, even
            // a within-battery component duplicate (non-strict
            // mode): its other components must still guard
            // future batteries. Only an exact repeated line is
            // already recorded.
            let line = fp.to_line();
            if !new_lines.contains(&line) {
                new_lines.push(line);
            }
        }
        append_seen_set(path, &new_lines)?;
        cross_battery_appended = new_lines.len();
    }
    // Shortcut-gate accounting identity, checked for real:
    // every candidate examined was issued, shortcut-rejected,
    // or other-rejected, and issued split full/partial covers
    // the battery exactly.
    if gate_candidates != ordered.len() + gate_rejected_shortcut + gate_rejected_other
        || gate_issued_full + gate_issued_partial != ordered.len()
    {
        return Err(format!(
            "shortcut-gate accounting gate: candidates={gate_candidates} issued={} (full={gate_issued_full} partial={gate_issued_partial}) rejected_shortcut={gate_rejected_shortcut} rejected_other={gate_rejected_other}; refusing to emit a battery whose gate accounting does not close",
            ordered.len()
        ));
    }
    Ok(Battery {
        gate_candidates,
        gate_rejected_shortcut,
        gate_rejected_other,
        gate_issued_full,
        gate_issued_partial,
        distinct_ideals: seen_ideals.len(),
        distinct_tasks: seen_keys.len(),
        distinct_prompts: emitted_prompts.len(),
        prompt_collisions,
        distinct_prompt_symbols: emitted_prompt_symbols.len(),
        prompt_symbol_collisions,
        collisions,
        cross_battery_seen_file: profile.seen_set_file.clone(),
        cross_battery_prior,
        cross_battery_rejected,
        cross_battery_appended,
        grid_size: grid.len(),
        excluded,
        strict_distinct: profile.strict_distinct,
        seed_encoding: profile.seed_encoding.clone(),
        seeds_consumed,
        seeds_skipped,
        headline: profile.headline,
        seed_commitment: profile
            .headline
            .then(|| seed_commitment(profile.seed_start, profile.count)),
        canary: profile
            .headline
            .then(|| battery_canary(profile.seed_start, profile.count)),
        entries: ordered,
    })
}

/// Measure seed distinctness for one family/size: how many of
/// `count` consecutive seeds give distinct ideal drawings.
/// Returns (generated, distinct, collisions) — reported honestly,
/// collisions are possible and counted, never hidden.
pub fn measure_seed_distinctness(
    family: &str,
    size: usize,
    content: &str,
    seed_start: u64,
    count: usize,
) -> Result<(usize, usize, usize), String> {
    let mut seen: HashSet<String> = HashSet::new();
    let (mut generated, mut collisions) = (0usize, 0usize);
    for i in 0..count {
        let opts = PropagationOptions {
            seed: Some(seed_start + i as u64),
            width: Some(size),
            height: Some(size),
            family: Some(family.to_string()),
            content: Some(content.to_string()),
            ..Default::default()
        };
        if let Some(task) = generate_propagation_task(&opts)? {
            generated += 1;
            if !seen.insert(task.ideal.rows_as_text().join("\n")) {
                collisions += 1;
            }
        }
    }
    Ok((generated, seen.len(), collisions))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn presets_monotone_in_difficulty() {
        let scores: Vec<usize> = ["easy", "medium", "hard", "extreme"]
            .iter()
            .map(|n| BatteryProfile::preset(n).unwrap().difficulty_score())
            .collect();
        assert!(scores.windows(2).all(|w| w[0] < w[1]), "{scores:?}");
    }

    #[test]
    fn grid_excludes_unhonourable_exactly() {
        let p = BatteryProfile::from_json(
            r#"{"families":["irregular","symmetry_tiling"],"sizes":[13],
                "contents":["single","multi"],"symbols":["+"],"count":4}"#,
        )
        .unwrap();
        let (grid, excluded) = p.parameter_grid();
        assert_eq!(grid.len(), 2);
        assert_eq!(excluded.len(), 2);
    }

    #[test]
    fn profile_rejects_unknown_keys_and_families() {
        assert!(BatteryProfile::from_json(r#"{"bogus":1}"#).is_err());
        assert!(BatteryProfile::from_json(r#"{"families":["nope"]}"#).is_err());
        assert!(BatteryProfile::from_json(r#"{"families":["custom"]}"#).is_err());
    }

    #[test]
    fn battery_covers_grid_and_respects_constraints() {
        let p = BatteryProfile::from_json(
            r##"{"families":["symmetry","tiling","semantic"],"sizes":[13,17],
                "contents":["single"],"symbols":["+","#"],"count":24,"seed_start":100}"##,
        )
        .unwrap();
        let b = generate_battery(&p).unwrap();
        assert_eq!(b.entries.len(), 24);
        // Every covered combination appears (count >= grid size).
        let combos: HashSet<String> = b.entries.iter().map(|e| e.combo.describe()).collect();
        assert_eq!(combos.len(), b.grid_size);
        for e in &b.entries {
            assert!(p.families.contains(&e.combo.family));
            assert!(p.sizes.contains(&e.combo.size));
            if e.generated {
                assert!(e.unique, "issued task must be proven unique");
                assert!(!e.prompt.is_empty());
            }
        }
        // Stratified: first entries span multiple families.
        let first_families: HashSet<&str> = b.entries[..3]
            .iter()
            .map(|e| e.combo.family.as_str())
            .collect();
        assert_eq!(first_families.len(), 3);
    }

    #[test]
    fn model_facing_prompts_never_leak_task_id_or_seed() {
        // TASK id / SEED are engine-private bookkeeping: the
        // prompt fields (the only text sent to a model) must
        // not carry them, even though the operator JSON does.
        // Every preset, not only easy: the leak once recurred in a
        // branch the earlier check did not cover, so the guard
        // must span all difficulty levels the battery can issue.
        for (i, name) in ["easy", "medium", "hard", "extreme"].iter().enumerate() {
            let mut p = BatteryProfile::preset(name).unwrap();
            p.count = 12;
            p.seed_start = 987_654_321 + (i as u64) * 100_003;
            let b = generate_battery(&p).unwrap();
            assert_eq!(b.entries.len(), 12, "{name}");
            for e in &b.entries {
                for prompt in [&e.prompt, &e.prompt_symbol] {
                    let lower = prompt.to_ascii_lowercase();
                    assert!(!lower.contains("seed"), "{name}: seed leaked: {prompt}");
                    assert!(
                        !lower.contains("task_id"),
                        "{name}: task_id leaked: {prompt}"
                    );
                    assert!(
                        !prompt.contains(&e.seed.to_string()),
                        "{name}: seed value {} leaked: {prompt}",
                        e.seed
                    );
                    assert!(
                        !prompt.contains(&e.task_hash),
                        "{name}: task hash leaked: {prompt}"
                    );
                }
            }
        }
    }

    #[test]
    fn every_preset_generates_without_panic() {
        // Regression: hard/extreme presets once carried "=" in the
        // symbol alphabet, which propagation Block validation
        // rejects (canonical delimiter) -> panic at generation.
        for name in ["easy", "medium", "hard", "extreme"] {
            let mut p = BatteryProfile::preset(name).unwrap();
            p.count = 8;
            p.seed_start = 7000;
            p.validate().unwrap();
            let b = generate_battery(&p).unwrap();
            assert_eq!(b.entries.len(), 8, "{name}");
            for e in &b.entries {
                if e.generated {
                    assert!(e.unique, "{name} {} must be proven unique", e.combo.family);
                    assert!(!e.prompt.is_empty(), "{name}");
                }
            }
            println!(
                "{name}: generated={}/8 grid={}",
                b.entries.iter().filter(|e| e.generated).count(),
                b.grid_size
            );
        }
    }

    #[test]
    fn delimiter_symbol_profile_handling() {
        // "=" with propagation families: explicit error, no panic.
        let bad = BatteryProfile::from_json(
            r#"{"families":["symmetry"],"sizes":[13],"contents":["single"],
                "symbols":["="],"count":2}"#,
        );
        assert!(bad.is_err(), "{bad:?}");
        // "=" semantic-only: supported via internal "eq" mapping.
        let ok = BatteryProfile::from_json(
            r#"{"families":["semantic"],"sizes":[13],"contents":["single"],
                "symbols":["="],"count":3,"seed_start":7000}"#,
        )
        .unwrap();
        let b = generate_battery(&ok).unwrap();
        assert_eq!(b.entries.len(), 3);
        assert!(b.entries.iter().all(|e| e.generated && e.unique));
        // Invalid symbols rejected loudly.
        for sym in [".", " ", "++", ""] {
            let json = format!(
                r#"{{"families":["semantic"],"sizes":[13],"contents":["single"],"symbols":[{sym:?}],"count":1}}"#
            );
            assert!(BatteryProfile::from_json(&json).is_err(), "symbol {sym:?}");
        }
    }

    #[test]
    fn shortcut_gate_mandatory_tiling_killer_cell_and_counters() {
        // Tiling 25x25 single-content is the cell that killed
        // the cheap-solver leaf (ungated: 15/40 solved by
        // position-copy baselines). Gated issuance must issue
        // only admitted tasks, count shortcut rejections, and
        // close the accounting identity.
        let p = BatteryProfile::from_json(
            r#"{"families":["tiling"],"sizes":[25],"contents":["single"],
                "symbols":["+"],"count":12,"seed_start":20261221}"#,
        )
        .unwrap();
        let b = generate_battery(&p).unwrap();
        assert_eq!(b.entries.len(), 12);
        assert_eq!(b.gate_issued_full, 12);
        assert_eq!(b.gate_issued_partial, 0);
        assert!(
            b.gate_rejected_shortcut > 0,
            "killer cell must actually reject cheap-solved candidates"
        );
        assert_eq!(
            b.gate_candidates,
            b.entries.len() + b.gate_rejected_shortcut + b.gate_rejected_other
        );
        for e in &b.entries {
            let gate = gate_task(e.certificate_task.as_ref().unwrap());
            assert!(
                gate.admitted,
                "issued cheap-solved task: {:?}",
                gate.violations
            );
            assert!(admit_entry(e).is_ok());
        }
        let json = b.to_json(&p);
        assert!(json.contains("\"gate_rejected_shortcut\":"), "{json}");
        assert!(json.contains("full:13-cheap-baselines-admitted"), "{json}");
    }

    #[test]
    fn shortcut_gate_partial_label_for_private_constraint_families() {
        // Semantic entries carry private constraints: full gate
        // would be privileged (greedy 30/30 from private pins),
        // so they issue under the labelled partial fill gate.
        let p = BatteryProfile::from_json(
            r#"{"families":["semantic"],"sizes":[25],"contents":["single"],
                "symbols":["+"],"count":6,"seed_start":1000}"#,
        )
        .unwrap();
        let b = generate_battery(&p).unwrap();
        assert_eq!(b.entries.len(), 6);
        assert_eq!(b.gate_issued_full, 0);
        assert_eq!(b.gate_issued_partial, 6);
        assert_eq!(
            b.gate_candidates,
            b.entries.len() + b.gate_rejected_shortcut + b.gate_rejected_other
        );
        let json = b.to_json(&p);
        assert!(
            json.contains("partial:4-prompt-visible-fill-baselines-admitted"),
            "{json}"
        );
    }

    #[test]
    fn strict_distinct_small_tiling_zero_collisions() {
        // Tiling at 13x13 collides under consecutive seeds
        // (measured); strict mode must still emit zero collisions
        // by deterministic seed advancement.
        let p = BatteryProfile::from_json(
            r#"{"families":["tiling"],"sizes":[13],"contents":["single"],
                "symbols":["+"],"count":30,"seed_start":5000}"#,
        )
        .unwrap();
        assert!(p.strict_distinct, "strict is the default");
        let b = generate_battery(&p).unwrap();
        assert_eq!(b.entries.len(), 30);
        assert_eq!(b.collisions, 0);
        assert_eq!(b.distinct_ideals, 30);
        assert_eq!(b.distinct_tasks, 30);
        let seeds: HashSet<u64> = b.entries.iter().map(|e| e.seed).collect();
        assert_eq!(seeds.len(), 30, "actual seeds pairwise distinct");
        assert_eq!(b.seeds_consumed, 30 + b.seeds_skipped);
        println!(
            "strict tiling: consumed={} skipped={}",
            b.seeds_consumed, b.seeds_skipped
        );
    }

    #[test]
    fn strict_distinct_exhaustion_fails_loudly() {
        // One repeated custom spec: only one distinct task exists,
        // so count=2 must exhaust, never emit a collision.
        let p = BatteryProfile::from_json(
            r#"{"families":["custom"],"sizes":[13],"contents":["single"],
                "symbols":["+"],"count":2,"seed_start":1,
                "max_attempts_per_slot":3,
                "custom_specs":[{"question":"What is 1+1?","answer":"2","answer_type":"number"}]}"#,
        )
        .unwrap();
        let err = generate_battery(&p).unwrap_err();
        assert!(err.contains("strict-distinct exhaustion"), "{err}");
        assert!(err.contains("pigeonhole"), "{err}");
    }

    #[test]
    fn grid_index_encoding_injective_combinations() {
        let p = BatteryProfile::from_json(
            r##"{"families":["symmetry","tiling"],"sizes":[13,17],
                "contents":["single"],"symbols":["+","#"],"count":8,
                "seed_start":7000,"seed_encoding":"grid_index"}"##,
        )
        .unwrap();
        let b = generate_battery(&p).unwrap();
        assert_eq!(b.grid_size, 8);
        let combos: HashSet<usize> = b.entries.iter().map(|e| e.combo_index).collect();
        assert_eq!(combos.len(), 8, "distinct seeds, distinct combinations");
        for e in &b.entries {
            assert_eq!(e.combo_index, (e.requested_seed % 8) as usize);
        }
        assert_eq!(b.collisions, 0);
        // Beyond the grid, injectivity is impossible: loud error.
        let too_many = BatteryProfile::from_json(
            r##"{"families":["symmetry"],"sizes":[13],"contents":["single"],
                "symbols":["+"],"count":2,"seed_encoding":"grid_index"}"##,
        )
        .unwrap();
        assert!(generate_battery(&too_many)
            .unwrap_err()
            .contains("pigeonhole"));
    }

    #[test]
    fn preset_batteries_strict_distinct() {
        for name in ["easy", "medium", "hard", "extreme"] {
            let mut p = BatteryProfile::preset(name).unwrap();
            p.count = 12;
            p.seed_start = 7000;
            let b = generate_battery(&p).unwrap();
            assert!(b.strict_distinct, "{name}");
            assert_eq!(b.collisions, 0, "{name}");
            assert_eq!(b.distinct_tasks, 12, "{name}");
            assert_eq!(b.distinct_ideals, 12, "{name}");
            assert!(
                b.entries
                    .iter()
                    .all(|e| e.generated && e.unique && admit_entry(e).is_ok()),
                "{name}"
            );
        }
    }

    fn forged_entry(generated: bool, unique: bool, certificate_method: &str) -> BatteryEntry {
        BatteryEntry {
            order: 0,
            slot: 0,
            seed: 42,
            combo: ParamCombo {
                family: "semantic".into(),
                size: 13,
                content: "single".into(),
                symbol: "+".into(),
            },
            generated,
            unique,
            certificate_method: certificate_method.into(),
            prompt: "forged".into(),
            prompt_symbol: String::new(),
            ideal_rows: vec!["+".into()],
            combo_index: 0,
            requested_seed: 42,
            seeds_skipped: 0,
            task_hash: String::new(),
            certificate_task: None,
        }
    }

    #[test]
    fn certificate_gate_rejects_forged_entries() {
        // Forged non-unique: generated, but unique=false — even
        // with a recognised method string attached.
        for method in CERTIFICATE_METHODS {
            let e = forged_entry(true, false, method);
            let err = admit_entry(&e).unwrap_err();
            assert!(err.contains("not proven unique"), "{err}");
        }
        // Forged unique claim without a certificate: unique=true
        // under an empty, construction-only, unproven, or
        // invented method is not a certificate.
        for method in [
            "",
            "semantic-construction",
            "compositional-construction",
            "custom-construction",
            "unproven",
            "not-unique",
            "not-checked",
            "forged-certificate",
        ] {
            let e = forged_entry(true, true, method);
            let err = admit_entry(&e).unwrap_err();
            assert!(err.contains("unrecognised certificate_method"), "{err}");
        }
        // Ungenerated placeholder, however it is labelled.
        let e = forged_entry(false, true, "propagation");
        assert!(admit_entry(&e).unwrap_err().contains("not generated"));
        // A recognised label alone is still not a certificate:
        // without the retained task whose proof re-runs, every
        // forged entry is refused.
        for method in CERTIFICATE_METHODS {
            let err = admit_entry(&forged_entry(true, true, method)).unwrap_err();
            assert!(err.contains("carries no retained"), "{err}");
        }
    }

    #[test]
    fn certificate_gate_binds_ideal_rows_and_symbol_prompt() {
        // Audit 2026-12-20: mutate one emitted field at a time
        // on a real certified entry; admission must refuse
        // every divergence from the retained certificate task.
        let p = BatteryProfile::from_json(
            r#"{"families":["symmetry","semantic"],"sizes":[13],
                "contents":["single"],"symbols":["+"],"count":2,
                "seed_start":9100}"#,
        )
        .unwrap();
        let b = generate_battery(&p).unwrap();
        for e in &b.entries {
            admit_entry(e).unwrap();
            let mut bad = e.clone();
            bad.ideal_rows = vec![".".repeat(13); 13];
            assert!(admit_entry(&bad).is_err(), "{} ideal_rows", e.combo.family);
            let mut bad = e.clone();
            bad.prompt_symbol = "SEED 9100 draw anything".into();
            assert!(
                admit_entry(&bad).is_err(),
                "{} prompt_symbol",
                e.combo.family
            );
            let mut bad = e.clone();
            bad.prompt = String::new();
            bad.certificate_task.as_mut().unwrap().prompt = String::new();
            assert!(
                admit_entry(&bad).is_err(),
                "{} empty prompt",
                e.combo.family
            );
            let mut bad = e.clone();
            bad.prompt = format!("{} TASK {}", e.prompt, "x".repeat(9));
            bad.certificate_task.as_mut().unwrap().prompt = bad.prompt.clone();
            assert!(admit_entry(&bad).is_err(), "{} TASK leak", e.combo.family);
        }
    }

    #[test]
    fn every_family_emits_only_certified_entries() {
        // Propagation, semantic, compositional, and custom in
        // one battery: every emitted entry is generated,
        // unique, and carries its certificate method, in the
        // struct and in the JSON.
        let p = BatteryProfile::from_json(
            r##"{"families":["symmetry","semantic","compositional","custom"],
                "sizes":[13],"contents":["single"],"symbols":["+"],
                "count":4,"seed_start":7000,
                "custom_specs":[
                  {"question":"What is 1+1?","answer":"2","answer_type":"number"},
                  {"question":"What is 2+3?","answer":"5","answer_type":"number"}]}"##,
        )
        .unwrap();
        let b = generate_battery(&p).unwrap();
        assert_eq!(b.entries.len(), 4);
        assert_eq!(b.collisions, 0);
        for e in &b.entries {
            assert!(
                e.generated && e.unique,
                "{} slot {}",
                e.combo.family,
                e.slot
            );
            assert!(
                CERTIFICATE_METHODS.contains(&e.certificate_method.as_str()),
                "{} certificate_method={:?}",
                e.combo.family,
                e.certificate_method
            );
            admit_entry(e).unwrap();
        }
        let json = b.to_json(&p);
        assert_eq!(json.matches("\"certificate_method\":").count(), 4);
        assert!(!json.contains("\"unique\": false"), "{json}");
        assert!(!json.contains("\"generated\": false"), "{json}");
    }

    #[test]
    fn non_strict_mode_still_enforces_certificate_gate() {
        // strict_distinct=false relaxes distinctness only: the
        // emitted entries are still all certified-unique.
        let p = BatteryProfile::from_json(
            r#"{"families":["tiling","semantic","compositional"],"sizes":[13],
                "contents":["single"],"symbols":["+"],"count":9,
                "seed_start":5000,"strict_distinct":false}"#,
        )
        .unwrap();
        assert!(!p.strict_distinct);
        let b = generate_battery(&p).unwrap();
        assert_eq!(b.entries.len(), 9);
        assert!(b
            .entries
            .iter()
            .all(|e| e.generated && e.unique && admit_entry(e).is_ok()));
    }

    #[test]
    fn seed_distinctness_measured() {
        for family in ["symmetry", "tiling", "irregular"] {
            let (generated, distinct, collisions) =
                measure_seed_distinctness(family, 13, "single", 5000, 20).unwrap();
            assert_eq!(generated, distinct + collisions);
            assert!(generated > 0);
            println!("{family}: generated={generated} distinct={distinct} collisions={collisions}");
        }
    }

    #[test]
    fn semantic_word_pool_valid_and_banded() {
        // Every pool word is drawable (each character has a
        // glyph), the pool has no duplicates, and every size
        // band used by `semantic_task_for_combo` is well filled.
        let glyphs: HashSet<&str> = engine_text::semantic::glyph_chars().into_iter().collect();
        let unique: HashSet<&str> = SEMANTIC_WORD_POOL.iter().copied().collect();
        assert_eq!(
            unique.len(),
            SEMANTIC_WORD_POOL.len(),
            "duplicate pool word"
        );
        for word in SEMANTIC_WORD_POOL {
            for ch in word.chars() {
                assert!(
                    glyphs.contains(ch.to_string().as_str()),
                    "word {word:?} char {ch:?} has no glyph"
                );
            }
        }
        for (lo, hi) in [(0, 23), (24, 31), (29, 37), (35, 43), (39, 47)] {
            let band = SEMANTIC_WORD_POOL
                .iter()
                .filter(|w| (lo..=hi).contains(&semantic_text_px_dims(w).0))
                .count();
            assert!(band >= 50, "word band {lo}..={hi} holds only {band}");
            println!("word band {lo}..={hi}: {band} words");
        }
        println!("semantic word pool: {} words", SEMANTIC_WORD_POOL.len());
        // Glyph pool: 22 Arabic isolated forms + 26 Latin.
        assert_eq!(arabic_glyphs().len(), 22);
    }

    #[test]
    fn semantic_scale_and_grid_honours_size() {
        // Fits at some scale: exact size x size grid.
        assert_eq!(semantic_scale_and_grid("ي", 25), (2, 25, 25));
        assert_eq!(semantic_scale_and_grid("A", 25), (3, 25, 25));
        assert_eq!(semantic_scale_and_grid("105", 41), (2, 41, 41));
        // Too wide even at scale 1: width grows to fit, height
        // stays at the declared size; never clipped, never shrunk.
        assert_eq!(semantic_scale_and_grid("SYMMETRY", 25), (1, 51, 25));
        assert_eq!(semantic_scale_and_grid("9801", 13), (1, 27, 13));
    }

    #[test]
    fn semantic_36_seeds_distinct_prompts_and_ideals() {
        // K4-style stratification for the semantic family: the
        // 12 (size x content x symbol) combinations of the K4
        // profile cycled three times, seeds from the K4 start.
        // Before the fix this shape gave 16 distinct prompts /
        // 15 distinct ideals out of 36; require >= 30 of each,
        // with every entry still passing the certificate gate.
        let profile = BatteryProfile::default();
        let mut prompts: HashSet<String> = HashSet::new();
        let mut ideals: HashSet<String> = HashSet::new();
        let mut kinds: HashSet<String> = HashSet::new();
        for i in 0..36usize {
            let combo = ParamCombo {
                family: "semantic".into(),
                size: [13, 17, 25][i % 3],
                content: ["single", "multi"][(i / 3) % 2].into(),
                symbol: ["+", "#"][(i / 6) % 2].into(),
            };
            let seed = 900_001 + i as u64;
            let (e, _stats) = generate_slot(&profile, &combo, seed, i).unwrap();
            assert!(e.generated && e.unique, "seed {seed} not certified");
            admit_entry(&e).unwrap();
            // Grid never shrinks below the declared combo size.
            assert!(e.ideal_rows.len() >= combo.size, "seed {seed} height");
            assert!(
                e.ideal_rows.iter().all(|r| r.chars().count() >= combo.size),
                "seed {seed} width"
            );
            if e.prompt.starts_with("Compute ") {
                kinds.insert("arithmetic".into());
            } else if e.prompt.contains("as glyphs") {
                kinds.insert("word".into());
            } else {
                kinds.insert("glyph".into());
            }
            prompts.insert(e.prompt.clone());
            ideals.insert(e.ideal_rows.join("\n"));
        }
        println!(
            "semantic 36 seeds: distinct prompts={} distinct ideals={} kinds={kinds:?}",
            prompts.len(),
            ideals.len()
        );
        assert_eq!(kinds.len(), 3, "all three semantic kinds appear");
        assert!(prompts.len() >= 30, "distinct prompts {}", prompts.len());
        assert!(ideals.len() >= 30, "distinct ideals {}", ideals.len());
    }

    #[test]
    fn semantic_deterministic_per_seed_and_combo() {
        let combo = ParamCombo {
            family: "semantic".into(),
            size: 25,
            content: "single".into(),
            symbol: "+".into(),
        };
        let a = semantic_task_for_combo(&combo, 424_242).unwrap();
        let b = semantic_task_for_combo(&combo, 424_242).unwrap();
        assert_eq!(a.prompt(), b.prompt());
        assert_eq!(plain_rows(&a), plain_rows(&b));
        assert!(a.task.unique && b.task.unique);
        // Neighbouring seeds are decorrelated draws, not the
        // same fixed glyph/word task.
        let prompts: HashSet<String> = (424_242..424_254)
            .map(|s| {
                semantic_task_for_combo(&combo, s)
                    .unwrap()
                    .prompt()
                    .to_string()
            })
            .collect();
        println!(
            "semantic 12 neighbouring seeds: {} distinct prompts",
            prompts.len()
        );
        assert!(prompts.len() >= 10, "distinct prompts {}", prompts.len());
    }

    #[test]
    fn semantic_glyph_dot_symbol_never_equals_body_symbol() {
        // Symbol "-" is in the extreme preset; glyph tasks default
        // to dot "-", which would make body and dots identical in
        // the prompt and the ideal (semantic audit 2026-12-20).
        let combo = ParamCombo {
            family: "semantic".into(),
            size: 25,
            content: "single".into(),
            symbol: "-".into(),
        };
        let mut glyph_tasks = 0usize;
        for seed in 800_001..800_121u64 {
            let sem = semantic_task_for_combo(&combo, seed).unwrap();
            assert!(
                !sem.prompt().contains("'-' for the body and '-' for dots"),
                "seed {seed}: body and dot symbols collide: {}",
                sem.prompt()
            );
            if sem.prompt().contains("for the body") {
                glyph_tasks += 1;
                assert!(
                    sem.prompt()
                        .contains("only the symbol '-' for the body and '+' for dots"),
                    "seed {seed}: {}",
                    sem.prompt()
                );
                assert!(sem.task.unique, "seed {seed} not certified");
            }
        }
        assert!(glyph_tasks > 0, "no glyph task drawn in 120 seeds");
        println!("semantic symbol '-': {glyph_tasks} glyph tasks in 120 seeds");
    }

    #[test]
    fn strict_distinct_rejects_same_prompt_different_ideal() {
        // Adversarial (2026-12-20 audit): answers 12 and 13 have
        // the same filled-cell count (96) at the same grid/block,
        // so both custom specs render the byte-identical prompt
        // with different ideals. Prompt distinctness and ideal
        // distinctness are separate guarantees: strict mode must
        // refuse this pair (loud exhaustion), never emit the
        // same question twice with two different correct answers.
        let p = BatteryProfile::from_json(
            r#"{"families":["custom"],"sizes":[13],"contents":["single"],
                "symbols":["+"],"count":2,"seed_start":1,
                "max_attempts_per_slot":3,
                "custom_specs":[
                  {"question":"What is six plus six?","answer":"12","answer_type":"number"},
                  {"question":"What is six plus six?","answer":"13","answer_type":"number"}]}"#,
        )
        .unwrap();
        assert!(p.strict_distinct);
        let err = generate_battery(&p).unwrap_err();
        assert!(err.contains("strict-distinct exhaustion"), "{err}");
        // The same pair with the guarantee explicitly disabled
        // is emitted, but counted: 1 distinct prompt, 1 prompt
        // collision, 2 distinct ideals, guarantee "none".
        let mut loose = p.clone();
        loose.strict_distinct = false;
        let b = generate_battery(&loose).unwrap();
        assert_eq!(b.entries.len(), 2);
        assert_eq!(b.distinct_prompts, 1);
        assert_eq!(b.prompt_collisions, 1);
        assert_eq!(b.distinct_ideals, 2);
        assert_eq!(b.collisions, 0);
        assert!(b
            .to_json(&loose)
            .contains("\"distinctness_guarantee\": \"none: strict_distinct=false"));
    }

    #[test]
    fn strict_distinct_rejects_same_ideal_different_prompt() {
        // The mirror image: two different questions, one ideal
        // drawing. Ideal distinctness alone must refuse it.
        let p = BatteryProfile::from_json(
            r#"{"families":["custom"],"sizes":[13],"contents":["single"],
                "symbols":["+"],"count":2,"seed_start":1,
                "max_attempts_per_slot":3,
                "custom_specs":[
                  {"question":"What is six plus six?","answer":"12","answer_type":"number"},
                  {"question":"What is three times four?","answer":"12","answer_type":"number"}]}"#,
        )
        .unwrap();
        assert!(p.strict_distinct);
        let err = generate_battery(&p).unwrap_err();
        assert!(err.contains("strict-distinct exhaustion"), "{err}");
    }

    #[test]
    fn semantic_strict_distinct_forced_tiny_pool() {
        // One semantic combination only (13/single/+), 200 slots
        // from seed 1: the non-strict run collides (measured
        // 197/200 distinct prompts and ideals), so this profile
        // genuinely forces duplicates. Strict mode on the same
        // profile must still emit 200 pairwise-distinct prompts
        // AND 200 pairwise-distinct ideals, by seed advancement.
        let base = r#"{"families":["semantic"],"sizes":[13],
            "contents":["single"],"symbols":["+"],"count":200,
            "seed_start":1,"strict_distinct":false}"#;
        let loose_profile = BatteryProfile::from_json(base).unwrap();
        let loose = generate_battery(&loose_profile).unwrap();
        let loose_prompts: HashSet<&str> =
            loose.entries.iter().map(|e| e.prompt.as_str()).collect();
        let loose_ideals: HashSet<String> = loose
            .entries
            .iter()
            .map(|e| e.ideal_rows.join("\n"))
            .collect();
        println!(
            "semantic tiny pool non-strict: prompts={}/200 ideals={}/200 collisions={}",
            loose_prompts.len(),
            loose_ideals.len(),
            loose.collisions
        );
        assert!(
            loose_prompts.len() < 200 && loose_ideals.len() < 200,
            "profile must force duplicates without enforcement"
        );
        // Non-strict duplicates are counted and the disabled
        // guarantee is stated in words in the output JSON.
        assert_eq!(loose.distinct_prompts, loose_prompts.len());
        assert_eq!(loose.prompt_collisions, 200 - loose_prompts.len());
        assert!(loose.prompt_collisions > 0);
        let loose_json = loose.to_json(&loose_profile);
        assert!(
            loose_json.contains("\"distinctness_guarantee\": \"none: strict_distinct=false"),
            "disabled guarantee must be loud in JSON"
        );
        assert!(
            loose_json.contains("\"prompt_collisions\": 3"),
            "{loose_json:.200}"
        );
        let strict_json = base.replace("\"strict_distinct\":false", "\"strict_distinct\":true");
        let strict_profile = BatteryProfile::from_json(&strict_json).unwrap();
        let b = generate_battery(&strict_profile).unwrap();
        let prompts: HashSet<&str> = b.entries.iter().map(|e| e.prompt.as_str()).collect();
        let ideals: HashSet<String> = b.entries.iter().map(|e| e.ideal_rows.join("\n")).collect();
        let seeds: HashSet<u64> = b.entries.iter().map(|e| e.seed).collect();
        println!(
            "semantic tiny pool strict: prompts={}/200 ideals={}/200 skipped={} consumed={}",
            prompts.len(),
            ideals.len(),
            b.seeds_skipped,
            b.seeds_consumed
        );
        assert_eq!(b.entries.len(), 200);
        assert_eq!(prompts.len(), 200, "prompts pairwise distinct");
        assert_eq!(ideals.len(), 200, "ideals pairwise distinct");
        assert_eq!(seeds.len(), 200, "seeds pairwise distinct");
        assert_eq!(b.collisions, 0);
        assert_eq!(b.prompt_collisions, 0);
        assert_eq!(b.distinct_prompts, 200);
        assert_eq!(b.distinct_tasks, 200);
        assert!(
            b.to_json(&strict_profile)
                .contains("\"distinctness_guarantee\": \"strict:"),
            "strict guarantee stated in JSON"
        );
        assert!(b.seeds_skipped > 0, "duplicates were actually rejected");
        assert!(b
            .entries
            .iter()
            .all(|e| e.generated && e.unique && admit_entry(e).is_ok()));
    }

    #[test]
    fn semantic_grid_index_strict_distinct_combinations() {
        // grid_index path, semantic only: 8 combinations, count 8.
        // Strict mode must keep combinations, prompts and ideals
        // all pairwise distinct; count 9 is pigeonhole-loud.
        let p = BatteryProfile::from_json(
            r##"{"families":["semantic"],"sizes":[13,17],
                "contents":["single","multi"],"symbols":["+","#"],
                "count":8,"seed_start":7000,"seed_encoding":"grid_index"}"##,
        )
        .unwrap();
        assert!(p.strict_distinct);
        let b = generate_battery(&p).unwrap();
        assert_eq!(b.grid_size, 8);
        let combos: HashSet<usize> = b.entries.iter().map(|e| e.combo_index).collect();
        let prompts: HashSet<&str> = b.entries.iter().map(|e| e.prompt.as_str()).collect();
        let ideals: HashSet<String> = b.entries.iter().map(|e| e.ideal_rows.join("\n")).collect();
        assert_eq!(combos.len(), 8, "combinations pairwise distinct");
        assert_eq!(prompts.len(), 8, "prompts pairwise distinct");
        assert_eq!(ideals.len(), 8, "ideals pairwise distinct");
        assert_eq!(b.collisions, 0);
        let too_many = BatteryProfile::from_json(
            r##"{"families":["semantic"],"sizes":[13,17],
                "contents":["single","multi"],"symbols":["+","#"],
                "count":9,"seed_start":7000,"seed_encoding":"grid_index"}"##,
        )
        .unwrap();
        assert!(generate_battery(&too_many)
            .unwrap_err()
            .contains("pigeonhole"));
    }

    #[test]
    fn cross_battery_gap_reproduction_without_seen_set() {
        // Reproduction (2026-12-20): strict_distinct dedupes
        // within one battery only. Two separately generated
        // batteries from the same seed range are task-for-task
        // identical (same prompt AND same ideal), and an
        // overlapping seed range shares tasks too — with no
        // cross-battery warning in either output. This is the
        // train/test leakage gap the opt-in seen-set file
        // closes; without that opt-in the behaviour is
        // unchanged by design (backward compatibility), so this
        // test pins the gap rather than the fix.
        let profile = |seed_start: u64| {
            BatteryProfile::from_json(&format!(
                r#"{{"families":["semantic"],"sizes":[13],
                    "contents":["single"],"symbols":["+"],"count":6,
                    "seed_start":{seed_start}}}"#
            ))
            .unwrap()
        };
        let a = generate_battery(&profile(100)).unwrap();
        let b = generate_battery(&profile(100)).unwrap();
        assert!(a.strict_distinct && b.strict_distinct);
        assert_eq!(a.distinct_prompts, 6);
        assert_eq!(b.distinct_prompts, 6);
        let identical = a
            .entries
            .iter()
            .filter(|x| {
                b.entries
                    .iter()
                    .any(|y| x.prompt == y.prompt && x.ideal_rows == y.ideal_rows)
            })
            .count();
        println!("cross-battery same-seed identical prompt+ideal: {identical}/6");
        assert_eq!(identical, 6, "same seed range repeats every task");
        // Overlapping range (seed_start 102 vs 100, count 6):
        // at least one identical prompt+ideal pair is shared.
        let c = generate_battery(&profile(102)).unwrap();
        let shared = a
            .entries
            .iter()
            .filter(|x| {
                c.entries
                    .iter()
                    .any(|y| x.prompt == y.prompt && x.ideal_rows == y.ideal_rows)
            })
            .count();
        println!("cross-battery overlapping-seed shared prompt+ideal: {shared}/6");
        assert!(shared >= 1, "overlapping seed range shares tasks");
        // And the output now says so loudly instead of hiding it.
        let json = a.to_json(&profile(100));
        assert!(
            json.contains("cross-battery: none (no seen_set_file"),
            "{json:.300}"
        );
        assert!(json.contains("\"cross_battery_seen_file\": null"));
    }

    fn seen_temp_path(tag: &str) -> String {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        std::env::temp_dir()
            .join(format!(
                "mizan-cross-battery-{tag}-{}-{nanos}.seen",
                std::process::id()
            ))
            .to_string_lossy()
            .into_owned()
    }

    fn semantic_seen_profile(path: &str, count: usize, strict: bool) -> BatteryProfile {
        BatteryProfile::from_json(&format!(
            r#"{{"families":["semantic"],"sizes":[13],"contents":["single"],
                "symbols":["+"],"count":{count},"seed_start":100,
                "strict_distinct":{strict},"seen_set_file":{path:?}}}"#
        ))
        .unwrap()
    }

    fn custom_seen_profile(path: &str, question: &str, answer: &str) -> BatteryProfile {
        BatteryProfile::from_json(&format!(
            r#"{{"families":["custom"],"sizes":[13],"contents":["single"],
                "symbols":["+"],"count":1,"seed_start":1,
                "max_attempts_per_slot":3,"seen_set_file":{path:?},
                "custom_specs":[{{"question":{question:?},"answer":{answer:?},
                "answer_type":"number"}}]}}"#
        ))
        .unwrap()
    }

    #[test]
    fn seen_fingerprint_covers_text_and_ideal_not_seed() {
        // SHA-256 known vectors pin the implementation.
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            sha256_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        let mut a = forged_entry(true, true, "propagation");
        a.prompt = "question".into();
        a.ideal_rows = vec!["++".into(), "+.".into()];
        let base = seen_fingerprint(&a);
        // Seed is not an input: same task, different seed,
        // identical fingerprint.
        let mut other_seed = a.clone();
        other_seed.seed = 999_999;
        other_seed.requested_seed = 999_999;
        assert_eq!(seen_fingerprint(&other_seed), base);
        // Same text, different ideal: combined and ideal move,
        // prompt fingerprint stays (so it is still caught).
        let mut other_ideal = a.clone();
        other_ideal.ideal_rows = vec!["+.".into(), "++".into()];
        let fp = seen_fingerprint(&other_ideal);
        assert_ne!(fp.combined, base.combined);
        assert_ne!(fp.ideal, base.ideal);
        assert_eq!(fp.prompt, base.prompt);
        // Same ideal, different text: mirror image.
        let mut other_prompt = a.clone();
        other_prompt.prompt = "another question".into();
        let fp = seen_fingerprint(&other_prompt);
        assert_ne!(fp.combined, base.combined);
        assert_ne!(fp.prompt, base.prompt);
        assert_eq!(fp.ideal, base.ideal);
        // Field boundaries cannot be smuggled: prompt "ab" +
        // ideal "c" is not prompt "a" + ideal "bc".
        let mut x = a.clone();
        x.prompt = "ab".into();
        x.ideal_rows = vec!["c".into()];
        let mut y = a.clone();
        y.prompt = "a".into();
        y.ideal_rows = vec!["bc".into()];
        assert_ne!(seen_fingerprint(&x).combined, seen_fingerprint(&y).combined);
    }

    #[test]
    fn cross_battery_seen_set_prevents_repeats() {
        let path = seen_temp_path("prevents");
        let _ = std::fs::remove_file(&path);
        // First battery: missing file = empty prior, created.
        let p = semantic_seen_profile(&path, 6, true);
        let first = generate_battery(&p).unwrap();
        assert_eq!(first.entries.len(), 6);
        assert_eq!(first.cross_battery_prior, 0);
        assert_eq!(first.cross_battery_rejected, 0);
        assert_eq!(first.cross_battery_appended, 6);
        // Second battery, identical profile/seed range: every
        // original task is now prior, so all 6 emitted tasks
        // must be new in prompt AND ideal, by seed advancement.
        let second = generate_battery(&p).unwrap();
        assert_eq!(second.entries.len(), 6);
        assert_eq!(second.cross_battery_prior, 6);
        assert_eq!(second.cross_battery_appended, 6);
        assert!(
            second.cross_battery_rejected >= 6,
            "rejected={}",
            second.cross_battery_rejected
        );
        for x in &second.entries {
            assert!(
                first.entries.iter().all(|y| y.prompt != x.prompt),
                "prompt leaked across batteries"
            );
            assert!(
                first.entries.iter().all(|y| y.ideal_rows != x.ideal_rows),
                "ideal leaked across batteries"
            );
        }
        let json = second.to_json(&p);
        assert!(json.contains("\"cross_battery_prior\": 6"), "{json:.300}");
        assert!(json.contains("cross-battery: candidates matching a prior"));
        // Third battery: prior grows, still no overlap with
        // either earlier battery.
        let third = generate_battery(&p).unwrap();
        assert_eq!(third.cross_battery_prior, 12);
        assert_eq!(third.cross_battery_appended, 6);
        for x in &third.entries {
            for y in first.entries.iter().chain(&second.entries) {
                assert_ne!(x.prompt, y.prompt);
                assert_ne!(x.ideal_rows, y.ideal_rows);
            }
        }
        let lines = std::fs::read_to_string(&path).unwrap();
        assert_eq!(lines.lines().count(), 18);
        assert!(lines.lines().all(|l| l.starts_with("v1 ")));
        println!(
            "cross-battery seen: prior 0->6->12, rejected2={} rejected3={}",
            second.cross_battery_rejected, third.cross_battery_rejected
        );
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn cross_battery_same_prompt_different_ideal_rejected() {
        // Answers 12/13 render the byte-identical prompt with
        // different ideals (see strict test). Across batteries
        // that is still the same question with a different
        // correct answer: loud refusal, seen file untouched.
        let path = seen_temp_path("same-prompt");
        let _ = std::fs::remove_file(&path);
        let first =
            generate_battery(&custom_seen_profile(&path, "What is six plus six?", "12")).unwrap();
        assert_eq!(first.cross_battery_appended, 1);
        let before = std::fs::read_to_string(&path).unwrap();
        let err = generate_battery(&custom_seen_profile(&path, "What is six plus six?", "13"))
            .unwrap_err();
        assert!(err.contains("cross-battery"), "{err}");
        assert!(err.contains("identical prompt"), "{err}");
        assert_eq!(std::fs::read_to_string(&path).unwrap(), before);
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn cross_battery_same_ideal_different_prompt_rejected() {
        let path = seen_temp_path("same-ideal");
        let _ = std::fs::remove_file(&path);
        generate_battery(&custom_seen_profile(&path, "What is six plus six?", "12")).unwrap();
        let before = std::fs::read_to_string(&path).unwrap();
        let err = generate_battery(&custom_seen_profile(
            &path,
            "What is three times four?",
            "12",
        ))
        .unwrap_err();
        assert!(err.contains("cross-battery"), "{err}");
        assert!(err.contains("identical ideal"), "{err}");
        assert_eq!(std::fs::read_to_string(&path).unwrap(), before);
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn cross_battery_corrupted_seen_file_fails_loudly() {
        // Every corruption shape must fail before generation
        // and leave the file byte-identical: never a silent
        // reset to "no prior tasks".
        let good_hash = "a".repeat(64);
        let variants: Vec<Vec<u8>> = vec![
            b"not a fingerprint\n".to_vec(),
            format!("v2 {good_hash} {good_hash} - {good_hash}\n").into_bytes(),
            format!("v1 {} {good_hash} - {good_hash}\n", "a".repeat(63)).into_bytes(),
            format!("v1 {good_hash} {good_hash} - {good_hash} extra\n").into_bytes(),
            format!("v1 {} {good_hash} - {good_hash}\n", "A".repeat(64)).into_bytes(),
            vec![0xff, 0xfe, b'\n'],
        ];
        for (i, bytes) in variants.iter().enumerate() {
            let path = seen_temp_path(&format!("corrupt-{i}"));
            std::fs::write(&path, bytes).unwrap();
            let err = generate_battery(&semantic_seen_profile(&path, 2, true)).unwrap_err();
            assert!(
                err.contains("seen_set_file")
                    && (err.contains("corrupted") || err.contains("cannot read")),
                "variant {i}: {err}"
            );
            assert_eq!(
                &std::fs::read(&path).unwrap(),
                bytes,
                "variant {i} untouched"
            );
            let _ = std::fs::remove_file(&path);
        }
    }

    #[test]
    fn cross_battery_empty_seen_file_is_empty_prior() {
        let path = seen_temp_path("empty");
        std::fs::write(&path, "").unwrap();
        let p = semantic_seen_profile(&path, 3, true);
        let b = generate_battery(&p).unwrap();
        assert_eq!(b.entries.len(), 3);
        assert_eq!(b.cross_battery_prior, 0);
        assert_eq!(b.cross_battery_rejected, 0);
        assert_eq!(b.cross_battery_appended, 3);
        assert_eq!(std::fs::read_to_string(&path).unwrap().lines().count(), 3);
        let _ = std::fs::remove_file(&path);
        // Profile parsing: null = opt-out, empty/non-string loud.
        let null = BatteryProfile::from_json(r#"{"seen_set_file":null}"#).unwrap();
        assert_eq!(null.seen_set_file, None);
        assert!(BatteryProfile::from_json(r#"{"seen_set_file":""}"#).is_err());
        assert!(BatteryProfile::from_json(r#"{"seen_set_file":7}"#).is_err());
        assert_eq!(BatteryProfile::default().seen_set_file, None);
    }

    #[test]
    fn cross_battery_seen_set_applies_when_strict_distinct_false() {
        // Opting into the seen file is an explicit leakage
        // guard: --allow-collisions relaxes within-battery
        // distinctness only, never cross-battery rejection.
        let path = seen_temp_path("non-strict");
        let _ = std::fs::remove_file(&path);
        let p = semantic_seen_profile(&path, 6, false);
        assert!(!p.strict_distinct);
        let first = generate_battery(&p).unwrap();
        assert_eq!(first.cross_battery_appended, first.distinct_tasks);
        let second = generate_battery(&p).unwrap();
        assert_eq!(second.entries.len(), 6);
        assert!(second.cross_battery_rejected >= 1);
        for x in &second.entries {
            assert!(first.entries.iter().all(|y| y.prompt != x.prompt));
            assert!(first.entries.iter().all(|y| y.ideal_rows != x.ideal_rows));
        }
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    #[allow(clippy::field_reassign_with_default)]
    fn headline_battery_requires_secret_seed_and_seen_set() {
        // Gap 3 regression: the public default seed stream is
        // diagnostic-only; headline issuance refuses it, refuses
        // a missing seen-set, and emits commitment + canary
        // (manifest only) when the protocol is honoured.
        let mut p = BatteryProfile::default();
        p.headline = true;
        p.count = 2;
        assert!(
            generate_battery(&p).is_err(),
            "default seed accepted headline"
        );
        p.seed_start = (1u64 << 63) + 12345;
        assert!(
            generate_battery(&p).is_err(),
            "headline without seen-set accepted"
        );
        let path = seen_temp_path("headline");
        let _ = std::fs::remove_file(&path);
        p.seen_set_file = Some(path.clone());
        let b = generate_battery(&p).unwrap();
        assert!(b.headline);
        let commitment = b.seed_commitment.clone().unwrap();
        assert!(verify_seed_commitment(p.seed_start, p.count, &commitment));
        assert!(!verify_seed_commitment(
            p.seed_start + 1,
            p.count,
            &commitment
        ));
        let canary = b.canary.clone().unwrap();
        assert!(canary.starts_with("mizan-canary-"));
        for e in &b.entries {
            assert!(!e.prompt.contains(&canary), "canary leaked into prompt");
        }
        // Derived slot seeds are not the public sequential stream.
        assert_ne!(derive_secret_seed(p.seed_start, 0), p.seed_start);
        assert_ne!(
            derive_secret_seed(p.seed_start, 0),
            derive_secret_seed(p.seed_start, 1)
        );
        let json = b.to_json(&p);
        assert!(json.contains("\"headline\": true"), "{json}");
        assert!(json.contains(&commitment));
        let _ = std::fs::remove_file(&path);
        // Partially-gated family refused headline.
        let mut pp = p.clone();
        pp.families = vec!["semantic".into()];
        assert!(generate_battery(&pp).is_err());
        // Diagnostic default stays non-headline and labelled.
        let d = generate_battery(&BatteryProfile {
            count: 1,
            ..Default::default()
        })
        .unwrap();
        assert!(!d.headline && d.seed_commitment.is_none() && d.canary.is_none());
    }
}
