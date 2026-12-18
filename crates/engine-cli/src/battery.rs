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
//! itself can still return `generated:false` for a seed whose
//! uniqueness proof did not close, in which case the slot is
//! retried with offset seeds and the actual seed is recorded).
//!
//! Distinctness guarantee (Mohamed order 2026-12-18): strict
//! mode is the default. A candidate task is accepted only when
//! its full prompt+ideal key (and actual seed) has not been
//! accepted before; duplicates advance the seed deterministically
//! (`seed+1, seed+2, ...`) and are counted in `seeds_skipped`.
//! Therefore an emitted strict battery is pairwise distinct by
//! construction, at any size. The honest boundary is exhaustion:
//! a finite task space cannot supply more distinct tasks than it
//! contains (pigeonhole), so after `max_attempts_per_slot`
//! rejected candidates the battery fails loudly instead of
//! emitting a collision. Proven in `lean/SeedDistinctness.lean`.
//! The optional `grid_index` seed encoding additionally derives
//! the parameter combination from the seed itself
//! (`grid[seed % grid_size]`); with `count <= grid_size` distinct
//! consecutive seeds then give distinct parameter combinations
//! by construction.

use engine_complexity::complexity::permute_task;
use engine_core::blocks::is_valid_token;
use engine_core::json_str;
use engine_generation::drawing::{
    generate_propagation_task, PropagationOptions, PROPAGATION_FAMILIES,
};
use engine_text::compositional::{generate_compositional_task, CompositionalOptions};
use engine_text::custom::{generate_custom_task, JsonValue};
use engine_text::semantic::{
    generate_arithmetic_task, generate_glyph_task, generate_word_task, plain_rows, SemanticOptions,
};
use engine_text::textgen;
use std::collections::HashSet;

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
    /// whose prompt+ideal key or actual seed duplicates an
    /// accepted entry, advancing the seed deterministically.
    /// Emitted batteries are then pairwise distinct by
    /// construction; exhaustion is a loud error, never a
    /// silently emitted collision.
    pub strict_distinct: bool,
    /// Seed encoding: "slot" (combo rotates by slot, seed =
    /// seed_start+slot) or "grid_index" (combo = grid[seed %
    /// grid_size], so distinct seeds give distinct parameter
    /// combinations when count <= grid_size).
    pub seed_encoding: String,
    /// Bounded candidate attempts per slot in strict mode before
    /// declaring the distinct-task space exhausted for that slot.
    pub max_attempts_per_slot: usize,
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
    /// Whether a proven-unique task was generated.
    pub generated: bool,
    /// Proven-unique flag of the issued task.
    pub unique: bool,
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
    /// (strict mode; 0 in non-strict mode).
    pub seeds_skipped: usize,
    /// Deterministic FNV-1a hash of prompt + ideal rows.
    pub task_hash: String,
}

impl BatteryEntry {
    fn to_json(&self) -> String {
        let rows: Vec<String> = self.ideal_rows.iter().map(|r| json_str(r)).collect();
        format!(
            "{{\"order\": {}, \"slot\": {}, \"seed\": {}, \"requested_seed\": {}, \"seeds_skipped\": {}, \"combo_index\": {}, \"task_hash\": {}, \"family\": {}, \"size\": {}, \"content\": {}, \"symbol\": {}, \"generated\": {}, \"unique\": {}, \"prompt\": {}, \"prompt_symbol\": {}, \"ideal_rows\": [{}]}}",
            self.order, self.slot, self.seed, self.requested_seed, self.seeds_skipped,
            self.combo_index, json_str(&self.task_hash), json_str(&self.combo.family),
            self.combo.size,
            json_str(&self.combo.content), json_str(&self.combo.symbol), self.generated,
            self.unique, json_str(&self.prompt), json_str(&self.prompt_symbol), rows.join(", ")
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
    /// Candidate seeds rejected as duplicates / ungenerated.
    pub seeds_skipped: usize,
    /// Distinct prompt+ideal tasks among generated entries.
    pub distinct_tasks: usize,
}

impl Battery {
    /// Serialize the battery as one JSON object.
    pub fn to_json(&self, profile: &BatteryProfile) -> String {
        let entries: Vec<String> = self.entries.iter().map(|e| e.to_json()).collect();
        let excluded: Vec<String> = self.excluded.iter().map(|e| json_str(e)).collect();
        format!(
            "{{\"preset\": {}, \"count\": {}, \"grid_size\": {}, \"excluded_combinations\": [{}], \"strict_distinct\": {}, \"seed_encoding\": {}, \"seeds_consumed\": {}, \"seeds_skipped\": {}, \"distinct_tasks\": {}, \"distinct_ideals\": {}, \"collisions\": {}, \"entries\": [{}]}}",
            profile.preset.as_deref().map(json_str).unwrap_or_else(|| "null".into()),
            self.entries.len(), self.grid_size, excluded.join(", "),
            self.strict_distinct, json_str(&self.seed_encoding),
            self.seeds_consumed, self.seeds_skipped, self.distinct_tasks,
            self.distinct_ideals, self.collisions, entries.join(", ")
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

fn generate_slot(
    profile: &BatteryProfile,
    combo: &ParamCombo,
    seed: u64,
    slot: usize,
) -> Result<BatteryEntry, String> {
    let base = BatteryEntry {
        order: 0,
        slot,
        seed,
        combo: combo.clone(),
        generated: false,
        unique: false,
        prompt: String::new(),
        prompt_symbol: String::new(),
        ideal_rows: Vec::new(),
        combo_index: 0,
        requested_seed: seed,
        seeds_skipped: 0,
        task_hash: String::new(),
    };
    match combo.family.as_str() {
        "semantic" => {
            let opts = SemanticOptions {
                symbol: Some(combo.symbol.clone()),
                seed,
                ..Default::default()
            };
            let sem = match seed % 3 {
                0 => generate_arithmetic_task(
                    (seed % 90 + 10) as i64,
                    (seed / 7 % 90 + 10) as i64,
                    "+",
                    &opts,
                )?,
                1 => generate_glyph_task("ي", &opts)?,
                _ => generate_word_task(["MIZAN", "SYMBOL", "PROOF"][(seed % 3) as usize], &opts)?,
            };
            Ok(BatteryEntry {
                generated: true,
                unique: sem.task.unique,
                prompt: sem.prompt().to_string(),
                ideal_rows: plain_rows(&sem),
                ..base
            })
        }
        "compositional" => {
            let opts = CompositionalOptions {
                symbols: Some(vec![combo.symbol.clone()]),
                ..Default::default()
            };
            let comp = generate_compositional_task(seed, &opts)?;
            Ok(BatteryEntry {
                generated: true,
                unique: comp.task.unique,
                prompt: comp.prompt().to_string(),
                ideal_rows: comp.plain_rows(),
                ..base
            })
        }
        "custom" => {
            let spec = &profile.custom_specs[slot % profile.custom_specs.len()];
            let custom = generate_custom_task(spec, true, 2)
                .map_err(|e| format!("custom spec error: {e:?}"))?;
            Ok(BatteryEntry {
                generated: true,
                unique: custom.task.unique,
                prompt: custom.task.prompt.clone(),
                ideal_rows: custom.task.ideal.rows_as_text(),
                ..base
            })
        }
        family => {
            // Retry offset seeds until uniqueness closes (bounded).
            for attempt in 0..8u64 {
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
                if let Some(task) = generate_propagation_task(&opts)? {
                    let task = if profile.permutation {
                        permute_task(&task, s as i64)?.task
                    } else {
                        task
                    };
                    return Ok(BatteryEntry {
                        seed: s,
                        generated: true,
                        unique: task.unique,
                        prompt: task.prompt.clone(),
                        prompt_symbol: textgen::prompt_symbol(&task),
                        ideal_rows: task.ideal.rows_as_text(),
                        ..base
                    });
                }
            }
            Ok(base)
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

/// Generate a battery from a profile: rotate through the whole
/// covered parameter grid with fresh seeds, then stratify the
/// execution order across families.
///
/// Strict mode (default): each slot examines candidate seeds
/// `seed, seed+1, seed+2, ...` deterministically and accepts the
/// first generated task whose prompt+ideal key and actual seed
/// are both new (and, under `grid_index` encoding, whose
/// parameter combination is also new). Rejected candidates are
/// counted in `seeds_skipped`. If `max_attempts_per_slot`
/// candidates are all rejected, generation fails with an exact
/// exhaustion error: a finite task space cannot supply more
/// distinct tasks than it contains, and strict mode never emits
/// a collision instead.
pub fn generate_battery(profile: &BatteryProfile) -> Result<Battery, String> {
    profile.validate()?;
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
    let mut seen_ideal_keys: HashSet<String> = HashSet::new();
    let mut seen_seeds: HashSet<u64> = HashSet::new();
    let mut seen_combos: HashSet<usize> = HashSet::new();
    let (mut seeds_consumed, mut seeds_skipped) = (0usize, 0usize);
    for slot in 0..profile.count {
        let requested_seed = profile.seed_start.wrapping_add(slot as u64);
        if !profile.strict_distinct {
            let combo_index = if grid_index {
                (requested_seed % grid.len() as u64) as usize
            } else {
                slot % grid.len()
            };
            let mut e = generate_slot(profile, &grid[combo_index], requested_seed, slot)?;
            e.combo_index = combo_index;
            e.requested_seed = requested_seed;
            e.task_hash = task_hash(&e);
            seeds_consumed += 1;
            if e.generated {
                seen_keys.insert(task_key(&e));
            }
            entries.push(e);
            continue;
        }
        let mut accepted = None;
        for attempt in 0..profile.max_attempts_per_slot {
            let candidate_seed = requested_seed.wrapping_add(attempt as u64);
            let combo_index = if grid_index {
                (candidate_seed % grid.len() as u64) as usize
            } else {
                slot % grid.len()
            };
            seeds_consumed += 1;
            if grid_index && seen_combos.contains(&combo_index) {
                seeds_skipped += 1;
                continue;
            }
            let mut e = generate_slot(profile, &grid[combo_index], candidate_seed, slot)?;
            e.combo_index = combo_index;
            e.requested_seed = requested_seed;
            e.seeds_skipped = attempt;
            e.task_hash = task_hash(&e);
            if !e.generated
                || seen_seeds.contains(&e.seed)
                || seen_keys.contains(&task_key(&e))
                || seen_ideal_keys.contains(&e.ideal_rows.join("\n"))
            {
                seeds_skipped += 1;
                continue;
            }
            seen_keys.insert(task_key(&e));
            seen_ideal_keys.insert(e.ideal_rows.join("\n"));
            seen_seeds.insert(e.seed);
            seen_combos.insert(combo_index);
            accepted = Some(e);
            break;
        }
        match accepted {
            Some(e) => entries.push(e),
            None => {
                return Err(format!(
                    "strict-distinct exhaustion at slot {slot}: {} candidate seeds examined from requested seed {requested_seed}, all duplicate or ungenerated; the declared task space cannot supply {} pairwise-distinct tasks (finite space, pigeonhole) — enlarge sizes/families/symbols or reduce count",
                    profile.max_attempts_per_slot, profile.count
                ));
            }
        }
    }
    let mut ordered = stratified_order(&entries, |e| e.combo.family.as_str());
    for (i, e) in ordered.iter_mut().enumerate() {
        e.order = i;
    }
    let mut seen_ideals: HashSet<String> = HashSet::new();
    let mut collisions = 0usize;
    for e in &ordered {
        if e.generated && !seen_ideals.insert(e.ideal_rows.join("\n")) {
            collisions += 1;
        }
    }
    if profile.strict_distinct {
        // By construction; asserted so a future edit cannot
        // silently reintroduce collisions.
        debug_assert_eq!(collisions, 0);
        debug_assert_eq!(seen_keys.len(), ordered.len());
    }
    Ok(Battery {
        distinct_ideals: seen_ideals.len(),
        distinct_tasks: seen_keys.len(),
        collisions,
        grid_size: grid.len(),
        excluded,
        strict_distinct: profile.strict_distinct,
        seed_encoding: profile.seed_encoding.clone(),
        seeds_consumed,
        seeds_skipped,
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
            assert!(b.entries.iter().all(|e| e.generated && e.unique), "{name}");
        }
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
}
