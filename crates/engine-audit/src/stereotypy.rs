//! Distribution / stereotypy metrics over a battery of tasks.
//!
//! A fixed ruler is only as good as the variety it actually
//! issues: if generated tasks collapse onto a few shapes, rule
//! sets or prompt skeletons, a model can score by memorising the
//! stereotype. This module measures that collapse directly --
//! entropy, effective distinct count, max share, duplicate rate,
//! pairwise similarity -- over shapes, sizes, rule kinds, rule
//! sets, prompt skeletons, palettes and uniqueness methods.
//!
//! Resource contract (huge bounds): every metric is computed in
//! O(total cells + total rules) time and O(distinct signatures)
//! memory; nothing enumerates a task's state space. State-space
//! size is reported in log10 (a 200x200 grid over 8x8 values is
//! ~10^72900 drawings -- exhaustive checking is a resource
//! impossibility there, and the report says so instead of
//! pretending). Pairwise similarity is capped at
//! [`MAX_PAIRS`] deterministic pairs. Thinking-cost proxies
//! (log10 state space, prompt length per filled cell, rules per
//! cell, position-rule fraction) are descriptive diagnostics:
//! they bound naive search, they do not measure a model's
//! internal cost, and they never upgrade a proof level.
//!
//! Every report is labelled `diagnostic-metric`.

use engine_core::program::{Rule, Task, RULE_KINDS, SHAPE_KINDS};
use engine_core::{json_f64_prec, summary_f64};
use std::collections::BTreeMap;

/// Cap on deterministic pairs for similarity metrics, so the
/// metric cost stays bounded for arbitrarily large batteries.
pub const MAX_PAIRS: usize = 2000;

/// log10 state-space above which exhaustive enumeration is
/// labelled a resource impossibility (10^7 drawings).
pub const EXHAUSTIVE_LOG10_LIMIT: f64 = 7.0;

/// One categorical distribution's stereotypy summary.
///
/// Empty-evidence rule (2026-12-20): with zero observations
/// `no_data` is true and every derived statistic below is
/// `NaN`, never a finite zero -- entropy 0 / max share 0 read
/// as a measured single-category distribution, which zero
/// observations do not establish. A measured single category
/// keeps entropy 0 / effective distinct 1 / max share 1.
/// Fields stay `f64` for existing readers; `no_data`, the
/// `*_opt` accessors and JSON `null` carry the absence.
#[derive(Clone, Debug, PartialEq)]
pub struct Distribution {
    /// Distinct categories observed.
    pub distinct: usize,
    /// Total observations (the named denominator).
    pub total: usize,
    /// True iff `total == 0`: statistics below are `NaN`.
    pub no_data: bool,
    /// Shannon entropy in bits (`NaN` iff `no_data`).
    pub entropy_bits: f64,
    /// Entropy / log2(distinct) (1 = perfectly uniform over the
    /// observed categories; measured 0 when distinct == 1;
    /// `NaN` iff `no_data`).
    pub normalized_entropy: f64,
    /// Effective distinct count, 2^entropy (`NaN` iff
    /// `no_data`).
    pub effective_distinct: f64,
    /// Share of the most common category (1 = total stereotype;
    /// `NaN` iff `no_data`).
    pub max_share: f64,
    /// Chi-square statistic against uniform over observed
    /// categories (descriptive; no p-value is claimed; `NaN`
    /// iff `no_data`).
    pub chi2_uniform: f64,
}

impl Distribution {
    fn opt(&self, value: f64) -> Option<f64> {
        if self.no_data || self.total == 0 || !value.is_finite() {
            None
        } else {
            Some(value)
        }
    }
    /// `entropy_bits` as `Option`: `None` iff no data.
    pub fn entropy_bits_opt(&self) -> Option<f64> {
        self.opt(self.entropy_bits)
    }
    /// `normalized_entropy` as `Option`: `None` iff no data.
    pub fn normalized_entropy_opt(&self) -> Option<f64> {
        self.opt(self.normalized_entropy)
    }
    /// `effective_distinct` as `Option`: `None` iff no data.
    pub fn effective_distinct_opt(&self) -> Option<f64> {
        self.opt(self.effective_distinct)
    }
    /// `max_share` as `Option`: `None` iff no data.
    pub fn max_share_opt(&self) -> Option<f64> {
        self.opt(self.max_share)
    }
    /// `chi2_uniform` as `Option`: `None` iff no data.
    pub fn chi2_uniform_opt(&self) -> Option<f64> {
        self.opt(self.chi2_uniform)
    }
}

fn distribution(counts: &BTreeMap<String, usize>) -> Distribution {
    let total: usize = counts.values().sum();
    let distinct = counts.len();
    if total == 0 || distinct == 0 {
        return Distribution {
            distinct: 0,
            total: 0,
            no_data: true,
            entropy_bits: f64::NAN,
            normalized_entropy: f64::NAN,
            effective_distinct: f64::NAN,
            max_share: f64::NAN,
            chi2_uniform: f64::NAN,
        };
    }
    let mut entropy = 0.0f64;
    let mut max_share = 0.0f64;
    let expected = total as f64 / distinct as f64;
    let mut chi2 = 0.0f64;
    for &count in counts.values() {
        let p = count as f64 / total as f64;
        entropy -= p * p.log2();
        max_share = max_share.max(p);
        chi2 += (count as f64 - expected).powi(2) / expected;
    }
    Distribution {
        distinct,
        total,
        no_data: false,
        entropy_bits: entropy,
        normalized_entropy: if distinct > 1 {
            entropy / (distinct as f64).log2()
        } else {
            0.0
        },
        effective_distinct: entropy.exp2(),
        max_share,
        chi2_uniform: chi2,
    }
}

fn bump(counts: &mut BTreeMap<String, usize>, key: &str) {
    // Borrowed key: only a first-seen key is cloned. The owned
    // signature cloned every key on every bump -- per filled
    // cell for the colour/symbol usage maps.
    match counts.get_mut(key) {
        Some(n) => *n += 1,
        None => {
            counts.insert(key.to_string(), 1);
        }
    }
}

/// Prompt skeleton: digit runs collapsed to `#`, so prompts that
/// differ only in numbers share a skeleton.
///
/// Fortify 2026-12-22: the run test was ASCII-only, so a
/// prompt stating its numbers in Arabic-Indic (`١٢`) or
/// fullwidth (`１２`) digits kept every number in its
/// skeleton and skeleton stereotypy was silently undercounted
/// for exactly the non-English prompts this engine issues.
/// Any Unicode numeric character (Nd/Nl/No) now joins a run.
pub fn prompt_skeleton(prompt: &str) -> String {
    let mut out = String::with_capacity(prompt.len());
    let mut in_digits = false;
    for ch in prompt.chars() {
        if ch.is_numeric() {
            if !in_digits {
                out.push('#');
            }
            in_digits = true;
        } else {
            out.push(ch);
            in_digits = false;
        }
    }
    out
}

/// Injective signature encoding (fortify 2026-12-22): each
/// part is length-prefixed (`<byte-len>:<part>`), so the
/// concatenation parses back uniquely whatever delimiters
/// the parts themselves contain. The old delimiter joins
/// collided on hand-built values: template fields
/// `("m", "x|y")` vs `("m|x", "y")` shared one signature,
/// a rule parameter value containing `;RULE ...` forged a
/// second rule in the rule-set signature, and ideal cells
/// `color="a=b", symbol="c"` vs `color="a", symbol="b=c"`
/// shared one ideal signature -- each silently undercounting
/// distinctness, the metric this module exists to report.
fn signature(parts: &[String]) -> String {
    let mut out = String::new();
    for part in parts {
        out.push_str(&part.len().to_string());
        out.push(':');
        out.push_str(part);
    }
    out
}

fn rule_set_signature(rules: &[Rule]) -> String {
    let mut parts: Vec<String> = rules
        .iter()
        .map(|r| {
            // Unknown kind: describe_rule would panic on the
            // parameter table; sign it by kind+params instead.
            if RULE_KINDS.contains(&r.kind.as_str()) {
                engine_rules::rules::describe_rule(r)
            } else {
                format!("RULE {} {:?}", r.kind, r.params)
            }
        })
        .collect();
    parts.sort();
    signature(&parts)
}

fn template_signature(task: &Task) -> String {
    let mut parts: Vec<String> = vec![
        task.symbol_mode.clone(),
        task.shape_kind.clone(),
        task.unique.to_string(),
    ];
    parts.extend(task.rules.iter().map(|r| r.kind.clone()));
    signature(&parts)
}

/// Ideal-drawing signature: dimensions, stored row shape and
/// every cell (empty marker, or position+colour+symbol),
/// length-prefixed per part so corrupt delimiter-bearing
/// colours/symbols cannot forge another drawing.
fn ideal_signature(task: &Task) -> String {
    let mut parts: Vec<String> = vec![
        task.width.to_string(),
        task.height.to_string(),
        task.ideal.width.to_string(),
        task.ideal.height.to_string(),
    ];
    for row in &task.ideal.cells {
        parts.push(format!("row:{}", row.len()));
        for cell in row {
            match cell {
                None => parts.push(".".to_string()),
                Some(block) => {
                    parts.push(block.x.to_string());
                    parts.push(block.y.to_string());
                    parts.push(block.color.clone());
                    parts.push(block.symbol.clone());
                }
            }
        }
    }
    signature(&parts)
}

/// log10 of the full drawing state space for a task:
/// `cells * log10(1 + colours * symbols)`. Finite and cheap for
/// arbitrarily huge grids -- that is the point.
pub fn log10_state_space(task: &Task) -> f64 {
    // f64 arithmetic throughout: huge hand-built dimensions must
    // not overflow usize (panic/wrap) before the log.
    let domain = 1.0 + task.allowed_colors.len() as f64 * task.allowed_symbols.len() as f64;
    task.width as f64 * task.height as f64 * domain.log10()
}

/// Full stereotypy report over a battery.
///
/// Empty-evidence rule (2026-12-20): an empty battery sets
/// `no_data` and every derived float is `NaN` (JSON `null`,
/// summary `no_data`), never a measured zero. The same holds
/// per denominator inside a non-empty battery: pairwise means
/// with zero pairs compared, position fractions with zero
/// rule-bearing tasks, chars-per-filled with zero filled
/// ideals, and fill ratio with zero cell-bearing tasks are
/// `NaN`, with the denominator named in its own field. Counts
/// (`n_tasks`, distinct/total, pairs) stay factual. Fields
/// stay `f64` for existing readers; `*_opt` accessors are the
/// safe surface for new callers.
#[derive(Clone, Debug)]
pub struct StereotypyReport {
    /// Tasks measured (the named denominator for most means).
    pub n_tasks: usize,
    /// True iff `n_tasks == 0`: derived floats are `NaN`.
    pub no_data: bool,
    /// Distinct prompts / n.
    pub distinct_prompt_fraction: f64,
    /// Distinct ideal drawings / n.
    pub distinct_ideal_fraction: f64,
    /// Distinct rule sets / n.
    pub distinct_rule_set_fraction: f64,
    /// 1 - distinct_prompt_fraction.
    pub duplicate_prompt_rate: f64,
    /// Shape distribution.
    pub shape: Distribution,
    /// Grid-size distribution.
    pub size: Distribution,
    /// Rule-kind distribution over rule occurrences.
    pub rule_kind_occurrence: Distribution,
    /// Rule-kind distribution over per-task presence.
    pub rule_kind_presence: Distribution,
    /// Rule-set signature distribution.
    pub rule_set: Distribution,
    /// Prompt-skeleton distribution.
    pub prompt_skeleton: Distribution,
    /// Template (mode|shape|rule kinds|unique) distribution.
    pub template: Distribution,
    /// Colour usage over filled cells.
    pub color_usage: Distribution,
    /// Symbol usage over filled cells.
    pub symbol_usage: Distribution,
    /// Uniqueness-method distribution.
    pub uniqueness_method: Distribution,
    /// Distinct rule kinds used, of 11 (flexibility).
    pub rule_kind_coverage: f64,
    /// Distinct shapes used, of 10 (flexibility).
    pub shape_coverage: f64,
    /// (min, max) width observed; `(0, 0)` sentinel iff
    /// `no_data` (see `width_range_opt`, JSON renders nulls).
    pub width_range: (usize, usize),
    /// (min, max) height observed; `(0, 0)` sentinel iff
    /// `no_data` (see `height_range_opt`).
    pub height_range: (usize, usize),
    /// Mean filled-cell ratio.
    pub mean_fill_ratio: f64,
    /// Mean rules per task.
    pub mean_rules: f64,
    /// Mean position-rule fraction (pinning stereotypy).
    pub mean_position_fraction: f64,
    /// Max position-rule fraction.
    pub max_position_fraction: f64,
    /// Mean prompt length in chars.
    pub mean_prompt_chars: f64,
    /// Mean log10 state space (thinking-cost proxy).
    pub mean_log10_state_space: f64,
    /// Max log10 state space.
    pub max_log10_state_space: f64,
    /// Fraction of tasks whose state space is exhaustively
    /// enumerable within [`EXHAUSTIVE_LOG10_LIMIT`]; the rest are
    /// a resource impossibility for exhaustive checking and need
    /// a propagation certificate or stay unproven.
    pub exhaustive_feasible_fraction: f64,
    /// Mean prompt chars per filled cell (reading-cost proxy).
    pub mean_prompt_chars_per_filled: f64,
    /// Mean pairwise Jaccard similarity of rule-kind sets
    /// (capped deterministic pairs; 1 = identical kind sets).
    pub mean_rule_kind_jaccard: f64,
    /// Mean pairwise Jaccard similarity of filled-cell sets with
    /// attributes, same-size tasks only (capped pairs).
    pub mean_ideal_jaccard: f64,
    /// Pairs actually compared (denominator of
    /// `mean_rule_kind_jaccard`): at most [`MAX_PAIRS`]
    /// spread-sampled pairs, excluding pairs where both
    /// rule-kind sets are empty (no similarity evidence).
    pub pairs_compared: usize,
    /// Same-size pairs actually compared (denominator of
    /// `mean_ideal_jaccard`), excluding pairs where both
    /// ideals are empty.
    pub ideal_pairs_compared: usize,
    /// Tasks with at least one rule (denominator of the
    /// position-fraction mean/max).
    pub n_tasks_with_rules: usize,
    /// Tasks with at least one filled ideal cell (denominator
    /// of `mean_prompt_chars_per_filled`).
    pub n_tasks_with_filled_ideal: usize,
    /// Tasks with at least one grid cell (denominator of
    /// `mean_fill_ratio`).
    pub n_tasks_with_cells: usize,
    /// Diagnostic flags (thresholds documented in code; a flag
    /// is a prompt to investigate, not a verdict).
    pub flags: Vec<String>,
    /// Evidence level label: always `diagnostic-metric`.
    pub proof_level: &'static str,
}

fn jaccard(a: &std::collections::BTreeSet<String>, b: &std::collections::BTreeSet<String>) -> f64 {
    if a.is_empty() && b.is_empty() {
        return 1.0;
    }
    let inter = a.intersection(b).count() as f64;
    // |a union b| = |a| + |b| - |a cap b|: no second merge.
    let union = (a.len() + b.len()) as f64 - inter;
    inter / union
}

/// Measure stereotypy/distribution over `tasks`. Empty input
/// yields a `no_data` report (derived floats `NaN`) with a
/// flag, never a panic and never measured zeros.
pub fn measure_stereotypy(tasks: &[Task]) -> StereotypyReport {
    let n = tasks.len();
    let mut shape = BTreeMap::new();
    let mut size = BTreeMap::new();
    let mut kind_occ = BTreeMap::new();
    let mut kind_pres = BTreeMap::new();
    let mut rule_set = BTreeMap::new();
    let mut skeleton = BTreeMap::new();
    let mut template = BTreeMap::new();
    let mut color_usage = BTreeMap::new();
    let mut symbol_usage = BTreeMap::new();
    let mut method = BTreeMap::new();
    let mut prompts = std::collections::BTreeSet::new();
    let mut ideals = std::collections::BTreeSet::new();
    let mut rule_sets = std::collections::BTreeSet::new();
    let (mut width_min, mut width_max) = (usize::MAX, 0usize);
    let (mut height_min, mut height_max) = (usize::MAX, 0usize);
    let (mut fill_sum, mut rules_sum, mut pos_sum, mut pos_max) =
        (0.0, 0.0, 0.0, f64::NEG_INFINITY);
    let (mut prompt_chars_sum, mut log10_sum, mut log10_max) = (0.0, 0.0, f64::NEG_INFINITY);
    let (mut feasible, mut chars_per_filled_sum) = (0usize, 0.0f64);
    // Named sub-denominators: a task contributes to a mean
    // only when that mean's denominator exists for it.
    let (mut n_with_rules, mut n_with_filled, mut n_with_cells) = (0usize, 0usize, 0usize);

    for task in tasks {
        bump(&mut shape, &task.shape_kind);
        bump(&mut size, &format!("{}x{}", task.width, task.height));
        let mut kinds_present = std::collections::BTreeSet::new();
        for rule in &task.rules {
            bump(&mut kind_occ, &rule.kind);
            kinds_present.insert(rule.kind.clone());
        }
        for kind in kinds_present {
            bump(&mut kind_pres, &kind);
        }
        let signature = rule_set_signature(&task.rules);
        bump(&mut rule_set, &signature);
        rule_sets.insert(signature);
        let prompt_text = if task.prompt.is_empty() {
            engine_text::textgen::prompt(task)
        } else {
            task.prompt.clone()
        };
        bump(&mut skeleton, &prompt_skeleton(&prompt_text));
        prompts.insert(prompt_text.clone());
        bump(&mut template, &template_signature(task));
        ideals.insert(ideal_signature(task));
        for block in task.ideal.filled_cells() {
            bump(&mut color_usage, &block.color);
            bump(&mut symbol_usage, &block.symbol);
        }
        bump(
            &mut method,
            if task.uniqueness_method.is_empty() {
                "(none)"
            } else {
                &task.uniqueness_method
            },
        );
        width_min = width_min.min(task.width);
        width_max = width_max.max(task.width);
        height_min = height_min.min(task.height);
        height_max = height_max.max(task.height);
        let cells = task.width as f64 * task.height as f64;
        let n_filled = task.ideal.n_filled();
        if cells > 0.0 {
            n_with_cells += 1;
            fill_sum += n_filled as f64 / cells;
        }
        rules_sum += task.rules.len() as f64;
        if !task.rules.is_empty() {
            n_with_rules += 1;
            let pos = task.rules.iter().filter(|r| r.kind == "position").count() as f64
                / task.rules.len() as f64;
            pos_sum += pos;
            pos_max = pos_max.max(pos);
        }
        let prompt_chars = prompt_text.chars().count() as f64;
        prompt_chars_sum += prompt_chars;
        if n_filled > 0 {
            n_with_filled += 1;
            chars_per_filled_sum += prompt_chars / n_filled as f64;
        }
        let log10 = log10_state_space(task);
        log10_sum += log10;
        log10_max = log10_max.max(log10);
        if log10 <= EXHAUSTIVE_LOG10_LIMIT {
            feasible += 1;
        }
    }

    // Capped deterministic pairwise similarity.
    //
    // Fortify 2026-12-22: the old cap took the first
    // MAX_PAIRS pairs in lexicographic (i, j) order -- a star
    // sample in which the earliest tasks are compared against
    // everything and late-late pairs are never compared. The
    // mean was a function of battery order, not of the
    // battery: one special task among 999 identical ones
    // measured mean rule-kind Jaccard 0.5005 with the special
    // task first and 0.9990 with it last (true mean 0.9980),
    // with no flag disclosing the truncation. The sample is
    // now (a) spread evenly over the whole pair-ordinal space
    // and (b) taken over tasks sorted by a canonical key, so
    // the reported mean is a permutation-invariant estimate
    // of the full pairwise mean; a flag names the sampling
    // whenever the cap binds. Pairs in which both sets are
    // empty (two rule-less tasks, two empty ideals) carry no
    // similarity evidence and leave the denominator, under
    // the same empty-evidence rule as every other statistic
    // here; degenerate tasks are flagged separately above.
    let kind_sets: Vec<std::collections::BTreeSet<String>> = tasks
        .iter()
        .map(|t| t.rules.iter().map(|r| r.kind.clone()).collect())
        .collect();
    let ideal_sets: Vec<std::collections::BTreeSet<String>> = tasks
        .iter()
        .map(|t| {
            t.ideal
                .filled_cells()
                .iter()
                .map(|b| {
                    signature(&[
                        b.x.to_string(),
                        b.y.to_string(),
                        b.color.clone(),
                        b.symbol.clone(),
                    ])
                })
                .collect()
        })
        .collect();
    // Canonical task order: identical tasks are interchangeable,
    // so sorting makes the sample a function of the multiset.
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by_cached_key(|&i| {
        // Part counts included: an empty-string kind must not
        // be able to shift the kind/ideal boundary and tie two
        // metrically different tasks in the canonical order.
        let mut parts: Vec<String> = vec![
            tasks[i].width.to_string(),
            tasks[i].height.to_string(),
            kind_sets[i].len().to_string(),
        ];
        parts.extend(kind_sets[i].iter().cloned());
        parts.push(ideal_sets[i].len().to_string());
        parts.extend(ideal_sets[i].iter().cloned());
        signature(&parts)
    });
    let total_pairs: u128 = if n >= 2 {
        (n as u128) * ((n - 1) as u128) / 2
    } else {
        0
    };
    let sampled: u128 = total_pairs.min(MAX_PAIRS as u128);
    let (mut pairs, mut kind_jac_sum, mut ideal_jac_sum, mut ideal_pairs) =
        (0usize, 0.0, 0.0, 0usize);
    // Multiplicative-step ordinals: a fixed stride over the
    // ordinal space aliases against structured pair blocks
    // (the 999 cross pairs of one special task sit at regular
    // ordinal intervals and a plain stride missed every one,
    // reporting 1.0000 against a true 0.9980). A step coprime
    // to the pair count permutes the ordinals deterministically
    // and hits every block in proportion.
    let step: u128 = {
        if total_pairs <= 1 {
            1
        } else {
            let mut s = 2_654_435_761u128 % total_pairs;
            if s == 0 {
                s = 1;
            }
            let gcd = |mut a: u128, mut b: u128| {
                while b != 0 {
                    (a, b) = (b, a % b);
                }
                a
            };
            while gcd(s, total_pairs) != 1 {
                s += 1;
                if s >= total_pairs {
                    s = 1;
                }
            }
            s
        }
    };
    for k in 0..sampled {
        let ordinal = if sampled == total_pairs {
            k
        } else {
            k * step % total_pairs
        };
        // Invert the triangular numbering: row i holds the
        // pairs (i, i+1..n); pairs before row i number
        // i*(2n-i-1)/2. Binary-search the row, then the column.
        let (mut lo, mut hi) = (0u128, (n - 1) as u128);
        while lo < hi {
            let mid = (lo + hi).div_ceil(2);
            if mid * (2 * n as u128 - mid - 1) / 2 <= ordinal {
                lo = mid;
            } else {
                hi = mid - 1;
            }
        }
        let i = lo as usize;
        let before = lo * (2 * n as u128 - lo - 1) / 2;
        let j = i + 1 + (ordinal - before) as usize;
        let (a, b) = (order[i], order[j]);
        if !(kind_sets[a].is_empty() && kind_sets[b].is_empty()) {
            pairs += 1;
            kind_jac_sum += jaccard(&kind_sets[a], &kind_sets[b]);
        }
        if tasks[a].width == tasks[b].width
            && tasks[a].height == tasks[b].height
            && !(ideal_sets[a].is_empty() && ideal_sets[b].is_empty())
        {
            ideal_pairs += 1;
            ideal_jac_sum += jaccard(&ideal_sets[a], &ideal_sets[b]);
        }
    }

    let frac = |distinct: usize| {
        if n == 0 {
            f64::NAN
        } else {
            distinct as f64 / n as f64
        }
    };
    let mean_or_nan = |sum: f64, denominator: usize| {
        if denominator == 0 {
            f64::NAN
        } else {
            sum / denominator as f64
        }
    };
    let shape_dist = distribution(&shape);
    let rule_set_dist = distribution(&rule_set);
    let mean_position_fraction = mean_or_nan(pos_sum, n_with_rules);
    let mean_rule_kind_jaccard = mean_or_nan(kind_jac_sum, pairs);
    let mut flags = Vec::new();
    if n == 0 {
        flags.push("empty battery: no distribution to measure".to_string());
    }
    let n_ruleless = tasks.iter().filter(|t| t.rules.is_empty()).count();
    if n_ruleless > 0 {
        flags.push(format!(
            "degenerate tasks: {n_ruleless} of {n} tasks have no rules"
        ));
    }
    let n_empty_ideal = tasks.iter().filter(|t| t.ideal.n_filled() == 0).count();
    if n_empty_ideal > 0 {
        flags.push(format!(
            "degenerate tasks: {n_empty_ideal} of {n} tasks have an empty ideal"
        ));
    }
    // Fortify 2026-12-22: an ideal larger than the task grid
    // (hand-built dimension disagreement) gave a fill ratio
    // above 1 with no flag; the value stays honest, the
    // degeneracy is named.
    let n_overfilled = tasks
        .iter()
        .filter(|t| {
            let cells = t.width as f64 * t.height as f64;
            cells > 0.0 && t.ideal.n_filled() as f64 > cells
        })
        .count();
    if n_overfilled > 0 {
        flags.push(format!(
            "degenerate tasks: {n_overfilled} of {n} tasks have an ideal larger than the grid (fill ratio above 1)"
        ));
    }
    if total_pairs > MAX_PAIRS as u128 {
        flags.push(format!(
            "pairwise similarity sampled: {MAX_PAIRS} of {total_pairs} pairs compared (deterministic spread sample over canonically ordered tasks; the Jaccard means are estimates, denominators named)"
        ));
    }
    if n >= 2 && prompts.len() < n {
        flags.push(format!(
            "duplicate prompts: {} distinct of {n} tasks",
            prompts.len()
        ));
    }
    if n >= 20 && shape_dist.max_share > 0.5 {
        flags.push(format!(
            "shape stereotypy: max shape share {:.2}",
            shape_dist.max_share
        ));
    }
    if n >= 20 && rule_set_dist.normalized_entropy < 0.5 && rule_set_dist.distinct > 1 {
        flags.push(format!(
            "rule-set stereotypy: normalized entropy {:.2}",
            rule_set_dist.normalized_entropy
        ));
    }
    if pairs >= 20 && mean_rule_kind_jaccard > 0.8 {
        flags.push(format!(
            "rule-kind similarity stereotypy: mean Jaccard {:.2}",
            mean_rule_kind_jaccard
        ));
    }
    if mean_position_fraction > 0.4 {
        flags.push(format!(
            "position pinning: mean position-rule fraction {:.2}",
            mean_position_fraction
        ));
    }
    if n > 0 && feasible < n {
        flags.push(format!(
            "resource impossibility: {} of {n} tasks exceed the \
             exhaustive log10 limit {EXHAUSTIVE_LOG10_LIMIT} \
             (max log10 state space {log10_max:.1}); those need a \
             propagation certificate or stay unproven",
            n - feasible
        ));
    }

    StereotypyReport {
        n_tasks: n,
        no_data: n == 0,
        distinct_prompt_fraction: frac(prompts.len()),
        distinct_ideal_fraction: frac(ideals.len()),
        distinct_rule_set_fraction: frac(rule_sets.len()),
        duplicate_prompt_rate: if n == 0 {
            f64::NAN
        } else {
            1.0 - frac(prompts.len())
        },
        shape: shape_dist,
        size: distribution(&size),
        // Only known kinds/shapes count toward coverage, capped
        // at 1: unknown hand-built labels must not inflate it
        // past 100%.
        rule_kind_coverage: if n == 0 {
            f64::NAN
        } else {
            (kind_occ
                .keys()
                .filter(|k| RULE_KINDS.contains(&k.as_str()))
                .count() as f64
                / RULE_KINDS.len() as f64)
                .min(1.0)
        },
        shape_coverage: if n == 0 {
            f64::NAN
        } else {
            (shape
                .keys()
                .filter(|k| SHAPE_KINDS.contains(&k.as_str()))
                .count() as f64
                / SHAPE_KINDS.len() as f64)
                .min(1.0)
        },
        rule_kind_occurrence: distribution(&kind_occ),
        rule_kind_presence: distribution(&kind_pres),
        rule_set: rule_set_dist,
        prompt_skeleton: distribution(&skeleton),
        template: distribution(&template),
        color_usage: distribution(&color_usage),
        symbol_usage: distribution(&symbol_usage),
        uniqueness_method: distribution(&method),
        width_range: if n == 0 {
            (0, 0)
        } else {
            (width_min, width_max)
        },
        height_range: if n == 0 {
            (0, 0)
        } else {
            (height_min, height_max)
        },
        mean_fill_ratio: mean_or_nan(fill_sum, n_with_cells),
        mean_rules: mean_or_nan(rules_sum, n),
        mean_position_fraction,
        max_position_fraction: if n_with_rules == 0 { f64::NAN } else { pos_max },
        mean_prompt_chars: mean_or_nan(prompt_chars_sum, n),
        mean_log10_state_space: mean_or_nan(log10_sum, n),
        max_log10_state_space: if n == 0 { f64::NAN } else { log10_max },
        exhaustive_feasible_fraction: frac(feasible),
        mean_prompt_chars_per_filled: mean_or_nan(chars_per_filled_sum, n_with_filled),
        mean_rule_kind_jaccard,
        mean_ideal_jaccard: mean_or_nan(ideal_jac_sum, ideal_pairs),
        pairs_compared: pairs,
        ideal_pairs_compared: ideal_pairs,
        n_tasks_with_rules: n_with_rules,
        n_tasks_with_filled_ideal: n_with_filled,
        n_tasks_with_cells: n_with_cells,
        flags,
        proof_level: "diagnostic-metric",
    }
}

/// JSON rendering gated on a named denominator: no data (or a
/// non-finite value) renders `null`, never a measured zero.
fn json_f64_data(x: f64, prec: usize, has_data: bool) -> String {
    if has_data {
        json_f64_prec(x, prec)
    } else {
        "null".to_string()
    }
}

/// Summary rendering gated on a named denominator: no data
/// renders the explicit `no_data` marker.
fn summary_f64_data(x: f64, prec: usize, has_data: bool) -> String {
    if has_data {
        summary_f64(x, prec)
    } else {
        "no_data".to_string()
    }
}

fn dist_json(d: &Distribution) -> String {
    // `no_data` is inserted only when true, so a measured
    // distribution's JSON stays byte-identical to before.
    let no_data = if d.no_data || d.total == 0 {
        ", \"no_data\": true"
    } else {
        ""
    };
    let has = !(d.no_data || d.total == 0);
    format!(
        "{{\"distinct\": {}, \"total\": {}{}, \"entropy_bits\": {}, \
         \"normalized_entropy\": {}, \"effective_distinct\": {}, \
         \"max_share\": {}, \"chi2_uniform\": {}}}",
        d.distinct,
        d.total,
        no_data,
        json_f64_data(d.entropy_bits, 4, has),
        json_f64_data(d.normalized_entropy, 4, has),
        json_f64_data(d.effective_distinct, 2, has),
        json_f64_data(d.max_share, 4, has),
        json_f64_data(d.chi2_uniform, 2, has)
    )
}

impl StereotypyReport {
    fn opt(&self, value: f64, denominator: usize) -> Option<f64> {
        if self.no_data || denominator == 0 || !value.is_finite() {
            None
        } else {
            Some(value)
        }
    }
    /// `distinct_prompt_fraction` as `Option` (`None` iff no
    /// tasks measured).
    pub fn distinct_prompt_fraction_opt(&self) -> Option<f64> {
        self.opt(self.distinct_prompt_fraction, self.n_tasks)
    }
    /// `distinct_ideal_fraction` as `Option`.
    pub fn distinct_ideal_fraction_opt(&self) -> Option<f64> {
        self.opt(self.distinct_ideal_fraction, self.n_tasks)
    }
    /// `distinct_rule_set_fraction` as `Option`.
    pub fn distinct_rule_set_fraction_opt(&self) -> Option<f64> {
        self.opt(self.distinct_rule_set_fraction, self.n_tasks)
    }
    /// `duplicate_prompt_rate` as `Option`: an empty battery
    /// has no duplicate rate, not a measured 0.
    pub fn duplicate_prompt_rate_opt(&self) -> Option<f64> {
        self.opt(self.duplicate_prompt_rate, self.n_tasks)
    }
    /// `rule_kind_coverage` as `Option`.
    pub fn rule_kind_coverage_opt(&self) -> Option<f64> {
        self.opt(self.rule_kind_coverage, self.n_tasks)
    }
    /// `shape_coverage` as `Option`.
    pub fn shape_coverage_opt(&self) -> Option<f64> {
        self.opt(self.shape_coverage, self.n_tasks)
    }
    /// `width_range` as `Option`: `None` iff no tasks.
    pub fn width_range_opt(&self) -> Option<(usize, usize)> {
        if self.no_data || self.n_tasks == 0 {
            None
        } else {
            Some(self.width_range)
        }
    }
    /// `height_range` as `Option`: `None` iff no tasks.
    pub fn height_range_opt(&self) -> Option<(usize, usize)> {
        if self.no_data || self.n_tasks == 0 {
            None
        } else {
            Some(self.height_range)
        }
    }
    /// `mean_fill_ratio` as `Option` (denominator
    /// `n_tasks_with_cells`).
    pub fn mean_fill_ratio_opt(&self) -> Option<f64> {
        self.opt(self.mean_fill_ratio, self.n_tasks_with_cells)
    }
    /// `mean_rules` as `Option`.
    pub fn mean_rules_opt(&self) -> Option<f64> {
        self.opt(self.mean_rules, self.n_tasks)
    }
    /// `mean_position_fraction` as `Option` (denominator
    /// `n_tasks_with_rules`).
    pub fn mean_position_fraction_opt(&self) -> Option<f64> {
        self.opt(self.mean_position_fraction, self.n_tasks_with_rules)
    }
    /// `max_position_fraction` as `Option` (denominator
    /// `n_tasks_with_rules`).
    pub fn max_position_fraction_opt(&self) -> Option<f64> {
        self.opt(self.max_position_fraction, self.n_tasks_with_rules)
    }
    /// `mean_prompt_chars` as `Option`.
    pub fn mean_prompt_chars_opt(&self) -> Option<f64> {
        self.opt(self.mean_prompt_chars, self.n_tasks)
    }
    /// `mean_log10_state_space` as `Option`.
    pub fn mean_log10_state_space_opt(&self) -> Option<f64> {
        self.opt(self.mean_log10_state_space, self.n_tasks)
    }
    /// `max_log10_state_space` as `Option`.
    pub fn max_log10_state_space_opt(&self) -> Option<f64> {
        self.opt(self.max_log10_state_space, self.n_tasks)
    }
    /// `exhaustive_feasible_fraction` as `Option`.
    pub fn exhaustive_feasible_fraction_opt(&self) -> Option<f64> {
        self.opt(self.exhaustive_feasible_fraction, self.n_tasks)
    }
    /// `mean_prompt_chars_per_filled` as `Option`
    /// (denominator `n_tasks_with_filled_ideal`).
    pub fn mean_prompt_chars_per_filled_opt(&self) -> Option<f64> {
        self.opt(
            self.mean_prompt_chars_per_filled,
            self.n_tasks_with_filled_ideal,
        )
    }
    /// `mean_rule_kind_jaccard` as `Option` (denominator
    /// `pairs_compared`).
    pub fn mean_rule_kind_jaccard_opt(&self) -> Option<f64> {
        self.opt(self.mean_rule_kind_jaccard, self.pairs_compared)
    }
    /// `mean_ideal_jaccard` as `Option` (denominator
    /// `ideal_pairs_compared`).
    pub fn mean_ideal_jaccard_opt(&self) -> Option<f64> {
        self.opt(self.mean_ideal_jaccard, self.ideal_pairs_compared)
    }

    /// One-line summary with named denominators; every
    /// statistic whose denominator is zero reads `no_data`,
    /// never a measured zero.
    pub fn summary(&self) -> String {
        let n = self.n_tasks;
        format!(
            "stereotypy: n_tasks={}{} duplicate_prompt_rate={} \
             distinct_prompt_fraction={} shape_max_share={} \
             rule_kind_coverage={} shape_coverage={} \
             mean_fill_ratio={} (tasks_with_cells={}) \
             mean_position_fraction={} (tasks_with_rules={}) \
             mean_log10_state_space={} max_log10_state_space={} \
             exhaustive_feasible_fraction={} \
             mean_prompt_chars_per_filled={} \
             (tasks_with_filled_ideal={}) \
             mean_rule_kind_jaccard={} (pairs_compared={}) \
             mean_ideal_jaccard={} (ideal_pairs_compared={})",
            n,
            if self.no_data || n == 0 {
                " no_data"
            } else {
                ""
            },
            summary_f64_data(self.duplicate_prompt_rate, 4, n > 0),
            summary_f64_data(self.distinct_prompt_fraction, 4, n > 0),
            summary_f64_data(
                self.shape.max_share,
                4,
                !(self.shape.no_data || self.shape.total == 0)
            ),
            summary_f64_data(self.rule_kind_coverage, 4, n > 0),
            summary_f64_data(self.shape_coverage, 4, n > 0),
            summary_f64_data(self.mean_fill_ratio, 4, self.n_tasks_with_cells > 0),
            self.n_tasks_with_cells,
            summary_f64_data(self.mean_position_fraction, 4, self.n_tasks_with_rules > 0),
            self.n_tasks_with_rules,
            summary_f64_data(self.mean_log10_state_space, 2, n > 0),
            summary_f64_data(self.max_log10_state_space, 2, n > 0),
            summary_f64_data(self.exhaustive_feasible_fraction, 4, n > 0),
            summary_f64_data(
                self.mean_prompt_chars_per_filled,
                1,
                self.n_tasks_with_filled_ideal > 0
            ),
            self.n_tasks_with_filled_ideal,
            summary_f64_data(self.mean_rule_kind_jaccard, 4, self.pairs_compared > 0),
            self.pairs_compared,
            summary_f64_data(self.mean_ideal_jaccard, 4, self.ideal_pairs_compared > 0),
            self.ideal_pairs_compared,
        )
    }

    /// JSON rendering (stable keys). A measured battery's JSON
    /// is byte-identical to before the empty-evidence rule;
    /// empty evidence inserts `"no_data": true` and renders
    /// every derived statistic `null` (ranges as
    /// `[null, null]`), never finite zeros.
    pub fn to_json(&self) -> String {
        let flags: Vec<String> = self
            .flags
            .iter()
            .map(|f| engine_core::json_str(f))
            .collect();
        let has = !(self.no_data || self.n_tasks == 0);
        let no_data = if has { "" } else { ", \"no_data\": true" };
        let range = |r: (usize, usize)| {
            if has {
                format!("[{}, {}]", r.0, r.1)
            } else {
                "[null, null]".to_string()
            }
        };
        format!(
            "{{\"n_tasks\": {}{}, \"distinct_prompt_fraction\": {}, \
             \"distinct_ideal_fraction\": {}, \
             \"distinct_rule_set_fraction\": {}, \
             \"duplicate_prompt_rate\": {}, \"shape\": {}, \"size\": {}, \
             \"rule_kind_occurrence\": {}, \"rule_kind_presence\": {}, \
             \"rule_set\": {}, \"prompt_skeleton\": {}, \"template\": {}, \
             \"color_usage\": {}, \"symbol_usage\": {}, \
             \"uniqueness_method\": {}, \"rule_kind_coverage\": {}, \
             \"shape_coverage\": {}, \"width_range\": {}, \
             \"height_range\": {}, \"mean_fill_ratio\": {}, \
             \"mean_rules\": {}, \"mean_position_fraction\": {}, \
             \"max_position_fraction\": {}, \"mean_prompt_chars\": {}, \
             \"mean_log10_state_space\": {}, \
             \"max_log10_state_space\": {}, \
             \"exhaustive_feasible_fraction\": {}, \
             \"mean_prompt_chars_per_filled\": {}, \
             \"mean_rule_kind_jaccard\": {}, \
             \"mean_ideal_jaccard\": {}, \"pairs_compared\": {}, \
             \"flags\": [{}], \"proof_level\": {}}}",
            self.n_tasks,
            no_data,
            json_f64_data(self.distinct_prompt_fraction, 4, has),
            json_f64_data(self.distinct_ideal_fraction, 4, has),
            json_f64_data(self.distinct_rule_set_fraction, 4, has),
            json_f64_data(self.duplicate_prompt_rate, 4, has),
            dist_json(&self.shape),
            dist_json(&self.size),
            dist_json(&self.rule_kind_occurrence),
            dist_json(&self.rule_kind_presence),
            dist_json(&self.rule_set),
            dist_json(&self.prompt_skeleton),
            dist_json(&self.template),
            dist_json(&self.color_usage),
            dist_json(&self.symbol_usage),
            dist_json(&self.uniqueness_method),
            json_f64_data(self.rule_kind_coverage, 4, has),
            json_f64_data(self.shape_coverage, 4, has),
            range(self.width_range),
            range(self.height_range),
            json_f64_data(self.mean_fill_ratio, 4, self.n_tasks_with_cells > 0),
            json_f64_data(self.mean_rules, 2, has),
            json_f64_data(self.mean_position_fraction, 4, self.n_tasks_with_rules > 0),
            json_f64_data(self.max_position_fraction, 4, self.n_tasks_with_rules > 0),
            json_f64_data(self.mean_prompt_chars, 1, has),
            json_f64_data(self.mean_log10_state_space, 2, has),
            json_f64_data(self.max_log10_state_space, 2, has),
            json_f64_data(self.exhaustive_feasible_fraction, 4, has),
            json_f64_data(
                self.mean_prompt_chars_per_filled,
                1,
                self.n_tasks_with_filled_ideal > 0
            ),
            json_f64_data(self.mean_rule_kind_jaccard, 4, self.pairs_compared > 0),
            json_f64_data(self.mean_ideal_jaccard, 4, self.ideal_pairs_compared > 0),
            self.pairs_compared,
            flags.join(", "),
            engine_core::json_str(self.proof_level)
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use engine_core::blocks::{Block, Drawing};

    fn task(id: &str, shape: &str, color: &str, unique: bool) -> Task {
        let ideal = Drawing::from_cells(2, 2, [Block::new(0, 0, color, "*")]);
        let mut task = Task::new(
            id,
            1,
            2,
            2,
            shape,
            "constrained",
            vec!["*".into()],
            vec!["red".into(), "blue".into()],
            vec![Rule::from_pairs(
                "count",
                &[
                    ("target", "color"),
                    ("value", color),
                    ("n", "1"),
                    ("op", "=="),
                ],
            )],
            ideal,
        );
        task.unique = unique;
        task.uniqueness_method = if unique {
            "exhaustive".into()
        } else {
            String::new()
        };
        task.prompt = engine_text::textgen::prompt(&task);
        task
    }

    #[test]
    fn duplicates_are_stereotypy() {
        let tasks: Vec<Task> = (0..10)
            .map(|i| task(&format!("t{i}"), "line", "red", true))
            .collect();
        let report = measure_stereotypy(&tasks);
        assert_eq!(report.n_tasks, 10);
        assert!((report.duplicate_prompt_rate - 0.9).abs() < 1e-9);
        assert_eq!(report.shape.max_share, 1.0);
        assert_eq!(report.shape.entropy_bits, 0.0);
        assert!(report.flags.iter().any(|f| f.contains("duplicate")));
        assert_eq!(report.proof_level, "diagnostic-metric");
    }

    #[test]
    fn varied_battery_has_entropy() {
        let shapes = ["line", "cross", "ring", "pyramid"];
        let tasks: Vec<Task> = (0..40)
            .map(|i| {
                task(
                    &format!("t{i}"),
                    shapes[i % 4],
                    if i % 2 == 0 { "red" } else { "blue" },
                    i % 3 == 0,
                )
            })
            .collect();
        let report = measure_stereotypy(&tasks);
        assert!((report.shape.normalized_entropy - 1.0).abs() < 1e-9);
        assert!((report.shape.effective_distinct - 4.0).abs() < 1e-9);
        assert!(report.distinct_prompt_fraction > 0.1);
        assert!(report
            .to_json()
            .contains("\"proof_level\": \"diagnostic-metric\""));
    }

    #[test]
    fn huge_bounds_are_cheap_and_labelled() {
        // 500x500 over 8x8: log10 state space ~455k, computed
        // without enumerating anything.
        let ideal = Drawing::from_cells(500, 500, [Block::new(0, 0, "red", "*")]);
        let task = Task::new(
            "huge",
            1,
            500,
            500,
            "irregular",
            "constrained",
            (0..8).map(|i| format!("s{i}")).collect(),
            (0..8).map(|i| format!("c{i}")).collect(),
            vec![],
            ideal,
        );
        let report = measure_stereotypy(&[task]);
        assert!(report.max_log10_state_space > 400_000.0);
        assert_eq!(report.exhaustive_feasible_fraction, 0.0);
        assert!(report
            .flags
            .iter()
            .any(|f| f.contains("resource impossibility")));
    }

    #[test]
    fn empty_battery_is_no_data_not_panic() {
        let report = measure_stereotypy(&[]);
        assert_eq!(report.n_tasks, 0);
        assert!(report.no_data);
        assert!(!report.flags.is_empty());
    }

    #[test]
    fn adversarial_stereotypy_bounds() {
        // Unknown kinds/shapes (hand-mutated) must not panic or
        // inflate coverage past 1.
        let mut tasks = Vec::new();
        for i in 0..12 {
            let mut task = task(&format!("t{i}"), "line", "red", true);
            task.shape_kind = format!("shape{i}");
            task.rules = vec![Rule {
                kind: format!("bogus{i}"),
                params: vec![],
            }];
            tasks.push(task);
        }
        let report = measure_stereotypy(&tasks);
        assert!(report.rule_kind_coverage <= 1.0);
        assert!(report.shape_coverage <= 1.0);
        assert_eq!(report.rule_kind_coverage, 0.0);
        // Huge hand-built dimensions: finite log, no overflow.
        let mut huge = task("huge", "line", "red", true);
        huge.width = usize::MAX / 2;
        huge.height = 4;
        assert!(log10_state_space(&huge).is_finite());
        // Rule-less tasks are flagged degenerate.
        let mut bare = task("bare", "line", "red", true);
        bare.rules.clear();
        let report = measure_stereotypy(&[bare]);
        assert!(report.flags.iter().any(|f| f.contains("no rules")));
    }

    #[test]
    fn empty_evidence_is_no_data_not_measured_zero_20261220() {
        // Empty battery: every derived float is undefined, not 0.
        let r = measure_stereotypy(&[]);
        let floats = [
            r.distinct_prompt_fraction,
            r.distinct_ideal_fraction,
            r.distinct_rule_set_fraction,
            r.duplicate_prompt_rate,
            r.rule_kind_coverage,
            r.shape_coverage,
            r.mean_fill_ratio,
            r.mean_rules,
            r.mean_position_fraction,
            r.max_position_fraction,
            r.mean_prompt_chars,
            r.mean_log10_state_space,
            r.max_log10_state_space,
            r.exhaustive_feasible_fraction,
            r.mean_prompt_chars_per_filled,
            r.mean_rule_kind_jaccard,
            r.mean_ideal_jaccard,
        ];
        assert!(floats.iter().all(|x| x.is_nan()), "{floats:?}");
        for d in [
            &r.shape,
            &r.size,
            &r.rule_kind_occurrence,
            &r.rule_kind_presence,
            &r.rule_set,
            &r.prompt_skeleton,
            &r.template,
            &r.color_usage,
            &r.symbol_usage,
            &r.uniqueness_method,
        ] {
            assert_eq!((d.distinct, d.total), (0, 0));
            assert!(
                d.entropy_bits.is_nan()
                    && d.normalized_entropy.is_nan()
                    && d.effective_distinct.is_nan()
                    && d.max_share.is_nan()
                    && d.chi2_uniform.is_nan(),
                "{d:?}"
            );
        }
        let json = r.to_json();
        assert!(json.contains("\"no_data\": true"), "{json}");
        assert!(json.contains("\"duplicate_prompt_rate\": null"), "{json}");
        assert!(json.contains("\"width_range\": [null, null]"), "{json}");
        assert!(!json.contains("0.0000"), "{json}");
        // One task: no pair compared, so pairwise means are
        // no-data, never measured dissimilarity (0).
        let one = measure_stereotypy(&[task("one", "line", "red", true)]);
        assert_eq!(one.pairs_compared, 0);
        assert!(one.mean_rule_kind_jaccard.is_nan());
        assert!(one.mean_ideal_jaccard.is_nan());
        // Rule-less tasks: position fraction has denominator 0.
        let mut bare = task("bare", "line", "red", true);
        bare.rules.clear();
        let bare = measure_stereotypy(&[bare]);
        assert!(bare.mean_position_fraction.is_nan());
        assert!(bare.max_position_fraction.is_nan());
        assert!(bare.rule_kind_occurrence.entropy_bits.is_nan());
        // Empty ideals: no filled cells, so colour/symbol usage
        // and chars-per-filled are no-data, not measured zeros.
        let mut empty_ideal = task("empty", "line", "red", true);
        empty_ideal.ideal = Drawing::empty(2, 2);
        let empty_ideal = measure_stereotypy(&[empty_ideal]);
        assert!(empty_ideal.color_usage.max_share.is_nan());
        assert!(empty_ideal.symbol_usage.max_share.is_nan());
        assert!(empty_ideal.mean_prompt_chars_per_filled.is_nan());
        assert_eq!(empty_ideal.mean_fill_ratio, 0.0);
        // Accessors and summary carry the same absence.
        assert!(r.no_data);
        assert_eq!(r.duplicate_prompt_rate_opt(), None);
        assert_eq!(r.mean_rule_kind_jaccard_opt(), None);
        assert_eq!(r.width_range_opt(), None);
        assert_eq!(r.shape.entropy_bits_opt(), None);
        assert!(r.shape.no_data);
        let summary = r.summary();
        assert!(summary.contains("n_tasks=0 no_data"), "{summary}");
        assert!(
            summary.contains("duplicate_prompt_rate=no_data"),
            "{summary}"
        );
        assert!(
            summary.contains("mean_ideal_jaccard=no_data (ideal_pairs_compared=0)"),
            "{summary}"
        );
        // Measured zeros stay measured: one category, no
        // duplicates, and the opt accessors return them.
        let measured = measure_stereotypy(&[task("m", "line", "red", true)]);
        assert!(!measured.no_data);
        assert_eq!(measured.duplicate_prompt_rate_opt(), Some(0.0));
        assert_eq!(measured.shape.entropy_bits_opt(), Some(0.0));
        assert_eq!(measured.shape.max_share_opt(), Some(1.0));
        assert_eq!(measured.mean_rule_kind_jaccard_opt(), None);
        assert!(!measured.to_json().contains("no_data"));
    }

    use engine_core::json_has_bare_nonfinite_token as bare_nonfinite_20261220;

    #[test]
    fn valid_output_fingerprint_20261220() {
        let tasks: Vec<Task> = (0..4)
            .map(|i| {
                task(
                    &format!("t{i}"),
                    ["line", "cross", "ring", "pyramid"][i],
                    if i % 2 == 0 { "red" } else { "blue" },
                    i % 3 == 0,
                )
            })
            .collect();
        let s = measure_stereotypy(&tasks).to_json();
        // Fingerprint updated 2026-12-22 (fairness form block in prompt); previously 2026-12-20 (prompt/scorer audit):
        // mean_prompt_chars rose because the word prompt now
        // states the scored answer format; tasks/ideals same.
        assert_eq!(
            (s.len(), engine_core::fnv1a(&s)),
            (2375, 17308685448015933509),
            "{s}"
        );
    }
    #[test]
    fn nonfinite_json_renders_null_20261220() {
        let tasks: Vec<Task> = (0..4)
            .map(|i| task(&format!("t{i}"), "line", "red", true))
            .collect();
        let mut r = measure_stereotypy(&tasks);
        r.distinct_prompt_fraction = f64::NAN;
        r.mean_log10_state_space = f64::INFINITY;
        r.mean_ideal_jaccard = f64::NEG_INFINITY;
        r.shape.entropy_bits = f64::NAN;
        r.shape.chi2_uniform = f64::INFINITY;
        let s = r.to_json();
        assert!(!bare_nonfinite_20261220(&s), "{s}");
        assert!(s.contains("\"distinct_prompt_fraction\": null"), "{s}");
        assert!(s.contains("\"entropy_bits\": null"), "{s}");
        let empty = measure_stereotypy(&[]).to_json();
        assert!(!bare_nonfinite_20261220(&empty), "{empty}");
    }

    #[test]
    fn fortify_pair_sampling_signatures_skeleton_20261222() {
        // Pair-cap order bias: one special task among 999
        // identical ones measured 0.5005 (special first) vs
        // 0.9990 (special last) under the lexicographic cap;
        // the true pairwise mean is 0.9980. The spread sample
        // over canonically ordered tasks is permutation
        // invariant and close to the truth, and names itself.
        let mk = |i: usize, kind: &str| {
            let mut t = task(&format!("t{i}"), "line", "red", true);
            t.rules = vec![Rule {
                kind: kind.into(),
                params: vec![],
            }];
            t.prompt = format!("p{i}");
            t
        };
        let mut star: Vec<Task> = vec![mk(0, "symmetry")];
        star.extend((1..1000).map(|i| mk(i, "count")));
        let mut star_rev = star.clone();
        star_rev.reverse();
        let fwd = measure_stereotypy(&star);
        let rev = measure_stereotypy(&star_rev);
        assert_eq!(fwd.pairs_compared, MAX_PAIRS);
        assert!(
            (fwd.mean_rule_kind_jaccard - rev.mean_rule_kind_jaccard).abs() < 1e-12,
            "{} vs {}",
            fwd.mean_rule_kind_jaccard,
            rev.mean_rule_kind_jaccard
        );
        assert!(
            (fwd.mean_rule_kind_jaccard - 0.9980).abs() < 0.01,
            "{}",
            fwd.mean_rule_kind_jaccard
        );
        assert!(
            fwd.flags.iter().any(|f| f.contains("sampled")),
            "{:?}",
            fwd.flags
        );
        // Signature collisions on delimiter-bearing hand-built
        // values: template fields, ideal colour/symbol.
        let mut a = task("a", "line", "red", true);
        a.shape_kind = "x|y".into();
        a.symbol_mode = "m".into();
        let mut b = task("b", "line", "red", true);
        b.shape_kind = "y".into();
        b.symbol_mode = "m|x".into();
        assert_eq!(measure_stereotypy(&[a, b]).template.distinct, 2);
        let mk_ideal = |color: &str, symbol: &str| {
            let mut t = task("x", "line", "red", true);
            t.ideal = Drawing {
                width: 2,
                height: 2,
                cells: vec![
                    vec![
                        Some(Block {
                            x: 0,
                            y: 0,
                            color: color.into(),
                            symbol: symbol.into(),
                        }),
                        None,
                    ],
                    vec![None, None],
                ],
            };
            t
        };
        assert_eq!(
            measure_stereotypy(&[mk_ideal("a=b", "c"), mk_ideal("a", "b=c")])
                .distinct_ideal_fraction,
            1.0
        );
        // Non-ASCII digits collapse in the skeleton.
        assert_eq!(prompt_skeleton("grid ١٢x٣٤"), "grid #x#");
        assert_eq!(prompt_skeleton("grid １２x３４"), "grid #x#");
        assert_eq!(prompt_skeleton("grid 12x34"), "grid #x#");
        // Fill ratio above 1 is flagged, value stays honest.
        let mut big = task("big", "line", "red", true);
        big.ideal =
            Drawing::from_cells(4, 4, (0..16).map(|i| Block::new(i % 4, i / 4, "red", "*")));
        let r = measure_stereotypy(&[big]);
        assert_eq!(r.mean_fill_ratio, 4.0);
        assert!(
            r.flags.iter().any(|f| f.contains("larger than the grid")),
            "{:?}",
            r.flags
        );
        // Empty-empty pairs carry no similarity evidence.
        let mut e1 = task("e1", "line", "red", true);
        e1.rules.clear();
        e1.ideal = Drawing::empty(2, 2);
        let mut e2 = task("e2", "line", "red", true);
        e2.rules.clear();
        e2.ideal = Drawing::empty(2, 2);
        let r = measure_stereotypy(&[e1, e2]);
        assert_eq!(r.pairs_compared, 0);
        assert!(r.mean_rule_kind_jaccard.is_nan());
        assert_eq!(r.ideal_pairs_compared, 0);
        assert!(r.mean_ideal_jaccard.is_nan());
    }
}
