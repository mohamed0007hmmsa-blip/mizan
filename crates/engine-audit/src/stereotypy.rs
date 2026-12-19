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
use std::collections::BTreeMap;

/// Cap on deterministic pairs for similarity metrics, so the
/// metric cost stays bounded for arbitrarily large batteries.
pub const MAX_PAIRS: usize = 2000;

/// log10 state-space above which exhaustive enumeration is
/// labelled a resource impossibility (10^7 drawings).
pub const EXHAUSTIVE_LOG10_LIMIT: f64 = 7.0;

/// One categorical distribution's stereotypy summary.
#[derive(Clone, Debug, PartialEq)]
pub struct Distribution {
    /// Distinct categories observed.
    pub distinct: usize,
    /// Total observations.
    pub total: usize,
    /// Shannon entropy in bits.
    pub entropy_bits: f64,
    /// Entropy / log2(distinct) (1 = perfectly uniform over the
    /// observed categories; 0 when distinct <= 1).
    pub normalized_entropy: f64,
    /// Effective distinct count, 2^entropy.
    pub effective_distinct: f64,
    /// Share of the most common category (1 = total stereotype).
    pub max_share: f64,
    /// Chi-square statistic against uniform over observed
    /// categories (descriptive; no p-value is claimed).
    pub chi2_uniform: f64,
}

fn distribution(counts: &BTreeMap<String, usize>) -> Distribution {
    let total: usize = counts.values().sum();
    let distinct = counts.len();
    if total == 0 || distinct == 0 {
        return Distribution {
            distinct: 0,
            total: 0,
            entropy_bits: 0.0,
            normalized_entropy: 0.0,
            effective_distinct: 0.0,
            max_share: 0.0,
            chi2_uniform: 0.0,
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

fn bump(counts: &mut BTreeMap<String, usize>, key: String) {
    *counts.entry(key).or_insert(0) += 1;
}

/// Prompt skeleton: digit runs collapsed to `#`, so prompts that
/// differ only in numbers share a skeleton.
pub fn prompt_skeleton(prompt: &str) -> String {
    let mut out = String::with_capacity(prompt.len());
    let mut in_digits = false;
    for ch in prompt.chars() {
        if ch.is_ascii_digit() {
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

fn rule_set_signature(rules: &[Rule]) -> String {
    let mut parts: Vec<String> = rules
        .iter()
        .map(engine_rules::rules::describe_rule)
        .collect();
    parts.sort();
    parts.join(";")
}

fn template_signature(task: &Task) -> String {
    let kinds: Vec<&str> = task.rules.iter().map(|r| r.kind.as_str()).collect();
    format!(
        "{}|{}|{}|unique={}",
        task.symbol_mode,
        task.shape_kind,
        kinds.join(","),
        task.unique
    )
}

/// log10 of the full drawing state space for a task:
/// `cells * log10(1 + colours * symbols)`. Finite and cheap for
/// arbitrarily huge grids -- that is the point.
pub fn log10_state_space(task: &Task) -> f64 {
    let domain = 1.0 + (task.allowed_colors.len() * task.allowed_symbols.len()) as f64;
    (task.width * task.height) as f64 * domain.log10()
}

/// Full stereotypy report over a battery.
#[derive(Clone, Debug)]
pub struct StereotypyReport {
    /// Tasks measured.
    pub n_tasks: usize,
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
    /// (min, max) width observed.
    pub width_range: (usize, usize),
    /// (min, max) height observed.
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
    /// Pairs actually compared.
    pub pairs_compared: usize,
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
    let union = a.union(b).count() as f64;
    inter / union
}

/// Measure stereotypy/distribution over `tasks`. Empty input
/// yields a zeroed report with a flag, never a panic.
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
    let (mut fill_sum, mut rules_sum, mut pos_sum, mut pos_max) = (0.0, 0.0, 0.0, 0.0f64);
    let (mut prompt_chars_sum, mut log10_sum, mut log10_max) = (0.0, 0.0, 0.0f64);
    let (mut feasible, mut chars_per_filled_sum) = (0usize, 0.0f64);

    for task in tasks {
        bump(&mut shape, task.shape_kind.clone());
        bump(&mut size, format!("{}x{}", task.width, task.height));
        let mut kinds_present = std::collections::BTreeSet::new();
        for rule in &task.rules {
            bump(&mut kind_occ, rule.kind.clone());
            kinds_present.insert(rule.kind.clone());
        }
        for kind in kinds_present {
            bump(&mut kind_pres, kind);
        }
        let signature = rule_set_signature(&task.rules);
        bump(&mut rule_set, signature.clone());
        rule_sets.insert(signature);
        let prompt_text = if task.prompt.is_empty() {
            engine_text::textgen::prompt(task)
        } else {
            task.prompt.clone()
        };
        bump(&mut skeleton, prompt_skeleton(&prompt_text));
        prompts.insert(prompt_text.clone());
        bump(&mut template, template_signature(task));
        ideals.insert(format!(
            "{}x{}:{}",
            task.width,
            task.height,
            task.ideal.rows_as_text().join("/")
        ));
        for block in task.ideal.filled_cells() {
            bump(&mut color_usage, block.color.clone());
            bump(&mut symbol_usage, block.symbol.clone());
        }
        bump(
            &mut method,
            if task.uniqueness_method.is_empty() {
                "(none)".to_string()
            } else {
                task.uniqueness_method.clone()
            },
        );
        width_min = width_min.min(task.width);
        width_max = width_max.max(task.width);
        height_min = height_min.min(task.height);
        height_max = height_max.max(task.height);
        let cells = (task.width * task.height).max(1) as f64;
        fill_sum += task.ideal.n_filled() as f64 / cells;
        rules_sum += task.rules.len() as f64;
        let pos = if task.rules.is_empty() {
            0.0
        } else {
            task.rules.iter().filter(|r| r.kind == "position").count() as f64
                / task.rules.len() as f64
        };
        pos_sum += pos;
        pos_max = pos_max.max(pos);
        prompt_chars_sum += prompt_text.chars().count() as f64;
        chars_per_filled_sum +=
            prompt_text.chars().count() as f64 / task.ideal.n_filled().max(1) as f64;
        let log10 = log10_state_space(task);
        log10_sum += log10;
        log10_max = log10_max.max(log10);
        if log10 <= EXHAUSTIVE_LOG10_LIMIT {
            feasible += 1;
        }
    }

    // Capped deterministic pairwise similarity.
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
                .map(|b| format!("{},{},{}:{}", b.x, b.y, b.color, b.symbol))
                .collect()
        })
        .collect();
    let (mut pairs, mut kind_jac_sum, mut ideal_jac_sum, mut ideal_pairs) =
        (0usize, 0.0, 0.0, 0usize);
    'pairs: for i in 0..n {
        for j in (i + 1)..n {
            if pairs >= MAX_PAIRS {
                break 'pairs;
            }
            pairs += 1;
            kind_jac_sum += jaccard(&kind_sets[i], &kind_sets[j]);
            if tasks[i].width == tasks[j].width && tasks[i].height == tasks[j].height {
                ideal_pairs += 1;
                ideal_jac_sum += jaccard(&ideal_sets[i], &ideal_sets[j]);
            }
        }
    }

    let frac = |distinct: usize| {
        if n == 0 {
            0.0
        } else {
            distinct as f64 / n as f64
        }
    };
    let shape_dist = distribution(&shape);
    let rule_set_dist = distribution(&rule_set);
    let mean_position_fraction = if n == 0 { 0.0 } else { pos_sum / n as f64 };
    let mean_rule_kind_jaccard = if pairs == 0 {
        0.0
    } else {
        kind_jac_sum / pairs as f64
    };
    let mut flags = Vec::new();
    if n == 0 {
        flags.push("empty battery: no distribution to measure".to_string());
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
        distinct_prompt_fraction: frac(prompts.len()),
        distinct_ideal_fraction: frac(ideals.len()),
        distinct_rule_set_fraction: frac(rule_sets.len()),
        duplicate_prompt_rate: if n == 0 {
            0.0
        } else {
            1.0 - frac(prompts.len())
        },
        shape: shape_dist,
        size: distribution(&size),
        rule_kind_coverage: kind_occ.len() as f64 / RULE_KINDS.len() as f64,
        shape_coverage: shape.len() as f64 / SHAPE_KINDS.len() as f64,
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
        mean_fill_ratio: if n == 0 { 0.0 } else { fill_sum / n as f64 },
        mean_rules: if n == 0 { 0.0 } else { rules_sum / n as f64 },
        mean_position_fraction,
        max_position_fraction: pos_max,
        mean_prompt_chars: if n == 0 {
            0.0
        } else {
            prompt_chars_sum / n as f64
        },
        mean_log10_state_space: if n == 0 { 0.0 } else { log10_sum / n as f64 },
        max_log10_state_space: log10_max,
        exhaustive_feasible_fraction: frac(feasible),
        mean_prompt_chars_per_filled: if n == 0 {
            0.0
        } else {
            chars_per_filled_sum / n as f64
        },
        mean_rule_kind_jaccard,
        mean_ideal_jaccard: if ideal_pairs == 0 {
            0.0
        } else {
            ideal_jac_sum / ideal_pairs as f64
        },
        pairs_compared: pairs,
        flags,
        proof_level: "diagnostic-metric",
    }
}

fn dist_json(d: &Distribution) -> String {
    format!(
        "{{\"distinct\": {}, \"total\": {}, \"entropy_bits\": {:.4}, \
         \"normalized_entropy\": {:.4}, \"effective_distinct\": {:.2}, \
         \"max_share\": {:.4}, \"chi2_uniform\": {:.2}}}",
        d.distinct,
        d.total,
        d.entropy_bits,
        d.normalized_entropy,
        d.effective_distinct,
        d.max_share,
        d.chi2_uniform
    )
}

impl StereotypyReport {
    /// JSON rendering (stable keys).
    pub fn to_json(&self) -> String {
        let flags: Vec<String> = self
            .flags
            .iter()
            .map(|f| engine_core::json_str(f))
            .collect();
        format!(
            "{{\"n_tasks\": {}, \"distinct_prompt_fraction\": {:.4}, \
             \"distinct_ideal_fraction\": {:.4}, \
             \"distinct_rule_set_fraction\": {:.4}, \
             \"duplicate_prompt_rate\": {:.4}, \"shape\": {}, \"size\": {}, \
             \"rule_kind_occurrence\": {}, \"rule_kind_presence\": {}, \
             \"rule_set\": {}, \"prompt_skeleton\": {}, \"template\": {}, \
             \"color_usage\": {}, \"symbol_usage\": {}, \
             \"uniqueness_method\": {}, \"rule_kind_coverage\": {:.4}, \
             \"shape_coverage\": {:.4}, \"width_range\": [{}, {}], \
             \"height_range\": [{}, {}], \"mean_fill_ratio\": {:.4}, \
             \"mean_rules\": {:.2}, \"mean_position_fraction\": {:.4}, \
             \"max_position_fraction\": {:.4}, \"mean_prompt_chars\": {:.1}, \
             \"mean_log10_state_space\": {:.2}, \
             \"max_log10_state_space\": {:.2}, \
             \"exhaustive_feasible_fraction\": {:.4}, \
             \"mean_prompt_chars_per_filled\": {:.1}, \
             \"mean_rule_kind_jaccard\": {:.4}, \
             \"mean_ideal_jaccard\": {:.4}, \"pairs_compared\": {}, \
             \"flags\": [{}], \"proof_level\": {}}}",
            self.n_tasks,
            self.distinct_prompt_fraction,
            self.distinct_ideal_fraction,
            self.distinct_rule_set_fraction,
            self.duplicate_prompt_rate,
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
            self.rule_kind_coverage,
            self.shape_coverage,
            self.width_range.0,
            self.width_range.1,
            self.height_range.0,
            self.height_range.1,
            self.mean_fill_ratio,
            self.mean_rules,
            self.mean_position_fraction,
            self.max_position_fraction,
            self.mean_prompt_chars,
            self.mean_log10_state_space,
            self.max_log10_state_space,
            self.exhaustive_feasible_fraction,
            self.mean_prompt_chars_per_filled,
            self.mean_rule_kind_jaccard,
            self.mean_ideal_jaccard,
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
    fn empty_battery_is_zeroed_not_panic() {
        let report = measure_stereotypy(&[]);
        assert_eq!(report.n_tasks, 0);
        assert!(!report.flags.is_empty());
    }
}
