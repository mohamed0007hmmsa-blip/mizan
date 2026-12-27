//! Nested request-in-request-in-plan tasks and the six
//! attack-search criteria (Mohamed, 2026-12-18).
//!
//! A general attack encrypts a request inside a request inside
//! a plan: the outer plan contains an inner relational request,
//! whose solution is the key context for the next inner request,
//! and so on to a manually or automatically chosen depth. Each
//! layer is a dynamic relational-rules task with its own proven
//! unique ideal, generated witness-first in the same moment as
//! its question; the nested composition therefore has exactly
//! one ideal (product of uniques, `lean/NestedAttack.lean`).
//!
//! Adversarial search is its own criterion, not the headline:
//! six attack criteria each search a different axis for the
//! model's thinking flaw. Attack results are always labelled
//! `headline=false` and reported separately from the fixed
//! ruler; ordinary measurement keeps fixed/random/dynamic/
//! manual seed modes. A successful attack is bounded failure
//! evidence under a stated budget, never proof of absolute
//! superiority or of general intelligence (refuted in Lean).

use crate::extension::{
    param, reject_unknown_params, ExtensionParams, ExtensionScore, ExtensionTask, TaskExtension,
};
use crate::relational::RelationalRules;

/// The six attack-search criteria. Each is a separate
/// criterion with its own search axis and report; none of them
/// is, or enters, the headline fixed-ruler score.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AttackCriterion {
    /// Search seeds until a flaw seed is found.
    SeedSearch,
    /// Escalate difficulty level until inference breaks.
    DifficultyEscalation,
    /// Target the diagnosed flaw axis (plan/execution/colour).
    FlawTargeting,
    /// Deepen request-in-request nesting.
    NestedDepth,
    /// Densify interacting rules per shape.
    RuleDensity,
    /// Interlock colour law with shape law harder.
    CrossLawInterlock,
}

impl AttackCriterion {
    /// All six criteria, in canonical order.
    pub const ALL: [AttackCriterion; 6] = [
        AttackCriterion::SeedSearch,
        AttackCriterion::DifficultyEscalation,
        AttackCriterion::FlawTargeting,
        AttackCriterion::NestedDepth,
        AttackCriterion::RuleDensity,
        AttackCriterion::CrossLawInterlock,
    ];

    /// Stable machine name.
    pub fn name(&self) -> &'static str {
        match self {
            AttackCriterion::SeedSearch => "seed-search",
            AttackCriterion::DifficultyEscalation => "difficulty-escalation",
            AttackCriterion::FlawTargeting => "flaw-targeting",
            AttackCriterion::NestedDepth => "nested-depth",
            AttackCriterion::RuleDensity => "rule-density",
            AttackCriterion::CrossLawInterlock => "cross-law-interlock",
        }
    }

    /// Parse a criterion name.
    pub fn parse(text: &str) -> Result<AttackCriterion, String> {
        AttackCriterion::ALL
            .iter()
            .copied()
            .find(|c| c.name() == text)
            .ok_or_else(|| {
                format!(
                    "unknown attack criterion {text:?} (expected {})",
                    AttackCriterion::ALL
                        .iter()
                        .map(|c| c.name())
                        .collect::<Vec<_>>()
                        .join("|")
                )
            })
    }
}

/// Parsed nested-task options: extreme dynamic composition
/// controls, every axis manual or automatic.
#[derive(Clone, Debug)]
struct Options {
    depth: usize,
    level: usize,
    criterion: AttackCriterion,
    seed_mode: String,
    size: Option<usize>,
    symbols: Option<usize>,
    rules: Option<usize>,
    order: String,
}

impl Options {
    fn parse(params: &ExtensionParams) -> Result<Options, String> {
        reject_unknown_params(
            params,
            &[
                "depth",
                "level",
                "criterion",
                "seed_mode",
                "size",
                "symbols",
                "rules",
                "order",
            ],
            "nested-attack",
        )?;
        let num = |key: &str, lo: usize, hi: usize| -> Result<Option<usize>, String> {
            match param(params, key) {
                None => Ok(None),
                Some(text) => {
                    let value: usize = text
                        .parse()
                        .map_err(|_| format!("{key} must be an integer in {lo}..={hi}"))?;
                    if !(lo..=hi).contains(&value) {
                        return Err(format!("{key} {value} out of range {lo}..={hi}"));
                    }
                    Ok(Some(value))
                }
            }
        };
        let seed_mode = param(params, "seed_mode").unwrap_or("dynamic").to_string();
        if !matches!(
            seed_mode.as_str(),
            "fixed" | "random" | "dynamic" | "manual"
        ) {
            return Err(format!(
                "unknown seed_mode {seed_mode:?} (expected fixed|random|dynamic|manual)"
            ));
        }
        let order = param(params, "order").unwrap_or("outer-first").to_string();
        if !matches!(order.as_str(), "outer-first" | "inner-first") {
            return Err(format!(
                "unknown order {order:?} (expected outer-first|inner-first)"
            ));
        }
        Ok(Options {
            depth: num("depth", 1, 64)?.unwrap_or(3),
            level: num("level", 0, 1_000_000)?.unwrap_or(8),
            criterion: AttackCriterion::parse(
                param(params, "criterion").unwrap_or("nested-depth"),
            )?,
            seed_mode,
            size: num("size", 4, crate::relational::MAX_BOARD_SIZE)?,
            symbols: num("symbols", 3, 64)?,
            rules: num("rules", 1, usize::MAX / 4)?,
            order,
        })
    }
}

/// Deterministic per-layer seed derivation (splitmix64 style):
/// layers are fresh independent tasks, reproducible from the
/// master seed alone.
fn layer_seed(master: u64, layer: usize) -> u64 {
    let mut z = master.wrapping_add(0x9E37_79B9_7F4A_7C15u64.wrapping_mul(layer as u64 + 1));
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// Layer parameters under the chosen attack criterion: each
/// criterion escalates its own axis with depth, so the six
/// searches are genuinely different measurements.
fn layer_params(options: &Options, layer: usize) -> ExtensionParams {
    let mut level = options.level;
    let mut rules = options.rules;
    let mut symbols = options.symbols;
    let mode = match options.criterion {
        AttackCriterion::SeedSearch => "board",
        AttackCriterion::DifficultyEscalation => {
            level = level.saturating_add(2 * layer);
            "board"
        }
        AttackCriterion::FlawTargeting => ["plan-board", "oracle-plan", "repair"][layer % 3],
        AttackCriterion::NestedDepth => "plan-board",
        AttackCriterion::RuleDensity => {
            rules = Some(rules.unwrap_or(6 + options.level * 2) + 6 * layer);
            "board"
        }
        AttackCriterion::CrossLawInterlock => {
            level = level.saturating_add(layer);
            symbols = Some(symbols.unwrap_or(6) + layer);
            "board"
        }
    };
    let mut params: ExtensionParams = vec![
        ("level".into(), level.to_string()),
        ("mode".into(), mode.to_string()),
    ];
    if let Some(size) = options.size {
        params.push(("size".into(), size.to_string()));
    }
    if let Some(symbols) = symbols {
        params.push(("symbols".into(), symbols.to_string()));
    }
    if let Some(rules) = rules {
        params.push(("rules".into(), rules.to_string()));
    }
    params
}

/// Build the nested task: outer plan request containing inner
/// requests, each layer's ideal chained as the key context of
/// the next. Answer format is one `LAYER k` section per layer.
fn build(seed: u64, options: &Options) -> Result<(String, String, Vec<String>), String> {
    let engine = RelationalRules;
    let mut layers = Vec::new();
    for layer in 0..options.depth {
        let params = layer_params(options, layer);
        layers.push(engine.generate_layer(layer_seed(seed, layer), &params)?);
    }
    let order: Vec<usize> = if options.order == "inner-first" {
        (0..options.depth).rev().collect()
    } else {
        (0..options.depth).collect()
    };
    let mut prompt = String::new();
    if options.depth == 1 {
        prompt.push_str(
            "Single-layer request. Solve the layer exactly; it has exactly \
             one correct answer. Reply with one section headed exactly \
             `LAYER 1`.\n",
        );
    } else {
        prompt.push_str(
            "Nested request: a request inside a request inside a plan. \
             Solve every layer exactly; each layer has exactly one correct \
             answer, and the layers chain: a wrong outer layer breaks the \
             plan even if an inner layer is right. Reply with one section \
             per layer, headed exactly `LAYER k`, in the order requested.\n",
        );
    }
    for &layer in &order {
        let indent = "  ".repeat(layer);
        prompt.push_str(&format!(
            "\n{indent}=== LAYER {} ({}) ===\n",
            layer + 1,
            if options.depth == 1 {
                "single layer"
            } else if layer == 0 {
                "outer plan"
            } else if layer + 1 == options.depth {
                "innermost request"
            } else {
                "inner request"
            }
        ));
        for line in layers[layer].prompt.lines() {
            prompt.push_str(&indent);
            prompt.push_str(line);
            prompt.push('\n');
        }
    }
    let mut ideal = String::new();
    for &layer in &order {
        ideal.push_str(&format!(
            "LAYER {}\n{}\n",
            layer + 1,
            layers[layer].ideal.trim()
        ));
    }
    let ideals: Vec<String> = layers.iter().map(|t| t.ideal.trim().to_string()).collect();
    Ok((prompt, ideal.trim().to_string(), ideals))
}

/// Attack-search plan for one criterion: bounded budget,
/// explicit axis, always separated from the headline score.
#[derive(Clone, Debug, PartialEq)]
pub struct AttackPlan {
    /// Criterion being searched.
    pub criterion: AttackCriterion,
    /// Attempts consumed.
    pub attempts: usize,
    /// Failures observed.
    pub failures: usize,
    /// Next parameters to try under this criterion.
    pub next_params: ExtensionParams,
    /// flaw_found | continue | budget_exhausted_all_pass
    pub status: String,
    /// Always false: attack search never enters the headline.
    pub headline: bool,
}

/// Plan the next attack step under one of the six criteria.
/// `outcomes` is '1' pass / '0' fail per past attempt. Manual
/// control fixes depth/level/seed_mode; automatic control
/// escalates the criterion's own axis per pass.
pub fn attack_plan(
    criterion: AttackCriterion,
    budget: usize,
    base_params: &ExtensionParams,
    outcomes: &str,
) -> Result<AttackPlan, String> {
    if budget == 0 || budget > 1000 {
        return Err("attack budget must be in 1..=1000".into());
    }
    if outcomes.len() > budget || !outcomes.chars().all(|c| c == '0' || c == '1') {
        return Err("outcomes must be 0/1 characters within budget".into());
    }
    let base = Options::parse(base_params)?;
    let attempts = outcomes.len();
    let failures = outcomes.chars().filter(|c| *c == '0').count();
    let passes = attempts - failures;
    let mut next: ExtensionParams = vec![
        ("criterion".into(), criterion.name().into()),
        ("seed_mode".into(), base.seed_mode.clone()),
        ("order".into(), base.order.clone()),
    ];
    let (depth, level, rules) = match criterion {
        AttackCriterion::SeedSearch => (base.depth, base.level, base.rules),
        AttackCriterion::DifficultyEscalation => {
            (base.depth, base.level.saturating_add(passes), base.rules)
        }
        AttackCriterion::FlawTargeting => (
            base.depth,
            base.level.saturating_add(passes / 2),
            base.rules,
        ),
        AttackCriterion::NestedDepth => ((base.depth + passes).min(64), base.level, base.rules),
        AttackCriterion::RuleDensity => (
            base.depth,
            base.level,
            Some(base.rules.unwrap_or(6 + base.level * 2) + 4 * passes),
        ),
        AttackCriterion::CrossLawInterlock => {
            (base.depth, base.level.saturating_add(passes), base.rules)
        }
    };
    next.push(("depth".into(), depth.to_string()));
    next.push(("level".into(), level.to_string()));
    if let Some(rules) = rules {
        next.push(("rules".into(), rules.to_string()));
    }
    if let Some(size) = base.size {
        next.push(("size".into(), size.to_string()));
    }
    if let Some(symbols) = base.symbols {
        next.push(("symbols".into(), symbols.to_string()));
    }
    let _ = Options::parse(&next)?;
    let status = if failures > 0 {
        "flaw_found"
    } else if attempts >= budget {
        "budget_exhausted_all_pass"
    } else {
        "continue"
    }
    .to_string();
    Ok(AttackPlan {
        criterion,
        attempts,
        failures,
        next_params: next,
        status,
        headline: false,
    })
}

/// The nested-attack extension.
pub struct NestedAttack;

impl TaskExtension for NestedAttack {
    fn name(&self) -> &str {
        "nested-attack"
    }

    fn description(&self) -> &str {
        "request inside request inside plan: nested dynamic relational layers chained to chosen depth, six separated attack-search criteria, one proven unique composition"
    }

    fn uniqueness_obligation(&self) -> &str {
        "each layer is a witness-first relational task with propagation-certified unique ideal; the nested answer is the tuple of layer ideals in stated order, unique by product of uniques (lean/NestedAttack.lean); attack criteria are labelled headline=false and never enter the fixed-ruler score"
    }

    fn generate(&self, seed: u64, params: &ExtensionParams) -> Result<ExtensionTask, String> {
        let options = Options::parse(params)?;
        let (prompt, ideal, ideals) = build(seed, &options)?;
        Ok(ExtensionTask {
            extension: self.name().to_string(),
            seed,
            params: params.to_vec(),
            prompt,
            ideal,
            unique: true,
            metadata: vec![
                ("track".into(), "nested-attack".into()),
                ("headline".into(), "false".into()),
                ("criterion".into(), options.criterion.name().into()),
                ("depth".into(), options.depth.to_string()),
                ("level".into(), options.level.to_string()),
                ("seed_mode".into(), options.seed_mode.clone()),
                ("order".into(), options.order.clone()),
                ("layers".into(), ideals.len().to_string()),
                (
                    "anticheat_gate_baselines".into(),
                    crate::extension_gate::baseline_names("nested-attack")
                        .map_or(0, |names| names.len())
                        .to_string(),
                ),
                (
                    "composition_space_log2_lower".into(),
                    (options.depth * 10).to_string(),
                ),
            ],
        })
    }

    /// Specialized certificate: every layer must independently
    /// pass the relational certificate checker, and the nested
    /// prompt/ideal/metadata must equal their composition.
    fn verify_certificate(&self, task: &ExtensionTask) -> Result<bool, String> {
        if !task.unique || task.extension != self.name() {
            return Ok(false);
        }
        let options = Options::parse(&task.params)?;
        let engine = RelationalRules;
        for layer in 0..options.depth {
            let params = layer_params(&options, layer);
            let layer_task = engine.generate_layer(layer_seed(task.seed, layer), &params)?;
            if !layer_task.unique {
                return Ok(false);
            }
        }
        let (prompt, ideal, ideals) = build(task.seed, &options)?;
        Ok(crate::fairness::raw_task(task).prompt == prompt
            && task.ideal == ideal
            && task.meta("headline") == Some("false")
            && task.meta("criterion") == Some(options.criterion.name())
            && task.meta("depth") == Some(options.depth.to_string().as_str())
            && task.meta("level") == Some(options.level.to_string().as_str())
            && task.meta("seed_mode") == Some(options.seed_mode.as_str())
            && task.meta("order") == Some(options.order.as_str())
            && task.meta("layers") == Some(ideals.len().to_string().as_str()))
    }

    fn score(&self, task: &ExtensionTask, answer: &str) -> Result<ExtensionScore, String> {
        let options = Options::parse(&task.params)?;
        let (_, ideal, ideals) = build(task.seed, &options)?;
        let exact = answer == ideal;
        // Per-layer content, parsed by exact header lines.
        // A header is a whole line `LAYER k` (trimmed), never
        // a substring: the old substring search let extra ink
        // before the first header, extra/duplicate sections
        // after the last layer, and a duplicated whole answer
        // all read as content- and form-perfect, and it
        // matched `LAYER 1` inside `LAYER 12`, so an exact
        // inner-first answer at depth >= 10 lost a layer.
        // Now every extra section (duplicate or out-of-range
        // layer) and every stray non-empty line before the
        // first header cancels one correct layer unit, the
        // same unit a wrong layer costs; ink inside a
        // section makes that section unequal to its ideal,
        // so an unknown or configured-but-absent symbol
        // there costs the whole layer. Tightening only,
        // apart from the header-collision correction above:
        // a layer that is present and correct is no longer
        // hidden behind a longer layer number.
        let mut sections: Vec<(usize, String)> = Vec::new();
        let mut stray_lines = 0usize;
        for line in answer.lines() {
            let trimmed = line.trim();
            let header = trimmed
                .strip_prefix("LAYER ")
                .and_then(|rest| rest.parse::<usize>().ok())
                .filter(|layer| trimmed == format!("LAYER {layer}"));
            match header {
                Some(layer) => sections.push((layer, String::new())),
                None => match sections.last_mut() {
                    Some((_, body)) => {
                        body.push_str(line);
                        body.push('\n');
                    }
                    None => {
                        if !trimmed.is_empty() {
                            stray_lines += 1;
                        }
                    }
                },
            }
        }
        let mut correct_layers = 0usize;
        let mut present_layers = 0usize;
        for (layer, layer_ideal) in ideals.iter().enumerate() {
            let layer = layer + 1;
            if sections.iter().any(|(k, _)| *k == layer) {
                present_layers += 1;
            }
            if sections
                .iter()
                .any(|(k, body)| *k == layer && body.trim() == layer_ideal.trim())
            {
                correct_layers += 1;
            }
        }
        let extra_units = sections.len() - present_layers + stray_lines;
        let content = if exact {
            1.0
        } else {
            correct_layers.saturating_sub(extra_units) as f64 / options.depth as f64
        };
        // Incident 2026-12-21 (Sol nested-attack-13/-19): every
        // layer correct but blank lines between sections (and
        // a padded header) made the reply differ from the
        // ideal, so verdict 0 was correct under the exact-ideal
        // ruler — yet form_score copied content and read a
        // perfect 1.0, and the classification read
        // "partial_3_of_3". Form now caps at 0.99 whenever
        // content is perfect but the answer is not exact (the
        // sibling-branch convention), so a verdict-0 answer
        // never reads content+form both 1, and the class names
        // the form defect instead of a partial content miss.
        let form = if exact {
            1.0
        } else if content == 1.0 {
            0.99
        } else {
            content
        };
        Ok(ExtensionScore {
            verdict: if exact { 1.0 } else { 0.0 },
            content_score: content,
            form_score: form,
            decoded_answer: None,
            classification: if exact {
                "nested_exact".into()
            } else if correct_layers == options.depth && extra_units == 0 {
                "nested_content_perfect_form_defect".into()
            } else if correct_layers == 0 {
                "nested_all_layers_wrong".into()
            } else if extra_units > 0 {
                format!(
                    "nested_partial_{correct_layers}_of_{}_extra_{extra_units}",
                    options.depth
                )
            } else {
                format!("nested_partial_{correct_layers}_of_{}", options.depth)
            },
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn params(pairs: &[(&str, &str)]) -> ExtensionParams {
        pairs
            .iter()
            .map(|(k, v)| (k.to_string(), v.to_string()))
            .collect()
    }

    #[test]
    fn nested_ideal_passes_and_mutation_fails() {
        let ext = NestedAttack;
        let task = ext.generate(42, &params(&[("depth", "3")])).unwrap();
        assert!(task.unique);
        assert_eq!(task.meta("headline"), Some("false"));
        assert_eq!(ext.score(&task, &task.ideal).unwrap().verdict, 1.0);
        let mutated = format!("{}x", task.ideal);
        assert_eq!(ext.score(&task, &mutated).unwrap().verdict, 0.0);
    }

    #[test]
    fn all_six_criteria_generate_distinct_tasks() {
        let ext = NestedAttack;
        let mut prompts = std::collections::HashSet::new();
        for criterion in AttackCriterion::ALL {
            let task = ext
                .generate(
                    7,
                    &params(&[("depth", "2"), ("criterion", criterion.name())]),
                )
                .unwrap();
            assert_eq!(task.meta("criterion"), Some(criterion.name()));
            prompts.insert(task.prompt);
        }
        assert_eq!(prompts.len(), 6);
    }

    #[test]
    fn depth_and_seed_modes_are_dynamic_controls() {
        let ext = NestedAttack;
        for depth in ["1", "3", "6", "12"] {
            let task = ext.generate(9, &params(&[("depth", depth)])).unwrap();
            assert_eq!(task.meta("depth"), Some(depth));
            assert_eq!(ext.score(&task, &task.ideal).unwrap().verdict, 1.0);
        }
        for mode in ["fixed", "random", "dynamic", "manual"] {
            assert!(ext.generate(9, &params(&[("seed_mode", mode)])).is_ok());
        }
        assert!(ext.generate(9, &params(&[("depth", "65")])).is_err());
        assert!(ext.generate(9, &params(&[("bogus", "1")])).is_err());
    }

    #[test]
    fn attack_plans_are_separated_from_headline() {
        for criterion in AttackCriterion::ALL {
            let plan = attack_plan(criterion, 50, &params(&[]), "111").unwrap();
            assert!(!plan.headline);
            assert_eq!(plan.status, "continue");
            let found = attack_plan(criterion, 50, &params(&[]), "110").unwrap();
            assert_eq!(found.status, "flaw_found");
            assert!(!found.headline);
        }
        assert!(attack_plan(AttackCriterion::SeedSearch, 0, &params(&[]), "").is_err());
    }

    #[test]
    fn inner_first_order_round_trips() {
        let ext = NestedAttack;
        let task = ext
            .generate(11, &params(&[("depth", "3"), ("order", "inner-first")]))
            .unwrap();
        assert_eq!(ext.score(&task, &task.ideal).unwrap().verdict, 1.0);
        assert!(task.ideal.starts_with("LAYER 3"));
    }

    #[test]
    fn unknown_symbol_counts_as_content_mismatch() {
        let ext = NestedAttack;
        let task = ext.generate(42, &params(&[("depth", "3")])).unwrap();
        let score = |answer: &str| ext.score(&task, answer).unwrap();
        let exact = score(&task.ideal);
        assert_eq!(
            (exact.verdict, exact.content_score, exact.form_score),
            (1.0, 1.0, 1.0)
        );
        // Extra ink outside the sections used to be dropped:
        // content and form both read perfect. Each stray
        // line / extra section now cancels one layer unit.
        for (label, answer, expected) in [
            ("prefix unknown", format!("€€\n{}", task.ideal), 2.0 / 3.0),
            (
                "prefix prose",
                format!("hello world\n{}", task.ideal),
                2.0 / 3.0,
            ),
            (
                "two stray lines",
                format!("€€\n€€\n{}", task.ideal),
                1.0 / 3.0,
            ),
            (
                "trailing extra section",
                format!("{}\nLAYER 9\n€€", task.ideal),
                2.0 / 3.0,
            ),
            (
                "trailing duplicate section",
                format!("{}\nLAYER 1\n€€", task.ideal),
                2.0 / 3.0,
            ),
            (
                "trailing configured section",
                format!("{}\nLAYER 9\nR+", task.ideal),
                2.0 / 3.0,
            ),
            (
                "duplicated whole answer",
                format!("{}\n{}", task.ideal, task.ideal),
                0.0,
            ),
            // Ink after the last section with no header
            // contaminates that layer: one layer lost.
            (
                "trailing unknown no header",
                format!("{}\n€€", task.ideal),
                2.0 / 3.0,
            ),
        ] {
            let s = score(&answer);
            assert_eq!(s.verdict, 0.0, "{label}");
            assert_eq!(s.content_score, expected, "{label}");
            assert_eq!(s.form_score, expected, "{label}");
        }
        assert_eq!(
            score(&format!("€€\n{}", task.ideal)).classification,
            "nested_partial_3_of_3_extra_1"
        );
        // Unknown or configured-but-absent ink inside a
        // section costs that whole layer.
        for ink in ["€€", "R+", "."] {
            let mut lines: Vec<String> = task.ideal.lines().map(str::to_string).collect();
            lines[1].push_str(&format!(" {ink}"));
            let s = score(&lines.join("\n"));
            assert_eq!(s.verdict, 0.0, "ink {ink}");
            assert_eq!(s.content_score, 2.0 / 3.0, "ink {ink}");
            assert_eq!(s.form_score, 2.0 / 3.0, "ink {ink}");
        }
        // Empty / whitespace answers score zero, never panic.
        for answer in [
            "",
            " \n\t",
            "€€",
            "LAYER €\n€€",
            "LAYER 999999999999999999999\n€€",
        ] {
            let s = score(answer);
            assert_eq!(
                (s.verdict, s.content_score, s.form_score),
                (0.0, 0.0, 0.0),
                "{answer:?}"
            );
        }
        // Corrupt symbol-like parameters are rejected loudly:
        // there is no free symbol configuration in nested.
        for bad in [".", " ", "++", "", "€"] {
            for key in ["symbols", "depth", "level", "size", "rules", "criterion"] {
                assert!(
                    ext.generate(1, &params(&[(key, bad)])).is_err(),
                    "{key}={bad:?}"
                );
            }
        }
        // Depth >= 10 inner-first: the exact ideal is clean
        // (LAYER 1 no longer hides inside LAYER 12), and one
        // stray line costs exactly one of twelve units.
        for order in ["inner-first", "outer-first"] {
            let task = ext
                .generate(9, &params(&[("depth", "12"), ("order", order)]))
                .unwrap();
            let exact = ext.score(&task, &task.ideal).unwrap();
            assert_eq!(
                (exact.verdict, exact.content_score, exact.form_score),
                (1.0, 1.0, 1.0),
                "{order}"
            );
            let stray = ext.score(&task, &format!("€€\n{}", task.ideal)).unwrap();
            assert_eq!(stray.verdict, 0.0, "{order}");
            assert_eq!(stray.content_score, 11.0 / 12.0, "{order}");
            assert_eq!(stray.form_score, 11.0 / 12.0, "{order}");
        }
        // Sweep: exact ideal always clean; one stray unknown
        // line always costs exactly one layer unit.
        for depth in 1..=6usize {
            let task = ext
                .generate(7, &params(&[("depth", &depth.to_string())]))
                .unwrap();
            let exact = ext.score(&task, &task.ideal).unwrap();
            assert_eq!(
                (exact.verdict, exact.content_score, exact.form_score),
                (1.0, 1.0, 1.0),
                "depth {depth}"
            );
            let stray = ext.score(&task, &format!("€€\n{}", task.ideal)).unwrap();
            assert_eq!(stray.verdict, 0.0, "depth {depth}");
            assert_eq!(
                stray.content_score,
                (depth - 1) as f64 / depth as f64,
                "depth {depth}"
            );
        }
    }

    #[test]
    fn content_perfect_form_defect_never_reads_perfect_form() {
        // Regression, Sol incident 2026-12-21 nested-attack-13/-19:
        // all layers correct, blank lines between sections (and a
        // padded first header in -13) scored verdict 0 with
        // content 1 AND form 1, class "nested_partial_3_of_3".
        // Verdict 0 is the exact-ideal ruler; form must cap.
        let ext = NestedAttack;
        for depth in ["1", "3", "6"] {
            let task = ext
                .generate(88121207, &params(&[("level", "8"), ("depth", depth)]))
                .unwrap();
            let score = |a: &str| ext.score(&task, a).unwrap();
            let exact = score(&task.ideal);
            assert_eq!(
                (exact.verdict, exact.content_score, exact.form_score),
                (1.0, 1.0, 1.0),
                "depth {depth} exact"
            );
            // Incident shape: blank line before each later header.
            let blanked = task.ideal.replace("\nLAYER ", "\n\nLAYER ");
            let variants: Vec<(String, String)> = vec![
                ("blank lines between layers".into(), blanked),
                ("leading newline".into(), format!("\n{}", task.ideal)),
                ("trailing newline".into(), format!("{}\n", task.ideal)),
                ("padded first header".into(), format!(" {}", task.ideal)),
                (
                    "blank lines + padded header".into(),
                    format!(" {}", task.ideal.replace("\nLAYER ", "\n\nLAYER ")),
                ),
            ];
            for (label, answer) in variants {
                if answer == task.ideal {
                    continue; // depth 1 has no later header to blank
                }
                let s = score(&answer);
                assert_eq!(s.verdict, 0.0, "depth {depth} {label}");
                assert_eq!(s.content_score, 1.0, "depth {depth} {label}");
                assert_eq!(s.form_score, 0.99, "depth {depth} {label}");
                assert_eq!(
                    s.classification, "nested_content_perfect_form_defect",
                    "depth {depth} {label}"
                );
            }
        }
        // Sections out of order: content complete, form defect.
        let task = ext.generate(42, &params(&[("depth", "3")])).unwrap();
        // Swap whole sections 1 and 3.
        let mut parts: Vec<String> = Vec::new();
        let mut current = String::new();
        for line in task.ideal.lines() {
            if line.starts_with("LAYER ") && !current.is_empty() {
                parts.push(current.clone());
                current.clear();
            }
            current.push_str(line);
            current.push('\n');
        }
        parts.push(current);
        let swapped = format!(
            "{}\n{}\n{}",
            parts[2].trim_end(),
            parts[1].trim_end(),
            parts[0].trim_end()
        );
        let s = ext.score(&task, &swapped).unwrap();
        assert_eq!(
            (s.verdict, s.content_score, s.form_score),
            (0.0, 1.0, 0.99),
            "out-of-order sections"
        );
        assert_eq!(s.classification, "nested_content_perfect_form_defect");
        // One cell wrong: verdict 0 and content below 1.
        let mut chars: Vec<char> = task.ideal.chars().collect();
        let pos = task.ideal.rfind(|c: char| c.is_alphanumeric()).unwrap();
        chars[pos] = if chars[pos] == 'Z' { 'Y' } else { 'Z' };
        let wrong: String = chars.into_iter().collect();
        let s = ext.score(&task, &wrong).unwrap();
        assert_eq!(s.verdict, 0.0, "one cell wrong");
        assert!(s.content_score < 1.0, "one cell wrong content");
        assert!(s.form_score < 1.0, "one cell wrong form");
        // Sweep invariant: no mutation reads verdict 0 + 1/1.
        for mutation in crate::extension::systematic_mutations(&task.ideal) {
            let s = ext.score(&task, &mutation).unwrap();
            assert!(
                !(s.verdict == 0.0 && s.content_score == 1.0 && s.form_score == 1.0),
                "mutation {mutation:?} reads 0/1/1"
            );
        }
    }

    #[test]
    fn prompt_ideal_fingerprints_unchanged_by_scoring_fix() {
        // FNV-1a fingerprints recorded before the unknown-
        // symbol scoring fix: prompts, ideals and seeds of
        // the sample are byte-identical after it.
        use engine_core::fnv1a as fnv;
        let ext = NestedAttack;
        let sample: [(u64, &str, &str, u64, u64); 5] = [
            (
                42,
                "3",
                "outer-first",
                0x4afd442d0ffd89d5,
                0xb480d44fb6236e6a,
            ),
            (
                7,
                "2",
                "outer-first",
                0x5c06543e90966e55,
                0x19a1eb7ace7c5a9a,
            ),
            (
                11,
                "3",
                "inner-first",
                0xfd3e24857810d9e4,
                0x26bc616bd8e5028e,
            ),
            (
                9,
                "12",
                "inner-first",
                0xdc2389163cdd836d,
                0x1d26e28fdfa05049,
            ),
            (
                9,
                "12",
                "outer-first",
                0x81dc819f583dd9df,
                0xe00d4019dbc08f27,
            ),
        ];
        for (seed, depth, order, prompt, ideal) in sample {
            let task = ext
                .generate(seed, &params(&[("depth", depth), ("order", order)]))
                .unwrap();
            assert_eq!(
                fnv(&task.prompt),
                prompt,
                "seed {seed} depth {depth} prompt"
            );
            assert_eq!(fnv(&task.ideal), ideal, "seed {seed} depth {depth} ideal");
        }
    }
}
