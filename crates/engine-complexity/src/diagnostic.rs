//! Weakness-targeting diagnostic mode (Mohamed order 2026-12-18).
//!
//! Explicitly separate from the headline fixed ruler: this mode
//! exists to *find and confirm* a model's weak points in specific
//! domains, not to score it. For each domain (track x difficulty
//! axis) it classifies observed strict outcomes as weakness,
//! strength, or uncertain; then it targets the next probes:
//!
//! * weakness -> ease the level to confirm the failure is a
//!   ceiling, not noise (pass below + fail above = located
//!   weakness), then harden step by step;
//! * strength -> harden the level to find where it breaks;
//! * uncertain -> probe the bracket midpoint.
//!
//! Diagnostic probes never enter headline numbers
//! (`diagnostic_only: true`, `headline_ruler_changed: false` in
//! every report), and the verdict rule is unchanged: strict is
//! still exactly the proven ideal. The goal is capturing model
//! errors and revealing flaws domain by domain.

use crate::adaptive::{level_params, Track, MAX_LEVEL};
use engine_core::json_str;
use std::collections::BTreeMap;

/// Difficulty axes a weakness can be localized on.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Axis {
    /// Grid size / length scale.
    Size,
    /// Coupling strength (combined families).
    Coupling,
    /// Symbol/colour permutation.
    Permutation,
    /// Multi-colour/multi-symbol content.
    Content,
    /// Noise dose.
    Dose,
    /// Noise separator density.
    Density,
    /// Language mixing.
    Language,
    /// Deviations/exceptions.
    Deviations,
    /// Form discipline (exact format execution).
    Form,
}

impl Axis {
    /// Parse an axis name.
    pub fn parse(name: &str) -> Result<Axis, String> {
        Ok(match name {
            "size" => Axis::Size,
            "coupling" => Axis::Coupling,
            "permutation" => Axis::Permutation,
            "content" => Axis::Content,
            "dose" => Axis::Dose,
            "density" => Axis::Density,
            "language" => Axis::Language,
            "deviations" => Axis::Deviations,
            "form" => Axis::Form,
            other => return Err(format!("unknown axis {other:?}")),
        })
    }
    /// Canonical axis name.
    pub fn name(self) -> &'static str {
        match self {
            Axis::Size => "size",
            Axis::Coupling => "coupling",
            Axis::Permutation => "permutation",
            Axis::Content => "content",
            Axis::Dose => "dose",
            Axis::Density => "density",
            Axis::Language => "language",
            Axis::Deviations => "deviations",
            Axis::Form => "form",
        }
    }
}

/// One observed strict outcome in one domain.
#[derive(Clone, Copy, Debug)]
pub struct Observation {
    /// Track.
    pub track: Track,
    /// Difficulty axis.
    pub axis: Axis,
    /// Adaptive level probed.
    pub level: usize,
    /// Strict pass (verdict == 1).
    pub passed: bool,
    /// Content error rate 0..=1, if recorded.
    pub content_error: Option<f64>,
    /// Form error rate 0..=1, if recorded.
    pub form_error: Option<f64>,
}

/// Domain classification from observed outcomes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    /// Pass rate below 0.5 with at least 2 trials, or a located
    /// low ceiling.
    Weakness,
    /// Pass rate at least 0.8 with at least 2 trials.
    Strength,
    /// Too few trials or mixed outcomes: probe more.
    Uncertain,
}

impl Class {
    /// Stable name.
    pub fn name(self) -> &'static str {
        match self {
            Class::Weakness => "weakness",
            Class::Strength => "strength",
            Class::Uncertain => "uncertain",
        }
    }
}

/// Per-domain weakness profile entry.
#[derive(Clone, Debug)]
pub struct DomainProfile {
    /// Track.
    pub track: Track,
    /// Axis.
    pub axis: Axis,
    /// Trials observed.
    pub trials: usize,
    /// Strict passes.
    pub passes: usize,
    /// Highest passed level.
    pub confirmed_pass: Option<usize>,
    /// Lowest failed level.
    pub confirmed_fail: Option<usize>,
    /// Mean content error over recorded rows.
    pub mean_content_error: Option<f64>,
    /// Mean form error over recorded rows.
    pub mean_form_error: Option<f64>,
    /// Classification.
    pub class: Class,
    /// Next targeted probe level and why.
    pub next_level: usize,
    /// Targeting action: ease_to_confirm | harden_strength |
    /// probe_midpoint | harden_step.
    pub action: &'static str,
}

fn classify(trials: usize, passes: usize) -> Class {
    if trials < 2 {
        return Class::Uncertain;
    }
    let rate = passes as f64 / trials as f64;
    if rate < 0.5 {
        Class::Weakness
    } else if rate >= 0.8 {
        Class::Strength
    } else {
        Class::Uncertain
    }
}

/// Build the weakness profile from observations, one entry per
/// (track, axis) domain, sorted weakest first (pass rate, then
/// mean content error descending) so flaws surface at the top.
///
/// Corrupt hand-built rows never become evidence (2026-12-20
/// adversarial audit): observations above `MAX_LEVEL` are
/// excluded (the parser already rejects them), non-finite or
/// out-of-`[0, 1]` error rates do not enter the means, and a
/// contradictory bracket (a fail at or below a passed level)
/// classifies `Uncertain`, never strength or weakness.
pub fn weakness_profile(observations: &[Observation]) -> Vec<DomainProfile> {
    let mut groups: BTreeMap<(String, Axis), Vec<&Observation>> = BTreeMap::new();
    for o in observations.iter().filter(|o| o.level <= MAX_LEVEL) {
        groups
            .entry((o.track.name().to_string(), o.axis))
            .or_default()
            .push(o);
    }
    let mut out: Vec<DomainProfile> = groups
        .into_iter()
        .map(|((_, axis), rows)| {
            let track = rows[0].track;
            let trials = rows.len();
            let passes = rows.iter().filter(|r| r.passed).count();
            let confirmed_pass = rows.iter().filter(|r| r.passed).map(|r| r.level).max();
            let confirmed_fail = rows.iter().filter(|r| !r.passed).map(|r| r.level).min();
            let mean = |f: fn(&Observation) -> Option<f64>| {
                let vals: Vec<f64> = rows
                    .iter()
                    .filter_map(|r| f(r))
                    .filter(|v| v.is_finite() && (0.0..=1.0).contains(v))
                    .collect();
                (!vals.is_empty()).then_some(vals.iter().sum::<f64>() / vals.len() as f64)
            };
            let contradictory = match (confirmed_pass, confirmed_fail) {
                (Some(pass), Some(fail)) => fail <= pass,
                _ => false,
            };
            let class = if contradictory {
                Class::Uncertain
            } else {
                classify(trials, passes)
            };
            // Targeting: weakness eases below the lowest fail to
            // confirm a ceiling; strength hardens above the
            // highest pass; uncertain probes the bracket midpoint.
            let (next_level, action) = match class {
                Class::Weakness => match (confirmed_pass, confirmed_fail) {
                    (Some(p), Some(f)) if f == p.saturating_add(1) => {
                        // Ceiling already located: harden one step
                        // to re-confirm the flaw boundary.
                        (f.min(MAX_LEVEL), "harden_step")
                    }
                    (_, Some(f)) => (f.saturating_sub(2), "ease_to_confirm"),
                    _ => (0, "ease_to_confirm"),
                },
                Class::Strength => (
                    confirmed_pass.map_or(MAX_LEVEL, |p| p.saturating_add(2).min(MAX_LEVEL)),
                    "harden_strength",
                ),
                Class::Uncertain => {
                    let lo = confirmed_pass.map(|p| p as i64).unwrap_or(-1);
                    let hi = confirmed_fail
                        .map(|f| f as i64)
                        .unwrap_or(MAX_LEVEL as i64 + 1);
                    (
                        ((lo + hi) / 2).clamp(0, MAX_LEVEL as i64) as usize,
                        "probe_midpoint",
                    )
                }
            };
            DomainProfile {
                track,
                axis,
                trials,
                passes,
                confirmed_pass,
                confirmed_fail,
                mean_content_error: mean(|r| r.content_error),
                mean_form_error: mean(|r| r.form_error),
                class,
                next_level,
                action,
            }
        })
        .collect();
    out.sort_by(|a, b| {
        let rank = |d: &DomainProfile| match d.class {
            Class::Weakness => 0,
            Class::Uncertain => 1,
            Class::Strength => 2,
        };
        let rate = |d: &DomainProfile| d.passes as f64 / d.trials.max(1) as f64;
        rank(a).cmp(&rank(b)).then_with(|| {
            rate(a)
                .partial_cmp(&rate(b))
                .unwrap_or(std::cmp::Ordering::Equal)
                .then_with(|| {
                    b.mean_content_error
                        .unwrap_or(0.0)
                        .partial_cmp(&a.mean_content_error.unwrap_or(0.0))
                        .unwrap_or(std::cmp::Ordering::Equal)
                })
        })
    });
    out
}

/// Parse `track:axis:level:outcome` observations, comma
/// separated; outcome `1`/`0`, optionally `1c0.2f0.1` style is
/// not supported — content/form errors come via JSONL runners.
/// Kept deliberately simple and loud on malformed input.
pub fn parse_observations(text: &str) -> Result<Vec<Observation>, String> {
    let mut out = Vec::new();
    for part in text.split(',').filter(|s| !s.trim().is_empty()) {
        let fields: Vec<&str> = part.trim().split(':').collect();
        if fields.len() != 4 {
            return Err(format!(
                "observation {part:?} must be track:axis:level:outcome"
            ));
        }
        let level: usize = fields[2]
            .parse()
            .map_err(|_| format!("bad level in {part:?}"))?;
        if level > MAX_LEVEL {
            return Err(format!("level {level} above MAX_LEVEL {MAX_LEVEL}"));
        }
        let passed = match fields[3] {
            "1" => true,
            "0" => false,
            other => return Err(format!("outcome {other:?} must be 1 or 0")),
        };
        out.push(Observation {
            track: Track::parse(fields[0])?,
            axis: Axis::parse(fields[1])?,
            level,
            passed,
            content_error: None,
            form_error: None,
        });
    }
    if out.is_empty() {
        return Err("no observations".into());
    }
    Ok(out)
}

/// JSON weakness-profile report. Diagnostic only, by construction.
pub fn profile_json(observations: &[Observation]) -> String {
    let profile = weakness_profile(observations);
    let opt = |v: Option<usize>| v.map(|n| n.to_string()).unwrap_or_else(|| "null".into());
    // Non-finite renders null, never bare NaN/inf (the means are
    // already filtered finite; this guards the rendering itself).
    let optf = |v: Option<f64>| {
        v.filter(|n| n.is_finite())
            .map(|n| format!("{n:.4}"))
            .unwrap_or_else(|| "null".into())
    };
    let entries: Vec<String> = profile
        .iter()
        .map(|d| {
            format!(
                "{{\"track\":{},\"axis\":{},\"trials\":{},\"passes\":{},\"pass_rate\":{:.4},\"confirmed_pass\":{},\"confirmed_fail\":{},\"mean_content_error\":{},\"mean_form_error\":{},\"class\":{},\"next_probe\":{{\"action\":{},\"params\":{}}}}}",
                json_str(d.track.name()),
                json_str(d.axis.name()),
                d.trials,
                d.passes,
                d.passes as f64 / d.trials.max(1) as f64,
                opt(d.confirmed_pass),
                opt(d.confirmed_fail),
                optf(d.mean_content_error),
                optf(d.mean_form_error),
                json_str(d.class.name()),
                json_str(d.action),
                level_params(d.next_level).to_json()
            )
        })
        .collect();
    let weaknesses = profile
        .iter()
        .filter(|d| d.class == Class::Weakness)
        .count();
    let strengths = profile
        .iter()
        .filter(|d| d.class == Class::Strength)
        .count();
    format!(
        "{{\"kind\":\"weakness_diagnostic\",\"diagnostic_only\":true,\"headline_ruler_changed\":false,\"domains\":{},\"weaknesses\":{},\"strengths\":{},\"profile\":[{}]}}",
        profile.len(),
        weaknesses,
        strengths,
        entries.join(",")
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn obs(track: Track, axis: Axis, level: usize, passed: bool) -> Observation {
        Observation {
            track,
            axis,
            level,
            passed,
            content_error: Some(if passed { 0.0 } else { 0.4 }),
            form_error: Some(0.05),
        }
    }

    #[test]
    fn weakness_eases_strength_hardens() {
        let rows = vec![
            // Permutation weakness: fails at 12, 14.
            obs(Track::Spatial, Axis::Permutation, 12, false),
            obs(Track::Spatial, Axis::Permutation, 14, false),
            // Size strength: passes 10, 12.
            obs(Track::Spatial, Axis::Size, 10, true),
            obs(Track::Spatial, Axis::Size, 12, true),
            // Dose uncertain: one trial.
            obs(Track::Noise, Axis::Dose, 10, false),
        ];
        let p = weakness_profile(&rows);
        assert_eq!(p[0].axis, Axis::Permutation);
        assert_eq!(p[0].class, Class::Weakness);
        assert_eq!(p[0].action, "ease_to_confirm");
        assert_eq!(p[0].next_level, 10); // lowest fail 12, eased by 2
        let size = p.iter().find(|d| d.axis == Axis::Size).unwrap();
        assert_eq!(size.class, Class::Strength);
        assert_eq!(size.action, "harden_strength");
        assert_eq!(size.next_level, 14); // highest pass 12, hardened by 2
        let dose = p.iter().find(|d| d.axis == Axis::Dose).unwrap();
        assert_eq!(dose.class, Class::Uncertain);
        assert_eq!(dose.action, "probe_midpoint");
    }

    #[test]
    fn located_ceiling_hardens_one_step() {
        let rows = vec![
            obs(Track::Noise, Axis::Density, 6, true),
            obs(Track::Noise, Axis::Density, 7, false),
            obs(Track::Noise, Axis::Density, 8, false),
        ];
        let p = weakness_profile(&rows);
        assert_eq!(p[0].class, Class::Weakness);
        assert_eq!(p[0].action, "harden_step");
        assert_eq!(p[0].next_level, 7);
    }

    #[test]
    fn parse_and_report_are_diagnostic_only() {
        let rows = parse_observations(
            "spatial:permutation:12:0,spatial:permutation:14:0,noise:dose:8:1,noise:dose:10:1",
        )
        .unwrap();
        let json = profile_json(&rows);
        assert!(json.contains("\"diagnostic_only\":true"));
        assert!(json.contains("\"headline_ruler_changed\":false"));
        assert!(json.contains("\"weaknesses\":1"));
        assert!(parse_observations("spatial:bogus:1:1").is_err());
        assert!(parse_observations("spatial:size:99:1").is_err());
        assert!(parse_observations("").is_err());
    }

    #[test]
    fn valid_input_fingerprint_unchanged() {
        // Pinned before the 2026-12-20 adversarial tightening:
        // valid-input outputs must stay byte-identical.
        let rows = vec![
            obs(Track::Spatial, Axis::Permutation, 12, false),
            obs(Track::Spatial, Axis::Permutation, 14, false),
            obs(Track::Spatial, Axis::Size, 10, true),
            obs(Track::Spatial, Axis::Size, 12, true),
        ];
        assert_eq!(
            profile_json(&rows),
            "{\"kind\":\"weakness_diagnostic\",\"diagnostic_only\":true,\"headline_ruler_changed\":false,\"domains\":2,\"weaknesses\":1,\"strengths\":1,\"profile\":[{\"track\":\"spatial\",\"axis\":\"permutation\",\"trials\":2,\"passes\":0,\"pass_rate\":0.0000,\"confirmed_pass\":null,\"confirmed_fail\":12,\"mean_content_error\":0.4000,\"mean_form_error\":0.0500,\"class\":\"weakness\",\"next_probe\":{\"action\":\"ease_to_confirm\",\"params\":{\"level\":10,\"size\":33,\"coupling\":2,\"permutation\":false,\"multi_content\":true,\"noise_dose_pct\":30,\"noise_density\":2,\"languages\":2,\"length_scale\":6,\"deviations\":5}}},{\"track\":\"spatial\",\"axis\":\"size\",\"trials\":2,\"passes\":2,\"pass_rate\":1.0000,\"confirmed_pass\":12,\"confirmed_fail\":null,\"mean_content_error\":0.0000,\"mean_form_error\":0.0500,\"class\":\"strength\",\"next_probe\":{\"action\":\"harden_strength\",\"params\":{\"level\":14,\"size\":44,\"coupling\":2,\"permutation\":true,\"multi_content\":true,\"noise_dose_pct\":42,\"noise_density\":3,\"languages\":2,\"length_scale\":8,\"deviations\":7}}}]}"
        );
        assert_eq!(
            crate::levels::level_from_bands("m", &[(0, 1.0), (2, 1.0), (3, 0.0)]).to_json(),
            "{\"model\": \"m\", \"level\": 2, \"bands\": [{\"band\": 0, \"solved\": 1, \"attempted\": 1}, {\"band\": 2, \"solved\": 1, \"attempted\": 1}, {\"band\": 3, \"solved\": 0, \"attempted\": 1}], \"solves\": 2, \"attempted\": 3}"
        );
        assert_eq!(
            crate::held_out::repeated_exam_stats(&[1.0, 2.0, 3.0], 1.0)
                .unwrap()
                .to_json(),
            "{\"n\": 3, \"mean\": 2, \"variance\": 0.6666666666666666, \"std_error\": 0.4714045207910317, \"luck_bound\": 0.2222222222222222}"
        );
        assert_eq!(
            crate::diversity::space_bounds(13, 13, 4, 4).summary(),
            "13x13 palette 4c/4s: log10 candidates=207.9 occupancy=50.9 rule-kind subsets=3.31; margin over atoms(10^80)=+127.9 orders, over generous universe ops(10^160)=+47.9 orders [enumeration/memorisation bound only; not a thinking lower bound, not a proven-unique task count]"
        );
    }

    #[test]
    fn corrupt_errors_and_levels_never_classify_or_emit_nan() {
        // Non-finite / out-of-range error rates are not evidence:
        // they must not poison the mean or the JSON.
        let mut rows = vec![
            obs(Track::Spatial, Axis::Size, 10, true),
            obs(Track::Spatial, Axis::Size, 12, true),
        ];
        for row in &mut rows {
            row.content_error = Some(f64::NAN);
            row.form_error = Some(f64::INFINITY);
        }
        rows[1].content_error = Some(2.0);
        rows[1].form_error = Some(-1.0);
        let p = weakness_profile(&rows);
        assert_eq!(p[0].mean_content_error, None);
        assert_eq!(p[0].mean_form_error, None);
        let json = profile_json(&rows);
        assert!(!json.contains("NaN") && !json.contains("inf"), "{json}");
        // Levels above the ladder (hand-built corrupt rows) are
        // excluded, never a strength and never an overflow panic.
        let corrupt = vec![
            obs(Track::Spatial, Axis::Size, usize::MAX, true),
            obs(Track::Spatial, Axis::Size, usize::MAX - 1, true),
        ];
        assert!(weakness_profile(&corrupt).is_empty());
        let mixed = vec![
            obs(Track::Spatial, Axis::Size, 10, true),
            obs(Track::Spatial, Axis::Size, usize::MAX, true),
        ];
        let p = weakness_profile(&mixed);
        assert_eq!(p[0].trials, 1);
        assert_eq!(p[0].class, Class::Uncertain);
    }

    #[test]
    fn contradictory_bracket_is_uncertain_not_strength_or_weakness() {
        // 4/5 passes would be strength, but a fail at/below a
        // passed level contradicts a located ceiling.
        let rows = vec![
            obs(Track::Spatial, Axis::Size, 10, true),
            obs(Track::Spatial, Axis::Size, 11, true),
            obs(Track::Spatial, Axis::Size, 12, true),
            obs(Track::Spatial, Axis::Size, 14, true),
            obs(Track::Spatial, Axis::Size, 12, false),
        ];
        assert_eq!(weakness_profile(&rows)[0].class, Class::Uncertain);
        // 1/3 passes would be weakness, but the pass sits above
        // both fails: no located weakness either.
        let rows = vec![
            obs(Track::Spatial, Axis::Size, 12, false),
            obs(Track::Spatial, Axis::Size, 13, false),
            obs(Track::Spatial, Axis::Size, 14, true),
        ];
        assert_eq!(weakness_profile(&rows)[0].class, Class::Uncertain);
    }

    #[test]
    fn classification_thresholds_partition() {
        assert_eq!(classify(1, 0), Class::Uncertain);
        assert_eq!(classify(2, 0), Class::Weakness);
        assert_eq!(classify(4, 1), Class::Weakness);
        assert_eq!(classify(4, 2), Class::Uncertain);
        assert_eq!(classify(5, 4), Class::Strength);
        assert_eq!(classify(2, 2), Class::Strength);
    }
}
