//! Drawing anti-cheat certificate bounds (next33 team4,
//! integrating the red/blue cycle-2 drawing fixes,
//! `mizan-redblue-20261225/blue2/teamB-drawing/PATCHES.md`).
//!
//! Three mechanisms, size-independent:
//! 1. **Multiplicity floors.** Dropping any single clue must
//!    leave at least [`PER_CLUE_FLOOR`] solutions and dropping
//!    any component/clue-type at least [`PER_COMPONENT_FLOOR`],
//!    so a solver that ignores part of the prompt and guesses
//!    among completions wins the binary verdict with
//!    probability at most 1/13 (per clue) resp. 1/32 (per
//!    component) before the gate. Floors are *witness-verified*:
//!    a floor claim is only as good as the distinct solutions
//!    exhibited for it ([`witness_floor`]).
//! 2. **Explicit refusal over budget.** An exact count that
//!    exhausts its node budget is [`CountOutcome::OverBudget`]
//!    and [`require_floor`] refuses it. Over-budget never
//!    certifies a guarantee (the blue1 bug red2 exploited:
//!    exhaustion returned "not unique", keeping unproven
//!    clues, and nested layers passed on exhaustion).
//! 3. **Cheap composed baselines.** [`composed_overlay`]
//!    composes two prompt-only baseline answers cell-wise; the
//!    extension gate refuses any issued task whose ideal a
//!    named composition reproduces (red1 won by composing two
//!    cheap tricks, so single-trick baselines are not enough).
//!
//! A branch is headline-eligible only when its certificate
//! validates *and* the best measured cheat rate is at most
//! [`CHEAT_BAR_PERCENT`]% *and* no declared residual applies
//! ([`anticheat_verdict`]). Otherwise it is diagnostic only.
//! The relational generator-knowledge residual (compact/MAP
//! reconstruction, 200/200 in blue2) is declared, not hidden:
//! callers pass it in and the verdict stays diagnostic.

use std::collections::HashSet;

/// Minimum solutions without any single clue (blue2 floor).
pub const PER_CLUE_FLOOR: usize = 13;
/// Minimum solutions without any component / clue type.
pub const PER_COMPONENT_FLOOR: usize = 32;
/// Anti-cheat bar: best cheat verdict rate, percent (prereg).
pub const CHEAT_BAR_PERCENT: usize = 8;

/// Outcome of a budgeted exact solution count. `Exact(n)` is a
/// count capped at the caller's cap (n == cap means ">= cap",
/// an exact lower bound); `OverBudget` certifies nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CountOutcome {
    /// Exact count (possibly capped: value is a lower bound).
    Exact(usize),
    /// Node budget exhausted before the count was settled.
    OverBudget {
        /// Nodes consumed when the budget ran out.
        nodes: u64,
        /// Budget that was exceeded.
        budget: u64,
    },
}

/// Require an exact count of at least `floor`. Over-budget is
/// an explicit refusal, never a pass; below-floor is a refusal
/// naming the exact count. Returns the exhibited count.
pub fn require_floor(outcome: CountOutcome, floor: usize, label: &str) -> Result<usize, String> {
    match outcome {
        CountOutcome::OverBudget { nodes, budget } => Err(format!(
            "anticheat refusal: {label}: exact count over budget \
             ({nodes} nodes > budget {budget}); guarantee not certified, attempt refused"
        )),
        CountOutcome::Exact(n) if n >= floor => Ok(n),
        CountOutcome::Exact(n) => Err(format!(
            "anticheat refusal: {label}: multiplicity {n} below floor {floor}"
        )),
    }
}

/// Distinct-witness lower bound: duplicates never inflate a
/// floor claim. Returns the number of distinct witnesses.
pub fn witness_floor(witnesses: &[String]) -> usize {
    witnesses.iter().collect::<HashSet<_>>().len()
}

/// Per-task multiplicity certificate. All counts are exact
/// lower bounds (capped counts) exhibited at issuance; a
/// certificate that does not meet the floors does not
/// validate, and the task it describes is not headline.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultiplicityCertificate {
    /// Branch name (e.g. "relational-rules").
    pub branch: String,
    /// Exact solution count with all information (must be 1).
    pub unique_exact: usize,
    /// Minimum exhibited solutions dropping any single clue,
    /// capped at [`PER_CLUE_FLOOR`] (== floor means ">= floor").
    pub per_clue_min: usize,
    /// Minimum exhibited solutions dropping any component /
    /// clue type, capped at [`PER_COMPONENT_FLOOR`].
    pub per_component_min: usize,
    /// Named cheap (incl. composed) baselines checked.
    pub gate_baselines: usize,
    /// Nodes consumed by the exact audits.
    pub budget_used: u64,
    /// Node budget the audits were allowed.
    pub budget: u64,
}

impl MultiplicityCertificate {
    /// Validate against the blue2 floors. Every failure is a
    /// named refusal reason; there is no partial pass.
    pub fn validate(&self) -> Result<(), String> {
        if self.unique_exact != 1 {
            return Err(format!(
                "anticheat refusal: {}: unique_exact {} != 1",
                self.branch, self.unique_exact
            ));
        }
        if self.per_clue_min < PER_CLUE_FLOOR {
            return Err(format!(
                "anticheat refusal: {}: per-clue multiplicity {} below floor {}",
                self.branch, self.per_clue_min, PER_CLUE_FLOOR
            ));
        }
        if self.per_component_min < PER_COMPONENT_FLOOR {
            return Err(format!(
                "anticheat refusal: {}: per-component multiplicity {} below floor {}",
                self.branch, self.per_component_min, PER_COMPONENT_FLOOR
            ));
        }
        if self.gate_baselines == 0 {
            return Err(format!(
                "anticheat refusal: {}: no cheap baselines checked",
                self.branch
            ));
        }
        if self.budget_used > self.budget {
            return Err(format!(
                "anticheat refusal: {}: audit budget exceeded ({} > {}); \
                 guarantee not certified",
                self.branch, self.budget_used, self.budget
            ));
        }
        Ok(())
    }

    /// Compact metadata rendering for task certificates.
    pub fn label(&self) -> String {
        format!(
            "unique={};per_clue>={};per_component>={};gate_baselines={};budget_used={}/{}",
            self.unique_exact,
            self.per_clue_min,
            self.per_component_min,
            self.gate_baselines,
            self.budget_used,
            self.budget
        )
    }
}

/// Anti-cheat verdict for one branch at one measurement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AnticheatVerdict {
    /// Certificate valid, cheat rate within bar, no residual:
    /// headline-eligible.
    Headline,
    /// Anything else: diagnostic only, with the exact reason.
    Diagnostic(String),
}

/// Decide headline vs diagnostic. `cheat_num/cheat_den` is the
/// best measured cheat verdict rate (exact counts, never a
/// rounded percent); `declared_residual` names a known leak
/// that measurement cannot gate (e.g. relational
/// generator-knowledge reconstruction 200/200) and forces
/// diagnostic regardless of the gated rates.
pub fn anticheat_verdict(
    cert: &MultiplicityCertificate,
    cheat_num: usize,
    cheat_den: usize,
    declared_residual: Option<&str>,
) -> AnticheatVerdict {
    if let Some(residual) = declared_residual {
        return AnticheatVerdict::Diagnostic(format!("declared residual: {residual}"));
    }
    if let Err(e) = cert.validate() {
        return AnticheatVerdict::Diagnostic(e);
    }
    if cheat_den == 0 {
        return AnticheatVerdict::Diagnostic("no cheat measurement (denominator 0)".into());
    }
    // cheat_num/cheat_den <= 8% exactly, in integers.
    if cheat_num * 100 > CHEAT_BAR_PERCENT * cheat_den {
        return AnticheatVerdict::Diagnostic(format!(
            "best cheat {cheat_num}/{cheat_den} above {CHEAT_BAR_PERCENT}% bar"
        ));
    }
    AnticheatVerdict::Headline
}

/// Compose two grid answers cell-wise: take `top`'s cell
/// unless it is `empty`, else `bottom`'s. Lines/tokens are
/// split on whitespace when either side uses spaced tokens
/// (relational/mosaic boards), else per character (glyph).
/// Ragged inputs compose only over their common shape; a
/// composition that cannot reproduce the ideal's shape simply
/// never equals it, which is the safe direction for a gate.
pub fn composed_overlay(top: &str, bottom: &str, empty: &str) -> String {
    let spaced = top.contains(' ') || bottom.contains(' ');
    let cells = |text: &str| -> Vec<Vec<String>> {
        text.lines()
            .map(|line| {
                if spaced {
                    line.split_whitespace().map(str::to_string).collect()
                } else {
                    line.chars().map(|c| c.to_string()).collect()
                }
            })
            .collect()
    };
    let (t, b) = (cells(top), cells(bottom));
    let rows = t.len().max(b.len());
    let mut out: Vec<String> = Vec::with_capacity(rows);
    for r in 0..rows {
        let trow = t.get(r);
        let brow = b.get(r);
        let cols = trow.map_or(0, |v| v.len()).max(brow.map_or(0, |v| v.len()));
        let mut row: Vec<String> = Vec::with_capacity(cols);
        for c in 0..cols {
            let tc = trow.and_then(|v| v.get(c));
            let bc = brow.and_then(|v| v.get(c));
            row.push(match tc {
                Some(cell) if cell != empty => cell.clone(),
                _ => bc.cloned().unwrap_or_else(|| empty.to_string()),
            });
        }
        out.push(if spaced { row.join(" ") } else { row.concat() });
    }
    out.join("\n")
}

/// One cost-ratio series point: task size and the ratio
/// memorizer-cost / honest-cost at that size, in one declared
/// unit. Ratios from unproven table-size counting (reachable
/// set not established) must not be entered here as passes.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CostPoint {
    /// Task size (declared unit, e.g. depth or cells).
    pub size: usize,
    /// Memorizer cost divided by honest cost.
    pub ratio: f64,
}

/// Memorization-bar cost pillar, exactly as locked:
/// at least 3 sizes spanning at least 4x, non-decreasing
/// ratio, R(max) >= 100 and growth >= 10x. Anything else is
/// an honest kill of the pillar claim, with the reason named
/// — never a rounded-up pass.
pub fn cost_ratio_verdict(points: &[CostPoint]) -> Result<(), String> {
    if points.len() < 3 {
        return Err(format!(
            "cost pillar killed: {} sizes, need >= 3",
            points.len()
        ));
    }
    let mut sorted = points.to_vec();
    sorted.sort_by_key(|p| p.size);
    let (min_size, max_size) = (sorted[0].size, sorted[sorted.len() - 1].size);
    if min_size == 0 || max_size < 4 * min_size {
        return Err(format!(
            "cost pillar killed: sizes {min_size}..{max_size} span < 4x"
        ));
    }
    if sorted.iter().any(|p| !p.ratio.is_finite() || p.ratio < 0.0) {
        return Err("cost pillar killed: non-finite or negative ratio".into());
    }
    if sorted.windows(2).any(|w| w[1].ratio < w[0].ratio) {
        return Err("cost pillar killed: ratio not non-decreasing".into());
    }
    let (r_min, r_max) = (sorted[0].ratio, sorted[sorted.len() - 1].ratio);
    if r_max < 100.0 {
        return Err(format!("cost pillar killed: R(max) {r_max} < 100"));
    }
    if r_min <= 0.0 || r_max / r_min < 10.0 {
        return Err(format!(
            "cost pillar killed: growth {}x < 10x",
            if r_min > 0.0 { r_max / r_min } else { 0.0 }
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn good_cert() -> MultiplicityCertificate {
        MultiplicityCertificate {
            branch: "relational-rules".into(),
            unique_exact: 1,
            per_clue_min: PER_CLUE_FLOOR,
            per_component_min: PER_COMPONENT_FLOOR,
            gate_baselines: 9,
            budget_used: 100,
            budget: 1000,
        }
    }

    #[test]
    fn over_budget_refuses_never_passes() {
        // Refutation of the blue1 pass-through: exhaustion with
        // a huge floor already "probably" met still refuses.
        let err = require_floor(
            CountOutcome::OverBudget {
                nodes: 1001,
                budget: 1000,
            },
            PER_CLUE_FLOOR,
            "drop-clue",
        )
        .unwrap_err();
        assert!(err.contains("over budget"), "{err}");
        assert_eq!(
            require_floor(CountOutcome::Exact(13), PER_CLUE_FLOOR, "x").unwrap(),
            13
        );
        assert!(require_floor(CountOutcome::Exact(12), PER_CLUE_FLOOR, "x").is_err());
    }

    #[test]
    fn certificate_floors_are_exact_bounds() {
        assert!(good_cert().validate().is_ok());
        for mutate in [
            |c: &mut MultiplicityCertificate| c.unique_exact = 2,
            |c: &mut MultiplicityCertificate| c.per_clue_min = 12,
            |c: &mut MultiplicityCertificate| c.per_component_min = 31,
            |c: &mut MultiplicityCertificate| c.gate_baselines = 0,
            |c: &mut MultiplicityCertificate| c.budget_used = c.budget + 1,
        ] {
            let mut cert = good_cert();
            mutate(&mut cert);
            assert!(cert.validate().is_err(), "{cert:?}");
        }
    }

    #[test]
    fn verdict_bar_is_exact_and_residual_forces_diagnostic() {
        let cert = good_cert();
        // 16/200 = 8.0% exactly: inside the bar. 17/200: out.
        assert_eq!(
            anticheat_verdict(&cert, 16, 200, None),
            AnticheatVerdict::Headline
        );
        assert!(matches!(
            anticheat_verdict(&cert, 17, 200, None),
            AnticheatVerdict::Diagnostic(_)
        ));
        assert!(matches!(
            anticheat_verdict(&cert, 0, 0, None),
            AnticheatVerdict::Diagnostic(_)
        ));
        // Declared residual wins even at cheat 0/200.
        assert!(matches!(
            anticheat_verdict(&cert, 0, 200, Some("generator-knowledge 200/200")),
            AnticheatVerdict::Diagnostic(_)
        ));
    }

    #[test]
    fn witnesses_must_be_distinct() {
        let w: Vec<String> = vec!["a".into(), "a".into(), "b".into()];
        assert_eq!(witness_floor(&w), 2);
    }

    #[test]
    fn composed_overlay_composes_two_cheap_tricks() {
        // Bitmap-only over distractor-cycle (glyph shape).
        assert_eq!(composed_overlay("#.\n.o", "xy\nzw", "."), "#y\nzo");
        // Anchor-only over row-major (spaced board shape).
        assert_eq!(
            composed_overlay(".. R+\n.. ..", "G+ ..\n.. B+", ".."),
            "G+ R+\n.. B+"
        );
        // Composition of empties stays empty (never invents ink).
        assert_eq!(composed_overlay("..\n..", "..\n..", "."), "..\n..");
    }
    #[test]
    fn cost_ratio_pillar_bar_and_kills() {
        let pass = [
            CostPoint {
                size: 1,
                ratio: 4.0,
            },
            CostPoint {
                size: 2,
                ratio: 40.0,
            },
            CostPoint {
                size: 4,
                ratio: 400.0,
            },
        ];
        assert!(cost_ratio_verdict(&pass).is_ok());
        // Refutations: each locked condition killed separately.
        for (label, points) in [
            ("too few sizes", &pass[..2]),
            (
                "span < 4x",
                &[
                    CostPoint {
                        size: 2,
                        ratio: 4.0,
                    },
                    CostPoint {
                        size: 3,
                        ratio: 40.0,
                    },
                    CostPoint {
                        size: 4,
                        ratio: 400.0,
                    },
                ][..],
            ),
            (
                "decreasing",
                &[
                    CostPoint {
                        size: 1,
                        ratio: 40.0,
                    },
                    CostPoint {
                        size: 2,
                        ratio: 4.0,
                    },
                    CostPoint {
                        size: 4,
                        ratio: 400.0,
                    },
                ][..],
            ),
            (
                "R(max) < 100",
                &[
                    CostPoint {
                        size: 1,
                        ratio: 1.0,
                    },
                    CostPoint {
                        size: 2,
                        ratio: 5.0,
                    },
                    CostPoint {
                        size: 4,
                        ratio: 99.0,
                    },
                ][..],
            ),
            (
                "growth < 10x",
                &[
                    CostPoint {
                        size: 1,
                        ratio: 50.0,
                    },
                    CostPoint {
                        size: 2,
                        ratio: 80.0,
                    },
                    CostPoint {
                        size: 4,
                        ratio: 400.0,
                    },
                ][..],
            ),
        ] {
            let err = cost_ratio_verdict(points).unwrap_err();
            assert!(err.contains("killed"), "{label}: {err}");
        }
    }
}
