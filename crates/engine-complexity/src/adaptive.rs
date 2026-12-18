//! Dynamic difficulty: adaptive ladders and ceiling finding.
//!
//! Mohamed's principle (2026-12-18): the more dynamic difficulty
//! levels an engine supports, the more accurately it can locate
//! each model's ceiling instead of wasting tasks far below it or
//! above it. This module turns that principle into a deterministic
//! staircase controller shared by every track.
//!
//! Design invariants (mirrored in `lean/AdaptiveDifficulty.lean`):
//!
//! * Levels are a finite ordered ladder `0..=MAX_LEVEL`; every
//!   track maps a level to parameters monotonically (size, coupling,
//!   permutation, noise dose/density, language mixing, composition
//!   length never decrease as the level rises).
//! * The controller maintains a bracket: `confirmed_pass` (highest
//!   level with a strict pass) and `confirmed_fail` (lowest level
//!   with a strict fail). A pass can only raise the lower bound, a
//!   fail can only lower the upper bound; bounds never move
//!   backwards, so the uncertainty width never grows.
//! * The next probe is the bracket midpoint (binary search), so
//!   each informative outcome at least halves the remaining
//!   uncertainty interval.
//! * Stopping is uncertainty-aware: stop when the bracket is
//!   adjacent (`fail == pass + 1`, ceiling located exactly), when
//!   the model passes the top level or fails the bottom level, or
//!   when the trial budget is exhausted. The report always states
//!   which reason stopped the run and the residual uncertainty
//!   width; an exhausted budget is never reported as a located
//!   ceiling.
//! * Adaptivity changes only *which* difficulty is probed next.
//!   It never changes the verdict rule (strict = exact proven
//!   ideal), the task generation, or the headline ruler: every
//!   probed task is an ordinary fresh-seed task at its level.

use engine_core::json_str;

/// Highest adaptive level (inclusive). 21 levels per track.
pub const MAX_LEVEL: usize = 20;

/// Measurement tracks that share the adaptive controller.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Track {
    /// Spatial symbol drawing.
    Spatial,
    /// Noise-channel encode/decode.
    Noise,
    /// Symbolic glyph drawing.
    Glyph,
    /// Semantic/compositional drawing.
    Semantic,
    /// Custom questions.
    Custom,
    /// READ description economy.
    Read,
    /// Cross-lingual invariance pairs.
    CrossLingual,
}

impl Track {
    /// Parse a track name.
    pub fn parse(name: &str) -> Result<Track, String> {
        Ok(match name {
            "spatial" => Track::Spatial,
            "noise" => Track::Noise,
            "glyph" => Track::Glyph,
            "semantic" => Track::Semantic,
            "custom" => Track::Custom,
            "read" => Track::Read,
            "crosslingual" | "cross-lingual" => Track::CrossLingual,
            other => {
                return Err(format!(
                "unknown track {other:?} (spatial|noise|glyph|semantic|custom|read|crosslingual)"
            ))
            }
        })
    }

    /// Canonical track name.
    pub fn name(self) -> &'static str {
        match self {
            Track::Spatial => "spatial",
            Track::Noise => "noise",
            Track::Glyph => "glyph",
            Track::Semantic => "semantic",
            Track::Custom => "custom",
            Track::Read => "read",
            Track::CrossLingual => "crosslingual",
        }
    }

    /// All tracks, in leaderboard order.
    pub const ALL: [Track; 7] = [
        Track::Spatial,
        Track::Noise,
        Track::Glyph,
        Track::Semantic,
        Track::Custom,
        Track::Read,
        Track::CrossLingual,
    ];
}

/// Parameters one adaptive level asks a track generator for.
/// Every field is monotone non-decreasing in `level`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LevelParams {
    /// Ladder level, `0..=MAX_LEVEL`.
    pub level: usize,
    /// Grid size for drawing tracks (odd sizes, 5..=61).
    pub size: usize,
    /// Coupling strength 0..=4 (single family .. combined +
    /// permutation + multi-content).
    pub coupling: usize,
    /// Symbol/colour permutation applied.
    pub permutation: bool,
    /// Multi-colour/multi-symbol content.
    pub multi_content: bool,
    /// Noise dose, percent of positions distorted (0..=60).
    pub noise_dose_pct: usize,
    /// Noise separator density 1..=4.
    pub noise_density: usize,
    /// Number of languages mixed (1..=3).
    pub languages: usize,
    /// Composition/question length scale 1..=12.
    pub length_scale: usize,
    /// Deviations/exceptions count 0..=10.
    pub deviations: usize,
}

/// Monotone level -> parameters mapping, shared by all tracks;
/// each track reads the fields that apply to it.
pub fn level_params(level: usize) -> LevelParams {
    let level = level.min(MAX_LEVEL);
    LevelParams {
        level,
        // 5, 8->odd steps ... 61 at the top: size grows with level
        // but difficulty claims rest on coupling too, not size alone.
        size: 5 + level * 28 / 10,
        coupling: (level / 5).min(4),
        permutation: level >= 12,
        multi_content: level >= 8,
        noise_dose_pct: (level * 3).min(60),
        noise_density: 1 + (level / 6).min(3),
        languages: 1 + (level / 8).min(2),
        length_scale: 1 + (level * 11 / MAX_LEVEL),
        deviations: (level / 2).min(10),
    }
}

impl LevelParams {
    /// JSON form.
    pub fn to_json(&self) -> String {
        format!(
            "{{\"level\":{},\"size\":{},\"coupling\":{},\"permutation\":{},\"multi_content\":{},\"noise_dose_pct\":{},\"noise_density\":{},\"languages\":{},\"length_scale\":{},\"deviations\":{}}}",
            self.level,
            self.size,
            self.coupling,
            self.permutation,
            self.multi_content,
            self.noise_dose_pct,
            self.noise_density,
            self.languages,
            self.length_scale,
            self.deviations
        )
    }
}

/// Why an adaptive run stopped (or has not).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StopReason {
    /// Still probing.
    Running,
    /// Bracket adjacent: ceiling located exactly.
    CeilingLocated,
    /// Passed the top level: ceiling at or above the ladder top.
    AboveLadder,
    /// Failed the bottom level: ceiling below the ladder.
    BelowLadder,
    /// Trial budget exhausted with residual uncertainty.
    BudgetExhausted,
}

impl StopReason {
    /// Stable machine-readable name.
    pub fn name(self) -> &'static str {
        match self {
            StopReason::Running => "running",
            StopReason::CeilingLocated => "ceiling_located",
            StopReason::AboveLadder => "above_ladder",
            StopReason::BelowLadder => "below_ladder",
            StopReason::BudgetExhausted => "budget_exhausted",
        }
    }
}

/// Deterministic adaptive staircase state for one track.
#[derive(Clone, Debug)]
pub struct AdaptiveState {
    /// Track being probed.
    pub track: Track,
    /// Highest level with a strict pass, if any.
    pub confirmed_pass: Option<usize>,
    /// Lowest level with a strict fail, if any.
    pub confirmed_fail: Option<usize>,
    /// Trials consumed.
    pub trials: usize,
    /// Trial budget.
    pub budget: usize,
    /// Per-level (passes, fails) counts.
    pub counts: [(usize, usize); MAX_LEVEL + 1],
}

impl AdaptiveState {
    /// New run. Budget must be at least 1.
    pub fn new(track: Track, budget: usize) -> Result<AdaptiveState, String> {
        if budget == 0 {
            return Err("adaptive budget must be >= 1".into());
        }
        Ok(AdaptiveState {
            track,
            confirmed_pass: None,
            confirmed_fail: None,
            trials: 0,
            budget,
            counts: [(0, 0); MAX_LEVEL + 1],
        })
    }

    /// Residual uncertainty width: number of levels strictly
    /// between the confirmed bounds (the whole ladder before any
    /// outcome). Never grows as outcomes arrive.
    pub fn uncertainty_width(&self) -> usize {
        let lo = self.confirmed_pass.map(|p| p as i64).unwrap_or(-1);
        let hi = self
            .confirmed_fail
            .map(|f| f as i64)
            .unwrap_or(MAX_LEVEL as i64 + 1);
        (hi - lo - 1).max(0) as usize
    }

    /// Stop reason for the current state.
    pub fn stop_reason(&self) -> StopReason {
        if self.confirmed_pass == Some(MAX_LEVEL) {
            return StopReason::AboveLadder;
        }
        if self.confirmed_fail == Some(0) {
            return StopReason::BelowLadder;
        }
        if let (Some(p), Some(f)) = (self.confirmed_pass, self.confirmed_fail) {
            if f == p + 1 {
                return StopReason::CeilingLocated;
            }
        }
        if self.trials >= self.budget {
            return StopReason::BudgetExhausted;
        }
        StopReason::Running
    }

    /// Next level to probe: the bracket midpoint, or `None` when
    /// stopped. Binary search halves the uncertainty interval on
    /// every informative outcome.
    pub fn next_level(&self) -> Option<usize> {
        if self.stop_reason() != StopReason::Running {
            return None;
        }
        let lo = self.confirmed_pass.map(|p| p as i64).unwrap_or(-1);
        let hi = self
            .confirmed_fail
            .map(|f| f as i64)
            .unwrap_or(MAX_LEVEL as i64 + 1);
        // Midpoint of the open interval (lo, hi); always inside
        // 0..=MAX_LEVEL while running.
        Some(((lo + hi) / 2).clamp(0, MAX_LEVEL as i64) as usize)
    }

    /// Record one strict outcome at `level`. Bounds only move
    /// inward; recording after stopping is an error, never a
    /// silent state change.
    pub fn record(&mut self, level: usize, passed: bool) -> Result<(), String> {
        if level > MAX_LEVEL {
            return Err(format!("level {level} above MAX_LEVEL {MAX_LEVEL}"));
        }
        if self.stop_reason() != StopReason::Running {
            return Err(format!(
                "adaptive run already stopped ({})",
                self.stop_reason().name()
            ));
        }
        self.trials += 1;
        if passed {
            self.counts[level].0 += 1;
            self.confirmed_pass = Some(self.confirmed_pass.map_or(level, |p| p.max(level)));
        } else {
            self.counts[level].1 += 1;
            self.confirmed_fail = Some(self.confirmed_fail.map_or(level, |f| f.min(level)));
        }
        Ok(())
    }

    /// Replay an outcome string (`1` = strict pass, `0` = fail),
    /// each outcome applied at the controller's next level. This
    /// is the offline planning/simulation surface: given recorded
    /// outcomes it reproduces the exact probe sequence a live
    /// runner would have followed.
    pub fn replay(&mut self, outcomes: &str) -> Result<Vec<usize>, String> {
        let mut probed = Vec::new();
        for ch in outcomes.chars() {
            let passed = match ch {
                '1' => true,
                '0' => false,
                other => return Err(format!("outcome {other:?} must be '1' or '0'")),
            };
            let Some(level) = self.next_level() else {
                break;
            };
            probed.push(level);
            self.record(level, passed)?;
        }
        Ok(probed)
    }

    /// JSON report: bracket, ceiling estimate, uncertainty,
    /// stop reason, and the next probe parameters.
    pub fn to_json(&self) -> String {
        let opt = |v: Option<usize>| v.map(|n| n.to_string()).unwrap_or_else(|| "null".into());
        let next = self
            .next_level()
            .map(|l| level_params(l).to_json())
            .unwrap_or_else(|| "null".into());
        format!(
            "{{\"track\":{},\"max_level\":{},\"trials\":{},\"budget\":{},\"confirmed_pass\":{},\"confirmed_fail\":{},\"ceiling_estimate\":{},\"uncertainty_width\":{},\"stop_reason\":{},\"next_probe\":{},\"headline_ruler_changed\":false}}",
            json_str(self.track.name()),
            MAX_LEVEL,
            self.trials,
            self.budget,
            opt(self.confirmed_pass),
            opt(self.confirmed_fail),
            opt(self.confirmed_pass),
            self.uncertainty_width(),
            json_str(self.stop_reason().name()),
            next
        )
    }
}

/// Full ladder table for a track (every level's parameters), so a
/// runner can pre-generate or audit the whole dynamic range.
pub fn ladder_json(track: Track) -> String {
    let levels: Vec<String> = (0..=MAX_LEVEL).map(|l| level_params(l).to_json()).collect();
    format!(
        "{{\"track\":{},\"levels\":[{}]}}",
        json_str(track.name()),
        levels.join(",")
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn params_monotone_in_level() {
        for l in 0..MAX_LEVEL {
            let (a, b) = (level_params(l), level_params(l + 1));
            assert!(b.size >= a.size, "size at {l}");
            assert!(b.coupling >= a.coupling);
            assert!(!a.permutation || b.permutation);
            assert!(!a.multi_content || b.multi_content);
            assert!(b.noise_dose_pct >= a.noise_dose_pct);
            assert!(b.noise_density >= a.noise_density);
            assert!(b.languages >= a.languages);
            assert!(b.length_scale >= a.length_scale);
            assert!(b.deviations >= a.deviations);
        }
        assert_eq!(level_params(MAX_LEVEL).size, 61);
        assert_eq!(level_params(0).noise_dose_pct, 0);
        assert_eq!(level_params(MAX_LEVEL).noise_dose_pct, 60);
    }

    #[test]
    fn binary_search_locates_ceiling() {
        // Model whose true ceiling is level 7: passes <=7, fails >7.
        let mut s = AdaptiveState::new(Track::Spatial, 32).unwrap();
        while let Some(level) = s.next_level() {
            s.record(level, level <= 7).unwrap();
        }
        assert_eq!(s.stop_reason(), StopReason::CeilingLocated);
        assert_eq!(s.confirmed_pass, Some(7));
        assert_eq!(s.confirmed_fail, Some(8));
        assert_eq!(s.uncertainty_width(), 0);
        // 21 levels located in at most ceil(log2(22)) = 5 probes.
        assert!(s.trials <= 5, "trials {}", s.trials);
    }

    #[test]
    fn every_ceiling_located_within_log_budget() {
        for ceiling in 0..=MAX_LEVEL {
            let mut s = AdaptiveState::new(Track::Noise, 32).unwrap();
            while let Some(level) = s.next_level() {
                s.record(level, level <= ceiling).unwrap();
            }
            if ceiling == MAX_LEVEL {
                assert_eq!(s.stop_reason(), StopReason::AboveLadder);
            } else {
                assert_eq!(s.stop_reason(), StopReason::CeilingLocated);
                assert_eq!(s.confirmed_pass, Some(ceiling));
            }
            assert!(s.trials <= 6, "ceiling {ceiling} trials {}", s.trials);
        }
        // Below ladder: fails even level 0.
        let mut s = AdaptiveState::new(Track::Read, 32).unwrap();
        while let Some(level) = s.next_level() {
            s.record(level, false).unwrap();
        }
        assert_eq!(s.stop_reason(), StopReason::BelowLadder);
        assert_eq!(s.confirmed_pass, None);
    }

    #[test]
    fn uncertainty_never_grows_and_budget_is_honest() {
        let mut s = AdaptiveState::new(Track::Semantic, 2).unwrap();
        let mut widths = vec![s.uncertainty_width()];
        let probed = s.replay("10").unwrap();
        assert_eq!(probed.len(), 2);
        widths.push(s.uncertainty_width());
        assert!(widths[1] < widths[0]);
        assert_eq!(s.stop_reason(), StopReason::BudgetExhausted);
        assert!(s.uncertainty_width() > 0);
        assert!(s.next_level().is_none());
        assert!(s.record(0, true).is_err());
    }

    #[test]
    fn replay_is_deterministic_and_bounds_inward_only() {
        let run = || {
            let mut s = AdaptiveState::new(Track::CrossLingual, 32).unwrap();
            let probed = s.replay("111000111000").unwrap();
            (probed, s.to_json())
        };
        assert_eq!(run(), run());
        // A later low pass never lowers the confirmed bound.
        let mut s = AdaptiveState::new(Track::Glyph, 32).unwrap();
        s.record(10, true).unwrap();
        s.record(3, true).unwrap();
        assert_eq!(s.confirmed_pass, Some(10));
        s.record(15, false).unwrap();
        s.record(18, false).unwrap();
        assert_eq!(s.confirmed_fail, Some(15));
    }

    #[test]
    fn tracks_parse_and_ladder_shape() {
        for t in Track::ALL {
            assert_eq!(Track::parse(t.name()).unwrap(), t);
            assert!(ladder_json(t).contains("\"level\":20"));
        }
        assert!(Track::parse("bogus").is_err());
        assert!(AdaptiveState::new(Track::Custom, 0).is_err());
    }
}
