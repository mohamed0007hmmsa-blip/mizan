//! Level-adaptive measurement: difficulty ladder + per-model level.
//! Faithful port of `engine/levels.py`.
//!
//! A mean score hides the ceiling; the LEVEL is the highest band
//! in which the model solved at least one task (binary verdict
//! 1.0), plus solves-per-band. A model that solves nothing has
//! level `None` -- no measured ceiling yet.
//!
//! [`ladder_tasks`] builds its ladder with
//! `drawing::generate_task` (the legacy exhaustive path, now
//! ported); [`ladder_tasks_with`] carries the same seed
//! derivation + band specs with the generator supplied by the
//! caller (Python's `**kwargs` pass-through is
//! [`ladder_tasks_opts`]).

use engine_core::program::Task;
use engine_core::pyrng::PyRandom;
use engine_generation::drawing::{fresh_seed, generate_task, GenerateOptions};
use engine_verify::verify::WriteResult;
use std::collections::BTreeMap;

/// Ordered ladder, by grid size: band `b` holds tasks with at
/// most `BAND_MAX_CELLS[b]` cells. Band 5 is open-ended.
pub const BAND_MAX_CELLS: [usize; 5] = [9, 16, 25, 36, 49];

/// What the ladder ASKS for at each band: (width, height,
/// n_rules). Grid size and rule count scale together.
pub const BAND_SPECS: [(usize, usize, usize); 6] = [
    (3, 3, 2),
    (4, 4, 4),
    (5, 5, 6),
    (6, 6, 8),
    (7, 7, 10),
    (8, 8, 12),
];

/// The ladder band of a grid: 0 up to 3x3, 1 up to 4x4, 2 up to
/// 5x5, 3 up to 6x6, 4 up to 7x7, 5 for anything larger.
/// (Python `difficulty_band` is duck-typed on width/height.)
pub fn difficulty_band(width: usize, height: usize) -> usize {
    // A zero dimension is a corrupt grid, not the easiest
    // band: cells = 0 previously read as band 0, so
    // difficulty_band(0, 100) claimed the 3x3 band
    // (2026-12-22 fortify fuzz). Fail closed to the top
    // band, as overflow-sized dims already do;
    // level_report additionally filters zero dims out.
    if width == 0 || height == 0 {
        return BAND_MAX_CELLS.len();
    }
    // Saturating: hand-built overflow-sized dims land in the top
    // band instead of panicking (2026-12-20 adversarial audit).
    let cells = width.saturating_mul(height);
    for (band, cap) in BAND_MAX_CELLS.iter().enumerate() {
        if cells <= *cap {
            return band;
        }
    }
    BAND_MAX_CELLS.len()
}

/// [`difficulty_band`] of a task.
pub fn difficulty_band_task(task: &Task) -> usize {
    difficulty_band(task.width, task.height)
}

/// One band of a level report.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BandResult {
    /// Difficulty band.
    pub band: i64,
    /// Solved count.
    pub solved: usize,
    /// Whether this was attempted.
    pub attempted: usize,
}

/// A model's level over a task set. `level` is the highest band
/// with at least one solve, or `None` when it solved nothing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LevelReport {
    /// Model name.
    pub model: String,
    /// Difficulty level.
    pub level: Option<i64>,
    /// Difficulty bands.
    pub bands: Vec<BandResult>,
    /// Solves.
    pub solves: usize,
    /// Whether this was attempted.
    pub attempted: usize,
}

impl LevelReport {
    /// JSON form (Python has no `to_dict` here; keys mirror the
    /// dataclass fields).
    pub fn to_json(&self) -> String {
        let bands: Vec<String> = self
            .bands
            .iter()
            .map(|b| {
                format!(
                    "{{\"band\": {}, \"solved\": {}, \"attempted\": {}}}",
                    b.band, b.solved, b.attempted
                )
            })
            .collect();
        format!(
            "{{\"model\": {}, \"level\": {}, \"bands\": [{}], \
             \"solves\": {}, \"attempted\": {}}}",
            engine_core::json_str(&self.model),
            match self.level {
                Some(l) => l.to_string(),
                None => "null".to_string(),
            },
            bands.join(", "),
            self.solves,
            self.attempted
        )
    }
}

/// Aggregate a level report from (band, verdict) pairs
/// (verdict 1.0 = solved). The aggregation behind
/// [`level_report`], kept separate so the counting is testable
/// without tasks. Pairs whose band is outside the ladder
/// `0..=5` are corrupt evidence and are skipped entirely --
/// they never claim a level (2026-12-20 adversarial audit).
/// A non-finite or out-of-`[0, 1]` verdict is likewise
/// corrupt evidence and is skipped entirely: it previously
/// inflated `attempted` (a NaN verdict counted as an
/// attempt that failed), unlike a corrupt band, which was
/// skipped (2026-12-22 fortify fuzz: 3164/5000 generated
/// pair lists). Only a verdict of exactly 1.0 counts as
/// solved.
pub fn level_from_bands(model: &str, pairs: &[(i64, f64)]) -> LevelReport {
    let mut per_band: BTreeMap<i64, [usize; 2]> = BTreeMap::new();
    for &(band, verdict) in pairs.iter().filter(|&&(band, verdict)| {
        (0..=BAND_MAX_CELLS.len() as i64).contains(&band)
            && verdict.is_finite()
            && (0.0..=1.0).contains(&verdict)
    }) {
        let entry = per_band.entry(band).or_insert([0, 0]);
        entry[0] += if verdict == 1.0 { 1 } else { 0 };
        entry[1] += 1;
    }
    let bands: Vec<BandResult> = per_band
        .into_iter()
        .map(|(band, v)| BandResult {
            band,
            solved: v[0],
            attempted: v[1],
        })
        .collect();
    let level = bands.iter().filter(|b| b.solved > 0).map(|b| b.band).max();
    LevelReport {
        model: model.to_string(),
        level,
        solves: bands.iter().map(|b| b.solved).sum(),
        attempted: bands.iter().map(|b| b.attempted).sum(),
        bands,
    }
}

/// A model's level over (task, WriteResult) pairs.
pub fn level_report(model: &str, entries: &[(&Task, &WriteResult)]) -> LevelReport {
    let pairs: Vec<(i64, f64)> = entries
        .iter()
        // A zero-sized grid is corrupt, not a band-0 solve.
        .filter(|(task, _)| task.width > 0 && task.height > 0)
        .map(|(task, result)| (difficulty_band_task(task) as i64, result.verdict))
        .collect();
    level_from_bands(model, &pairs)
}

/// Ladder construction with the task generator supplied:
/// per-band seeds are derived from `seed` exactly as Python
/// (`random.Random(seed)`, then `rng.randrange(2**31)` per
/// band, bands `0..min(n_bands, 6)`), and `generate` is called
/// as `generate_task(seed=..., width=..., height=...,
/// n_rules=..., **kwargs)` would be. `seed=None` draws fresh
/// random seeds, as Python's `random.Random(None)` does.
pub fn ladder_tasks_with<F>(
    seed: Option<i64>,
    n_bands: i64,
    mut generate: F,
) -> Result<Vec<Task>, String>
where
    F: FnMut(u64, usize, usize, usize) -> Result<Task, String>,
{
    let n = n_bands.min(BAND_SPECS.len() as i64);
    if n <= 0 {
        return Ok(Vec::new());
    }
    let mut rng = match seed {
        Some(seed) => PyRandom::seed_i128(seed as i128),
        None => PyRandom::new(fresh_seed()),
    };
    let mut tasks = Vec::new();
    for (band, &(width, height, n_rules)) in BAND_SPECS[..n as usize].iter().enumerate() {
        let task_seed = rng.randrange(1 << 31) as u64;
        let task = generate(task_seed, width, height, n_rules)?;
        // The ladder's meaning is band = grid size; a generator
        // returning different dims (50x50 for band 0) was
        // silently laddered and would later claim its true
        // band as if measured on the ladder
        // (2026-12-22 fortify fuzz). Reject mismatched dims.
        // Rule count is not checked: generate_task may return
        // exactly n_rules PLUS structural rules.
        if task.width != width || task.height != height {
            return Err(format!(
                "ladder band {band}: generator returned {}x{} task, expected {width}x{height}",
                task.width, task.height
            ));
        }
        tasks.push(task);
    }
    Ok(tasks)
}

/// Generate one fresh task per ladder band, bands
/// `0..n_bands-1`, from `BAND_SPECS`, with extra
/// `generate_task` options passed through (Python `**kwargs`,
/// e.g. `shape_kind` or `unique_loop=false` to skip the
/// uniqueness loop on the higher bands). The template's
/// seed/width/height/n_rules are overwritten per band.
pub fn ladder_tasks_opts(
    seed: Option<i64>,
    n_bands: i64,
    template: &GenerateOptions,
) -> Result<Vec<Task>, String> {
    ladder_tasks_with(seed, n_bands, |task_seed, width, height, n_rules| {
        let mut opts = template.clone();
        opts.seed = Some(task_seed);
        opts.width = Some(width as i64);
        opts.height = Some(height as i64);
        opts.n_rules = Some(n_rules as i64);
        generate_task(&opts)
    })
}

/// Generate one fresh task per ladder band (Python
/// `ladder_tasks` with no extra kwargs).
pub fn ladder_tasks(seed: Option<i64>, n_bands: i64) -> Result<Vec<Task>, String> {
    ladder_tasks_opts(seed, n_bands, &GenerateOptions::default())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn band_boundaries() {
        assert_eq!(difficulty_band(3, 3), 0);
        assert_eq!(difficulty_band(3, 4), 1);
        assert_eq!(difficulty_band(4, 4), 1);
        assert_eq!(difficulty_band(5, 5), 2);
        assert_eq!(difficulty_band(6, 6), 3);
        assert_eq!(difficulty_band(7, 7), 4);
        assert_eq!(difficulty_band(8, 8), 5);
        assert_eq!(difficulty_band(50, 50), 5);
    }

    #[test]
    fn level_is_highest_solved_band() {
        let report = level_from_bands("m", &[(0, 1.0), (0, 0.0), (2, 1.0), (3, 0.0), (2, 0.0)]);
        assert_eq!(report.level, Some(2));
        assert_eq!(report.solves, 2);
        assert_eq!(report.attempted, 5);
        assert_eq!(
            report.bands,
            vec![
                BandResult {
                    band: 0,
                    solved: 1,
                    attempted: 2
                },
                BandResult {
                    band: 2,
                    solved: 1,
                    attempted: 2
                },
                BandResult {
                    band: 3,
                    solved: 0,
                    attempted: 1
                },
            ]
        );
        // Non-monotone: solving band 3 but not band 1 still
        // reports level 3 (highest solved band).
        assert_eq!(level_from_bands("m", &[(1, 0.0), (3, 1.0)]).level, Some(3));
        // Nothing solved / empty: no level.
        assert_eq!(level_from_bands("m", &[(0, 0.0)]).level, None);
        assert_eq!(level_from_bands("m", &[]).level, None);
    }

    #[test]
    fn ladder_empty_and_band_zero() {
        assert_eq!(ladder_tasks(Some(1), 0).unwrap().len(), 0);
        assert_eq!(ladder_tasks(None, -2).unwrap().len(), 0);
        // Band 0 only (3x3, 2 rules): fast, deterministic.
        let a = ladder_tasks(Some(42), 1).unwrap();
        let b = ladder_tasks(Some(42), 1).unwrap();
        assert_eq!(a.len(), 1);
        assert_eq!((a[0].width, a[0].height), (3, 3));
        assert_eq!(a[0].task_id, b[0].task_id);
        assert_eq!(a[0].ideal, b[0].ideal);
        assert_eq!(difficulty_band_task(&a[0]), 0);
    }

    #[test]
    fn ladder_seed_derivation_matches_python() {
        // CPython: rng = random.Random(42);
        // [rng.randrange(2**31) for _ in range(3)]
        // == [478163327, 107420369, 1181241943]
        let mut seeds = Vec::new();
        let tasks = ladder_tasks_with(Some(42), 3, |seed, w, h, n| {
            seeds.push((seed, w, h, n));
            Err("stop".to_string())
        });
        assert!(tasks.is_err());
        assert_eq!(seeds, vec![(478163327, 3, 3, 2)]);
    }

    #[test]
    fn fortify_20261222_zero_dims_corrupt_verdict_ladder_dims() {
        assert_eq!(difficulty_band(0, 0), 5);
        assert_eq!(difficulty_band(0, 100), 5);
        assert_eq!(difficulty_band(100, 0), 5);
        // Corrupt verdicts skipped entirely, not attempted.
        let report = level_from_bands(
            "m",
            &[
                (2, f64::NAN),
                (3, f64::INFINITY),
                (1, 2.0),
                (1, -1.0),
                (0, 0.5),
            ],
        );
        assert_eq!(
            (report.attempted, report.solves, report.level),
            (1, 0, None)
        );
        // Ladder rejects a generator returning wrong dims.
        use engine_core::blocks::{Block, Drawing};
        let wrong = ladder_tasks_with(Some(42), 1, |_s, _w, _h, _n| {
            Ok(Task::new(
                "stub",
                0,
                50,
                50,
                "cross",
                "constrained",
                vec!["*".into()],
                vec!["red".into()],
                vec![],
                Drawing::from_cells(50, 50, [Block::new(0, 0, "red", "*")]),
            ))
        });
        assert!(wrong.is_err());
    }

    #[test]
    fn corrupt_bands_and_dims_never_claim_a_level() {
        // Bands outside the ladder 0..=5 are corrupt evidence:
        // skipped, never a level 999 / -5 claim.
        let report = level_from_bands(
            "m",
            &[(999, 1.0), (-5, 1.0), (2, f64::NAN), (3, f64::INFINITY)],
        );
        assert_eq!(report.level, None);
        assert_eq!(report.solves, 0);
        // Corrupt verdicts are skipped entirely, like corrupt
        // bands (2026-12-22 fortify): NaN/inf no longer count
        // as attempted. Was 2 before the fix.
        assert_eq!(report.attempted, 0);
        // Overflow-sized grids saturate to the top band, no panic.
        assert_eq!(difficulty_band(usize::MAX, usize::MAX), 5);
        assert_eq!(difficulty_band(usize::MAX, 2), 5);
    }
}
