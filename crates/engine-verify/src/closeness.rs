//! Closeness *vector*: verdict + raw + filled-F1 + named baselines
//! + excess, always published whole, never as one closeness number.
//!
//! **Why.** Red/blue repair round 2026-12-26
//! (`~/workspace/mizan-redblue-repair-engine-20261226/SYNTHESIS.md`,
//! 120 fresh-seed tasks): the empty grid scored raw mean 0.4981,
//! max 0.9936, raw >= 0.90 on 16/120, while its filled-F1 was 0 on
//! 120/120. Raw alone rewards emptiness on mostly-empty ideals, so
//! raw is never published alone: this module has no raw-only entry
//! point, and [`ClosenessVector::to_json`] emits the whole vector.
//! The binary verdict is unchanged (1 iff the candidate drawing is
//! exactly the ideal, modulo a caller verdict of 0 for form issues;
//! see [`closeness_vector_with_verdict`]).
//!
//! **Baselines.** `empty` (not oracle) plus oracle diagnostics
//! derived from the ideal, each named and flagged `oracle: true`:
//! `modal_cell`, `modal_filled`, `copy_first_row`,
//! `copy_first_column`, `checkerboard_even`, `checkerboard_odd`,
//! `row_alternation`, `column_alternation` (the last five are the
//! synthesis's proposed expansion after a trivial checkerboard beat
//! the strongest of the original four baselines in F1 on 24/120
//! tasks; including them puts that candidate inside the envelope,
//! excess <= 0 by construction for the candidate itself -- declared
//! tautology, not a discovery). Oracle baselines are a diagnostic
//! ceiling, not competitors available to a model; excess over the
//! strongest baseline is therefore a diagnostic, never "the model
//! beat a fair opponent". `trivial_saturation` flags any baseline
//! reaching verdict 1 or raw/F1 >= 0.90, without removing the task
//! from any denominator.
//!
//! **Definitions.** A cell value is `(color, symbol)` or empty;
//! position is implicit in the grid. TP = ideal filled and candidate
//! equal; FP = candidate filled and not equal to ideal (including a
//! wrong filled value, which is FP and FN together); FN = ideal
//! filled and candidate not equal; TN = both empty. Raw = matching
//! cells / total cells (empty-empty matches count, which is exactly
//! why raw inflates). Filled-F1 = 2TP/(2TP+FP+FN); edge case: an
//! all-empty ideal gives F1 1.0 for the empty candidate and 0.0
//! otherwise (declared; for any ideal with a filled cell the empty
//! candidate's F1 is exactly 0). Precision = TP/(TP+FP), recall =
//! TP/(TP+FN), each 0.0 when its denominator is 0 except the
//! all-empty-ideal empty candidate (1.0). Modal ties break to the
//! lexicographically smallest `(color, symbol)` (empty sorts first),
//! declared and deterministic.
//!
//! **Trust boundary.** [`ClosenessVector`] fields are private and
//! the only constructors compute from the two drawings, so a vector
//! cannot be minted by literal; it is evidence only for the exact
//! ideal/candidate pair passed in. Dimension or shape mismatch is a
//! typed `Err`, never a silent zero.

use engine_core::blocks::Drawing;
use std::collections::BTreeMap;

/// One cell value: `None` empty, `Some((color, symbol))` filled.
type Cell = Option<(String, String)>;

/// Metrics for one candidate (or baseline) against the ideal.
#[derive(Debug, Clone, PartialEq)]
pub struct CellMetrics {
    verdict: bool,
    raw: f64,
    filled_f1: f64,
    precision: f64,
    recall: f64,
    tp: usize,
    fp: usize,
    fn_: usize,
    tn: usize,
    match_cells: usize,
    n_cells: usize,
}

impl CellMetrics {
    /// Binary verdict: candidate exactly equals the ideal.
    pub fn verdict(&self) -> bool {
        self.verdict
    }
    /// Matching cells / total cells. Never publish without the
    /// rest of the vector (see module docs).
    pub fn raw(&self) -> f64 {
        self.raw
    }
    /// Filled-cell F1 (see module docs for the all-empty edge).
    pub fn filled_f1(&self) -> f64 {
        self.filled_f1
    }
    /// TP/(TP+FP).
    pub fn precision(&self) -> f64 {
        self.precision
    }
    /// TP/(TP+FN).
    pub fn recall(&self) -> f64 {
        self.recall
    }
    /// True positives (filled and exactly right).
    pub fn tp(&self) -> usize {
        self.tp
    }
    /// False positives (filled and not exactly right).
    pub fn fp(&self) -> usize {
        self.fp
    }
    /// False negatives (ideal filled, candidate not exactly right).
    pub fn fn_count(&self) -> usize {
        self.fn_
    }
    /// True negatives (both empty).
    pub fn tn(&self) -> usize {
        self.tn
    }
    /// Cells matching the ideal, empty-empty included.
    pub fn match_cells(&self) -> usize {
        self.match_cells
    }
    /// Total cells.
    pub fn n_cells(&self) -> usize {
        self.n_cells
    }
}

/// One named baseline's metrics plus the candidate's excess over it.
#[derive(Debug, Clone, PartialEq)]
pub struct BaselineReport {
    name: &'static str,
    oracle: bool,
    metrics: CellMetrics,
    excess_raw_pp: f64,
    excess_f1_pp: f64,
}

impl BaselineReport {
    /// Baseline name (`empty`, `modal_cell`, ...).
    pub fn name(&self) -> &'static str {
        self.name
    }
    /// True when derived from the ideal (diagnostic ceiling, not
    /// available to a model). Only `empty` is non-oracle.
    pub fn oracle(&self) -> bool {
        self.oracle
    }
    /// The baseline's own metrics against the ideal.
    pub fn metrics(&self) -> &CellMetrics {
        &self.metrics
    }
    /// Candidate raw minus baseline raw, percentage points.
    pub fn excess_raw_pp(&self) -> f64 {
        self.excess_raw_pp
    }
    /// Candidate filled-F1 minus baseline filled-F1, percentage points.
    pub fn excess_f1_pp(&self) -> f64 {
        self.excess_f1_pp
    }
}

/// The whole closeness vector for one candidate against one ideal.
/// Publish whole or not at all; there is no single closeness score.
#[derive(Debug, Clone, PartialEq)]
pub struct ClosenessVector {
    candidate: CellMetrics,
    baselines: Vec<BaselineReport>,
    strongest_baseline_raw: &'static str,
    strongest_baseline_f1: &'static str,
    excess_raw_pp_vs_strongest: f64,
    excess_f1_pp_vs_strongest: f64,
    trivial_saturation: bool,
}

impl ClosenessVector {
    /// Candidate metrics (verdict, raw, filled-F1, TP/FP/FN/TN, ...).
    pub fn candidate(&self) -> &CellMetrics {
        &self.candidate
    }
    /// All named baselines with excess over each.
    pub fn baselines(&self) -> &[BaselineReport] {
        &self.baselines
    }
    /// Name of the baseline with the highest raw (ties: first in
    /// the declared baseline order).
    pub fn strongest_baseline_raw(&self) -> &'static str {
        self.strongest_baseline_raw
    }
    /// Name of the baseline with the highest filled-F1.
    pub fn strongest_baseline_f1(&self) -> &'static str {
        self.strongest_baseline_f1
    }
    /// Candidate raw minus strongest-baseline raw, percentage points.
    pub fn excess_raw_pp_vs_strongest(&self) -> f64 {
        self.excess_raw_pp_vs_strongest
    }
    /// Candidate filled-F1 minus strongest-baseline filled-F1, pp.
    pub fn excess_f1_pp_vs_strongest(&self) -> f64 {
        self.excess_f1_pp_vs_strongest
    }
    /// Any baseline reached verdict 1 or raw/F1 >= 0.90: the task
    /// is trivially saturable by a named trivial candidate. Flag
    /// only; the task stays in every denominator.
    pub fn trivial_saturation(&self) -> bool {
        self.trivial_saturation
    }

    /// Whole vector as one JSON object. Raw never appears without
    /// verdict, filled-F1, baselines, and excess beside it.
    pub fn to_json(&self) -> String {
        fn m(x: &CellMetrics) -> String {
            format!(
                "{{\"verdict\": {}, \"raw\": {:.6}, \"filled_f1\": {:.6}, \
                 \"precision\": {:.6}, \"recall\": {:.6}, \"tp\": {}, \"fp\": {}, \
                 \"fn\": {}, \"tn\": {}, \"match_cells\": {}, \"n_cells\": {}}}",
                if x.verdict { 1 } else { 0 },
                x.raw,
                x.filled_f1,
                x.precision,
                x.recall,
                x.tp,
                x.fp,
                x.fn_,
                x.tn,
                x.match_cells,
                x.n_cells
            )
        }
        let baselines: Vec<String> = self
            .baselines
            .iter()
            .map(|b| {
                format!(
                    "{{\"name\": \"{}\", \"oracle\": {}, \"metrics\": {}, \
                     \"excess_raw_pp\": {:.4}, \"excess_f1_pp\": {:.4}}}",
                    b.name,
                    b.oracle,
                    m(&b.metrics),
                    b.excess_raw_pp,
                    b.excess_f1_pp
                )
            })
            .collect();
        format!(
            "{{\"candidate\": {}, \"baselines\": [{}], \
             \"strongest_baseline_raw\": \"{}\", \"strongest_baseline_f1\": \"{}\", \
             \"excess_raw_pp_vs_strongest\": {:.4}, \
             \"excess_f1_pp_vs_strongest\": {:.4}, \"trivial_saturation\": {}}}",
            m(&self.candidate),
            baselines.join(", "),
            self.strongest_baseline_raw,
            self.strongest_baseline_f1,
            self.excess_raw_pp_vs_strongest,
            self.excess_f1_pp_vs_strongest,
            self.trivial_saturation
        )
    }
}

fn grid(d: &Drawing, what: &str) -> Result<Vec<Vec<Cell>>, String> {
    if d.width == 0 || d.height == 0 {
        return Err(format!("{what} drawing has zero dimension"));
    }
    if d.cells.len() != d.height || d.cells.iter().any(|r| r.len() != d.width) {
        return Err(format!(
            "{what} drawing cells shape disagrees with width/height"
        ));
    }
    let mut out = Vec::with_capacity(d.height);
    for (y, row) in d.cells.iter().enumerate() {
        let mut r = Vec::with_capacity(d.width);
        for (x, cell) in row.iter().enumerate() {
            match cell {
                None => r.push(None),
                Some(b) => {
                    if (b.x, b.y) != (x, y) {
                        return Err(format!(
                            "{what} block at ({x}, {y}) reports position ({}, {})",
                            b.x, b.y
                        ));
                    }
                    r.push(Some((b.color.clone(), b.symbol.clone())));
                }
            }
        }
        out.push(r);
    }
    Ok(out)
}

fn metrics(candidate: &[Vec<Cell>], ideal: &[Vec<Cell>]) -> CellMetrics {
    let (mut tp, mut fp, mut fn_, mut tn, mut match_cells, mut n_cells) =
        (0usize, 0usize, 0usize, 0usize, 0usize, 0usize);
    for (crow, irow) in candidate.iter().zip(ideal) {
        for (c, i) in crow.iter().zip(irow) {
            n_cells += 1;
            if c == i {
                match_cells += 1;
            }
            match (c, i) {
                (Some(_), Some(_)) if c == i => tp += 1,
                (Some(_), Some(_)) => {
                    fp += 1;
                    fn_ += 1;
                }
                (Some(_), None) => fp += 1,
                (None, Some(_)) => fn_ += 1,
                (None, None) => tn += 1,
            }
        }
    }
    let ideal_filled = tp + fn_;
    let (filled_f1, precision, recall) = if ideal_filled == 0 {
        if fp == 0 {
            (1.0, 1.0, 1.0)
        } else {
            (0.0, 0.0, 0.0)
        }
    } else {
        let f1 = (2 * tp) as f64 / (2 * tp + fp + fn_) as f64;
        let precision = if tp + fp == 0 {
            0.0
        } else {
            tp as f64 / (tp + fp) as f64
        };
        (f1, precision, tp as f64 / ideal_filled as f64)
    };
    CellMetrics {
        verdict: match_cells == n_cells,
        raw: match_cells as f64 / n_cells as f64,
        filled_f1,
        precision,
        recall,
        tp,
        fp,
        fn_,
        tn,
        match_cells,
        n_cells,
    }
}

fn modal(cells: impl Iterator<Item = Cell>) -> Cell {
    let mut counts: BTreeMap<Cell, usize> = BTreeMap::new();
    for c in cells {
        *counts.entry(c).or_insert(0) += 1;
    }
    // BTreeMap order + strict > keeps the lexicographically
    // smallest value among maximal counts (declared tie-break).
    let mut best: Option<(Cell, usize)> = None;
    for (value, count) in counts {
        if best.as_ref().is_none_or(|(_, bc)| count > *bc) {
            best = Some((value, count));
        }
    }
    best.map(|(v, _)| v).unwrap_or(None)
}

/// Closeness vector with the verdict computed here (1 iff the
/// candidate drawing is exactly the ideal).
pub fn closeness_vector(ideal: &Drawing, candidate: &Drawing) -> Result<ClosenessVector, String> {
    closeness_vector_inner(ideal, candidate, None)
}

/// Closeness vector carrying the scorer's verdict (e.g.
/// `WriteResult::verdict == 1.0`). A verdict of true for a drawing
/// that is not exactly the ideal is rejected loudly (planted-fault
/// guard: no verdict-1 closeness for a non-ideal grid). A verdict
/// of false with an exactly-ideal drawing is allowed: form issues
/// can zero the verdict while the drawing content is exact, and
/// the vector then shows verdict 0 beside raw/F1 1.0, which is the
/// honest picture.
pub fn closeness_vector_with_verdict(
    ideal: &Drawing,
    candidate: &Drawing,
    verdict: bool,
) -> Result<ClosenessVector, String> {
    closeness_vector_inner(ideal, candidate, Some(verdict))
}

fn closeness_vector_inner(
    ideal: &Drawing,
    candidate: &Drawing,
    verdict: Option<bool>,
) -> Result<ClosenessVector, String> {
    if (ideal.width, ideal.height) != (candidate.width, candidate.height) {
        return Err(format!(
            "candidate dimensions {}x{} != ideal {}x{}",
            candidate.width, candidate.height, ideal.width, ideal.height
        ));
    }
    let ig = grid(ideal, "ideal")?;
    let cg = grid(candidate, "candidate")?;
    let (w, h) = (ideal.width, ideal.height);
    let mut cand = metrics(&cg, &ig);
    if let Some(v) = verdict {
        if v && !cand.verdict {
            return Err("verdict=true but candidate drawing is not exactly the ideal".to_string());
        }
        cand.verdict = v;
    }

    let modal_cell = modal(ig.iter().flatten().cloned());
    let modal_filled = modal(ig.iter().flatten().filter(|c| c.is_some()).cloned());
    let fill = |value: &Cell| -> Vec<Vec<Cell>> { vec![vec![value.clone(); w]; h] };
    let pattern = |on: &dyn Fn(usize, usize) -> bool| -> Vec<Vec<Cell>> {
        (0..h)
            .map(|y| {
                (0..w)
                    .map(|x| if on(x, y) { modal_filled.clone() } else { None })
                    .collect()
            })
            .collect()
    };
    let grids: [(&'static str, bool, Vec<Vec<Cell>>); 9] = [
        ("empty", false, fill(&None)),
        ("modal_cell", true, fill(&modal_cell)),
        ("modal_filled", true, fill(&modal_filled)),
        (
            "copy_first_row",
            true,
            (0..h).map(|_| ig[0].clone()).collect(),
        ),
        (
            "copy_first_column",
            true,
            (0..h).map(|y| vec![ig[y][0].clone(); w]).collect(),
        ),
        ("checkerboard_even", true, pattern(&|x, y| (x + y) % 2 == 0)),
        ("checkerboard_odd", true, pattern(&|x, y| (x + y) % 2 == 1)),
        ("row_alternation", true, pattern(&|_, y| y % 2 == 0)),
        ("column_alternation", true, pattern(&|x, _| x % 2 == 0)),
    ];

    let mut baselines = Vec::with_capacity(grids.len());
    for (name, oracle, g) in &grids {
        let m = metrics(g, &ig);
        baselines.push(BaselineReport {
            name,
            oracle: *oracle,
            excess_raw_pp: 100.0 * (cand.raw - m.raw),
            excess_f1_pp: 100.0 * (cand.filled_f1 - m.filled_f1),
            metrics: m,
        });
    }
    let strongest = |key: &dyn Fn(&CellMetrics) -> f64| -> &'static str {
        let mut best = &baselines[0];
        for b in &baselines[1..] {
            if key(&b.metrics) > key(&best.metrics) {
                best = b;
            }
        }
        best.name
    };
    let strongest_baseline_raw = strongest(&|m| m.raw);
    let strongest_baseline_f1 = strongest(&|m| m.filled_f1);
    let max_raw = baselines
        .iter()
        .map(|b| b.metrics.raw)
        .fold(f64::NEG_INFINITY, f64::max);
    let max_f1 = baselines
        .iter()
        .map(|b| b.metrics.filled_f1)
        .fold(f64::NEG_INFINITY, f64::max);
    let trivial_saturation = baselines
        .iter()
        .any(|b| b.metrics.verdict || b.metrics.raw >= 0.90 || b.metrics.filled_f1 >= 0.90);
    Ok(ClosenessVector {
        excess_raw_pp_vs_strongest: 100.0 * (cand.raw - max_raw),
        excess_f1_pp_vs_strongest: 100.0 * (cand.filled_f1 - max_f1),
        candidate: cand,
        baselines,
        strongest_baseline_raw,
        strongest_baseline_f1,
        trivial_saturation,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use engine_core::blocks::Block;

    fn drawing(w: usize, h: usize, filled: &[(usize, usize, &str, &str)]) -> Drawing {
        Drawing::from_cells(
            w,
            h,
            filled.iter().map(|(x, y, c, s)| Block::new(*x, *y, *c, *s)),
        )
    }

    /// Sparse ideal: 2 filled of 100 cells (empty raw = 0.98).
    fn sparse_ideal() -> Drawing {
        drawing(10, 10, &[(0, 0, "red", "*"), (9, 9, "blue", "#")])
    }

    #[test]
    fn empty_candidate_f1_zero_despite_high_raw() {
        let v = closeness_vector(&sparse_ideal(), &Drawing::empty(10, 10)).unwrap();
        assert!(!v.candidate().verdict());
        assert_eq!(v.candidate().raw(), 0.98);
        assert_eq!(v.candidate().filled_f1(), 0.0);
        assert_eq!(v.candidate().tp(), 0);
        assert_eq!(v.candidate().fn_count(), 2);
        // The empty baseline is the candidate itself: excess 0.
        let empty = &v.baselines()[0];
        assert_eq!(empty.name(), "empty");
        assert!(!empty.oracle());
        assert_eq!(empty.metrics().filled_f1(), 0.0);
        assert_eq!(empty.excess_f1_pp(), 0.0);
        // Sparse ideal is trivially saturable by raw alone.
        assert!(v.trivial_saturation());
        assert_eq!(v.baselines().len(), 9);
        assert!(v.baselines()[1..].iter().all(|b| b.oracle()));
    }

    #[test]
    fn honest_ideal_and_partial_pass() {
        let ideal = sparse_ideal();
        let v = closeness_vector(&ideal, &ideal).unwrap();
        assert!(v.candidate().verdict());
        assert_eq!(v.candidate().raw(), 1.0);
        assert_eq!(v.candidate().filled_f1(), 1.0);
        assert!(v.excess_f1_pp_vs_strongest() > 0.0);

        // Half the filled cells right: F1 = 2/(2+0+1) = 2/3.
        let half = drawing(10, 10, &[(0, 0, "red", "*")]);
        let v = closeness_vector(&ideal, &half).unwrap();
        assert!(!v.candidate().verdict());
        assert!((v.candidate().filled_f1() - 2.0 / 3.0).abs() < 1e-12);
        assert_eq!(v.candidate().precision(), 1.0);
        assert_eq!(v.candidate().recall(), 0.5);
    }

    #[test]
    fn wrong_filled_value_is_fp_and_fn() {
        let ideal = drawing(2, 1, &[(0, 0, "red", "*")]);
        let cand = drawing(2, 1, &[(0, 0, "blue", "*")]);
        let v = closeness_vector(&ideal, &cand).unwrap();
        assert_eq!((v.candidate().tp(), v.candidate().fp()), (0, 1));
        assert_eq!((v.candidate().fn_count(), v.candidate().tn()), (1, 1));
        assert_eq!(v.candidate().filled_f1(), 0.0);
        assert_eq!(v.candidate().raw(), 0.5);
    }

    #[test]
    fn checkerboard_candidate_inside_envelope() {
        // Ideal is itself a checkerboard of one value: the
        // checkerboard_even baseline solves it (saturation flagged)
        // and a checkerboard candidate's excess vs strongest <= 0.
        let filled: Vec<(usize, usize, &str, &str)> = (0..4)
            .flat_map(|y| (0..4).map(move |x| (x, y)))
            .filter(|(x, y)| (x + y) % 2 == 0)
            .map(|(x, y)| (x, y, "red", "*"))
            .collect();
        let ideal = drawing(4, 4, &filled);
        let v = closeness_vector(&ideal, &ideal).unwrap();
        assert!(v.trivial_saturation());
        let cb = v
            .baselines()
            .iter()
            .find(|b| b.name() == "checkerboard_even")
            .unwrap();
        assert!(cb.metrics().verdict());
        assert_eq!(cb.excess_f1_pp(), 0.0);
        assert_eq!(v.excess_f1_pp_vs_strongest(), 0.0);
    }

    #[test]
    fn planted_faults_rejected() {
        let ideal = sparse_ideal();
        // Verdict claimed for a non-ideal drawing.
        assert!(closeness_vector_with_verdict(&ideal, &Drawing::empty(10, 10), true).is_err());
        // Dimension mismatch is an error, never a silent zero.
        assert!(closeness_vector(&ideal, &Drawing::empty(9, 10)).is_err());
        // Corrupt shape (cells disagree with width/height).
        let mut corrupt = Drawing::empty(2, 2);
        corrupt.cells.pop();
        assert!(closeness_vector(&Drawing::empty(2, 2), &corrupt).is_err());
        // Form-zeroed verdict with exact drawing is allowed and shown.
        let v = closeness_vector_with_verdict(&ideal, &ideal, false).unwrap();
        assert!(!v.candidate().verdict());
        assert_eq!(v.candidate().filled_f1(), 1.0);
    }

    #[test]
    fn all_empty_ideal_edge_declared() {
        let ideal = Drawing::empty(3, 3);
        let v = closeness_vector(&ideal, &ideal).unwrap();
        assert!(v.candidate().verdict());
        assert_eq!(v.candidate().filled_f1(), 1.0);
        let cand = drawing(3, 3, &[(1, 1, "red", "*")]);
        let v = closeness_vector(&ideal, &cand).unwrap();
        assert_eq!(v.candidate().filled_f1(), 0.0);
    }

    #[test]
    fn json_is_whole_vector() {
        let v = closeness_vector(&sparse_ideal(), &Drawing::empty(10, 10)).unwrap();
        let j = v.to_json();
        for key in [
            "\"verdict\"",
            "\"raw\"",
            "\"filled_f1\"",
            "\"baselines\"",
            "\"empty\"",
            "\"modal_filled\"",
            "\"checkerboard_even\"",
            "\"excess_f1_pp_vs_strongest\"",
            "\"trivial_saturation\": true",
        ] {
            assert!(j.contains(key), "missing {key} in {j}");
        }
    }
}
