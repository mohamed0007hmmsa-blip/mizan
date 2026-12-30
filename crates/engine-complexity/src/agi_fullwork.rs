//! AGI-necessity full-work root (agi-fullwork-v1, 2026-12-28).
//!
//! Root 5, different root after root 4 (charged work units, greedy
//! stage only) passed its locked bars but independent review marked
//! NOT COUNTED: full literal work (memo-table init 32256 cells and
//! DP state scan 1170 steps were uncharged; six of seven stages were
//! excluded as a common constant), graded capability (sharp DP
//! cliff, exact solver cheapest on 384/400 large), wiring (0
//! callers), real model (0 measured), lock independence.
//!
//! This root charges FULL WORK for the WHOLE task, no exclusions
//! inside a solver run:
//!
//! * `scan` -- prompt bytes + whitespace tokens + lines, charged to
//!   every solver that reads the prompt (only the constant-final
//!   guesser reads nothing and pays no scan, declared);
//! * `init` -- every table/list cell allocated by the counted
//!   solver, including memo tables, DP state tables (branch
//!   `w * P` tables per step), adjacency lists and the token table;
//! * `decode` -- every data number / symbol token transformed by
//!   the chain decoding, all seven stages;
//! * `arith` -- every modular add/mul/compare, table-cell scan
//!   (including zero cells), candidate write and pivot scan;
//! * `edge` -- every edge record inspected / relaxed;
//! * `merge_compare` -- every DP merge / dedup comparison;
//! * `memo_lookup` -- every lookahead memo lookup, hit or miss
//!   (a miss additionally pays its edge expansions);
//! * `selection` -- declared approximation: top-`keep` selection
//!   among `n` costs `n * ceil(log2(keep+1))`, a full sort costs
//!   `n * ceil(log2(n))`, a heap op costs `ceil(log2(heap+1))`;
//! * `output` -- answer bytes written.
//!
//! Every declared solver runs ALL SEVEN stages chained (a wrong
//! stage value keys every later stage wrong), and success is the
//! FINAL answer equalling the certified ideal, not one stage in
//! isolation. The portfolio varies the greedy-stage strategy
//! (beam width / lookahead depth / merging / schema), the branch
//! strategy (state-capped DP), and includes exact-full, cheap-all,
//! constant-final and seven single-stage ablations (exact except
//! one stage guessed, its decode skipped, declared). Attacks are
//! charged by the same counters and are NOT in the portfolio:
//! backward/sparse branch DP, backward/best-first/tree-lookahead
//! greedy search, off-portfolio beam widths, and cheaper exact
//! algorithms for coupling (forward elimination), compress
//! (Newton divided differences) and transfer (map squaring). A
//! solver outside the portfolio succeeding at low total work at a
//! high rate is a HOLE and kills this root's claim.
//!
//! The graded curve is cumulative by construction: success at
//! budget `B` iff some portfolio solver succeeds with total charged
//! work `<= B`; monotone in `B` (proved abstractly in
//! `rust/lean/AgiFullwork.lean`). Plain single-solver success is
//! NOT claimed monotone. The estimate is the smallest budget
//! reaching 90% with a Wilson band, on a larger locked denominator
//! than root 4 (1200 measurement tasks vs 800).
//!
//! Wiring: this module is the public issuance/scoring API for the
//! family (`issue_fullwork_task`, `issue_fullwork_batch`,
//! `score_fullwork_batch`, `registry_entry`). The CLI caller is
//! reserved to another coordinator and does not exist yet;
//! declared, not hidden. `registry_entry().headline_eligible` is
//! `false`: diagnostic only.
//!
//! Honest boundary: work units are declared pseudocode operations,
//! not literal CPU cycles (selection is a formula approximation,
//! array indexing is O(1) charged 1); the curve is expected to be
//! a steep organisation cliff near the exact solver's total work,
//! dominated by the branch stage's dense `edges * P` distribution
//! DP, not a smooth capability ladder; necessity is
//! DEFINITION-RELATIVE and graded only (Lean refutes unconditional
//! necessity/sufficiency, a single unconditional posterior, a
//! universal work lower bound, undeclared-solver accounting, and
//! work-equals-capability); no real model is measured in this
//! root (0 measured, declared in the round report); no theorem
//! binds this Rust module to capabilities. Product headline stays
//! refused: memorisation ruler pass 0/11, fail 11/11, unknown
//! 0/11. Locked denominator, bars and key fingerprint:
//! `root5/LOCK.md` in the round docs, hashed before measurement.

use crate::agi_composite::{
    decode_stage, issue_task, parse_prompt, score_batch, CompositeTask, ParsedStage, ScoreReport,
    StageData, Technique,
};
use std::collections::BinaryHeap;

pub use crate::agi_budget::{
    capability_estimate, curve_from_min_works, curve_is_monotone, wilson_interval, BudgetPoint,
    CapabilityEstimate,
};

/// Budgets (total charged work units) swept by the graded curve.
pub const BUDGETS_FULL: [u64; 30] = [
    0, 10, 1_000, 5_000, 10_000, 20_000, 30_000, 40_000, 50_000, 60_000, 75_000, 90_000, 110_000,
    130_000, 150_000, 175_000, 200_000, 225_000, 250_000, 275_000, 300_000, 325_000, 350_000,
    375_000, 400_000, 450_000, 500_000, 600_000, 800_000, 1_200_000,
];

/// Full-work account: every component of a solver run. Total work
/// is the sum; no component is excluded or free.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FullAccount {
    /// Prompt scan: bytes + tokens + lines.
    pub scan: u64,
    /// Table/list cells allocated (memo, DP state, adjacency, tokens).
    pub init: u64,
    /// Data numbers / symbols decoded across all seven stages.
    pub decode: u64,
    /// Modular arithmetic, compares, cell scans, writes.
    pub arith: u64,
    /// Edge records inspected / relaxed.
    pub edge: u64,
    /// DP merge / dedup comparisons.
    pub merge_compare: u64,
    /// Lookahead memo lookups (hit or miss).
    pub memo_lookup: u64,
    /// Selection/sort/heap comparison charge (declared approx.).
    pub selection: u64,
    /// Answer bytes written.
    pub output: u64,
}

impl FullAccount {
    /// Total charged work units (sum of all components).
    pub fn total(&self) -> u64 {
        self.scan
            + self.init
            + self.decode
            + self.arith
            + self.edge
            + self.merge_compare
            + self.memo_lookup
            + self.selection
            + self.output
    }
    fn charge_selection(&mut self, n: usize, keep: usize) {
        if n > 1 {
            let k = keep.min(n).max(1);
            let bits = (usize::BITS - k.leading_zeros()) as u64;
            self.selection += n as u64 * bits;
        }
    }
    fn charge_sort(&mut self, n: usize) {
        if n > 1 {
            let bits = (usize::BITS - (n - 1).leading_zeros()) as u64;
            self.selection += n as u64 * bits.max(1);
        }
    }
    fn charge_heap_op(&mut self, heap_len: usize) {
        if heap_len > 1 {
            self.selection += (usize::BITS - heap_len.leading_zeros()) as u64;
        } else {
            self.selection += 1;
        }
    }
}

/// Registry entry for this family: the wiring contract a CLI /
/// leaderboard caller (reserved elsewhere) consumes. Diagnostic
/// only; never headline-eligible in this root.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RegistryEntry {
    /// Stable family identifier.
    pub id: &'static str,
    /// Family version.
    pub version: u32,
    /// Number of chained stages per task.
    pub stage_count: usize,
    /// Size tiers issued (0=S, 1=M, 2=L).
    pub size_tiers: [usize; 3],
    /// Whether results may enter the product headline. False here.
    pub headline_eligible: bool,
    /// Diagnostic-only family.
    pub diagnostic_only: bool,
    /// Who calls this API in the product today. Declared honestly.
    pub cli_caller: &'static str,
    /// Declared work model (pseudocode units, not CPU cycles).
    pub work_model: &'static str,
}

/// The registry entry function for agi-fullwork-v1.
pub fn registry_entry() -> RegistryEntry {
    RegistryEntry {
        id: "agi-fullwork-v1",
        version: 1,
        stage_count: 7,
        size_tiers: [0, 1, 2],
        headline_eligible: false,
        diagnostic_only: true,
        cli_caller: "none-yet-cli-reserved-elsewhere",
        work_model:
            "full-7-stage-pseudocode-units-scan-init-decode-arith-edge-merge-memo-selection-output",
    }
}

/// One issued full-work task: the certified composite task plus
/// its registry identity. Seed/id stay engine-private in `task`.
#[derive(Clone, Debug)]
pub struct FullworkTask {
    /// Registry family id (`agi-fullwork-v1`).
    pub registry_id: &'static str,
    /// Certified composite task (prompt, ideal, certificate).
    pub task: CompositeTask,
}

/// Public issuance API: issue one full-work task. `None` for an
/// invalid size tier.
pub fn issue_fullwork_task(key: u128, size: usize, seed: usize) -> Option<FullworkTask> {
    issue_task(key, size, seed).map(|task| FullworkTask {
        registry_id: registry_entry().id,
        task,
    })
}

/// Public issuance API: issue `count` tasks of one size tier from
/// consecutive seeds starting at `seed_start`.
pub fn issue_fullwork_batch(
    key: u128,
    size: usize,
    seed_start: usize,
    count: usize,
) -> Vec<FullworkTask> {
    (0..count)
        .filter_map(|i| issue_fullwork_task(key, size, seed_start + i))
        .collect()
}

/// Public scoring API: exact batch scoring (certificate verified,
/// duplicate ids rejected, byte-exact answers), delegated to the
/// composite scorer. Scorer work is the scorer's, not the
/// solver's, and is never mixed into solver work accounts.
pub fn score_fullwork_batch(key: u128, tasks: &[FullworkTask], answers: &[String]) -> ScoreReport {
    let inner: Vec<CompositeTask> = tasks.iter().map(|t| t.task.clone()).collect();
    score_batch(key, &inner, answers)
}

/// A declared full-task solver. Portfolio solvers define the
/// curve; attack solvers are evaluated separately, NOT absorbed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FullSolver {
    /// Guess FINAL=0 without reading the prompt (scan = 0).
    ConstantFinal,
    /// Read and decode everything, guess every stage value 0.
    CheapAll,
    /// Exact on all seven stages (dense branch DP, greedy DP).
    ExactFull,
    /// Exact except the named technique's stage, guessed 0 with
    /// its decode skipped (declared).
    Ablate(Technique),
    /// Exact except greedy: schema path (lexicographic / min /
    /// max immediate reward / seeded random), checksum of path.
    GreedySchema(SchemaKind),
    /// Exact except greedy: beam search, memoised lookahead.
    GreedyBeam {
        /// Beam width.
        width: usize,
        /// Lookahead depth (memoised, charged).
        h: usize,
        /// Deduplicate candidates by node (state merging).
        merge: bool,
    },
    /// Exact except branch: distribution DP capped at `keep`
    /// (node, sum) states per step, top counts retained.
    BranchBeam {
        /// Maximum retained states per step.
        keep: usize,
    },
    /// Attack: exact except branch uses sparse distribution DP.
    BranchSparse,
    /// Attack: exact except branch uses backward DP table.
    BranchBackward,
    /// Attack: exact except branch uses touched-list sparse-dense
    /// DP (direct-addressed table, only active sums iterated,
    /// touched cells reset and charged).
    BranchTouched,
    /// Attack: exact except greedy uses backward DP.
    GreedyDpBackward,
    /// Attack: exact except greedy uses best-first search.
    GreedyBestFirst {
        /// Heuristic lookahead depth.
        h: usize,
        /// Total-work cap at which expansion stops.
        work_cap: u64,
        /// Exact remaining-value bound (first complete = optimal).
        exact_bound: bool,
    },
    /// Attack: exact except greedy uses backward beam.
    GreedyBackwardBeam {
        /// Beam width.
        width: usize,
    },
    /// Attack: exact except greedy beam with UNMEMOISED tree
    /// lookahead, charged its full tree, aborting at the cap.
    GreedyTreeBeam {
        /// Beam width.
        width: usize,
        /// Tree lookahead depth.
        h: usize,
        /// Total-work cap at which the solver aborts (stage = 0).
        work_cap: u64,
    },
    /// Attack: exact except coupling by forward elimination +
    /// back substitution (cheaper exact algorithm).
    CouplingForward,
    /// Attack: exact except compress by Newton divided
    /// differences (cheaper exact algorithm).
    CompressNewton,
    /// Attack: exact except transfer by map squaring.
    TransferSquaring,
}

/// Schema path rule for the greedy stage.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SchemaKind {
    /// Smallest destination node.
    Lexicographic,
    /// Smallest immediate reward.
    MinImmediate,
    /// Largest immediate reward (plain greedy).
    MaxImmediate,
    /// Seeded pseudo-random choice.
    RandomPath(u64),
}

impl FullSolver {
    /// Human-readable solver name for reports.
    pub fn name(&self) -> String {
        match self {
            FullSolver::ConstantFinal => "constant-final".into(),
            FullSolver::CheapAll => "cheap-all".into(),
            FullSolver::ExactFull => "exact-full".into(),
            FullSolver::Ablate(t) => format!(
                "ablate-{}",
                match t {
                    Technique::Secret => "shares",
                    Technique::Twin => "twin",
                    Technique::Coupling => "coupling",
                    Technique::Branch => "branch",
                    Technique::Greedy => "greedy",
                    Technique::Compress => "compress",
                    Technique::Transfer => "transfer",
                }
            ),
            FullSolver::GreedySchema(k) => match k {
                SchemaKind::Lexicographic => "greedy-lexicographic".into(),
                SchemaKind::MinImmediate => "greedy-min-immediate".into(),
                SchemaKind::MaxImmediate => "greedy-max-immediate".into(),
                SchemaKind::RandomPath(s) => format!("greedy-random-{s}"),
            },
            FullSolver::GreedyBeam { width, h, merge } => {
                format!(
                    "greedy-beam-w{width}-h{h}{}",
                    if *merge { "-merge" } else { "" }
                )
            }
            FullSolver::BranchBeam { keep } => format!("branch-beam-keep{keep}"),
            FullSolver::BranchSparse => "branch-sparse".into(),
            FullSolver::BranchBackward => "branch-backward".into(),
            FullSolver::BranchTouched => "branch-touched".into(),
            FullSolver::GreedyDpBackward => "greedy-dp-backward".into(),
            FullSolver::GreedyBestFirst {
                h,
                work_cap,
                exact_bound,
            } => {
                if *exact_bound {
                    "greedy-bestfirst-exact".into()
                } else {
                    format!("greedy-bestfirst-h{h}-cap{work_cap}")
                }
            }
            FullSolver::GreedyBackwardBeam { width } => format!("greedy-backward-beam-w{width}"),
            FullSolver::GreedyTreeBeam { width, h, work_cap } => {
                format!("greedy-tree-beam-w{width}-h{h}-cap{work_cap}")
            }
            FullSolver::CouplingForward => "coupling-forward".into(),
            FullSolver::CompressNewton => "compress-newton".into(),
            FullSolver::TransferSquaring => "transfer-squaring".into(),
        }
    }
}

/// Declared portfolio defining the cumulative curve. Frozen in
/// the yellow lock; attacks below are deliberately excluded.
pub fn portfolio() -> Vec<FullSolver> {
    let mut out = vec![
        FullSolver::ConstantFinal,
        FullSolver::CheapAll,
        FullSolver::GreedySchema(SchemaKind::Lexicographic),
        FullSolver::GreedySchema(SchemaKind::MaxImmediate),
    ];
    for t in Technique::ALL {
        out.push(FullSolver::Ablate(t));
    }
    for width in [1usize, 2, 4, 8, 16, 32] {
        for h in [0usize, 2] {
            out.push(FullSolver::GreedyBeam {
                width,
                h,
                merge: false,
            });
        }
    }
    for (width, h) in [
        (1usize, 1usize),
        (1, 3),
        (1, 5),
        (1, 20),
        (4, 1),
        (8, 1),
        (8, 3),
    ] {
        out.push(FullSolver::GreedyBeam {
            width,
            h,
            merge: false,
        });
    }
    for (width, h) in [(4usize, 0usize), (8, 0), (4, 1)] {
        out.push(FullSolver::GreedyBeam {
            width,
            h,
            merge: true,
        });
    }
    for keep in [256usize, 1024] {
        out.push(FullSolver::BranchBeam { keep });
    }
    out.push(FullSolver::ExactFull);
    out
}

/// Held-out attack solvers, charged by the same counters, NOT in
/// the portfolio. Success at low total work here is a hole.
pub fn attack_solvers() -> Vec<FullSolver> {
    vec![
        FullSolver::BranchSparse,
        FullSolver::BranchBackward,
        FullSolver::BranchTouched,
        FullSolver::GreedyDpBackward,
        FullSolver::GreedyBestFirst {
            h: 0,
            work_cap: u64::MAX,
            exact_bound: true,
        },
        FullSolver::GreedyBestFirst {
            h: 1,
            work_cap: 400_000,
            exact_bound: false,
        },
        FullSolver::GreedyBestFirst {
            h: 3,
            work_cap: 400_000,
            exact_bound: false,
        },
        FullSolver::GreedyBackwardBeam { width: 4 },
        FullSolver::GreedyBackwardBeam { width: 16 },
        FullSolver::GreedyTreeBeam {
            width: 1,
            h: 5,
            work_cap: 600_000,
        },
        FullSolver::GreedyTreeBeam {
            width: 1,
            h: 10,
            work_cap: 600_000,
        },
        FullSolver::GreedyBeam {
            width: 3,
            h: 2,
            merge: false,
        },
        FullSolver::GreedyBeam {
            width: 6,
            h: 2,
            merge: false,
        },
        FullSolver::GreedyBeam {
            width: 12,
            h: 2,
            merge: false,
        },
        FullSolver::GreedyBeam {
            width: 24,
            h: 2,
            merge: false,
        },
        FullSolver::GreedyBeam {
            width: 48,
            h: 2,
            merge: false,
        },
        FullSolver::GreedyBeam {
            width: 16,
            h: 1,
            merge: true,
        },
        FullSolver::GreedySchema(SchemaKind::MinImmediate),
        FullSolver::GreedySchema(SchemaKind::RandomPath(7)),
        FullSolver::CouplingForward,
        FullSolver::CompressNewton,
        FullSolver::TransferSquaring,
        FullSolver::BranchBeam { keep: 64 },
        FullSolver::BranchBeam { keep: 4096 },
    ]
}

/// Outcome of one full-task solver run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FullOutcome {
    /// Solver that ran.
    pub solver: FullSolver,
    /// Answer line produced, `FINAL=<v>`.
    pub answer: String,
    /// Stage values produced, in chain order (empty for constant).
    pub stage_values: Vec<i64>,
    /// Full charged work account (no exclusions).
    pub account: FullAccount,
}

impl FullOutcome {
    /// Total charged work units.
    pub fn work(&self) -> u64 {
        self.account.total()
    }
}

fn modu(x: i64, p: i64) -> i64 {
    x.rem_euclid(p)
}

/// Counted modular inverse by Fermat exponentiation (p prime).
/// Each multiplication is charged as one arith unit.
fn mod_inv_counted(a: i64, p: i64, acc: &mut FullAccount) -> Option<i64> {
    let a = modu(a, p);
    acc.arith += 1;
    if a == 0 {
        return None;
    }
    let mut r = 1i64;
    let mut base = a;
    let mut e = p - 2;
    while e > 0 {
        if e & 1 == 1 {
            r = r * base % p;
            acc.arith += 1;
        }
        base = base * base % p;
        acc.arith += 1;
        e >>= 1;
    }
    Some(r)
}

/// Number of data numbers + symbol tokens a decode transforms.
fn decode_count(data: &StageData) -> u64 {
    match data {
        StageData::Secret { shares } => shares.len() as u64,
        StageData::Twin { pairs, .. } => (pairs.len() * 3) as u64,
        StageData::Coupling { rows, weights } => {
            (rows.iter().map(|r| r.len()).sum::<usize>() + weights.len()) as u64
        }
        StageData::Branch { edges, .. } => (edges.len() + 1) as u64,
        StageData::Greedy { edges, weights, .. } => {
            (edges.len() + weights.iter().map(|r| r.len()).sum::<usize>()) as u64
        }
        StageData::Compress { points, .. } => (points.len() * 2 + 1) as u64,
        StageData::Transfer {
            codebook,
            word,
            values,
            ..
        } => (codebook.len() * 2 + word.len() + values.len()) as u64,
    }
}

/// Exact secret stage, counted: one add per share.
fn solve_secret(shares: &[i64], p: i64, acc: &mut FullAccount) -> i64 {
    acc.init += 1;
    let mut sum = 0i64;
    for &s in shares {
        sum += s;
        acc.arith += 1;
    }
    acc.arith += 1;
    modu(sum, p)
}

/// Exact twin stage, counted: cue compare + add per pair.
fn solve_twin(pick: char, pairs: &[(i64, i64, char)], p: i64, acc: &mut FullAccount) -> i64 {
    acc.init += 1;
    let mut sum = 0i64;
    for &(a, b, cue) in pairs {
        acc.arith += 2;
        sum += if cue == pick { a } else { b };
    }
    acc.arith += 1;
    modu(sum, p)
}

/// Exact coupling by Gauss-Jordan, counted cell by cell
/// (pivot scans included). Falls back to 0 if singular (only
/// possible under a wrong chain key; declared).
fn solve_coupling_jordan(rows: &[Vec<i64>], weights: &[i64], p: i64, acc: &mut FullAccount) -> i64 {
    let n = weights.len();
    if rows.len() != n || rows.iter().any(|r| r.len() != n + 1) {
        return 0;
    }
    acc.init += (n * (n + 1)) as u64;
    let mut a: Vec<Vec<i64>> = rows
        .iter()
        .map(|r| r.iter().map(|&x| modu(x, p)).collect())
        .collect();
    for col in 0..n {
        let mut pivot = None;
        for r in col..n {
            acc.arith += 1;
            if a[r][col] != 0 {
                pivot = Some(r);
                break;
            }
        }
        let Some(pivot) = pivot else { return 0 };
        if pivot != col {
            a.swap(col, pivot);
            acc.arith += (n + 1) as u64;
        }
        let Some(inv) = mod_inv_counted(a[col][col], p, acc) else {
            return 0;
        };
        for j in col..=n {
            a[col][j] = a[col][j] * inv % p;
            acc.arith += 1;
        }
        for r in 0..n {
            if r != col {
                acc.arith += 1;
                if a[r][col] != 0 {
                    let f = a[r][col];
                    for j in col..=n {
                        a[r][j] = modu(a[r][j] - f * a[col][j], p);
                        acc.arith += 2;
                    }
                }
            }
        }
    }
    let mut sum = 0i64;
    for i in 0..n {
        sum += weights[i] * a[i][n];
        acc.arith += 2;
    }
    acc.arith += 1;
    modu(sum, p)
}

/// Attack: coupling by forward elimination + back substitution,
/// counted. Cheaper exact algorithm than Gauss-Jordan.
fn solve_coupling_forward(
    rows: &[Vec<i64>],
    weights: &[i64],
    p: i64,
    acc: &mut FullAccount,
) -> i64 {
    let n = weights.len();
    if rows.len() != n || rows.iter().any(|r| r.len() != n + 1) {
        return 0;
    }
    acc.init += (n * (n + 1)) as u64;
    let mut a: Vec<Vec<i64>> = rows
        .iter()
        .map(|r| r.iter().map(|&x| modu(x, p)).collect())
        .collect();
    for col in 0..n {
        let mut pivot = None;
        for r in col..n {
            acc.arith += 1;
            if a[r][col] != 0 {
                pivot = Some(r);
                break;
            }
        }
        let Some(pivot) = pivot else { return 0 };
        if pivot != col {
            a.swap(col, pivot);
            acc.arith += (n + 1) as u64;
        }
        let Some(inv) = mod_inv_counted(a[col][col], p, acc) else {
            return 0;
        };
        for r in (col + 1)..n {
            acc.arith += 1;
            if a[r][col] != 0 {
                let f = a[r][col] * inv % p;
                acc.arith += 1;
                for j in col..=n {
                    a[r][j] = modu(a[r][j] - f * a[col][j], p);
                    acc.arith += 2;
                }
            }
        }
    }
    acc.init += n as u64;
    let mut x = vec![0i64; n];
    for i in (0..n).rev() {
        let mut s = a[i][n];
        for j in (i + 1)..n {
            s = modu(s - a[i][j] * x[j], p);
            acc.arith += 2;
        }
        let Some(inv) = mod_inv_counted(a[i][i], p, acc) else {
            return 0;
        };
        x[i] = s * inv % p;
        acc.arith += 1;
    }
    let mut sum = 0i64;
    for i in 0..n {
        sum += weights[i] * x[i];
        acc.arith += 2;
    }
    acc.arith += 1;
    modu(sum, p)
}

/// Branch adjacency [step][src] -> [(dst, label)], build counted:
/// list init + one edge inspection + one write per edge.
fn branch_adjacency(
    w: usize,
    d: usize,
    edges: &[(usize, usize, usize, i64)],
    acc: &mut FullAccount,
) -> Option<Vec<Vec<Vec<(usize, i64)>>>> {
    acc.init += (d * w) as u64;
    let mut adj: Vec<Vec<Vec<(usize, i64)>>> = vec![vec![Vec::new(); w]; d];
    for &(step, u, v, label) in edges {
        acc.edge += 1;
        acc.arith += 1;
        if step >= d || u >= w || v >= w {
            return None;
        }
        adj[step][u].push((v, label));
    }
    Some(adj)
}

/// Exact branch stage: dense distribution DP. Table init
/// (`w * P` per step), every distribution cell examined per edge
/// (zero cells included), and the per-step mod scan are all
/// charged -- the root-4 excluded scan/init are inside here.
fn solve_branch_dense(
    w: usize,
    d: usize,
    start: usize,
    edges: &[(usize, usize, usize, i64)],
    target: i64,
    p: i64,
    acc: &mut FullAccount,
) -> i64 {
    let Some(adj) = branch_adjacency(w, d, edges, acc) else {
        return 0;
    };
    let pu = p as usize;
    acc.init += (w * pu) as u64;
    let mut dp = vec![0i64; w * pu];
    if start >= w {
        return 0;
    }
    dp[start * pu] = 1;
    acc.arith += 1;
    for step in 0..d {
        acc.init += (w * pu) as u64;
        let mut ndp = vec![0i64; w * pu];
        for u in 0..w {
            for &(v, label) in &adj[step][u] {
                acc.edge += 1;
                let shift = modu(label, p) as usize;
                // Rotated distribution add: every sum cell examined.
                acc.arith += pu as u64;
                let src = &dp[u * pu..(u + 1) * pu];
                let dst = &mut ndp[v * pu..(v + 1) * pu];
                for s in 0..pu {
                    let ns = if s + shift >= pu {
                        s + shift - pu
                    } else {
                        s + shift
                    };
                    dst[ns] += src[s];
                }
            }
        }
        // Mod scan of every cell, charged.
        acc.arith += (w * pu) as u64;
        for cell in ndp.iter_mut() {
            *cell %= p;
        }
        dp = ndp;
    }
    let t = modu(target, p) as usize;
    let mut count = 0i64;
    for u in 0..w {
        count += dp[u * pu + t];
        acc.arith += 1;
    }
    acc.arith += 2;
    modu(count + target, p)
}

/// Attack: sparse branch DP. Only nonzero (sum, count) entries
/// are stored; every merge search comparison is charged.
fn solve_branch_sparse(
    w: usize,
    d: usize,
    start: usize,
    edges: &[(usize, usize, usize, i64)],
    target: i64,
    p: i64,
    acc: &mut FullAccount,
) -> i64 {
    let Some(adj) = branch_adjacency(w, d, edges, acc) else {
        return 0;
    };
    if start >= w {
        return 0;
    }
    acc.init += w as u64;
    let mut dp: Vec<Vec<(i64, i64)>> = vec![Vec::new(); w];
    dp[start].push((0, 1));
    acc.arith += 1;
    for step in 0..d {
        acc.init += w as u64;
        let mut ndp: Vec<Vec<(i64, i64)>> = vec![Vec::new(); w];
        for u in 0..w {
            for &(v, label) in &adj[step][u] {
                acc.edge += 1;
                for &(sum, count) in &dp[u] {
                    acc.arith += 1;
                    let ns = modu(sum + label, p);
                    let mut found = false;
                    for entry in ndp[v].iter_mut() {
                        acc.merge_compare += 1;
                        if entry.0 == ns {
                            entry.1 = (entry.1 + count) % p;
                            acc.arith += 1;
                            found = true;
                            break;
                        }
                    }
                    if !found {
                        ndp[v].push((ns, count));
                        acc.arith += 1;
                    }
                }
            }
        }
        dp = ndp;
    }
    let t = modu(target, p);
    let mut count = 0i64;
    for u in 0..w {
        for &(sum, c) in &dp[u] {
            acc.arith += 1;
            if sum == t {
                count += c;
            }
        }
    }
    acc.arith += 2;
    modu(count + target, p)
}

/// Attack: backward branch DP with a full (d+1) x w x P table;
/// table init and every cell operation charged.
fn solve_branch_backward(
    w: usize,
    d: usize,
    start: usize,
    edges: &[(usize, usize, usize, i64)],
    target: i64,
    p: i64,
    acc: &mut FullAccount,
) -> i64 {
    let Some(adj) = branch_adjacency(w, d, edges, acc) else {
        return 0;
    };
    if start >= w {
        return 0;
    }
    let pu = p as usize;
    // g[step][node][s] = paths from node at step with label sum s.
    acc.init += ((d + 1) * w * pu) as u64;
    let mut g = vec![0i64; (d + 1) * w * pu];
    for u in 0..w {
        g[(d * w + u) * pu] = 1;
        acc.arith += 1;
    }
    for step in (0..d).rev() {
        for u in 0..w {
            for &(v, label) in &adj[step][u] {
                acc.edge += 1;
                acc.arith += pu as u64;
                let shift = modu(label, p) as usize;
                let src_base = ((step + 1) * w + v) * pu;
                let dst_base = (step * w + u) * pu;
                for s in 0..pu {
                    let ns = if s + shift >= pu {
                        s + shift - pu
                    } else {
                        s + shift
                    };
                    g[dst_base + ns] += g[src_base + s];
                }
            }
        }
        acc.arith += (w * pu) as u64;
        let base = step * w * pu;
        for cell in &mut g[base..base + w * pu] {
            *cell %= p;
        }
    }
    let t = modu(target, p) as usize;
    acc.arith += 3;
    modu(g[start * pu + t] + target, p)
}

/// Attack: touched-list sparse-dense branch DP. Direct-addressed
/// value tables allocated once (init charged), only active sums
/// iterated per edge, first-touch checks charged as merge
/// compares, touched-cell resets charged as arith. Exact.
fn solve_branch_touched(
    w: usize,
    d: usize,
    start: usize,
    edges: &[(usize, usize, usize, i64)],
    target: i64,
    p: i64,
    acc: &mut FullAccount,
) -> i64 {
    let Some(adj) = branch_adjacency(w, d, edges, acc) else {
        return 0;
    };
    if start >= w {
        return 0;
    }
    let pu = p as usize;
    // Two value tables + one seen-stamp table, init charged once.
    acc.init += (3 * w * pu) as u64;
    acc.init += (2 * w) as u64;
    let mut dp = vec![0i64; w * pu];
    let mut ndp = vec![0i64; w * pu];
    let mut seen = vec![0u32; w * pu];
    let mut active: Vec<Vec<usize>> = vec![Vec::new(); w];
    let mut nactive: Vec<Vec<usize>> = vec![Vec::new(); w];
    dp[start * pu] = 1;
    acc.arith += 1;
    active[start].push(0);
    acc.arith += 1;
    for step in 0..d {
        let stamp = (step + 1) as u32;
        for u in 0..w {
            for &(v, label) in &adj[step][u] {
                acc.edge += 1;
                let shift = modu(label, p) as usize;
                for &sum in &active[u] {
                    acc.arith += 2;
                    let ns = if sum + shift >= pu {
                        sum + shift - pu
                    } else {
                        sum + shift
                    };
                    let idx = v * pu + ns;
                    acc.merge_compare += 1;
                    if seen[idx] != stamp {
                        seen[idx] = stamp;
                        nactive[v].push(ns);
                        acc.arith += 2;
                    }
                    ndp[idx] += dp[u * pu + sum];
                }
            }
        }
        // Reset dp touched cells and mod ndp active cells, charged.
        for u in 0..w {
            for &sum in &active[u] {
                dp[u * pu + sum] = 0;
                acc.arith += 1;
            }
            active[u].clear();
            for &sum in &nactive[u] {
                ndp[u * pu + sum] %= p;
                acc.arith += 1;
            }
        }
        std::mem::swap(&mut dp, &mut ndp);
        std::mem::swap(&mut active, &mut nactive);
    }
    let t = modu(target, p) as usize;
    let mut count = 0i64;
    for u in 0..w {
        count += dp[u * pu + t];
        acc.arith += 1;
    }
    acc.arith += 2;
    modu(count + target, p)
}

/// Branch DP capped at `keep` (node, sum) states per step:
/// expansion, dedup sort and top-keep selection all charged.
fn solve_branch_beam(
    w: usize,
    d: usize,
    start: usize,
    edges: &[(usize, usize, usize, i64)],
    target: i64,
    p: i64,
    keep: usize,
    acc: &mut FullAccount,
) -> i64 {
    let Some(adj) = branch_adjacency(w, d, edges, acc) else {
        return 0;
    };
    if start >= w || keep == 0 {
        return 0;
    }
    acc.init += 1;
    let mut states: Vec<(usize, i64, i64)> = vec![(start, 0, 1)];
    for step in 0..d {
        let mut cand: Vec<(usize, i64, i64)> = Vec::new();
        for &(u, sum, count) in &states {
            for &(v, label) in &adj[step][u] {
                acc.edge += 1;
                acc.arith += 2;
                cand.push((v, modu(sum + label, p), count));
            }
        }
        if cand.is_empty() {
            return 0;
        }
        // Dedup by (node, sum): full sort charged, scan charged.
        acc.charge_sort(cand.len());
        cand.sort_by_key(|&(v, s, _)| (v, s));
        let mut dedup: Vec<(usize, i64, i64)> = Vec::new();
        for c in cand {
            acc.merge_compare += 1;
            match dedup.last_mut() {
                Some(last) if last.0 == c.0 && last.1 == c.1 => {
                    last.2 = (last.2 + c.2) % p;
                    acc.arith += 1;
                }
                _ => {
                    dedup.push(c);
                    acc.arith += 1;
                }
            }
        }
        if dedup.len() > keep {
            acc.charge_selection(dedup.len(), keep);
            dedup.sort_by_key(|c| std::cmp::Reverse(c.2));
            dedup.truncate(keep);
        }
        states = dedup;
    }
    let t = modu(target, p);
    let mut count = 0i64;
    for &(_, sum, c) in &states {
        acc.arith += 1;
        if sum == t {
            count += c;
        }
    }
    acc.arith += 2;
    modu(count + target, p)
}

/// Greedy adjacency per board [step][src] -> [(dst, reward)],
/// build + per-list sort counted.
type BoardMap = Vec<Vec<Vec<(usize, i64)>>>;

fn greedy_maps(
    w: usize,
    d: usize,
    starts: &[usize],
    edges: &[(usize, usize, usize, usize, i64)],
    acc: &mut FullAccount,
) -> Option<Vec<BoardMap>> {
    let m = starts.len();
    acc.init += (m * d * w) as u64;
    let mut maps: Vec<BoardMap> = (0..m).map(|_| vec![vec![Vec::new(); w]; d]).collect();
    for &(b, step, u, v, reward) in edges {
        acc.edge += 1;
        acc.arith += 1;
        if b >= m || step >= d || u >= w || v >= w {
            return None;
        }
        maps[b][step][u].push((v, reward));
    }
    for map in maps.iter_mut() {
        for layer in map.iter_mut() {
            for outs in layer.iter_mut() {
                acc.charge_sort(outs.len());
                outs.sort();
            }
        }
    }
    Some(maps)
}

/// Checksum of a packed path (4 bits/node, depth <= 15).
fn path_checksum(packed: u64, d: usize, weights: &[i64], p: i64, acc: &mut FullAccount) -> i64 {
    let mut sum = 0i64;
    for step in 0..d {
        let node = ((packed >> (4 * (14 - step))) & 0xf) as i64;
        sum += weights[step] * (node + 1);
        acc.arith += 2;
    }
    acc.arith += 1;
    modu(sum, p)
}

/// Exact greedy DP per board with checksum, counted: state-table
/// init per step, edge + arith + merge per relaxation, final scan.
fn greedy_dp_board(
    map: &BoardMap,
    start: usize,
    d: usize,
    w: usize,
    weights: &[i64],
    p: i64,
    acc: &mut FullAccount,
) -> i64 {
    acc.init += w as u64;
    // state: Option<(best, packed path)>
    let mut state: Vec<Option<(i64, u64)>> = vec![None; w];
    if start < w {
        state[start] = Some((0, 0));
        acc.arith += 1;
    }
    for step in 0..d {
        acc.init += w as u64;
        let mut next: Vec<Option<(i64, u64)>> = vec![None; w];
        let shift = 4 * (14 - step);
        for (node, cur) in state.iter().enumerate() {
            acc.arith += 1;
            if let Some((cum, packed)) = cur {
                for &(dst, reward) in &map[step][node] {
                    acc.edge += 1;
                    acc.arith += 1;
                    acc.merge_compare += 1;
                    let cand = (cum + reward, packed | ((dst as u64) << shift));
                    match &mut next[dst] {
                        None => next[dst] = Some(cand),
                        Some(existing) => {
                            if cand.0 > existing.0 {
                                *existing = cand;
                            }
                        }
                    }
                }
            }
        }
        state = next;
    }
    let mut best: Option<(i64, u64)> = None;
    for st in state.into_iter() {
        acc.arith += 1;
        if let Some(cand) = st {
            acc.merge_compare += 1;
            if best.is_none_or(|b| cand.0 > b.0) {
                best = Some(cand);
            }
        }
    }
    match best {
        Some((_, packed)) => path_checksum(packed, d, weights, p, acc),
        None => 0,
    }
}

/// Memoised lookahead, charged: table init is charged by the
/// caller, 1 per lookup, edge + arith per expansion on a miss.
fn lookahead(
    map: &BoardMap,
    step: usize,
    node: usize,
    len: usize,
    memo: &mut [i64],
    acc: &mut FullAccount,
) -> i64 {
    if len == 0 || step >= map.len() || node >= 16 {
        return 0;
    }
    acc.memo_lookup += 1;
    let idx = ((step * 16) + node) * 21 + len.min(20);
    if memo[idx] != i64::MIN {
        return memo[idx];
    }
    let mut best = 0i64;
    for &(dst, r) in &map[step][node] {
        acc.edge += 1;
        acc.arith += 2;
        let cand = r + lookahead(map, step + 1, dst, len - 1, memo, acc);
        if cand > best {
            best = cand;
        }
    }
    memo[idx] = best;
    acc.arith += 1;
    best
}

/// Allocate a lookahead memo table, init charged in full
/// (the root-4 excluded 32256-cell init is inside here).
fn new_memo(d: usize, acc: &mut FullAccount) -> Vec<i64> {
    let cells = (d + 1) * 16 * 21;
    acc.init += cells as u64;
    vec![i64::MIN; cells]
}

/// Greedy beam search on one board, counted; returns the
/// checksum of the retained best path.
fn greedy_beam_board(
    map: &BoardMap,
    start: usize,
    d: usize,
    width: usize,
    h: usize,
    merge: bool,
    weights: &[i64],
    p: i64,
    acc: &mut FullAccount,
) -> i64 {
    if width == 0 || d > 15 || start >= 16 {
        return 0;
    }
    let mut memo = new_memo(d, acc);
    acc.init += 1;
    let mut beam: Vec<(i64, usize, u64)> = vec![(0, start, 0)];
    for step in 0..d {
        let shift = 4 * (14 - step);
        let mut cand: Vec<(i64, i64, usize, u64)> = Vec::new();
        for &(cum, node, packed) in &beam {
            for &(dst, reward) in &map[step][node] {
                if dst >= 16 {
                    return 0;
                }
                acc.edge += 1;
                acc.arith += 2;
                let ncum = cum + reward;
                let score =
                    ncum + lookahead(map, step + 1, dst, h.min(d - step - 1), &mut memo, acc);
                cand.push((score, ncum, dst, packed | ((dst as u64) << shift)));
                acc.arith += 1;
            }
        }
        if cand.is_empty() {
            return 0;
        }
        acc.charge_selection(cand.len(), width);
        cand.sort_by(|a, b| b.0.cmp(&a.0).then(b.1.cmp(&a.1)).then(a.3.cmp(&b.3)));
        if merge {
            acc.merge_compare += cand.len() as u64;
            let mut seen = [false; 16];
            cand.retain(|c| {
                if seen[c.2] {
                    false
                } else {
                    seen[c.2] = true;
                    true
                }
            });
        }
        cand.truncate(width);
        beam = cand
            .into_iter()
            .map(|(_, cum, node, packed)| (cum, node, packed))
            .collect();
        acc.arith += beam.len() as u64;
    }
    let mut best: Option<(i64, u64)> = None;
    for (cum, _, packed) in beam {
        acc.arith += 1;
        acc.merge_compare += 1;
        if best.is_none_or(|b| cum > b.0) {
            best = Some((cum, packed));
        }
    }
    match best {
        Some((_, packed)) => path_checksum(packed, d, weights, p, acc),
        None => 0,
    }
}

/// Schema path on one board, counted; checksum of chosen path.
fn greedy_schema_board(
    map: &BoardMap,
    start: usize,
    d: usize,
    kind: SchemaKind,
    board: usize,
    weights: &[i64],
    p: i64,
    acc: &mut FullAccount,
) -> i64 {
    let mut node = start;
    let mut packed = 0u64;
    acc.init += 2;
    for step in 0..d {
        let outs = &map[step][node];
        if outs.is_empty() {
            return 0;
        }
        acc.edge += outs.len() as u64;
        acc.arith += outs.len() as u64;
        let pick = match kind {
            SchemaKind::Lexicographic => outs.iter().min_by_key(|&&(dst, _)| dst),
            SchemaKind::MinImmediate => outs.iter().min_by_key(|&&(_, r)| r),
            SchemaKind::MaxImmediate => outs.iter().max_by_key(|&&(_, r)| r),
            SchemaKind::RandomPath(seed) => {
                let idx = ((seed
                    .wrapping_mul(0x9e37_79b9_7f4a_7c15)
                    .wrapping_add((board as u64) << 32)
                    .wrapping_add(step as u64))
                    >> 33) as usize
                    % outs.len();
                outs.get(idx)
            }
        };
        let Some(&(dst, _)) = pick else { return 0 };
        packed |= (dst as u64) << (4 * (14 - step));
        node = dst;
        acc.arith += 1;
    }
    path_checksum(packed, d, weights, p, acc)
}

/// Attack: greedy backward DP, counted (value table init,
/// relaxations, reconstruction inspections).
fn greedy_dp_backward_board(
    map: &BoardMap,
    start: usize,
    d: usize,
    w: usize,
    weights: &[i64],
    p: i64,
    acc: &mut FullAccount,
) -> i64 {
    acc.init += ((d + 1) * w) as u64;
    let mut value: Vec<Vec<i64>> = vec![vec![0; w]; d + 1];
    for step in (0..d).rev() {
        for node in 0..w {
            let mut best: Option<i64> = None;
            for &(dst, reward) in &map[step][node] {
                acc.edge += 1;
                acc.arith += 1;
                acc.merge_compare += 1;
                let cand = reward + value[step + 1][dst];
                best = Some(best.map_or(cand, |b: i64| b.max(cand)));
            }
            value[step][node] = best.unwrap_or(i64::MIN / 2);
            acc.arith += 1;
        }
    }
    let mut node = start;
    let mut packed = 0u64;
    for step in 0..d {
        let outs = &map[step][node];
        if outs.is_empty() {
            return 0;
        }
        let mut best: Option<(i64, usize)> = None;
        for &(dst, reward) in outs {
            acc.edge += 1;
            acc.arith += 1;
            acc.merge_compare += 1;
            let cand = reward + value[step + 1][dst];
            if best.is_none_or(|(b, _)| cand > b) {
                best = Some((cand, dst));
            }
        }
        let Some((_, dst)) = best else { return 0 };
        packed |= (dst as u64) << (4 * (14 - step));
        node = dst;
        acc.arith += 1;
    }
    path_checksum(packed, d, weights, p, acc)
}

/// Attack: greedy best-first search, counted (memo init,
/// lookahead, heap ops). Returns checksum of best complete path.
fn greedy_bestfirst_board(
    map: &BoardMap,
    start: usize,
    d: usize,
    h: usize,
    work_cap: u64,
    exact_bound: bool,
    weights: &[i64],
    p: i64,
    acc: &mut FullAccount,
) -> i64 {
    let mut memo = new_memo(d, acc);
    // Heap entry: (score, cum, step, node, packed).
    let mut heap: BinaryHeap<(i64, i64, usize, usize, u64)> = BinaryHeap::new();
    let h0 = if exact_bound { d } else { h.min(d) };
    let s0 = lookahead(map, 0, start, h0, &mut memo, acc);
    acc.charge_heap_op(heap.len());
    heap.push((s0, 0, 0, start, 0));
    acc.arith += 1;
    let mut best_complete: Option<(i64, u64)> = None;
    while let Some((_, cum, step, node, packed)) = heap.pop() {
        acc.charge_heap_op(heap.len());
        acc.arith += 1;
        if step == d {
            if exact_bound {
                return path_checksum(packed, d, weights, p, acc);
            }
            acc.merge_compare += 1;
            if best_complete.is_none_or(|b| cum > b.0) {
                best_complete = Some((cum, packed));
            }
            continue;
        }
        if !exact_bound && acc.total() > work_cap {
            break;
        }
        let shift = 4 * (14 - step);
        for &(dst, reward) in &map[step][node] {
            acc.edge += 1;
            acc.arith += 2;
            let ncum = cum + reward;
            let len = if exact_bound {
                d - step - 1
            } else {
                h.min(d - step - 1)
            };
            let score = ncum + lookahead(map, step + 1, dst, len, &mut memo, acc);
            acc.charge_heap_op(heap.len());
            heap.push((score, ncum, step + 1, dst, packed | ((dst as u64) << shift)));
            acc.arith += 1;
        }
    }
    match best_complete {
        Some((_, packed)) => path_checksum(packed, d, weights, p, acc),
        None => 0,
    }
}

/// Attack: greedy backward beam, counted (reverse index build
/// charged per edge).
fn greedy_backward_beam_board(
    map: &BoardMap,
    start: usize,
    d: usize,
    w: usize,
    width: usize,
    weights: &[i64],
    p: i64,
    acc: &mut FullAccount,
) -> i64 {
    if width == 0 {
        return 0;
    }
    acc.init += (d * w) as u64;
    let mut rev: BoardMap = vec![vec![Vec::new(); w]; d];
    for (step, layer) in map.iter().enumerate() {
        for (src, outs) in layer.iter().enumerate() {
            for &(dst, reward) in outs {
                acc.edge += 1;
                acc.arith += 1;
                rev[step][dst].push((src, reward));
            }
        }
    }
    acc.init += w as u64;
    // Beam entries: (cum, node, packed suffix).
    let mut beam: Vec<(i64, usize, u64)> = (0..w).map(|node| (0, node, 0)).collect();
    for step in (0..d).rev() {
        let shift = 4 * (14 - step);
        let mut cand: Vec<(i64, usize, u64)> = Vec::new();
        for &(cum, node, packed) in &beam {
            for &(src, reward) in &rev[step][node] {
                acc.edge += 1;
                acc.arith += 2;
                cand.push((cum + reward, src, packed | ((node as u64) << shift)));
            }
        }
        if cand.is_empty() {
            return 0;
        }
        acc.charge_selection(cand.len(), width);
        cand.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
        cand.truncate(width);
        beam = cand;
        acc.arith += beam.len() as u64;
    }
    let mut best: Option<(i64, u64)> = None;
    for (cum, node, packed) in beam {
        acc.arith += 1;
        if node == start {
            acc.merge_compare += 1;
            if best.is_none_or(|b| cum > b.0) {
                best = Some((cum, packed));
            }
        }
    }
    match best {
        Some((_, packed)) => path_checksum(packed, d, weights, p, acc),
        None => 0,
    }
}

/// Unmemoised tree lookahead, charged per expansion; `Err(())`
/// once total charged work exceeds `cap` (declared abort).
fn lookahead_tree(
    map: &BoardMap,
    step: usize,
    node: usize,
    len: usize,
    cap: u64,
    acc: &mut FullAccount,
) -> Result<i64, ()> {
    if len == 0 {
        return Ok(0);
    }
    if acc.total() > cap {
        return Err(());
    }
    if step >= map.len() || node >= map[step].len() {
        return Ok(0);
    }
    let mut best = i64::MIN;
    for &(dst, r) in &map[step][node] {
        acc.edge += 1;
        acc.arith += 2;
        let cand = r + lookahead_tree(map, step + 1, dst, len - 1, cap, acc)?;
        if cand > best {
            best = cand;
        }
    }
    Ok(if best == i64::MIN { 0 } else { best })
}

/// Attack: greedy beam with unmemoised tree lookahead, counted;
/// abort at cap returns stage guess 0 (declared).
fn greedy_tree_beam_board(
    map: &BoardMap,
    start: usize,
    d: usize,
    width: usize,
    h: usize,
    cap: u64,
    weights: &[i64],
    p: i64,
    acc: &mut FullAccount,
) -> i64 {
    if width == 0 {
        return 0;
    }
    acc.init += 1;
    let mut beam: Vec<(i64, usize, u64)> = vec![(0, start, 0)];
    for step in 0..d {
        let shift = 4 * (14 - step);
        let mut cand: Vec<(i64, i64, usize, u64)> = Vec::new();
        for &(cum, node, packed) in &beam {
            for &(dst, reward) in &map[step][node] {
                acc.edge += 1;
                acc.arith += 2;
                let ncum = cum + reward;
                let Ok(la) = lookahead_tree(map, step + 1, dst, h.min(d - step - 1), cap, acc)
                else {
                    return 0;
                };
                cand.push((ncum + la, ncum, dst, packed | ((dst as u64) << shift)));
                acc.arith += 1;
            }
        }
        if cand.is_empty() {
            return 0;
        }
        acc.charge_selection(cand.len(), width);
        cand.sort_by(|a, b| b.0.cmp(&a.0).then(b.1.cmp(&a.1)).then(a.3.cmp(&b.3)));
        cand.truncate(width);
        beam = cand
            .into_iter()
            .map(|(_, cum, node, packed)| (cum, node, packed))
            .collect();
        acc.arith += beam.len() as u64;
    }
    let mut best: Option<(i64, u64)> = None;
    for (cum, _, packed) in beam {
        acc.arith += 1;
        acc.merge_compare += 1;
        if best.is_none_or(|b| cum > b.0) {
            best = Some((cum, packed));
        }
    }
    match best {
        Some((_, packed)) => path_checksum(packed, d, weights, p, acc),
        None => 0,
    }
}

/// Exact compress by Lagrange interpolation, counted.
fn solve_compress_lagrange(
    deg: usize,
    points: &[(i64, i64)],
    query: i64,
    p: i64,
    acc: &mut FullAccount,
) -> i64 {
    if points.len() != deg + 1 {
        return 0;
    }
    acc.init += 1;
    let q = modu(query, p);
    acc.arith += 1;
    let mut result = 0i64;
    for (i, &(xi, yi)) in points.iter().enumerate() {
        let xi = modu(xi, p);
        acc.arith += 2;
        if q == xi {
            return modu(yi, p);
        }
        let mut num = 1i64;
        let mut den = 1i64;
        for (j, &(xj, _)) in points.iter().enumerate() {
            if i != j {
                let xj = modu(xj, p);
                num = num * modu(q - xj, p) % p;
                den = den * modu(xi - xj, p) % p;
                acc.arith += 6;
            }
        }
        let Some(inv) = mod_inv_counted(den, p, acc) else {
            return 0;
        };
        result = modu(result + modu(yi, p) * num % p * inv, p);
        acc.arith += 4;
    }
    result
}

/// Attack: compress by Newton divided differences, counted.
fn solve_compress_newton(
    deg: usize,
    points: &[(i64, i64)],
    query: i64,
    p: i64,
    acc: &mut FullAccount,
) -> i64 {
    let n = points.len();
    if n != deg + 1 || n == 0 {
        return 0;
    }
    acc.init += (2 * n) as u64;
    let xs: Vec<i64> = points.iter().map(|&(x, _)| modu(x, p)).collect();
    let mut coef: Vec<i64> = points.iter().map(|&(_, y)| modu(y, p)).collect();
    acc.arith += (2 * n) as u64;
    for level in 1..n {
        for i in (level..n).rev() {
            let den = modu(xs[i] - xs[i - level], p);
            acc.arith += 1;
            let Some(inv) = mod_inv_counted(den, p, acc) else {
                return 0;
            };
            coef[i] = modu(coef[i] - coef[i - 1], p) * inv % p;
            acc.arith += 3;
        }
    }
    let q = modu(query, p);
    acc.arith += 1;
    let mut result = coef[n - 1];
    for i in (0..n - 1).rev() {
        result = modu(coef[i] + modu(q - xs[i], p) * result, p);
        acc.arith += 4;
    }
    result
}

/// Exact transfer, counted: codebook table init + inserts,
/// per-letter iterated lookup, value adds.
fn solve_transfer_exact(
    t: usize,
    codebook: &[(char, char)],
    word: &str,
    values: &[i64],
    p: i64,
    acc: &mut FullAccount,
) -> i64 {
    if codebook.len() != 26 || values.len() != 26 {
        return 0;
    }
    acc.init += 26;
    let mut map = [usize::MAX; 26];
    for &(from, to) in codebook {
        acc.arith += 1;
        if !from.is_ascii_lowercase() || !to.is_ascii_lowercase() {
            return 0;
        }
        map[(from as u8 - b'a') as usize] = (to as u8 - b'a') as usize;
    }
    acc.arith += 26;
    if map.contains(&usize::MAX) {
        return 0;
    }
    let mut sum = 0i64;
    for ch in word.chars() {
        if !ch.is_ascii_lowercase() {
            return 0;
        }
        let mut idx = (ch as u8 - b'a') as usize;
        for _ in 0..t {
            idx = map[idx];
            acc.arith += 1;
        }
        sum += values[idx];
        acc.arith += 1;
    }
    acc.arith += 1;
    modu(sum, p)
}

/// Attack: transfer by binary map squaring, counted.
fn solve_transfer_squaring(
    t: usize,
    codebook: &[(char, char)],
    word: &str,
    values: &[i64],
    p: i64,
    acc: &mut FullAccount,
) -> i64 {
    if codebook.len() != 26 || values.len() != 26 {
        return 0;
    }
    acc.init += 26;
    let mut base = [0usize; 26];
    let mut seen = [false; 26];
    for &(from, to) in codebook {
        acc.arith += 1;
        if !from.is_ascii_lowercase() || !to.is_ascii_lowercase() {
            return 0;
        }
        base[(from as u8 - b'a') as usize] = (to as u8 - b'a') as usize;
        seen[(from as u8 - b'a') as usize] = true;
    }
    acc.arith += 26;
    if seen.contains(&false) {
        return 0;
    }
    acc.init += 26;
    let mut result_map: [usize; 26] = std::array::from_fn(|i| i);
    let mut exp = t;
    while exp > 0 {
        if exp & 1 == 1 {
            acc.init += 26;
            let mut next = [0usize; 26];
            for i in 0..26 {
                next[i] = base[result_map[i]];
                acc.arith += 1;
            }
            result_map = next;
        }
        exp >>= 1;
        if exp > 0 {
            acc.init += 26;
            let mut next = [0usize; 26];
            for i in 0..26 {
                next[i] = base[base[i]];
                acc.arith += 1;
            }
            base = next;
        }
    }
    let mut sum = 0i64;
    for ch in word.chars() {
        if !ch.is_ascii_lowercase() {
            return 0;
        }
        sum += values[result_map[(ch as u8 - b'a') as usize]];
        acc.arith += 2;
    }
    acc.arith += 1;
    modu(sum, p)
}

/// Solve one decoded stage with the strategy `solver` declares
/// for that technique. Exact unless the solver varies this stage.
fn solve_stage_counted(
    solver: FullSolver,
    technique: Technique,
    data: &StageData,
    p: i64,
    acc: &mut FullAccount,
) -> i64 {
    match data {
        StageData::Secret { shares } => solve_secret(shares, p, acc),
        StageData::Twin { pick, pairs } => solve_twin(*pick, pairs, p, acc),
        StageData::Coupling { rows, weights } => {
            if solver == FullSolver::CouplingForward {
                solve_coupling_forward(rows, weights, p, acc)
            } else {
                solve_coupling_jordan(rows, weights, p, acc)
            }
        }
        StageData::Branch {
            w,
            d,
            start,
            edges,
            target,
            ..
        } => match solver {
            FullSolver::BranchSparse => solve_branch_sparse(*w, *d, *start, edges, *target, p, acc),
            FullSolver::BranchBackward => {
                solve_branch_backward(*w, *d, *start, edges, *target, p, acc)
            }
            FullSolver::BranchTouched => {
                solve_branch_touched(*w, *d, *start, edges, *target, p, acc)
            }
            FullSolver::BranchBeam { keep } => {
                solve_branch_beam(*w, *d, *start, edges, *target, p, keep, acc)
            }
            _ => solve_branch_dense(*w, *d, *start, edges, *target, p, acc),
        },
        StageData::Greedy {
            w,
            d,
            starts,
            edges,
            weights,
            ..
        } => {
            let Some(maps) = greedy_maps(*w, *d, starts, edges, acc) else {
                return 0;
            };
            let mut total = 0i64;
            for (board, map) in maps.iter().enumerate() {
                let v = match solver {
                    FullSolver::GreedySchema(kind) => greedy_schema_board(
                        map,
                        starts[board],
                        *d,
                        kind,
                        board,
                        &weights[board],
                        p,
                        acc,
                    ),
                    FullSolver::GreedyBeam { width, h, merge } => greedy_beam_board(
                        map,
                        starts[board],
                        *d,
                        width,
                        h,
                        merge,
                        &weights[board],
                        p,
                        acc,
                    ),
                    FullSolver::GreedyDpBackward => greedy_dp_backward_board(
                        map,
                        starts[board],
                        *d,
                        *w,
                        &weights[board],
                        p,
                        acc,
                    ),
                    FullSolver::GreedyBestFirst {
                        h,
                        work_cap,
                        exact_bound,
                    } => greedy_bestfirst_board(
                        map,
                        starts[board],
                        *d,
                        h,
                        work_cap,
                        exact_bound,
                        &weights[board],
                        p,
                        acc,
                    ),
                    FullSolver::GreedyBackwardBeam { width } => greedy_backward_beam_board(
                        map,
                        starts[board],
                        *d,
                        *w,
                        width,
                        &weights[board],
                        p,
                        acc,
                    ),
                    FullSolver::GreedyTreeBeam { width, h, work_cap } => greedy_tree_beam_board(
                        map,
                        starts[board],
                        *d,
                        width,
                        h,
                        work_cap,
                        &weights[board],
                        p,
                        acc,
                    ),
                    _ => greedy_dp_board(map, starts[board], *d, *w, &weights[board], p, acc),
                };
                total += v;
                acc.arith += 1;
            }
            let _ = technique;
            acc.arith += 1;
            modu(total, p)
        }
        StageData::Compress { deg, points, query } => {
            if solver == FullSolver::CompressNewton {
                solve_compress_newton(*deg, points, *query, p, acc)
            } else {
                solve_compress_lagrange(*deg, points, *query, p, acc)
            }
        }
        StageData::Transfer {
            t,
            codebook,
            word,
            values,
        } => {
            if solver == FullSolver::TransferSquaring {
                solve_transfer_squaring(*t, codebook, word, values, p, acc)
            } else {
                solve_transfer_exact(*t, codebook, word, values, p, acc)
            }
        }
    }
}

/// Run one declared solver on a whole prompt, all seven stages
/// chained, full work charged with no exclusions. `None` only
/// if the prompt does not parse.
pub fn run_full_solver(prompt: &str, solver: FullSolver) -> Option<FullOutcome> {
    let mut acc = FullAccount::default();
    if solver == FullSolver::ConstantFinal {
        let answer = "FINAL=0".to_string();
        acc.output += answer.len() as u64;
        acc.arith += 1;
        return Some(FullOutcome {
            solver,
            answer,
            stage_values: Vec::new(),
            account: acc,
        });
    }
    // Scan: bytes + tokens + lines; token/line table init.
    let tokens = prompt.split_whitespace().count();
    let lines = prompt.lines().count();
    acc.scan += (prompt.len() + tokens + lines) as u64;
    acc.init += (tokens + lines) as u64;
    let stages: Vec<ParsedStage> = parse_prompt(prompt)?;
    let mut vprev = 0i64;
    let mut stage_values = Vec::with_capacity(7);
    for st in &stages {
        // Chain key computation.
        acc.arith += 3;
        let k = modu(st.a * vprev + st.b, st.p);
        let v = match solver {
            FullSolver::CheapAll => {
                acc.decode += decode_count(&st.data);
                acc.arith += 1;
                0
            }
            FullSolver::Ablate(t) if t == st.technique => {
                // Declared: decode of the ablated stage is skipped.
                acc.arith += 1;
                0
            }
            _ => {
                acc.decode += decode_count(&st.data);
                let plain = decode_stage(&st.data, st.p, k);
                solve_stage_counted(solver, st.technique, &plain, st.p, &mut acc)
            }
        };
        stage_values.push(v);
        vprev = v;
    }
    let answer = format!("FINAL={vprev}");
    acc.output += answer.len() as u64;
    Some(FullOutcome {
        solver,
        answer,
        stage_values,
        account: acc,
    })
}

/// Per-task full-work evaluation over the declared portfolio.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TaskFullWork {
    /// Outcome of every portfolio solver, in portfolio order.
    pub outcomes: Vec<FullOutcome>,
    /// Minimum total charged work among succeeding solvers.
    /// `None` if no portfolio solver succeeds (declared).
    pub min_work_success: Option<u64>,
}

/// Evaluate one task over the whole portfolio. Success is the
/// FINAL answer equalling the certified ideal.
pub fn evaluate_fullwork_task(task: &CompositeTask) -> Option<TaskFullWork> {
    let outcomes: Vec<FullOutcome> = portfolio()
        .into_iter()
        .map(|s| run_full_solver(&task.prompt, s))
        .collect::<Option<Vec<_>>>()?;
    let min_work_success = outcomes
        .iter()
        .filter(|o| o.answer == task.ideal)
        .map(|o| o.work())
        .min();
    Some(TaskFullWork {
        outcomes,
        min_work_success,
    })
}

/// Evaluate attack solvers on one task (not in the portfolio).
pub fn evaluate_fullwork_attacks(task: &CompositeTask) -> Option<Vec<FullOutcome>> {
    attack_solvers()
        .into_iter()
        .map(|s| run_full_solver(&task.prompt, s))
        .collect()
}

/// Cumulative success-vs-total-work curve over issued tasks.
pub fn measure_fullwork_curve(tasks: &[FullworkTask], budgets: &[u64]) -> Vec<BudgetPoint> {
    let mins: Vec<Option<u64>> = tasks
        .iter()
        .map(|t| evaluate_fullwork_task(&t.task).and_then(|e| e.min_work_success))
        .collect();
    curve_from_min_works(&mins, budgets)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::agi_composite::{
        key_fingerprint, prompt_leaks, verify_certificate, verify_with_seed,
    };

    // Declared public fixture key (dev only, proves nothing secret).
    const FIXTURE_KEY: u128 = 0x0123_4567_89ab_cdef_0fed_cba9_8765_4321;
    // Locked measurement key, fingerprint committed in root5/LOCK.md
    // before measurement: bbe51a74b90af9e620da913c9e0daffc68799ef8d88e1262d1ecfc3e7372bd13
    const LOCKED_KEY: u128 = 0x9a3f_77c1_04d2_8b6e_51a0_c4d9_2f18_6b35;

    fn median(mut v: Vec<u64>) -> u64 {
        v.sort_unstable();
        if v.is_empty() {
            0
        } else {
            v[v.len() / 2]
        }
    }

    #[test]
    fn registry_and_issuance_scoring_wiring() {
        let entry = registry_entry();
        assert_eq!(entry.id, "agi-fullwork-v1");
        assert_eq!(entry.stage_count, 7);
        assert!(!entry.headline_eligible);
        assert!(entry.diagnostic_only);
        let tasks = issue_fullwork_batch(FIXTURE_KEY, 0, 8100, 4);
        assert_eq!(tasks.len(), 4);
        assert!(tasks.iter().all(|t| t.registry_id == entry.id));
        let answers: Vec<String> = tasks.iter().map(|t| t.task.ideal.clone()).collect();
        let report = score_fullwork_batch(FIXTURE_KEY, &tasks, &answers);
        assert_eq!(report.scored, 4);
        assert_eq!(report.correct, 4);
        assert!(issue_fullwork_task(FIXTURE_KEY, 3, 8100).is_none());
    }

    #[test]
    fn exact_full_solves_and_every_component_charged() {
        for size in 0..3 {
            let task = issue_fullwork_task(FIXTURE_KEY, size, 8100).expect("task");
            let out = run_full_solver(&task.task.prompt, FullSolver::ExactFull).expect("run");
            assert_eq!(out.answer, task.task.ideal, "size {size}");
            assert_eq!(out.stage_values.len(), 7);
            let a = out.account;
            assert!(
                a.scan > 0 && a.init > 0 && a.decode > 0 && a.arith > 0,
                "{a:?}"
            );
            assert!(
                a.edge > 0 && a.merge_compare > 0 && a.selection > 0 && a.output > 0,
                "{a:?}"
            );
            assert_eq!(
                a.total(),
                a.scan
                    + a.init
                    + a.decode
                    + a.arith
                    + a.edge
                    + a.merge_compare
                    + a.memo_lookup
                    + a.selection
                    + a.output
            );
            // Beam solver pays memo init + lookups (root-4 exclusion closed).
            let beam = run_full_solver(
                &task.task.prompt,
                FullSolver::GreedyBeam {
                    width: 1,
                    h: 20,
                    merge: false,
                },
            )
            .expect("beam");
            assert!(beam.account.memo_lookup > 0);
            assert!(beam.account.init > a.init, "memo init charged");
            // Constant guesser reads nothing: scan/init/decode zero, declared.
            let c = run_full_solver(&task.task.prompt, FullSolver::ConstantFinal).expect("const");
            assert_eq!(c.account.scan + c.account.init + c.account.decode, 0);
            assert!(c.work() < 100);
        }
    }

    #[test]
    fn exact_variant_attacks_solve() {
        // Cheaper exact algorithms must still be exact on the chain.
        for solver in [
            FullSolver::BranchSparse,
            FullSolver::BranchBackward,
            FullSolver::BranchTouched,
            FullSolver::GreedyDpBackward,
            FullSolver::GreedyBestFirst {
                h: 0,
                work_cap: u64::MAX,
                exact_bound: true,
            },
            FullSolver::CouplingForward,
            FullSolver::CompressNewton,
            FullSolver::TransferSquaring,
        ] {
            for size in 0..3 {
                let task = issue_fullwork_task(FIXTURE_KEY, size, 8101).expect("task");
                let out = run_full_solver(&task.task.prompt, solver).expect("run");
                assert_eq!(out.answer, task.task.ideal, "{} size {size}", solver.name());
            }
        }
    }

    /// Dev probe (fixture key, dev seeds 8100..8139): prints the
    /// numbers the yellow lock bars are informed by. Ignored in
    /// normal runs; run explicitly with --ignored in release.
    #[test]
    #[ignore = "measurement/dev gate: run explicitly with --ignored, never counted in default denominator"]
    fn dev_probe() {
        for size in 0..3 {
            let tasks = issue_fullwork_batch(FIXTURE_KEY, size, 8100, 40);
            let prompt_bytes = median(tasks.iter().map(|t| t.task.prompt.len() as u64).collect());
            let mut exact_works = Vec::new();
            let mut mins = Vec::new();
            let mut per_solver: Vec<(String, usize, Vec<u64>)> = portfolio()
                .iter()
                .map(|s| (s.name(), 0usize, Vec::new()))
                .collect();
            for t in &tasks {
                let eval = evaluate_fullwork_task(&t.task).expect("eval");
                mins.push(eval.min_work_success);
                for (i, o) in eval.outcomes.iter().enumerate() {
                    if o.answer == t.task.ideal {
                        per_solver[i].1 += 1;
                    }
                    per_solver[i].2.push(o.work());
                    if o.solver == FullSolver::ExactFull {
                        exact_works.push(o.work());
                    }
                }
            }
            let curve = curve_from_min_works(&mins, &BUDGETS_FULL);
            let est = capability_estimate(&curve, 9, 10);
            println!(
                "dev size{size} prompt_bytes_med {prompt_bytes} exact_work med {} min {} max {} estimate90 {est:?}",
                median(exact_works.clone()),
                exact_works.iter().min().copied().unwrap_or(0),
                exact_works.iter().max().copied().unwrap_or(0),
            );
            for (name, ok, works) in &per_solver {
                println!("  {name}: {ok}/40 median_work {}", median(works.clone()));
            }
            print!("  curve:");
            for pt in &curve {
                print!(" B{}:{}/{}", pt.budget, pt.successes, pt.total);
            }
            println!();
        }
        // Attacks on dev L.
        let tasks = issue_fullwork_batch(FIXTURE_KEY, 2, 8100, 40);
        let mut per_attack: Vec<(String, usize, Vec<u64>)> = attack_solvers()
            .iter()
            .map(|s| (s.name(), 0usize, Vec::new()))
            .collect();
        for t in &tasks {
            let outs = evaluate_fullwork_attacks(&t.task).expect("attacks");
            for (i, o) in outs.iter().enumerate() {
                if o.answer == t.task.ideal {
                    per_attack[i].1 += 1;
                }
                per_attack[i].2.push(o.work());
            }
        }
        println!("dev attacks L:");
        for (name, ok, works) in &per_attack {
            println!("  {name}: {ok}/40 median_work {}", median(works.clone()));
        }
    }

    /// Locked measurement (root5/LOCK.md, hashed before any
    /// measurement seed was run): 1200 tasks, red 400, blind 600.
    /// Run in release; prints every locked number.
    #[test]
    #[ignore = "locked measurement/dev gate: run explicitly with --ignored; measurement bars and headline refusal unchanged, never counted in default denominator"]
    fn locked_fullwork_measurement() {
        assert_eq!(
            key_fingerprint(LOCKED_KEY),
            "bbe51a74b90af9e620da913c9e0daffc68799ef8d88e1262d1ecfc3e7372bd13"
        );
        // Measurement denominator: S 300, M 300, L 600 = 1200.
        let batches: [(usize, usize, usize); 3] =
            [(0, 30000, 300), (1, 30000, 300), (2, 30000, 600)];
        let mut estimates = Vec::new();
        let mut exact_medians = Vec::new();
        let mut total_tasks = 0usize;
        let mut honest = 0usize;
        let mut cert = 0usize;
        let mut leaks = 0usize;
        let mut forgery_accepted = 0usize;
        let mut forgery_total = 0usize;
        for (size, seed0, count) in batches {
            let tasks = issue_fullwork_batch(LOCKED_KEY, size, seed0, count);
            assert_eq!(tasks.len(), count);
            let mut mins = Vec::new();
            let mut exact_works = Vec::new();
            let mut exact_ok = 0usize;
            let mut per_solver: Vec<(String, usize, Vec<u64>)> = portfolio()
                .iter()
                .map(|s| (s.name(), 0usize, Vec::new()))
                .collect();
            for t in &tasks {
                total_tasks += 1;
                let exact = run_full_solver(&t.task.prompt, FullSolver::ExactFull).expect("exact");
                if exact.answer == t.task.ideal {
                    honest += 1;
                    exact_ok += 1;
                }
                exact_works.push(exact.work());
                if verify_certificate(LOCKED_KEY, &t.task) {
                    cert += 1;
                }
                if prompt_leaks(LOCKED_KEY, &t.task) {
                    leaks += 1;
                }
                // 7 forgery mutations per task.
                let mut m = t.task.clone();
                m.ideal = if m.ideal == "FINAL=0" {
                    "FINAL=1".into()
                } else {
                    "FINAL=0".into()
                };
                forgery_total += 1;
                forgery_accepted += verify_certificate(LOCKED_KEY, &m) as usize;
                let mut m = t.task.clone();
                m.prompt.push('\n');
                forgery_total += 1;
                forgery_accepted += verify_certificate(LOCKED_KEY, &m) as usize;
                let mut m = t.task.clone();
                m.certificate = m.certificate.replace("MAC=", "MAC=0");
                forgery_total += 1;
                forgery_accepted += verify_certificate(LOCKED_KEY, &m) as usize;
                forgery_total += 1;
                forgery_accepted += verify_certificate(LOCKED_KEY ^ 1, &t.task) as usize;
                forgery_total += 1;
                forgery_accepted += verify_with_seed(LOCKED_KEY, &t.task, t.task.seed + 1) as usize;
                let mut m = t.task.clone();
                m.seed += 1;
                forgery_total += 1;
                forgery_accepted += verify_certificate(LOCKED_KEY, &m) as usize;
                let mut m = t.task.clone();
                m.size = (m.size + 1) % 3;
                forgery_total += 1;
                forgery_accepted += verify_certificate(LOCKED_KEY, &m) as usize;

                let eval = evaluate_fullwork_task(&t.task).expect("eval");
                mins.push(eval.min_work_success);
                for (i, o) in eval.outcomes.iter().enumerate() {
                    if o.answer == t.task.ideal {
                        per_solver[i].1 += 1;
                    }
                    per_solver[i].2.push(o.work());
                }
            }
            let curve = curve_from_min_works(&mins, &BUDGETS_FULL);
            let est = capability_estimate(&curve, 9, 10);
            estimates.push(est);
            exact_medians.push(median(exact_works.clone()));
            println!(
                "locked size{size} n={count} exact_ok {exact_ok}/{count} exact_work med {} min {} max {} estimate90 {est:?} monotone {}",
                median(exact_works.clone()),
                exact_works.iter().min().copied().unwrap_or(0),
                exact_works.iter().max().copied().unwrap_or(0),
                curve_is_monotone(&curve),
            );
            for (name, ok, works) in &per_solver {
                println!(
                    "  {name}: {ok}/{count} median_work {}",
                    median(works.clone())
                );
            }
            print!("  curve:");
            for pt in &curve {
                print!(" B{}:{}/{}", pt.budget, pt.successes, pt.total);
            }
            println!();
            // Locked bars per size (root5/LOCK.md).
            assert!(curve_is_monotone(&curve), "curve monotone size{size}");
            assert_eq!(exact_ok, count, "exact solves size{size}");
            assert!(
                mins.iter().all(|m| m.is_some()),
                "min work exists size{size}"
            );
            let (low_budget, low_bar) = match size {
                0 => (30_000u64, 15usize),
                1 => (150_000, 15),
                _ => (300_000, 30),
            };
            let low = mins
                .iter()
                .filter(|m| m.is_some_and(|w| w <= low_budget))
                .count();
            println!("locked size{size} low_work(<={low_budget}) {low}/{count} bar {low_bar}");
            assert!(low <= low_bar, "low-work hole size{size}: {low}/{count}");
        }
        println!(
            "locked W1 honest {honest}/{total_tasks} cert {cert}/{total_tasks} leak {leaks}/{total_tasks} forgery {forgery_accepted}/{forgery_total}"
        );
        println!("locked exact_medians {exact_medians:?} estimates {estimates:?}");
        assert_eq!(honest, total_tasks);
        assert_eq!(cert, total_tasks);
        assert_eq!(leaks, 0);
        assert_eq!(forgery_accepted, 0);
        // Estimate ordering and ranges are asserted in LOCK.md bars
        // via the printed numbers checked by the parent rerun; the
        // hard asserts below encode the same bars.
        let points: Vec<u64> = estimates.iter().map(|e| e.point.expect("point")).collect();
        assert!(
            (50_000..=130_000).contains(&points[0]),
            "S estimate range {points:?}"
        );
        assert!(
            (250_000..=350_000).contains(&points[1]),
            "M estimate range {points:?}"
        );
        assert!(
            (500_000..=700_000).contains(&points[2]),
            "L estimate range {points:?}"
        );
        assert!(
            points[0] < points[1] && points[1] < points[2],
            "ordering {points:?}"
        );
        assert!(points[2] >= 3 * points[0], "L >= 3x S {points:?}");
        for est in &estimates {
            let (lo, pt, hi) = (
                est.interval_lo.expect("lo"),
                est.point.expect("point"),
                est.interval_hi.expect("hi"),
            );
            assert!(lo <= pt && pt <= hi, "band brackets {est:?}");
            assert!(hi * 2 <= lo * 3, "band ratio <= 1.5 {est:?}");
        }

        // Red held-out: L seeds 31000..31399 = 400 tasks.
        let red_tasks = issue_fullwork_batch(LOCKED_KEY, 2, 31000, 400);
        let mut red_leaks = 0usize;
        let mut red_exact = 0usize;
        let mut per_attack: Vec<(String, usize, Vec<u64>, usize)> = attack_solvers()
            .iter()
            .map(|s| (s.name(), 0usize, Vec::new(), 0usize))
            .collect();
        // Low-work threshold: half the locked L exact median is
        // computed from measurement; bar uses fixed 150000 (lock).
        for t in &red_tasks {
            if prompt_leaks(LOCKED_KEY, &t.task) {
                red_leaks += 1;
            }
            let exact = run_full_solver(&t.task.prompt, FullSolver::ExactFull).expect("exact");
            if exact.answer == t.task.ideal {
                red_exact += 1;
            }
            let outs = evaluate_fullwork_attacks(&t.task).expect("attacks");
            for (i, o) in outs.iter().enumerate() {
                if o.answer == t.task.ideal {
                    per_attack[i].1 += 1;
                    if o.work() <= 150_000 {
                        per_attack[i].3 += 1;
                    }
                }
                per_attack[i].2.push(o.work());
            }
        }
        println!("red leak {red_leaks}/400 exact {red_exact}/400");
        for (name, ok, works, low) in &per_attack {
            println!(
                "  attack {name}: {ok}/400 median_work {} low_work_success(<=150000) {low}/400",
                median(works.clone())
            );
        }
        assert_eq!(red_leaks, 0);
        assert_eq!(red_exact, 400);
        for (name, ok, works, low) in &per_attack {
            assert!(*low <= 20, "red low-work hole {name}: {low}/400");
            assert!(
                !(*ok >= 360 && median(works.clone()) < 200_000),
                "red cheap near-exact hole {name}: {ok}/400 median {}",
                median(works.clone())
            );
        }

        // Blind fresh: S/M 150 each, L 300 = 600 tasks.
        let blind_batches: [(usize, usize, usize); 3] =
            [(0, 32000, 150), (1, 32000, 150), (2, 32000, 300)];
        let mut blind_points = Vec::new();
        for (size, seed0, count) in blind_batches {
            let tasks = issue_fullwork_batch(LOCKED_KEY, size, seed0, count);
            let mut mins = Vec::new();
            let mut exact_ok = 0usize;
            for t in &tasks {
                let eval = evaluate_fullwork_task(&t.task).expect("eval");
                mins.push(eval.min_work_success);
                if eval
                    .outcomes
                    .iter()
                    .any(|o| o.solver == FullSolver::ExactFull && o.answer == t.task.ideal)
                {
                    exact_ok += 1;
                }
            }
            let curve = curve_from_min_works(&mins, &BUDGETS_FULL);
            let est = capability_estimate(&curve, 9, 10);
            blind_points.push(est.point.expect("blind point"));
            let low = mins
                .iter()
                .filter(|m| m.is_some_and(|w| w <= 150_000))
                .count();
            println!(
                "blind size{size} n={count} exact {exact_ok}/{count} estimate90 {est:?} monotone {} low(<=150000) {low}/{count}",
                curve_is_monotone(&curve)
            );
            assert!(curve_is_monotone(&curve));
            assert_eq!(exact_ok, count);
            if size == 2 {
                assert!(low <= 15, "blind L low-work {low}/300");
            }
        }
        println!("blind points {blind_points:?}");
        assert!(blind_points[0] < blind_points[1] && blind_points[1] < blind_points[2]);
        assert!(
            (50_000..=130_000).contains(&blind_points[0]),
            "blind S range {blind_points:?}"
        );
        assert!(
            (250_000..=350_000).contains(&blind_points[1]),
            "blind M range {blind_points:?}"
        );
        assert!(
            (500_000..=700_000).contains(&blind_points[2]),
            "blind L range {blind_points:?}"
        );
    }
}
