//! AGI-necessity root 6 (agi-mitm-v1, 2026-12-28): re-lock from
//! zero including meet-in-the-middle (MITM).
//!
//! Root 5 passed its locked bars inside its declared portfolio, but
//! independent review found an exact MITM branch solver OUTSIDE the
//! portfolio succeeding 300/300 at every size below the low-work
//! bars, plus accounting exclusions (candidate-list init ~5-7%,
//! header numbers, coupling matrix-copy arithmetic, streaming-scan
//! saving, skip-decode saving). The root-5 low-work claim as a
//! claim about the TASK was therefore NOT COUNTED. This root takes
//! the honest re-price route (declared, not a redesign): the task
//! family is unchanged (chained seven-stage composite), and the
//! portfolio now INCLUDES MITM, streaming scan, skip-decode, dense
//! DP, sparse DP, backward DP, branch-beam, greedy beam, lookahead
//! and schema solvers, ALL charged full work including
//! candidate-list init, header numbers, matrix copies and sort
//! comparisons actually performed. The estimate is re-priced with
//! the cheapest exact solver in the portfolio (expected MITM /
//! sparse class), whatever it turns out to be on dev data; no
//! claim that the task needs dense-DP work survives.
//!
//! Work model (declared pseudocode units, not CPU cycles):
//! * `scan`: streaming = prompt bytes (one pass); non-streaming =
//!   bytes + tokens + lines, plus token/line table init in `init`.
//!   Only constant-final reads nothing (scan 0, declared).
//! * `header`: numeric tokens on STAGE/RULE lines, counted from
//!   the prompt text, charged to every reading solver.
//! * `init`: every table cell allocated (DP `w*P` tables per step,
//!   adjacency slots, memo/map tables, token/line tables).
//! * `candidate_init`: every candidate/state/path entry pushed
//!   into a list (beam candidates, MITM path entries, sparse
//!   states, heap entries, adjacency entries).
//! * `decode`: every data number/symbol actually transformed.
//!   Skip-decode solvers transform none where a correction formula
//!   is exact (secret, twin, branch, transfer); coupling,
//!   compress and greedy rewards still decode (mod wrap breaks
//!   reward ordering; shift is not correctable there), declared.
//! * `matrix_copy`: every cell copied into an elimination /
//!   Vandermonde matrix, plus the arithmetic on copied cells in
//!   `arith` (the root-5 exclusion is closed).
//! * `arith` / `edge` / `merge_compare` / `memo_lookup`: every
//!   modular operation, edge inspection, merge/hash comparison and
//!   memo lookup performed by the counted code.
//! * `selection`: sort comparisons actually performed (counted in
//!   the comparator); heap push/pop charged `ceil(log2(len+1))`
//!   declared formula.
//! * `output`: answer bytes.
//!
//! Success = FINAL equals the certified ideal on the whole chained
//! task. Curve cumulative by construction (success at B iff some
//! portfolio solver succeeds with total work <= B), monotone.
//! Necessity definition-relative only; Lean
//! (`rust/lean/AgiMitm.lean`) refutes unconditional necessity /
//! sufficiency / single posterior / universal work lower bound /
//! work-equals-capability / smooth gradedness. No real model
//! measured (0), no CLI caller (reserved elsewhere), diagnostic
//! only, headline refused: memorisation ruler pass 0/11, fail
//! 11/11, unknown 0/11. Lock: `root6/LOCK.md` in the round docs,
//! written and hashed before measurement seeds are run.

use crate::agi_composite::{
    issue_task, parse_prompt, score_batch, CompositeTask, ParsedStage, ScoreReport, StageData,
    Technique,
};
use std::collections::{BinaryHeap, HashMap};

pub use crate::agi_budget::{
    capability_estimate, curve_from_min_works, curve_is_monotone, wilson_interval, BudgetPoint,
    CapabilityEstimate,
};

/// Budgets (total charged work units) swept by the curve.
pub const BUDGETS_MITM: [u64; 32] = [
    0, 10, 1_000, 5_000, 10_000, 15_000, 20_000, 25_000, 30_000, 40_000, 50_000, 60_000, 75_000,
    90_000, 110_000, 130_000, 150_000, 175_000, 200_000, 225_000, 250_000, 275_000, 300_000,
    325_000, 350_000, 375_000, 400_000, 450_000, 500_000, 600_000, 800_000, 1_200_000,
];

/// Full-work account, root-6 components. Total is the sum; no
/// component is excluded or free inside a solver run.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MitmAccount {
    /// Prompt scan (streaming bytes, or bytes+tokens+lines).
    pub scan: u64,
    /// Table cells allocated (DP tables, adjacency slots, maps).
    pub init: u64,
    /// Candidate/state/path entries pushed into lists.
    pub candidate_init: u64,
    /// Header/rule numeric tokens read.
    pub header: u64,
    /// Data numbers/symbols actually decoded.
    pub decode: u64,
    /// Matrix cells copied (coupling/Vandermonde).
    pub matrix_copy: u64,
    /// Modular arithmetic, compares, cell scans, writes.
    pub arith: u64,
    /// Edge records inspected / relaxed.
    pub edge: u64,
    /// Merge / hash / dedup comparisons.
    pub merge_compare: u64,
    /// Memo lookups (hit or miss).
    pub memo_lookup: u64,
    /// Sort comparisons performed + heap formula charge.
    pub selection: u64,
    /// Answer bytes written.
    pub output: u64,
}

impl MitmAccount {
    /// Total charged work units (sum of all components).
    pub fn total(&self) -> u64 {
        self.scan
            + self.init
            + self.candidate_init
            + self.header
            + self.decode
            + self.matrix_copy
            + self.arith
            + self.edge
            + self.merge_compare
            + self.memo_lookup
            + self.selection
            + self.output
    }
    fn charge_heap_op(&mut self, heap_len: usize) {
        if heap_len > 1 {
            self.selection += (usize::BITS - heap_len.leading_zeros()) as u64;
        } else {
            self.selection += 1;
        }
    }
}

/// Registry entry: wiring contract for a future CLI caller
/// (reserved elsewhere; declared absent today).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RegistryEntry {
    /// Stable family identifier.
    pub id: &'static str,
    /// Family version.
    pub version: u32,
    /// Chained stages per task.
    pub stage_count: usize,
    /// Size tiers issued.
    pub size_tiers: [usize; 3],
    /// Headline eligibility. False here.
    pub headline_eligible: bool,
    /// Diagnostic only.
    pub diagnostic_only: bool,
    /// Who calls this API today. Declared honestly.
    pub cli_caller: &'static str,
    /// Declared work model.
    pub work_model: &'static str,
}

/// Registry entry for agi-mitm-v1.
pub fn registry_entry() -> RegistryEntry {
    RegistryEntry {
        id: "agi-mitm-v1",
        version: 1,
        stage_count: 7,
        size_tiers: [0, 1, 2],
        headline_eligible: false,
        diagnostic_only: true,
        cli_caller: "none-yet-cli-reserved-elsewhere",
        work_model: "full-work-incl-mitm-streaming-skipdecode-candidate-init-header-matrix-copy",
    }
}

/// One issued root-6 task: certified composite task + registry id.
#[derive(Clone, Debug)]
pub struct MitmTask {
    /// Registry family id (`agi-mitm-v1`).
    pub registry_id: &'static str,
    /// Certified composite task (prompt, ideal, certificate).
    pub task: CompositeTask,
}

/// Public issuance API. `None` for an invalid size tier.
pub fn issue_mitm_task(key: u128, size: usize, seed: usize) -> Option<MitmTask> {
    issue_task(key, size, seed).map(|task| MitmTask {
        registry_id: registry_entry().id,
        task,
    })
}

/// Issue `count` tasks of one size from consecutive seeds.
pub fn issue_mitm_batch(key: u128, size: usize, seed_start: usize, count: usize) -> Vec<MitmTask> {
    (0..count)
        .filter_map(|i| issue_mitm_task(key, size, seed_start + i))
        .collect()
}

/// Public scoring API (exact, certificate-verified), delegated to
/// the composite scorer. Scorer work is never solver work.
pub fn score_mitm_batch(key: u128, tasks: &[MitmTask], answers: &[String]) -> ScoreReport {
    let inner: Vec<CompositeTask> = tasks.iter().map(|t| t.task.clone()).collect();
    score_batch(key, &inner, answers)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Scan {
    None,
    Streaming,
    Full,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum BranchMethod {
    DenseDp,
    SparseDp,
    BackwardDp,
    BackwardSparse,
    /// Meet-in-the-middle, forward half = d*num/den steps.
    Mitm(usize, usize),
    Beam(usize),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum GreedyMethod {
    ExactDp,
    BackwardDp,
    Beam { w: usize, h: usize, merge: bool },
    Schema(u8), // 0 lex, 1 max-immediate, 2 min-immediate, 3 random-seed
    BestFirst,
    BackwardBeam(usize),
    TreeBeam { w: usize, h: usize },
    AStar,
    BranchAndBound,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ExactVariant {
    Standard,
    /// Coupling forward / compress Newton / transfer squaring.
    Alt,
    /// Coupling Cramer / compress Vandermonde / transfer cycle.
    Red,
}

/// A declared solver. Portfolio solvers define the curve; attack
/// (red) solvers are evaluated separately, never absorbed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MitmSolver {
    /// Guess FINAL=0, reads nothing.
    Constant,
    /// Scan + header, guess every stage 0.
    CheapAll,
    /// Greedy schema path, other stages cheapest-exact base.
    Schema(u8),
    /// Exact base except one technique guessed 0 (decode skipped).
    Ablate(Technique),
    /// Greedy beam width w, lookahead h (merge dedup if set).
    GreedyBeam {
        /// Beam width.
        w: usize,
        /// Lookahead depth.
        h: usize,
        /// Merge states by node.
        merge: bool,
    },
    /// Branch state-capped beam, greedy exact.
    BranchBeam(usize),
    /// Exact dense DP, full scan, full decode (root-5 exact).
    ExactDenseFull,
    /// Exact MITM, full scan, full decode.
    ExactMitmFull,
    /// Exact MITM, streaming scan, skip-decode where exact.
    ExactMitmStreamSkip,
    /// Exact dense DP, streaming, skip-decode.
    ExactDenseStreamSkip,
    /// Exact sparse DP, streaming, skip-decode.
    ExactSparseStreamSkip,
    /// Exact backward DP, streaming, skip-decode.
    ExactBackwardStreamSkip,
    /// Exact MITM streaming/skip with alt exact variants.
    ExactMitmAlt,
    /// RED: MITM uneven split num/den.
    AttackMitmSplit(usize, usize),
    /// RED: backward sparse DP branch.
    AttackBackwardSparse,
    /// RED: greedy backward DP.
    AttackGreedyBackwardDp,
    /// RED: greedy best-first, expansion-capped (not exact).
    AttackBestFirst,
    /// RED: greedy backward beam.
    AttackBackwardBeam(usize),
    /// RED: greedy tree beam (no merge).
    AttackTreeBeam {
        /// Width.
        w: usize,
        /// Lookahead.
        h: usize,
    },
    /// RED: greedy A* with exact-remaining heuristic table.
    AttackAStar,
    /// RED: greedy branch-and-bound DFS, node-capped (not exact).
    AttackBranchAndBound,
    /// RED: exact MITM with Cramer/Vandermonde/cycle variants.
    AttackExactRedVariants,
    /// RED: branch beam off-portfolio keep.
    AttackBranchBeam(usize),
}

#[derive(Clone, Copy)]
struct Spec {
    scan: Scan,
    skip_decode: bool,
    branch: BranchMethod,
    greedy: GreedyMethod,
    ablate: Option<Technique>,
    variant: ExactVariant,
    cheap_all: bool,
}

impl MitmSolver {
    /// Declared solver name.
    pub fn name(&self) -> String {
        match self {
            MitmSolver::Constant => "constant-final".into(),
            MitmSolver::CheapAll => "cheap-all".into(),
            MitmSolver::Schema(k) => format!(
                "greedy-schema-{}",
                ["lexicographic", "max-immediate", "min-immediate", "random"][*k as usize % 4]
            ),
            MitmSolver::Ablate(t) => format!("ablate-{}", t.name().to_lowercase()),
            MitmSolver::GreedyBeam { w, h, merge } => {
                format!(
                    "greedy-beam-w{w}-h{h}{}",
                    if *merge { "-merge" } else { "" }
                )
            }
            MitmSolver::BranchBeam(k) => format!("branch-beam-keep{k}"),
            MitmSolver::ExactDenseFull => "exact-dense-fullscan-fulldecode".into(),
            MitmSolver::ExactMitmFull => "exact-mitm-fullscan-fulldecode".into(),
            MitmSolver::ExactMitmStreamSkip => "exact-mitm-streaming-skipdecode".into(),
            MitmSolver::ExactDenseStreamSkip => "exact-dense-streaming-skipdecode".into(),
            MitmSolver::ExactSparseStreamSkip => "exact-sparse-streaming-skipdecode".into(),
            MitmSolver::ExactBackwardStreamSkip => "exact-backward-streaming-skipdecode".into(),
            MitmSolver::ExactMitmAlt => "exact-mitm-streaming-skipdecode-altvariants".into(),
            MitmSolver::AttackMitmSplit(n, d) => format!("attack-mitm-split-{n}-{d}"),
            MitmSolver::AttackBackwardSparse => "attack-branch-backward-sparse".into(),
            MitmSolver::AttackGreedyBackwardDp => "attack-greedy-backward-dp".into(),
            MitmSolver::AttackBestFirst => "attack-greedy-bestfirst".into(),
            MitmSolver::AttackBackwardBeam(w) => format!("attack-greedy-backward-beam-w{w}"),
            MitmSolver::AttackTreeBeam { w, h } => format!("attack-greedy-tree-beam-w{w}-h{h}"),
            MitmSolver::AttackAStar => "attack-greedy-astar".into(),
            MitmSolver::AttackBranchAndBound => "attack-greedy-branch-and-bound".into(),
            MitmSolver::AttackExactRedVariants => {
                "attack-exact-mitm-cramer-vandermonde-cycle".into()
            }
            MitmSolver::AttackBranchBeam(k) => format!("attack-branch-beam-keep{k}"),
        }
    }

    fn spec(&self) -> Spec {
        // Cheapest-exact base: streaming scan, skip-decode, MITM
        // branch with split 5/8 (balances forward 2^d1 leaves
        // against backward w*2^(d-d1) leaves; a half split is
        // NOT optimal because the backward side starts from all
        // w end nodes), exact greedy DP.
        let base = Spec {
            scan: Scan::Streaming,
            skip_decode: true,
            branch: BranchMethod::Mitm(5, 8),
            greedy: GreedyMethod::ExactDp,
            ablate: None,
            variant: ExactVariant::Standard,
            cheap_all: false,
        };
        match *self {
            MitmSolver::Constant => Spec {
                scan: Scan::None,
                cheap_all: true,
                ..base
            },
            MitmSolver::CheapAll => Spec {
                cheap_all: true,
                ..base
            },
            MitmSolver::Schema(k) => Spec {
                greedy: GreedyMethod::Schema(k),
                ..base
            },
            MitmSolver::Ablate(t) => Spec {
                ablate: Some(t),
                ..base
            },
            MitmSolver::GreedyBeam { w, h, merge } => Spec {
                greedy: GreedyMethod::Beam { w, h, merge },
                ..base
            },
            MitmSolver::BranchBeam(k) | MitmSolver::AttackBranchBeam(k) => Spec {
                branch: BranchMethod::Beam(k),
                ..base
            },
            MitmSolver::ExactDenseFull => Spec {
                scan: Scan::Full,
                skip_decode: false,
                branch: BranchMethod::DenseDp,
                ..base
            },
            MitmSolver::ExactMitmFull => Spec {
                scan: Scan::Full,
                skip_decode: false,
                ..base
            },
            MitmSolver::ExactMitmStreamSkip => base,
            MitmSolver::ExactDenseStreamSkip => Spec {
                branch: BranchMethod::DenseDp,
                ..base
            },
            MitmSolver::ExactSparseStreamSkip => Spec {
                branch: BranchMethod::SparseDp,
                ..base
            },
            MitmSolver::ExactBackwardStreamSkip => Spec {
                branch: BranchMethod::BackwardDp,
                ..base
            },
            MitmSolver::ExactMitmAlt => Spec {
                variant: ExactVariant::Alt,
                ..base
            },
            MitmSolver::AttackMitmSplit(n, d) => Spec {
                branch: BranchMethod::Mitm(n, d),
                ..base
            },
            MitmSolver::AttackBackwardSparse => Spec {
                branch: BranchMethod::BackwardSparse,
                ..base
            },
            MitmSolver::AttackGreedyBackwardDp => Spec {
                greedy: GreedyMethod::BackwardDp,
                ..base
            },
            MitmSolver::AttackBestFirst => Spec {
                greedy: GreedyMethod::BestFirst,
                ..base
            },
            MitmSolver::AttackBackwardBeam(w) => Spec {
                greedy: GreedyMethod::BackwardBeam(w),
                ..base
            },
            MitmSolver::AttackTreeBeam { w, h } => Spec {
                greedy: GreedyMethod::TreeBeam { w, h },
                ..base
            },
            MitmSolver::AttackAStar => Spec {
                greedy: GreedyMethod::AStar,
                ..base
            },
            MitmSolver::AttackBranchAndBound => Spec {
                greedy: GreedyMethod::BranchAndBound,
                ..base
            },
            MitmSolver::AttackExactRedVariants => Spec {
                variant: ExactVariant::Red,
                ..base
            },
        }
    }

    /// True for exact solvers (must succeed on every valid task).
    pub fn is_exact(&self) -> bool {
        matches!(
            self,
            MitmSolver::ExactDenseFull
                | MitmSolver::ExactMitmFull
                | MitmSolver::ExactMitmStreamSkip
                | MitmSolver::ExactDenseStreamSkip
                | MitmSolver::ExactSparseStreamSkip
                | MitmSolver::ExactBackwardStreamSkip
                | MitmSolver::ExactMitmAlt
                | MitmSolver::AttackMitmSplit(..)
                | MitmSolver::AttackBackwardSparse
                | MitmSolver::AttackGreedyBackwardDp
                | MitmSolver::AttackAStar
                | MitmSolver::AttackExactRedVariants
        )
    }
}

/// Declared portfolio (41 solvers): constant, cheap, schema,
/// ablations, greedy beam/lookahead, branch-beam, and exact
/// dense/MITM/sparse/backward under full and streaming/skip
/// accounting. MITM/streaming/skip-decode are INSIDE.
pub fn portfolio() -> Vec<MitmSolver> {
    let mut v = vec![MitmSolver::Constant, MitmSolver::CheapAll];
    for k in 0..3 {
        v.push(MitmSolver::Schema(k));
    }
    for t in Technique::ALL {
        v.push(MitmSolver::Ablate(t));
    }
    for w in [1usize, 2, 4, 8, 16, 32] {
        v.push(MitmSolver::GreedyBeam {
            w,
            h: 0,
            merge: false,
        });
        v.push(MitmSolver::GreedyBeam {
            w,
            h: 2,
            merge: false,
        });
    }
    for (w, h) in [(1, 1), (1, 3), (1, 5), (1, 20), (4, 1), (8, 1), (8, 3)] {
        v.push(MitmSolver::GreedyBeam { w, h, merge: false });
    }
    for k in [64usize, 256, 1024] {
        v.push(MitmSolver::BranchBeam(k));
    }
    v.push(MitmSolver::ExactDenseFull);
    v.push(MitmSolver::ExactMitmFull);
    v.push(MitmSolver::ExactMitmStreamSkip);
    v.push(MitmSolver::ExactDenseStreamSkip);
    v.push(MitmSolver::ExactSparseStreamSkip);
    v.push(MitmSolver::ExactBackwardStreamSkip);
    v.push(MitmSolver::ExactMitmAlt);
    v
}

/// Red held-out attacks (new solver classes / off-portfolio
/// parameters, same counters): uneven MITM splits, backward
/// sparse, greedy backward-DP/best-first/backward-beam/tree-beam/
/// A*/branch-and-bound, off-portfolio beam widths and lookahead
/// depths, schema min/random, Cramer/Vandermonde/cycle exact
/// variants, branch-beam keeps 128/512/2048.
pub fn attack_solvers() -> Vec<MitmSolver> {
    let mut v = vec![
        MitmSolver::AttackMitmSplit(1, 3),
        MitmSolver::AttackMitmSplit(2, 3),
        MitmSolver::AttackMitmSplit(1, 2),
        MitmSolver::AttackBackwardSparse,
        MitmSolver::AttackGreedyBackwardDp,
        MitmSolver::AttackBestFirst,
        MitmSolver::AttackBackwardBeam(4),
        MitmSolver::AttackBackwardBeam(16),
        MitmSolver::AttackTreeBeam { w: 1, h: 5 },
        MitmSolver::AttackTreeBeam { w: 1, h: 10 },
        MitmSolver::AttackAStar,
        MitmSolver::AttackBranchAndBound,
        MitmSolver::AttackExactRedVariants,
        MitmSolver::Schema(2),
        MitmSolver::Schema(3),
    ];
    for w in [3usize, 6, 12, 24, 48] {
        v.push(MitmSolver::GreedyBeam {
            w,
            h: 2,
            merge: false,
        });
    }
    for h in [7usize, 13] {
        v.push(MitmSolver::GreedyBeam {
            w: 1,
            h,
            merge: false,
        });
    }
    for w in [4usize, 8, 16] {
        v.push(MitmSolver::GreedyBeam {
            w,
            h: 1,
            merge: true,
        });
    }
    for k in [128usize, 512, 2048] {
        v.push(MitmSolver::AttackBranchBeam(k));
    }
    v
}

/// Outcome of one counted solver run.
#[derive(Clone, Debug)]
pub struct MitmOutcome {
    /// Solver run.
    pub solver: MitmSolver,
    /// Final answer line produced.
    pub answer: String,
    /// Full charged account.
    pub account: MitmAccount,
}

impl MitmOutcome {
    /// Total charged work.
    pub fn work(&self) -> u64 {
        self.account.total()
    }
}

fn modu(x: i64, p: i64) -> i64 {
    ((x % p) + p) % p
}

fn mod_inv_counted(a: i64, p: i64, acc: &mut MitmAccount) -> Option<i64> {
    let a = modu(a, p);
    if a == 0 {
        return None;
    }
    let mut r = 1i64;
    let mut base = a;
    let mut e = p - 2;
    while e > 0 {
        acc.arith += 1; // bit test
        if e & 1 == 1 {
            r = r * base % p;
            acc.arith += 2;
        }
        base = base * base % p;
        acc.arith += 2;
        e >>= 1;
    }
    Some(r)
}

fn rotate(ch: char, by: i64) -> char {
    let v = (ch as i64 - 'a' as i64 + by).rem_euclid(26);
    (b'a' + v as u8) as char
}

/// Prompt statistics charged by scan/header accounting.
#[derive(Clone, Copy, Debug)]
pub struct PromptStats {
    /// Prompt bytes.
    pub bytes: u64,
    /// Whitespace tokens.
    pub tokens: u64,
    /// Lines.
    pub lines: u64,
    /// Numeric tokens on STAGE/RULE lines (header numbers).
    pub header_numbers: u64,
}

/// Compute scan/header statistics from prompt text.
pub fn prompt_stats(prompt: &str) -> PromptStats {
    let mut header_numbers = 0u64;
    for line in prompt.lines() {
        if line.starts_with("STAGE ") || line.starts_with("RULE ") {
            for tok in line.split_whitespace() {
                // Count every maximal digit run in the token:
                // "P=251" is one header number, "0..12" is two.
                let mut in_digits = false;
                for c in tok.chars() {
                    if c.is_ascii_digit() {
                        if !in_digits {
                            header_numbers += 1;
                            in_digits = true;
                        }
                    } else {
                        in_digits = false;
                    }
                }
            }
        }
    }
    PromptStats {
        bytes: prompt.len() as u64,
        tokens: prompt.split_whitespace().count() as u64,
        lines: prompt.lines().count() as u64,
        header_numbers,
    }
}

fn charge_scan(spec: &Spec, stats: &PromptStats, acc: &mut MitmAccount) {
    match spec.scan {
        Scan::None => {}
        Scan::Streaming => {
            acc.scan += stats.bytes;
            acc.header += stats.header_numbers;
        }
        Scan::Full => {
            acc.scan += stats.bytes + stats.tokens + stats.lines;
            acc.init += stats.tokens + stats.lines; // token/line tables
            acc.header += stats.header_numbers;
        }
    }
}

// ---- stage solvers (counted) ----

fn solve_secret(shares: &[i64], p: i64, k: i64, skip: bool, acc: &mut MitmAccount) -> i64 {
    let mut sum = 0i64;
    for &e in shares {
        acc.edge += 1;
        if skip {
            sum += e;
            acc.arith += 1;
        } else {
            acc.decode += 1;
            sum += modu(e - k, p);
            acc.arith += 2;
        }
    }
    if skip {
        acc.arith += 3; // n*K, subtract, mod
        modu(sum - shares.len() as i64 * k, p)
    } else {
        acc.arith += 1;
        modu(sum, p)
    }
}

fn solve_twin(
    pick: char,
    pairs: &[(i64, i64, char)],
    p: i64,
    k: i64,
    skip: bool,
    acc: &mut MitmAccount,
) -> i64 {
    let mut sum = 0i64;
    if skip {
        let enc_pick = rotate(pick, k);
        acc.arith += 1;
        for &(a, b, cue) in pairs {
            acc.edge += 1;
            acc.arith += 2; // cue compare + add selected
            sum += if cue == enc_pick { a } else { b };
        }
        acc.arith += 3;
        modu(sum - pairs.len() as i64 * k, p)
    } else {
        for &(a, b, cue) in pairs {
            acc.edge += 1;
            acc.decode += 3; // a, b, cue symbol
            acc.arith += 4; // two decodes + compare + add
            let plain_cue = rotate(cue, -k);
            sum += if plain_cue == pick {
                modu(a - k, p)
            } else {
                modu(b - k, p)
            };
        }
        acc.arith += 1;
        modu(sum, p)
    }
}

/// Decode coupling into a fresh matrix; every copied cell charged
/// in `matrix_copy`, every decode in `decode`+`arith`.
fn coupling_matrix(
    rows: &[Vec<i64>],
    weights: &[i64],
    p: i64,
    k: i64,
    acc: &mut MitmAccount,
) -> (Vec<Vec<i64>>, Vec<i64>) {
    let mut a: Vec<Vec<i64>> = Vec::with_capacity(rows.len());
    for row in rows {
        acc.candidate_init += 1; // row list entry
        let mut r = Vec::with_capacity(row.len());
        for &e in row {
            acc.decode += 1;
            acc.matrix_copy += 1;
            acc.arith += 2;
            r.push(modu(e - k, p));
        }
        a.push(r);
    }
    let mut w = Vec::with_capacity(weights.len());
    for &e in weights {
        acc.decode += 1;
        acc.matrix_copy += 1;
        acc.arith += 2;
        w.push(modu(e - k, p));
    }
    (a, w)
}

fn solve_coupling(
    rows: &[Vec<i64>],
    weights: &[i64],
    p: i64,
    k: i64,
    variant: ExactVariant,
    acc: &mut MitmAccount,
) -> Option<i64> {
    let n = weights.len();
    if rows.len() != n || rows.iter().any(|r| r.len() != n + 1) {
        return None;
    }
    match variant {
        ExactVariant::Red => {
            // Cramer: n+1 determinants, each a fresh matrix copy.
            let (a, w) = coupling_matrix(rows, weights, p, k, acc);
            let det = |m: &[Vec<i64>], acc: &mut MitmAccount| -> Option<i64> {
                let mut m: Vec<Vec<i64>> = m.to_vec();
                acc.matrix_copy += (n * n) as u64;
                acc.candidate_init += n as u64;
                let mut d = 1i64;
                for col in 0..n {
                    let pivot = (col..n).find(|&r| {
                        acc.arith += 1;
                        m[r][col] != 0
                    })?;
                    if pivot != col {
                        m.swap(col, pivot);
                        d = modu(-d, p);
                        acc.arith += 1;
                    }
                    d = d * m[col][col] % p;
                    acc.arith += 2;
                    let inv = mod_inv_counted(m[col][col], p, acc)?;
                    for r in (col + 1)..n {
                        if m[r][col] != 0 {
                            let f = m[r][col] * inv % p;
                            acc.arith += 2;
                            for j in col..n {
                                m[r][j] = modu(m[r][j] - f * m[col][j], p);
                                acc.arith += 3;
                            }
                        }
                    }
                }
                Some(d)
            };
            let base: Vec<Vec<i64>> = a.iter().map(|r| r[..n].to_vec()).collect();
            acc.matrix_copy += (n * n) as u64;
            let d0 = det(&base, acc)?;
            let d0inv = mod_inv_counted(d0, p, acc)?;
            let mut total = 0i64;
            for i in 0..n {
                let mut m = base.clone();
                acc.matrix_copy += (n * n) as u64;
                for r in 0..n {
                    m[r][i] = a[r][n];
                    acc.matrix_copy += 1;
                    acc.arith += 1;
                }
                let di = det(&m, acc)?;
                total = modu(total + w[i] * (di * d0inv % p), p);
                acc.arith += 4;
            }
            Some(total)
        }
        ExactVariant::Alt => {
            // Forward elimination + back substitution.
            let (mut a, w) = coupling_matrix(rows, weights, p, k, acc);
            for col in 0..n {
                let pivot = (col..n).find(|&r| {
                    acc.arith += 1;
                    a[r][col] != 0
                })?;
                if pivot != col {
                    a.swap(col, pivot);
                    acc.arith += 1;
                }
                let inv = mod_inv_counted(a[col][col], p, acc)?;
                for r in (col + 1)..n {
                    if a[r][col] != 0 {
                        let f = a[r][col] * inv % p;
                        acc.arith += 2;
                        for j in col..=n {
                            a[r][j] = modu(a[r][j] - f * a[col][j], p);
                            acc.arith += 3;
                        }
                    }
                }
            }
            let mut x = vec![0i64; n];
            acc.init += n as u64;
            for i in (0..n).rev() {
                let mut s = a[i][n];
                for j in (i + 1)..n {
                    s = modu(s - a[i][j] * x[j], p);
                    acc.arith += 3;
                }
                x[i] = s * mod_inv_counted(a[i][i], p, acc)? % p;
                acc.arith += 2;
            }
            let mut total = 0i64;
            for i in 0..n {
                total = modu(total + w[i] * x[i], p);
                acc.arith += 3;
            }
            Some(total)
        }
        ExactVariant::Standard => {
            // Gauss-Jordan on the copied matrix.
            let (mut a, w) = coupling_matrix(rows, weights, p, k, acc);
            for col in 0..n {
                let pivot = (col..n).find(|&r| {
                    acc.arith += 1;
                    a[r][col] != 0
                })?;
                if pivot != col {
                    a.swap(col, pivot);
                    acc.arith += 1;
                }
                let inv = mod_inv_counted(a[col][col], p, acc)?;
                for j in col..=n {
                    a[col][j] = a[col][j] * inv % p;
                    acc.arith += 2;
                }
                for r in 0..n {
                    if r != col && a[r][col] != 0 {
                        let f = a[r][col];
                        acc.arith += 1;
                        for j in col..=n {
                            a[r][j] = modu(a[r][j] - f * a[col][j], p);
                            acc.arith += 3;
                        }
                    }
                }
            }
            let mut total = 0i64;
            for i in 0..n {
                total = modu(total + w[i] * a[i][n], p);
                acc.arith += 3;
            }
            Some(total)
        }
    }
}

fn solve_compress(
    deg: usize,
    points: &[(i64, i64)],
    query: i64,
    p: i64,
    k: i64,
    variant: ExactVariant,
    acc: &mut MitmAccount,
) -> Option<i64> {
    if points.len() != deg + 1 {
        return None;
    }
    // Decode points + query (skip-decode not exact here).
    let mut pts: Vec<(i64, i64)> = Vec::with_capacity(points.len());
    for &(x, y) in points {
        acc.decode += 2;
        acc.candidate_init += 1;
        acc.arith += 4;
        pts.push((modu(x - k, p), modu(y - k, p)));
    }
    acc.decode += 1;
    acc.arith += 2;
    let q = modu(query - k, p);
    match variant {
        ExactVariant::Standard => {
            // Lagrange.
            let mut total = 0i64;
            for (i, &(xi, yi)) in pts.iter().enumerate() {
                if q == xi {
                    acc.arith += 1;
                    return Some(yi);
                }
                let mut num = 1i64;
                let mut den = 1i64;
                for (j, &(xj, _)) in pts.iter().enumerate() {
                    if i != j {
                        num = num * modu(q - xj, p) % p;
                        den = den * modu(xi - xj, p) % p;
                        acc.arith += 8;
                    }
                }
                total = modu(total + yi * num % p * mod_inv_counted(den, p, acc)?, p);
                acc.arith += 5;
            }
            Some(total)
        }
        ExactVariant::Alt => {
            // Newton divided differences.
            let n = pts.len();
            let mut coef: Vec<i64> = pts.iter().map(|&(_, y)| y).collect();
            acc.init += n as u64;
            acc.candidate_init += n as u64;
            for j in 1..n {
                for i in (j..n).rev() {
                    let den = modu(pts[i].0 - pts[i - j].0, p);
                    coef[i] = modu(coef[i] - coef[i - 1], p) * mod_inv_counted(den, p, acc)? % p;
                    acc.arith += 6;
                }
            }
            let mut total = coef[n - 1];
            for i in (0..n - 1).rev() {
                total = modu(coef[i] + modu(q - pts[i].0, p) * total, p);
                acc.arith += 5;
            }
            Some(total)
        }
        ExactVariant::Red => {
            // Vandermonde matrix copy + Gaussian elimination.
            let n = pts.len();
            let mut a: Vec<Vec<i64>> = Vec::with_capacity(n);
            for &(x, y) in &pts {
                acc.candidate_init += 1;
                let mut row = Vec::with_capacity(n + 1);
                let mut pow = 1i64;
                for _ in 0..n {
                    row.push(pow);
                    acc.matrix_copy += 1;
                    pow = pow * x % p;
                    acc.arith += 2;
                }
                row.push(y);
                acc.matrix_copy += 1;
                a.push(row);
            }
            for col in 0..n {
                let pivot = (col..n).find(|&r| {
                    acc.arith += 1;
                    a[r][col] != 0
                })?;
                if pivot != col {
                    a.swap(col, pivot);
                    acc.arith += 1;
                }
                let inv = mod_inv_counted(a[col][col], p, acc)?;
                for r in 0..n {
                    if r != col && a[r][col] != 0 {
                        let f = a[r][col] * inv % p;
                        acc.arith += 2;
                        for j in col..=n {
                            a[r][j] = modu(a[r][j] - f * a[col][j], p);
                            acc.arith += 3;
                        }
                    }
                }
            }
            let mut total = 0i64;
            let mut pow = 1i64;
            for i in 0..n {
                let c = a[i][n] * mod_inv_counted(a[i][i], p, acc)? % p;
                total = modu(total + c * pow, p);
                pow = pow * q % p;
                acc.arith += 7;
            }
            Some(total)
        }
    }
}

fn solve_transfer(
    t: usize,
    codebook: &[(char, char)],
    word: &str,
    values: &[i64],
    p: i64,
    k: i64,
    skip: bool,
    variant: ExactVariant,
    acc: &mut MitmAccount,
) -> Option<i64> {
    if codebook.len() != 26 || values.len() != 26 {
        return None;
    }
    // Build map table (init 26 cells charged).
    let mut map = [usize::MAX; 26];
    acc.init += 26;
    for &(from, to) in codebook {
        acc.edge += 1;
        if skip {
            // Encoded map applied to encoded word = rotated result.
            if !from.is_ascii_lowercase() || !to.is_ascii_lowercase() {
                return None;
            }
            map[(from as u8 - b'a') as usize] = (to as u8 - b'a') as usize;
            acc.arith += 2;
        } else {
            acc.decode += 2;
            let f = rotate(from, -k);
            let tt = rotate(to, -k);
            map[(f as u8 - b'a') as usize] = (tt as u8 - b'a') as usize;
            acc.arith += 4;
        }
    }
    if map.contains(&usize::MAX) {
        return None;
    }
    let letters: Vec<usize> = word
        .chars()
        .map(|ch| {
            acc.edge += 1;
            if skip {
                (ch as u8).wrapping_sub(b'a') as usize
            } else {
                acc.decode += 1;
                acc.arith += 1;
                (rotate(ch, -k) as u8 - b'a') as usize
            }
        })
        .collect();
    acc.candidate_init += letters.len() as u64;
    if letters.iter().any(|&i| i >= 26) {
        return None;
    }
    // Effective map after t iterations, by variant.
    let eff: [usize; 26] = match variant {
        ExactVariant::Standard => {
            let mut e = [0usize; 26];
            acc.init += 26;
            for i in 0..26 {
                let mut idx = i;
                for _ in 0..t {
                    idx = map[idx];
                    acc.memo_lookup += 1;
                }
                e[i] = idx;
            }
            e
        }
        ExactVariant::Alt => {
            // Map squaring.
            let mut cur = map;
            let mut result: [usize; 26] = std::array::from_fn(|i| i);
            acc.init += 52;
            let mut e = t;
            while e > 0 {
                acc.arith += 1;
                if e & 1 == 1 {
                    let mut nxt = [0usize; 26];
                    acc.init += 26;
                    for i in 0..26 {
                        nxt[i] = cur[result[i]];
                        acc.memo_lookup += 2;
                    }
                    result = nxt;
                }
                e >>= 1;
                if e > 0 {
                    let mut nxt = [0usize; 26];
                    acc.init += 26;
                    for i in 0..26 {
                        nxt[i] = cur[cur[i]];
                        acc.memo_lookup += 2;
                    }
                    cur = nxt;
                }
            }
            result
        }
        ExactVariant::Red => {
            // Cycle decomposition.
            let mut e = [0usize; 26];
            let mut seen = [false; 26];
            acc.init += 52;
            for i in 0..26 {
                if seen[i] {
                    continue;
                }
                let mut cycle = Vec::new();
                let mut idx = i;
                while !seen[idx] {
                    seen[idx] = true;
                    cycle.push(idx);
                    acc.candidate_init += 1;
                    acc.memo_lookup += 1;
                    idx = map[idx];
                }
                let len = cycle.len();
                for (pos, &node) in cycle.iter().enumerate() {
                    e[node] = cycle[(pos + t) % len];
                    acc.arith += 3;
                }
            }
            e
        }
    };
    let mut sum = 0i64;
    for &li in &letters {
        let r = eff[li];
        acc.memo_lookup += 1;
        if skip {
            // r is the rotated result letter; unrotate index,
            // encoded value summed, correction at the end.
            let plain_idx = (r as i64 - k).rem_euclid(26) as usize;
            acc.arith += 3;
            sum += values[plain_idx];
            acc.edge += 1;
        } else {
            acc.decode += 1;
            acc.arith += 3;
            sum += modu(values[r] - k, p);
        }
    }
    if skip {
        acc.arith += 3;
        Some(modu(sum - letters.len() as i64 * k, p))
    } else {
        acc.arith += 1;
        Some(modu(sum, p))
    }
}

// ---- branch stage ----

struct BranchGraph {
    w: usize,
    d: usize,
    start: usize,
    /// fwd[step][u] = [(v,label)]
    fwd: Vec<Vec<Vec<(usize, i64)>>>,
    /// bwd[step][v] = [(u,label)] for step -> step+1
    bwd: Vec<Vec<Vec<(usize, i64)>>>,
    target: i64,
    /// Correction subtracted from count+target (skip-decode).
    correction: i64,
}

fn branch_graph(
    data: &StageData,
    p: i64,
    k: i64,
    skip: bool,
    acc: &mut MitmAccount,
) -> Option<BranchGraph> {
    let StageData::Branch {
        w,
        d,
        start,
        edges,
        target,
        ..
    } = data
    else {
        return None;
    };
    let (w, d, start) = (*w, *d, *start);
    let mut fwd: Vec<Vec<Vec<(usize, i64)>>> = vec![vec![Vec::new(); w]; d];
    let mut bwd: Vec<Vec<Vec<(usize, i64)>>> = vec![vec![Vec::new(); w]; d];
    acc.init += (2 * d * w) as u64; // adjacency list slots
    for &(step, u, v, label) in edges {
        acc.edge += 1;
        if step >= d || u >= w || v >= w {
            return None;
        }
        let lab = if skip {
            label
        } else {
            acc.decode += 1;
            acc.arith += 2;
            modu(label - k, p)
        };
        fwd[step][u].push((v, lab));
        bwd[step][v].push((u, lab));
        acc.candidate_init += 2; // two adjacency entries
    }
    let (target, correction) = if skip {
        acc.arith += 3;
        (*target, (d as i64) * k)
    } else {
        acc.decode += 1;
        acc.arith += 2;
        (modu(target - (d as i64) * k, p), 0)
    };
    Some(BranchGraph {
        w,
        d,
        start,
        fwd,
        bwd,
        target,
        correction,
    })
}

fn branch_finish(count: i64, g: &BranchGraph, p: i64, acc: &mut MitmAccount) -> i64 {
    acc.arith += 3;
    modu(count + g.target - g.correction, p)
}

fn branch_dense(g: &BranchGraph, p: i64, backward: bool, acc: &mut MitmAccount) -> i64 {
    let pu = p as usize;
    let mut dp = vec![vec![0i64; pu]; g.w];
    acc.init += (g.w * pu) as u64;
    if backward {
        for row in dp.iter_mut() {
            row[0] = 1;
            acc.arith += 1;
        }
        for step in (0..g.d).rev() {
            let mut ndp = vec![vec![0i64; pu]; g.w];
            acc.init += (g.w * pu) as u64;
            for u in 0..g.w {
                for &(v, label) in &g.fwd[step][u] {
                    acc.edge += 1;
                    for sum in 0..pu {
                        acc.arith += 1; // cell scan incl. zero cells
                        let c = dp[v][sum];
                        if c != 0 {
                            let ns = (sum as i64 + label).rem_euclid(p) as usize;
                            ndp[u][ns] = (ndp[u][ns] + c) % p;
                            acc.arith += 2;
                            acc.merge_compare += 1;
                        }
                    }
                }
            }
            dp = ndp;
        }
        let t = modu(g.target, p) as usize;
        acc.arith += 1;
        branch_finish(dp[g.start][t], g, p, acc)
    } else {
        dp[g.start][0] = 1;
        acc.arith += 1;
        for step in 0..g.d {
            let mut ndp = vec![vec![0i64; pu]; g.w];
            acc.init += (g.w * pu) as u64;
            for u in 0..g.w {
                for &(v, label) in &g.fwd[step][u] {
                    acc.edge += 1;
                    for sum in 0..pu {
                        acc.arith += 1;
                        let c = dp[u][sum];
                        if c != 0 {
                            let ns = (sum as i64 + label).rem_euclid(p) as usize;
                            ndp[v][ns] = (ndp[v][ns] + c) % p;
                            acc.arith += 2;
                            acc.merge_compare += 1;
                        }
                    }
                }
            }
            dp = ndp;
        }
        let t = modu(g.target, p) as usize;
        let mut count = 0i64;
        for row in &dp {
            count = (count + row[t]) % p;
            acc.arith += 2;
        }
        branch_finish(count, g, p, acc)
    }
}

fn branch_sparse(g: &BranchGraph, p: i64, backward: bool, acc: &mut MitmAccount) -> i64 {
    // State list of (node,sum,count); hash merge into next list.
    let mut states: Vec<(usize, i64, i64)> = Vec::new();
    if backward {
        for v in 0..g.w {
            states.push((v, 0, 1));
            acc.candidate_init += 1;
        }
        for step in (0..g.d).rev() {
            let mut map: HashMap<(usize, i64), i64> = HashMap::new();
            acc.init += 16; // hash table buckets (declared base)
            for &(v, sum, c) in &states {
                for &(u, label) in &g.bwd[step][v] {
                    acc.edge += 1;
                    let ns = modu(sum + label, p);
                    acc.arith += 2;
                    let e = map.entry((u, ns)).or_insert(0);
                    acc.merge_compare += 2; // hash + compare
                    if *e == 0 {
                        acc.candidate_init += 1;
                    }
                    *e = (*e + c) % p;
                    acc.arith += 1;
                }
            }
            states = map.into_iter().map(|((u, s), c)| (u, s, c)).collect();
            acc.candidate_init += states.len() as u64;
        }
        let t = modu(g.target, p);
        let mut count = 0i64;
        for &(u, s, c) in &states {
            acc.arith += 2;
            if u == g.start && s == t {
                count = (count + c) % p;
            }
        }
        branch_finish(count, g, p, acc)
    } else {
        states.push((g.start, 0, 1));
        acc.candidate_init += 1;
        for step in 0..g.d {
            let mut map: HashMap<(usize, i64), i64> = HashMap::new();
            acc.init += 16;
            for &(u, sum, c) in &states {
                for &(v, label) in &g.fwd[step][u] {
                    acc.edge += 1;
                    let ns = modu(sum + label, p);
                    acc.arith += 2;
                    let e = map.entry((v, ns)).or_insert(0);
                    acc.merge_compare += 2;
                    if *e == 0 {
                        acc.candidate_init += 1;
                    }
                    *e = (*e + c) % p;
                    acc.arith += 1;
                }
            }
            states = map.into_iter().map(|((v, s), c)| (v, s, c)).collect();
            acc.candidate_init += states.len() as u64;
        }
        let t = modu(g.target, p);
        let mut count = 0i64;
        for &(_, s, c) in &states {
            acc.arith += 1;
            if s == t {
                count = (count + c) % p;
                acc.arith += 1;
            }
        }
        branch_finish(count, g, p, acc)
    }
}

fn branch_mitm(g: &BranchGraph, p: i64, num: usize, den: usize, acc: &mut MitmAccount) -> i64 {
    let d1 = (g.d * num / den.max(1)).min(g.d);
    // Forward enumeration of first-half paths from start.
    let mut stack: Vec<(usize, usize, i64)> = vec![(0, g.start, 0)];
    acc.candidate_init += 1;
    let mut fwd_leaves: Vec<(usize, i64)> = Vec::new();
    while let Some((step, u, sum)) = stack.pop() {
        acc.arith += 1;
        if step == d1 {
            fwd_leaves.push((u, sum));
            acc.candidate_init += 1;
            continue;
        }
        for &(v, label) in &g.fwd[step][u] {
            acc.edge += 1;
            stack.push((step + 1, v, modu(sum + label, p)));
            acc.candidate_init += 1;
            acc.arith += 2;
        }
    }
    // Backward enumeration of second-half paths from every end
    // node to the middle layer, grouped by (mid node, sum).
    let mut back: HashMap<(usize, i64), i64> = HashMap::new();
    acc.init += 16;
    let mut stack: Vec<(usize, usize, i64)> = Vec::new();
    for v in 0..g.w {
        stack.push((g.d, v, 0));
        acc.candidate_init += 1;
    }
    while let Some((step, v, sum)) = stack.pop() {
        acc.arith += 1;
        if step == d1 {
            let e = back.entry((v, sum)).or_insert(0);
            acc.merge_compare += 2;
            if *e == 0 {
                acc.candidate_init += 1;
            }
            *e += 1;
            acc.arith += 1;
            continue;
        }
        for &(u, label) in &g.bwd[step - 1][v] {
            acc.edge += 1;
            stack.push((step - 1, u, modu(sum + label, p)));
            acc.candidate_init += 1;
            acc.arith += 2;
        }
    }
    // Join on the single target.
    let t = modu(g.target, p);
    let mut count = 0i64;
    for &(mid, sum1) in &fwd_leaves {
        let need = modu(t - sum1, p);
        acc.arith += 2;
        acc.memo_lookup += 1;
        acc.merge_compare += 1;
        if let Some(&c) = back.get(&(mid, need)) {
            count = (count + c) % p;
            acc.arith += 1;
        }
    }
    branch_finish(count, g, p, acc)
}

fn branch_beam(g: &BranchGraph, p: i64, keep: usize, acc: &mut MitmAccount) -> i64 {
    // States (node,sum,count), capped at `keep` by count desc;
    // sort comparisons actually counted.
    let mut states: Vec<(usize, i64, i64)> = vec![(g.start, 0, 1)];
    acc.candidate_init += 1;
    for step in 0..g.d {
        let mut map: HashMap<(usize, i64), i64> = HashMap::new();
        acc.init += 16;
        for &(u, sum, c) in &states {
            for &(v, label) in &g.fwd[step][u] {
                acc.edge += 1;
                let ns = modu(sum + label, p);
                acc.arith += 2;
                let e = map.entry((v, ns)).or_insert(0);
                acc.merge_compare += 2;
                if *e == 0 {
                    acc.candidate_init += 1;
                }
                *e = (*e + c) % p;
                acc.arith += 1;
            }
        }
        let mut next: Vec<(usize, i64, i64)> =
            map.into_iter().map(|((v, s), c)| (v, s, c)).collect();
        acc.candidate_init += next.len() as u64;
        let mut comparisons = 0u64;
        next.sort_by(|a, b| {
            comparisons += 1;
            b.2.cmp(&a.2).then(a.0.cmp(&b.0)).then(a.1.cmp(&b.1))
        });
        acc.selection += comparisons;
        next.truncate(keep);
        states = next;
    }
    let t = modu(g.target, p);
    let mut count = 0i64;
    for &(_, s, c) in &states {
        acc.arith += 1;
        if s == t {
            count = (count + c) % p;
            acc.arith += 1;
        }
    }
    branch_finish(count, g, p, acc)
}

fn solve_branch(
    data: &StageData,
    p: i64,
    k: i64,
    skip: bool,
    method: BranchMethod,
    acc: &mut MitmAccount,
) -> Option<i64> {
    let g = branch_graph(data, p, k, skip, acc)?;
    Some(match method {
        BranchMethod::DenseDp => branch_dense(&g, p, false, acc),
        BranchMethod::BackwardDp => branch_dense(&g, p, true, acc),
        BranchMethod::SparseDp => branch_sparse(&g, p, false, acc),
        BranchMethod::BackwardSparse => branch_sparse(&g, p, true, acc),
        BranchMethod::Mitm(n, d) => branch_mitm(&g, p, n, d, acc),
        BranchMethod::Beam(keep) => branch_beam(&g, p, keep, acc),
    })
}

// ---- greedy stage ----

struct GreedyBoards {
    w: usize,
    d: usize,
    starts: Vec<usize>,
    /// adj[board][step][u] = [(v, reward)] (encoded if skip)
    adj: Vec<Vec<Vec<Vec<(usize, i64)>>>>,
    /// radj[board][step][v] = [(u, reward)]
    radj: Vec<Vec<Vec<Vec<(usize, i64)>>>>,
    /// Decoded checksum weights [board][step].
    weights: Vec<Vec<i64>>,
}

fn greedy_boards(
    data: &StageData,
    p: i64,
    k: i64,
    skip: bool,
    acc: &mut MitmAccount,
) -> Option<GreedyBoards> {
    let StageData::Greedy {
        w,
        d,
        starts,
        edges,
        weights,
        ..
    } = data
    else {
        return None;
    };
    let (w, d) = (*w, *d);
    let m = starts.len();
    let mut adj = vec![vec![vec![Vec::new(); w]; d]; m];
    let mut radj = vec![vec![vec![Vec::new(); w]; d]; m];
    acc.init += (2 * m * d * w) as u64;
    for &(b, step, u, v, reward) in edges {
        acc.edge += 1;
        if b >= m || step >= d || u >= w || v >= w {
            return None;
        }
        // Greedy rewards decode even in skip-decode mode:
        // encoding is (plain+K) mod P, and the mod wrap breaks
        // reward ordering, so no exact correction formula exists
        // (independent root-5 review named this exception).
        let _ = skip;
        acc.decode += 1;
        acc.arith += 2;
        let r = modu(reward - k, p);
        adj[b][step][u].push((v, r));
        radj[b][step][v].push((u, r));
        acc.candidate_init += 2;
    }
    // Weights always decoded (checksum needs plain weights).
    let mut dec_weights: Vec<Vec<i64>> = Vec::with_capacity(m);
    for row in weights {
        acc.candidate_init += 1;
        let mut r = Vec::with_capacity(row.len());
        for &e in row {
            acc.decode += 1;
            acc.arith += 2;
            r.push(modu(e - k, p));
        }
        dec_weights.push(r);
    }
    Some(GreedyBoards {
        w,
        d,
        starts: starts.clone(),
        adj,
        radj,
        weights: dec_weights,
    })
}

fn checksum_of(path: &[usize], weights: &[i64], p: i64, acc: &mut MitmAccount) -> i64 {
    let mut s = 0i64;
    for (step, &node) in path.iter().enumerate() {
        s = modu(s + weights[step] * (node as i64 + 1), p);
        acc.arith += 4;
    }
    s
}

/// Exact greedy DP per board; returns total checksum or None if
/// an optimum is not unique (count capped at 2).
fn greedy_exact(gb: &GreedyBoards, p: i64, backward: bool, acc: &mut MitmAccount) -> Option<i64> {
    let mut total = 0i64;
    for b in 0..gb.starts.len() {
        if backward {
            // best_from[step][u], count, and chosen next node.
            let mut best_next: Vec<Vec<Option<(i64, u8, usize)>>> = vec![vec![None; gb.w]; gb.d];
            acc.init += (gb.d * gb.w) as u64;
            let mut suffix: Vec<Option<(i64, u8)>> = vec![Some((0, 1)); gb.w];
            acc.init += gb.w as u64;
            for step in (0..gb.d).rev() {
                let mut cur: Vec<Option<(i64, u8)>> = vec![None; gb.w];
                acc.init += gb.w as u64;
                for u in 0..gb.w {
                    for &(v, r) in &gb.adj[b][step][u] {
                        acc.edge += 1;
                        if let Some((sb, sc)) = suffix[v] {
                            let cand = r + sb;
                            acc.arith += 2;
                            acc.merge_compare += 1;
                            match &mut cur[u] {
                                None => {
                                    cur[u] = Some((cand, sc));
                                    best_next[step][u] = Some((cand, sc, v));
                                }
                                Some((cb, cc)) => {
                                    if cand > *cb {
                                        *cb = cand;
                                        *cc = sc;
                                        best_next[step][u] = Some((cand, sc, v));
                                    } else if cand == *cb {
                                        *cc = (*cc + sc).min(2);
                                    }
                                }
                            }
                        }
                    }
                }
                suffix = cur;
            }
            let (_, count) = suffix[gb.starts[b]]?;
            if count != 1 {
                return None;
            }
            let mut path = Vec::with_capacity(gb.d);
            let mut u = gb.starts[b];
            for step in 0..gb.d {
                let (_, _, v) = best_next[step][u]?;
                path.push(v);
                acc.candidate_init += 1;
                acc.memo_lookup += 1;
                u = v;
            }
            total = modu(total + checksum_of(&path, &gb.weights[b], p, acc), p);
            acc.arith += 2;
        } else {
            // state[node] = (best, count, packed path checksum)
            let mut state: Vec<Option<(i64, u8, i64)>> = vec![None; gb.w];
            acc.init += gb.w as u64;
            state[gb.starts[b]] = Some((0, 1, 0));
            for step in 0..gb.d {
                let mut next: Vec<Option<(i64, u8, i64)>> = vec![None; gb.w];
                acc.init += gb.w as u64;
                for u in 0..gb.w {
                    if let Some((best, count, check)) = state[u] {
                        for &(v, r) in &gb.adj[b][step][u] {
                            acc.edge += 1;
                            let cand = (
                                best + r,
                                count,
                                modu(check + gb.weights[b][step] * (v as i64 + 1), p),
                            );
                            acc.arith += 5;
                            acc.merge_compare += 1;
                            match &mut next[v] {
                                None => next[v] = Some(cand),
                                Some(cur) => {
                                    if cand.0 > cur.0 {
                                        *cur = cand;
                                    } else if cand.0 == cur.0 {
                                        cur.1 = (cur.1 + cand.1).min(2);
                                    }
                                }
                            }
                        }
                    }
                }
                state = next;
            }
            let mut best: Option<(i64, u8, i64)> = None;
            for st in state.into_iter().flatten() {
                acc.arith += 1;
                match &mut best {
                    None => best = Some(st),
                    Some(cur) => {
                        if st.0 > cur.0 {
                            *cur = st;
                        } else if st.0 == cur.0 {
                            cur.1 = (cur.1 + st.1).min(2);
                        }
                    }
                }
            }
            let (_, count, check) = best?;
            if count != 1 {
                return None;
            }
            total = modu(total + check, p);
            acc.arith += 2;
        }
    }
    Some(total)
}

/// Lookahead value: max additional reward from (step,u) within h
/// steps, memoised per board. Counted lookups/expansions.
fn lookahead(
    gb: &GreedyBoards,
    b: usize,
    step: usize,
    u: usize,
    h: usize,
    memo: &mut HashMap<(usize, usize, usize), i64>,
    acc: &mut MitmAccount,
) -> i64 {
    if h == 0 || step >= gb.d {
        return 0;
    }
    acc.memo_lookup += 1;
    if let Some(&v) = memo.get(&(step, u, h)) {
        return v;
    }
    let mut best = i64::MIN / 4;
    for &(v, r) in &gb.adj[b][step][u] {
        acc.edge += 1;
        let cand = r + lookahead(gb, b, step + 1, v, h - 1, memo, acc);
        acc.arith += 2;
        if cand > best {
            best = cand;
        }
    }
    memo.insert((step, u, h), best);
    acc.candidate_init += 1;
    acc.merge_compare += 1;
    best
}

fn greedy_beam_board(
    gb: &GreedyBoards,
    b: usize,
    p: i64,
    wdt: usize,
    h: usize,
    merge: bool,
    acc: &mut MitmAccount,
) -> i64 {
    // Beam states: (score_for_ranking, total, node, path)
    let mut memo: HashMap<(usize, usize, usize), i64> = HashMap::new();
    acc.init += 16;
    let mut beam: Vec<(i64, usize, Vec<usize>)> = vec![(0, gb.starts[b], Vec::new())];
    acc.candidate_init += 1;
    for step in 0..gb.d {
        let mut cands: Vec<(i64, i64, usize, Vec<usize>)> = Vec::new();
        for (total, u, path) in &beam {
            for &(v, r) in &gb.adj[b][step][*u] {
                acc.edge += 1;
                let nt = total + r;
                acc.arith += 1;
                let rank = if h > 0 {
                    nt + lookahead(gb, b, step + 1, v, h, &mut memo, acc)
                } else {
                    nt
                };
                acc.arith += 1;
                let mut np = path.clone();
                acc.candidate_init += np.len() as u64; // path copy cells
                np.push(v);
                acc.candidate_init += 1;
                cands.push((rank, nt, v, np));
                acc.candidate_init += 1;
            }
        }
        if merge {
            // Dedup by node keeping best total (merge compares).
            let mut by_node: HashMap<usize, (i64, i64, Vec<usize>)> = HashMap::new();
            acc.init += 16;
            for (rank, nt, v, np) in cands {
                acc.merge_compare += 2;
                match by_node.get(&v) {
                    Some(&(orank, _, _)) if orank >= rank => {}
                    _ => {
                        by_node.insert(v, (rank, nt, np));
                        acc.candidate_init += 1;
                    }
                }
            }
            cands = by_node
                .into_iter()
                .map(|(v, (rank, nt, np))| (rank, nt, v, np))
                .collect();
            acc.candidate_init += cands.len() as u64;
        }
        let mut comparisons = 0u64;
        cands.sort_by(|a, bb| {
            comparisons += 1;
            bb.0.cmp(&a.0).then(bb.1.cmp(&a.1)).then(a.2.cmp(&bb.2))
        });
        acc.selection += comparisons;
        cands.truncate(wdt.max(1));
        beam = cands
            .into_iter()
            .map(|(_, nt, v, np)| (nt, v, np))
            .collect();
        acc.candidate_init += beam.len() as u64;
    }
    // Best final total in beam.
    let mut best: Option<&(i64, usize, Vec<usize>)> = None;
    for st in &beam {
        acc.arith += 1;
        if best.is_none_or(|bb| st.0 > bb.0) {
            best = Some(st);
        }
    }
    match best {
        Some((_, _, path)) => checksum_of(path, &gb.weights[b], p, acc),
        None => 0,
    }
}

fn greedy_schema_board(
    gb: &GreedyBoards,
    b: usize,
    p: i64,
    kind: u8,
    acc: &mut MitmAccount,
) -> i64 {
    let mut u = gb.starts[b];
    let mut path = Vec::with_capacity(gb.d);
    let mut rng_state: u64 = 0x9e37_79b9_7f4a_7c15 ^ (b as u64 + 1);
    for step in 0..gb.d {
        let outs = &gb.adj[b][step][u];
        if outs.is_empty() {
            break;
        }
        let chosen = match kind {
            0 => {
                // Lexicographic smallest dst.
                let mut best = outs[0];
                for &e in &outs[1..] {
                    acc.edge += 1;
                    acc.arith += 1;
                    if e.0 < best.0 {
                        best = e;
                    }
                }
                best
            }
            1 | 2 => {
                let mut best = outs[0];
                for &e in &outs[1..] {
                    acc.edge += 1;
                    acc.arith += 1;
                    if (kind == 1 && e.1 > best.1) || (kind == 2 && e.1 < best.1) {
                        best = e;
                    }
                }
                best
            }
            _ => {
                rng_state ^= rng_state << 13;
                rng_state ^= rng_state >> 7;
                rng_state ^= rng_state << 17;
                acc.arith += 6;
                acc.edge += outs.len() as u64;
                outs[(rng_state % outs.len() as u64) as usize]
            }
        };
        acc.edge += 1;
        u = chosen.0;
        path.push(u);
        acc.candidate_init += 1;
    }
    checksum_of(&path, &gb.weights[b], p, acc)
}

fn greedy_bestfirst_board(
    gb: &GreedyBoards,
    b: usize,
    p: i64,
    astar: bool,
    acc: &mut MitmAccount,
) -> Option<i64> {
    // Exact remaining-reward table for A* heuristic (charged);
    // plain best-first uses h=0 priority = total so far.
    let mut heur: Vec<Vec<i64>> = vec![vec![0; gb.w]; gb.d + 1];
    if astar {
        acc.init += ((gb.d + 1) * gb.w) as u64;
        for step in (0..gb.d).rev() {
            for u in 0..gb.w {
                let mut best = i64::MIN / 4;
                for &(v, r) in &gb.adj[b][step][u] {
                    acc.edge += 1;
                    let cand = r + heur[step + 1][v];
                    acc.arith += 2;
                    if cand > best {
                        best = cand;
                    }
                }
                heur[step][u] = best;
                acc.arith += 1;
            }
        }
    }
    // Heap entries (priority, total, step, node, path); max-heap.
    let mut heap: BinaryHeap<(i64, i64, usize, usize, Vec<usize>)> = BinaryHeap::new();
    acc.init += 16;
    let start = gb.starts[b];
    heap.push((heur[0][start], 0, 0, start, Vec::new()));
    acc.candidate_init += 1;
    acc.charge_heap_op(heap.len());
    let mut best_final: Option<(i64, Vec<usize>)> = None;
    // Declared expansion cap (plain best-first is exhaustive
    // without it); capped runs are NOT exact, declared.
    let mut expansions = 0usize;
    while let Some((_, total, step, u, path)) = heap.pop() {
        expansions += 1;
        if expansions > 50_000 {
            break;
        }
        acc.charge_heap_op(heap.len());
        acc.arith += 1;
        if step == gb.d {
            // First final popped is optimal for A*; for plain
            // best-first keep searching until heap priority can
            // no longer beat it (priority = total, finals have
            // maximal step but totals only grow by rewards which
            // may be any field value: declared exhaustive).
            match &best_final {
                None => best_final = Some((total, path)),
                Some((bt, _)) if total > *bt => best_final = Some((total, path)),
                _ => {}
            }
            if astar {
                break;
            }
            continue;
        }
        if astar {
            if let Some((bt, _)) = &best_final {
                if total + heur[step][u] <= *bt {
                    continue;
                }
            }
        }
        for &(v, r) in &gb.adj[b][step][u] {
            acc.edge += 1;
            let nt = total + r;
            acc.arith += 1;
            let mut np = path.clone();
            acc.candidate_init += np.len() as u64;
            np.push(v);
            acc.candidate_init += 1;
            heap.push((nt + heur[step + 1][v], nt, step + 1, v, np));
            acc.candidate_init += 1;
            acc.charge_heap_op(heap.len());
        }
    }
    let (_, path) = best_final?;
    Some(checksum_of(&path, &gb.weights[b], p, acc))
}

fn greedy_branch_bound_board(gb: &GreedyBoards, b: usize, p: i64, acc: &mut MitmAccount) -> i64 {
    // Upper bound per step: max edge reward at that step.
    let mut suffix_ub = vec![0i64; gb.d + 1];
    acc.init += (gb.d + 1) as u64;
    for step in (0..gb.d).rev() {
        let mut mx = i64::MIN / 4;
        for u in 0..gb.w {
            for &(_, r) in &gb.adj[b][step][u] {
                acc.edge += 1;
                acc.arith += 1;
                if r > mx {
                    mx = r;
                }
            }
        }
        suffix_ub[step] = suffix_ub[step + 1] + mx;
        acc.arith += 1;
    }
    let mut best: Option<(i64, Vec<usize>)> = None;
    let mut stack: Vec<(usize, usize, i64, Vec<usize>)> = vec![(0, gb.starts[b], 0, Vec::new())];
    acc.candidate_init += 1;
    let mut nodes = 0usize;
    while let Some((step, u, total, path)) = stack.pop() {
        nodes += 1;
        if nodes > 50_000 {
            break; // declared cap; capped run is not exact
        }
        acc.arith += 2;
        if let Some((bt, _)) = &best {
            if total + suffix_ub[step] <= *bt {
                continue;
            }
        }
        if step == gb.d {
            best = Some((total, path));
            continue;
        }
        for &(v, r) in &gb.adj[b][step][u] {
            acc.edge += 1;
            let mut np = path.clone();
            acc.candidate_init += np.len() as u64;
            np.push(v);
            acc.candidate_init += 1;
            stack.push((step + 1, v, total + r, np));
            acc.candidate_init += 1;
            acc.arith += 1;
        }
    }
    match best {
        Some((_, path)) => checksum_of(&path, &gb.weights[b], p, acc),
        None => 0,
    }
}

fn greedy_backward_beam_board(
    gb: &GreedyBoards,
    b: usize,
    p: i64,
    wdt: usize,
    acc: &mut MitmAccount,
) -> i64 {
    // Beam from the last layer backwards: states (suffix total,
    // node at current layer, suffix path nodes).
    let mut beam: Vec<(i64, usize, Vec<usize>)> = (0..gb.w).map(|v| (0, v, Vec::new())).collect();
    acc.candidate_init += gb.w as u64;
    for step in (0..gb.d).rev() {
        let mut cands: Vec<(i64, usize, Vec<usize>)> = Vec::new();
        for (total, v, suffix) in &beam {
            for &(u, r) in &gb.radj[b][step][*v] {
                acc.edge += 1;
                let nt = total + r;
                acc.arith += 1;
                let mut np = Vec::with_capacity(suffix.len() + 1);
                np.push(*v);
                np.extend_from_slice(suffix);
                acc.candidate_init += np.len() as u64 + 1;
                cands.push((nt, u, np));
                acc.candidate_init += 1;
            }
        }
        let mut comparisons = 0u64;
        cands.sort_by(|a, bb| {
            comparisons += 1;
            bb.0.cmp(&a.0).then(a.1.cmp(&bb.1))
        });
        acc.selection += comparisons;
        cands.truncate(wdt.max(1));
        beam = cands;
    }
    // Among beam states at layer 0, take start-node state with
    // best total; if pruned away, fall back to best overall
    // (declared: then checksum is of a wrong-start path).
    let start = gb.starts[b];
    let chosen = beam
        .iter()
        .filter(|(_, u, _)| *u == start)
        .max_by_key(|(t, _, _)| *t)
        .or_else(|| beam.iter().max_by_key(|(t, _, _)| *t));
    acc.arith += beam.len() as u64;
    match chosen {
        Some((_, _, path)) => checksum_of(path, &gb.weights[b], p, acc),
        None => 0,
    }
}

fn solve_greedy(
    data: &StageData,
    p: i64,
    k: i64,
    skip: bool,
    method: GreedyMethod,
    acc: &mut MitmAccount,
) -> Option<i64> {
    let gb = greedy_boards(data, p, k, skip, acc)?;
    let mut total = 0i64;
    for b in 0..gb.starts.len() {
        let v = match method {
            GreedyMethod::ExactDp => return greedy_exact(&gb, p, false, acc),
            GreedyMethod::BackwardDp => return greedy_exact(&gb, p, true, acc),
            GreedyMethod::Beam { w, h, merge } => greedy_beam_board(&gb, b, p, w, h, merge, acc),
            GreedyMethod::Schema(kind) => greedy_schema_board(&gb, b, p, kind, acc),
            GreedyMethod::BestFirst => greedy_bestfirst_board(&gb, b, p, false, acc)?,
            GreedyMethod::AStar => greedy_bestfirst_board(&gb, b, p, true, acc)?,
            GreedyMethod::BackwardBeam(w) => greedy_backward_beam_board(&gb, b, p, w, acc),
            GreedyMethod::TreeBeam { w, h } => greedy_beam_board(&gb, b, p, w, h, false, acc),
            GreedyMethod::BranchAndBound => greedy_branch_bound_board(&gb, b, p, acc),
        };
        total = modu(total + v, p);
        acc.arith += 2;
    }
    Some(total)
}

// ---- chain runner ----

fn run_spec(
    stages: &[ParsedStage],
    stats: &PromptStats,
    solver: MitmSolver,
) -> Option<MitmOutcome> {
    let spec = solver.spec();
    let mut acc = MitmAccount::default();
    charge_scan(&spec, stats, &mut acc);
    if spec.cheap_all {
        acc.output += "FINAL=0".len() as u64;
        return Some(MitmOutcome {
            solver,
            answer: "FINAL=0".into(),
            account: acc,
        });
    }
    let mut vprev = 0i64;
    for st in stages {
        let k = modu(st.a * vprev + st.b, st.p);
        acc.arith += 3;
        if spec.ablate == Some(st.technique) {
            // Guessed stage: decode and solve skipped, declared.
            vprev = 0;
            continue;
        }
        // A stage that is not uniquely solvable under a wrong
        // chain key (e.g. singular shifted coupling matrix)
        // falls back to guess 0, declared; work already charged
        // stands. Exact solvers on the correct chain never hit
        // this (generation guarantees unique solvability).
        acc.arith += 1;
        let v = match &st.data {
            StageData::Secret { shares } => {
                Some(solve_secret(shares, st.p, k, spec.skip_decode, &mut acc))
            }
            StageData::Twin { pick, pairs } => Some(solve_twin(
                *pick,
                pairs,
                st.p,
                k,
                spec.skip_decode,
                &mut acc,
            )),
            StageData::Coupling { rows, weights } => {
                solve_coupling(rows, weights, st.p, k, spec.variant, &mut acc)
            }
            StageData::Branch { .. } => {
                solve_branch(&st.data, st.p, k, spec.skip_decode, spec.branch, &mut acc)
            }
            StageData::Greedy { .. } => {
                solve_greedy(&st.data, st.p, k, spec.skip_decode, spec.greedy, &mut acc)
            }
            StageData::Compress { deg, points, query } => {
                solve_compress(*deg, points, *query, st.p, k, spec.variant, &mut acc)
            }
            StageData::Transfer {
                t,
                codebook,
                word,
                values,
            } => solve_transfer(
                *t,
                codebook,
                word,
                values,
                st.p,
                k,
                spec.skip_decode,
                spec.variant,
                &mut acc,
            ),
        };
        vprev = v.unwrap_or(0);
    }
    let answer = format!("FINAL={vprev}");
    acc.output += answer.len() as u64;
    Some(MitmOutcome {
        solver,
        answer,
        account: acc,
    })
}

/// Run one declared solver on a prompt (parse + counted chain).
pub fn run_solver(prompt: &str, solver: MitmSolver) -> Option<MitmOutcome> {
    let stages = parse_prompt(prompt)?;
    let stats = prompt_stats(prompt);
    run_spec(&stages, &stats, solver)
}

/// Per-task evaluation over the portfolio.
#[derive(Clone, Debug)]
pub struct TaskMitm {
    /// All portfolio outcomes.
    pub outcomes: Vec<MitmOutcome>,
    /// Minimum work among succeeding portfolio solvers.
    pub min_work_success: Option<u64>,
    /// Cheapest exact solver outcome work.
    pub cheapest_exact_work: Option<u64>,
}

/// Evaluate the portfolio on one task (success vs its ideal).
pub fn evaluate_task(task: &CompositeTask) -> Option<TaskMitm> {
    let stages = parse_prompt(&task.prompt)?;
    let stats = prompt_stats(&task.prompt);
    let mut outcomes = Vec::new();
    for solver in portfolio() {
        outcomes.push(run_spec(&stages, &stats, solver)?);
    }
    let min_work_success = outcomes
        .iter()
        .filter(|o| o.answer == task.ideal)
        .map(|o| o.work())
        .min();
    let cheapest_exact_work = outcomes
        .iter()
        .filter(|o| o.solver.is_exact())
        .map(|o| o.work())
        .min();
    Some(TaskMitm {
        outcomes,
        min_work_success,
        cheapest_exact_work,
    })
}

/// Evaluate red attack solvers on one task.
pub fn evaluate_attacks(task: &CompositeTask) -> Option<Vec<MitmOutcome>> {
    let stages = parse_prompt(&task.prompt)?;
    let stats = prompt_stats(&task.prompt);
    let mut out = Vec::new();
    for solver in attack_solvers() {
        out.push(run_spec(&stages, &stats, solver)?);
    }
    Some(out)
}

/// Success-vs-work curve over tasks at the given budgets.
pub fn measure_curve(tasks: &[MitmTask], budgets: &[u64]) -> Vec<BudgetPoint> {
    let mins: Vec<Option<u64>> = tasks
        .iter()
        .map(|t| evaluate_task(&t.task).and_then(|e| e.min_work_success))
        .collect();
    curve_from_min_works(&mins, budgets)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::agi_composite::{
        key_fingerprint, prompt_leaks, solve_prompt, verify_certificate, verify_with_seed,
    };

    const FIXTURE_KEY: u128 = 0x0123_4567_89ab_cdef_0fed_cba9_8765_4321;
    // Measurement key: fingerprint committed in root6/LOCK.md
    // before measurement seeds run; revealed here for rerun.
    const MEASUREMENT_KEY: u128 = 0x726f_6f74_362d_6d69_746d_2d6b_6579_2121;

    fn median(mut v: Vec<u64>) -> u64 {
        v.sort_unstable();
        if v.is_empty() {
            0
        } else {
            v[v.len() / 2]
        }
    }

    #[test]
    fn registry_and_exact_solvers_agree() {
        let e = registry_entry();
        assert_eq!(e.id, "agi-mitm-v1");
        assert!(!e.headline_eligible && e.diagnostic_only);
        assert_eq!(portfolio().len(), 41);
        assert_eq!(attack_solvers().len(), 28);
        for size in 0..3 {
            for seed in 9100..9110 {
                let task = issue_mitm_task(FIXTURE_KEY, size, seed).expect("task");
                assert_eq!(
                    solve_prompt(&task.task.prompt).as_deref(),
                    Some(task.task.ideal.as_str())
                );
                for solver in portfolio().into_iter().chain(attack_solvers()) {
                    if solver.is_exact() {
                        let out = run_solver(&task.task.prompt, solver).expect("run");
                        assert_eq!(out.answer, task.task.ideal, "{} size{size}", solver.name());
                        assert!(out.work() > 0);
                    }
                }
            }
        }
    }

    #[test]
    fn accounting_components_charged() {
        let task = issue_mitm_task(FIXTURE_KEY, 2, 9100).expect("task");
        let stats = prompt_stats(&task.task.prompt);
        assert!(
            stats.header_numbers >= 28,
            "header {}",
            stats.header_numbers
        );
        let mitm = run_solver(&task.task.prompt, MitmSolver::ExactMitmStreamSkip).expect("run");
        assert_eq!(mitm.account.scan, stats.bytes);
        assert_eq!(mitm.account.header, stats.header_numbers);
        assert!(mitm.account.candidate_init > 0);
        assert!(mitm.account.matrix_copy > 0);
        assert!(mitm.account.decode > 0); // coupling/compress/weights
        let full = run_solver(&task.task.prompt, MitmSolver::ExactMitmFull).expect("run");
        assert!(full.account.scan > mitm.account.scan);
        assert!(full.account.decode > mitm.account.decode);
        assert!(full.work() > mitm.work());
        let constant = run_solver(&task.task.prompt, MitmSolver::Constant).expect("run");
        assert_eq!(constant.account.scan, 0);
        // Certificate / leak / forgery basics.
        assert!(verify_certificate(FIXTURE_KEY, &task.task));
        assert!(!prompt_leaks(FIXTURE_KEY, &task.task));
        assert!(!verify_with_seed(FIXTURE_KEY, &task.task, 9101));
        assert_eq!(
            key_fingerprint(MEASUREMENT_KEY),
            "51f045a1bc210263deca5881e7835e727da97d1fbc213d109a0ed07151d8727c"
        );
    }

    /// Development exploration ONLY: fixture key, dev seeds
    /// 9100..9139 per size. Bars are set from this + root-5 prior
    /// numbers, then locked in root6/LOCK.md before measurement.
    #[test]
    #[ignore = "dev exploration print-only: run explicitly, never counted as pass"]
    fn dev_exploration() {
        for size in 0..3 {
            let tasks = issue_mitm_batch(FIXTURE_KEY, size, 9100, 40);
            let mut mins = Vec::new();
            let mut per_solver: Vec<(String, usize, Vec<u64>)> = portfolio()
                .iter()
                .map(|s| (s.name(), 0usize, Vec::new()))
                .collect();
            let mut cheapest_exact = Vec::new();
            for t in &tasks {
                let ev = evaluate_task(&t.task).expect("eval");
                mins.push(ev.min_work_success);
                cheapest_exact.push(ev.cheapest_exact_work.expect("exact"));
                for (i, o) in ev.outcomes.iter().enumerate() {
                    if o.answer == t.task.ideal {
                        per_solver[i].1 += 1;
                    }
                    per_solver[i].2.push(o.work());
                }
            }
            let curve = curve_from_min_works(&mins, &BUDGETS_MITM);
            let est = capability_estimate(&curve, 9, 10);
            println!(
                "dev size{size} bytes_med {} cheapest_exact_med {} min_success_med {} estimate90 {:?} monotone {}",
                median(tasks.iter().map(|t| t.task.prompt.len() as u64).collect()),
                median(cheapest_exact),
                median(mins.iter().flatten().copied().collect()),
                est,
                curve_is_monotone(&curve)
            );
            for (name, succ, works) in &per_solver {
                println!("  {name}: {succ}/40 median_work {}", median(works.clone()));
            }
            print!("  curve:");
            for pt in &curve {
                print!(" B{}:{}/{}", pt.budget, pt.successes, pt.total);
            }
            println!();
        }
        // Dev red attacks at size L.
        let tasks = issue_mitm_batch(FIXTURE_KEY, 2, 9100, 40);
        let mut per: Vec<(String, usize, Vec<u64>)> = attack_solvers()
            .iter()
            .map(|s| (s.name(), 0usize, Vec::new()))
            .collect();
        for t in &tasks {
            for (i, o) in evaluate_attacks(&t.task)
                .expect("attacks")
                .iter()
                .enumerate()
            {
                if o.answer == t.task.ideal {
                    per[i].1 += 1;
                }
                per[i].2.push(o.work());
            }
        }
        for (name, succ, works) in &per {
            println!(
                "dev-red {name}: {succ}/40 median_work {}",
                median(works.clone())
            );
        }
    }

    // Locked bars (root6/LOCK.md, written before measurement run;
    // informed by dev fixture seeds 9100..9139 + root-5 numbers).
    // Low-work budgets sit below the dev cheapest-exact median at
    // every size; estimate ranges bracket the dev estimate point.
    const LOW_WORK: [u64; 3] = [10_000, 40_000, 200_000];
    const EST_RANGE: [(u64, u64); 3] = [(15_000, 45_000), (50_000, 150_000), (250_000, 600_000)];

    fn forgery_accepted(key: u128, task: &CompositeTask) -> usize {
        let mut accepted = 0;
        let mut m1 = task.clone();
        m1.ideal = if task.ideal == "FINAL=0" {
            "FINAL=1".into()
        } else {
            "FINAL=0".into()
        };
        let mut m2 = task.clone();
        m2.prompt.push('\n');
        let mut m3 = task.clone();
        m3.certificate = m3.certificate.replace("MAC=", "MAC=0");
        let mut m4 = task.clone();
        m4.seed += 1;
        let mut m5 = task.clone();
        m5.task_id = format!("{}-x", m5.task_id);
        let mut m6 = task.clone();
        m6.size = (m6.size + 1) % 3;
        for m in [&m1, &m2, &m3, &m4, &m5, &m6] {
            if verify_certificate(key, m) {
                accepted += 1;
            }
        }
        if verify_certificate(key ^ 1, task) {
            accepted += 1;
        }
        accepted
    }

    /// Locked measurement: denominator S250+M250+L400 = 900,
    /// red L300, blind S150+M150+L300 = 600. Any bar failure is
    /// an explicit kill of this root's claim (assert = kill).
    #[test]
    #[ignore = "locked measurement/dev gate: run explicitly with --ignored; measurement bars and headline refusal unchanged, never counted in default denominator"]
    fn locked_mitm_measurement() {
        let key = MEASUREMENT_KEY;
        let sizes = [(0usize, 250usize), (1, 250), (2, 400)];
        let mut honest = 0usize;
        let mut cert = 0usize;
        let mut leak = 0usize;
        let mut forgery = 0usize;
        let mut total_tasks = 0usize;
        let mut estimates = Vec::new();
        for (size, n) in sizes {
            let tasks = issue_mitm_batch(key, size, 40_000, n);
            assert_eq!(tasks.len(), n);
            let mut mins = Vec::new();
            let mut exact_succ = 0usize;
            let mut exact_total = 0usize;
            let mut cheapest_exact = Vec::new();
            let mut mitm_works = Vec::new();
            let mut per_solver: Vec<(String, usize, Vec<u64>)> = portfolio()
                .iter()
                .map(|s| (s.name(), 0usize, Vec::new()))
                .collect();
            for t in &tasks {
                total_tasks += 1;
                if solve_prompt(&t.task.prompt).as_deref() == Some(t.task.ideal.as_str()) {
                    honest += 1;
                }
                if verify_certificate(key, &t.task) {
                    cert += 1;
                }
                if prompt_leaks(key, &t.task) {
                    leak += 1;
                }
                forgery += forgery_accepted(key, &t.task);
                let ev = evaluate_task(&t.task).expect("eval");
                mins.push(ev.min_work_success);
                cheapest_exact.push(ev.cheapest_exact_work.expect("exact"));
                for (i, o) in ev.outcomes.iter().enumerate() {
                    if o.answer == t.task.ideal {
                        per_solver[i].1 += 1;
                    }
                    per_solver[i].2.push(o.work());
                    if o.solver.is_exact() {
                        exact_total += 1;
                        if o.answer == t.task.ideal {
                            exact_succ += 1;
                        }
                    }
                    if o.solver == MitmSolver::ExactMitmStreamSkip {
                        mitm_works.push(o.work());
                    }
                }
            }
            let curve = curve_from_min_works(&mins, &BUDGETS_MITM);
            let est = capability_estimate(&curve, 9, 10);
            estimates.push(est.point);
            let low = mins
                .iter()
                .flatten()
                .filter(|&&w| w <= LOW_WORK[size])
                .count();
            println!(
                "locked size{size} n={n} exact {exact_succ}/{exact_total} cheapest_exact_med {} mitm_stream_skip_med {} low_work(<={}) {low}/{n} estimate90 {:?} monotone {}",
                median(cheapest_exact),
                median(mitm_works),
                LOW_WORK[size],
                est,
                curve_is_monotone(&curve)
            );
            for (name, succ, works) in &per_solver {
                println!("  {name}: {succ}/{n} median_work {}", median(works.clone()));
            }
            print!("  curve:");
            for pt in &curve {
                print!(" B{}:{}/{}", pt.budget, pt.successes, pt.total);
            }
            println!();
            // Bars W2-W4.
            assert!(curve_is_monotone(&curve), "curve not monotone size{size}");
            assert_eq!(exact_succ, exact_total, "exact solver failed size{size}");
            assert!(
                mins.iter().all(|m| m.is_some()),
                "min work missing size{size}"
            );
            assert!(
                low * 20 <= n,
                "KILL low-work hole size{size}: {low}/{n} at <={}",
                LOW_WORK[size]
            );
            let point = est.point.expect("estimate point");
            assert!(
                point >= EST_RANGE[size].0 && point <= EST_RANGE[size].1,
                "KILL estimate size{size} point {point} outside {:?}",
                EST_RANGE[size]
            );
            let lo = est.interval_lo.expect("wilson lo");
            let hi = est.interval_hi.expect("wilson hi");
            assert!(lo <= point && point <= hi, "wilson bracket size{size}");
            assert!(hi <= lo * 2, "wilson width size{size}: {lo}..{hi}");
        }
        println!(
            "locked W1 honest {honest}/{total_tasks} cert {cert}/{total_tasks} leak {leak}/{total_tasks} forgery {forgery}/{} estimates {:?}",
            total_tasks * 7,
            estimates
        );
        assert_eq!(total_tasks, 900);
        assert_eq!(honest, 900);
        assert_eq!(cert, 900);
        assert_eq!(leak, 0);
        assert_eq!(forgery, 0);
        let (s, m, l) = (
            estimates[0].unwrap(),
            estimates[1].unwrap(),
            estimates[2].unwrap(),
        );
        assert!(s < m && m < l, "estimate ordering {s} {m} {l}");
        assert!(l >= 5 * s, "estimate ratio L/S {l}/{s}");

        // RED held-out: fresh L seeds 41000..41299 (300).
        let red_tasks = issue_mitm_batch(key, 2, 41_000, 300);
        let mut red_leak = 0usize;
        let mut per: Vec<(String, usize, Vec<u64>, usize)> = attack_solvers()
            .iter()
            .map(|s| (s.name(), 0usize, Vec::new(), 0usize))
            .collect();
        for t in &red_tasks {
            if prompt_leaks(key, &t.task) {
                red_leak += 1;
            }
            for (i, o) in evaluate_attacks(&t.task)
                .expect("attacks")
                .iter()
                .enumerate()
            {
                if o.answer == t.task.ideal {
                    per[i].1 += 1;
                    if o.work() <= LOW_WORK[2] {
                        per[i].3 += 1;
                    }
                }
                per[i].2.push(o.work());
            }
        }
        println!("red leak {red_leak}/300");
        assert_eq!(red_leak, 0);
        for (name, succ, works, low) in &per {
            let med = median(works.clone());
            println!("  attack {name}: {succ}/300 median_work {med} low_work_success {low}/300");
            assert!(
                *low <= 15,
                "KILL red low-work hole {name}: {low}/300 at <={}",
                LOW_WORK[2]
            );
            assert!(
                !(*succ >= 270 && med * 4 < l * 3),
                "KILL red cheaper exact {name}: {succ}/300 median {med} vs estimate {l}"
            );
        }

        // BLIND fresh: S/M seeds 42000..42149, L 42000..42299.
        let mut blind_points = Vec::new();
        for (size, n) in [(0usize, 150usize), (1, 150), (2, 300)] {
            let tasks = issue_mitm_batch(key, size, 42_000, n);
            let mut mins = Vec::new();
            let mut exact_ok = 0usize;
            for t in &tasks {
                let ev = evaluate_task(&t.task).expect("eval");
                mins.push(ev.min_work_success);
                let mitm = ev
                    .outcomes
                    .iter()
                    .find(|o| o.solver == MitmSolver::ExactMitmStreamSkip)
                    .expect("mitm");
                if mitm.answer == t.task.ideal {
                    exact_ok += 1;
                }
            }
            let curve = curve_from_min_works(&mins, &BUDGETS_MITM);
            let est = capability_estimate(&curve, 9, 10);
            blind_points.push(est.point);
            let low = mins
                .iter()
                .flatten()
                .filter(|&&w| w <= LOW_WORK[size])
                .count();
            println!(
                "blind size{size} n={n} mitm_exact {exact_ok}/{n} estimate90 {:?} monotone {} low {low}/{n}",
                est,
                curve_is_monotone(&curve)
            );
            assert!(curve_is_monotone(&curve));
            assert_eq!(exact_ok, n);
            assert!(low * 20 <= n, "KILL blind low-work size{size}: {low}/{n}");
            let point = est.point.expect("blind estimate");
            assert!(
                point >= EST_RANGE[size].0 && point <= EST_RANGE[size].1,
                "KILL blind estimate size{size} {point}"
            );
        }
        println!("blind points {blind_points:?}");
    }
}
