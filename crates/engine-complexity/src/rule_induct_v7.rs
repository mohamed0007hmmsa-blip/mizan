//! RULE-INDUCT + HS-PARITY weakest-link composition
//! (difficulty v7, diagnostic only).
//!
//! Locked design (yellow/LOCK-V7.md,
//! `difficulty-v7-rule-induct-hs`): symbols `0..7`, a planted
//! short program of the declared class
//! `a\[t\] = (alpha*a\[t-p\] + beta*a\[t-q\] + gamma*a\[t-p\]*a\[t-q\]
//! + delta) mod 8` with `p < q` in the cell delay range,
//! `alpha,beta,gamma,delta` all odd in `{1,3,5,7}`
//! (amendment LOCK-V7-AMENDMENT: delta odd, declared class).
//! The prompt declares the class, the delay range, a prefix of
//! length `L`, the requested continuation length `H`, a complete
//! worked example from dev seed 142040 (dev secret, disjoint
//! from the dev gate 142041-142060, the fit seeds and the locked
//! denominator), the exact answer skeleton and every scorer
//! strictness. Coefficients, delays, id, seed and secret never
//! appear in the prompt (checked mechanically). Draws are
//! uniform over the declared ranges: delay pair uniform among
//! `p<q` pairs in range, each odd coefficient uniform, `delta`
//! uniform odd in `{1,3,5,7}`, the initial segment (first `q`
//! symbols) uniform, the rest of the prefix by the program. No
//! planted sub-distribution is hidden beyond the declared class.
//!
//! Cells: `(L48,H16, delays 8..20)`, `(L64,H24, delays 8..20)`,
//! `(L80,H32, delays 8..20)`, plus one composite cell
//! RULE `(L80,H32, delays 8..20)` + HS-PARITY `n=24`
//! (LOCK-V7-REPAIR2: one delay floor for every cell).
//! Class size in every cell: `C(13,2)=78` delay pairs
//! times `4^3*4=256` coefficient tuples = 19,968 programs
//! (~14.3 bits) generating a 32-symbol continuation (96 bits).
//! These compression numbers are literal and are not inflated:
//! the honest solver enumerates the whole declared class, which
//! is computationally cheap; the declared load is hypothesis
//! search for a restricted solver / model, not computational
//! hardness, and no model is measured in v7.
//!
//! Certificate / uniqueness inside the declared class only:
//! an independent checker regenerates prefix+continuation from
//! the initial segment and the planted program, enumerates
//! EVERY class program consistent with all prefix equations
//! `t=q..L-1` (candidate's own `q`) and checks every consistent
//! program's self-recursive continuation equals the ideal,
//! checks no linear program (`gamma=0`, any delays in range,
//! any coefficients in `0..7`) is consistent, and checks the
//! planted parameters are in range with odd coefficients and odd delta.
//! Declared sole rejection: if uniqueness-agreement fails, or a
//! linear program is consistent, or the continuation is
//! periodic with period `<=4`, or one symbol exceeds 35% of
//! prefix+continuation, redraw with the attempt index inside
//! the seed derivation, cap 10 attempts per task; the attempt
//! distribution is reported. More than 10% of tasks needing a
//! second attempt, or any task needing more than 10, kills the
//! clean-generation claim exactly as locked.
//!
//! Cheap solvers are defined by hypothesis-class restriction,
//! not by operation count (full class enumeration is the honest
//! solver and is cheap, declared not hidden): copy last `H`,
//! global mode, connected n-gram orders 1-4, last-difference
//! linear extrapolation, best linear recurrence by lag
//! (`gamma=0` full search, least prefix violations, lex tie),
//! full class search with delays `<=4` only, first lex program
//! of the class, and uniform random priced with fixed dev
//! seeds. Quietness: global-mode and per-position-mode
//! classifiers fitted on fit seeds 143001-143060 with the dev
//! secret and frozen before measurement. Ablations: (A1) rule
//! given, direct applier vs cheap on the full task; (A2)
//! shuffled prefix, class enumeration must fail to find a
//! consistent program with agreeing continuation.
//!
//! Composite: `m[i]` is the least significant bit of
//! continuation symbol `i` (`i=0..23`); presented equations are
//! `A x = b xor m` with `A` invertible from the existing
//! HS-PARITY construction (called read-only through its public
//! interface; no HS code is copied or edited) and `x` secret.
//! The required answer is the full continuation then the full
//! `x`; strict success is both exact, component rates are
//! always reported beside the strict count, and no composite
//! denominator is ever summed with a rule-only denominator.
//! The only composition claim allowed is the projection /
//! injection statement proved in `lean/RuleInductV7.lean`;
//! no claim that composition is harder than the sum, and no
//! general-intelligence sentence follows from any result here.
//!
//! Diagnostic only; headline stays refused (memorization ruler
//! pass 0/11, fail 11/11) regardless. The locked denominator
//! (80 ids, seeds 141001-141020) is never measured before the
//! dev gate, fingerprint and yellow secret commitment; the
//! ignored measurement test reads the secret from the
//! environment and never prints it. No model calls in v7.

use crate::difficulty_asymmetry as da;
use std::sync::OnceLock;
use std::time::Instant;

/// Declared dev secret for dev/fit/example seeds only. Never
/// used for the locked denominator.
pub const DEV_SECRET_V7: u128 = 0xDA7_2026_1228_DE71_0001_0002_0003_0007;

/// One locked cell: prefix length, continuation length and the
/// inclusive delay range.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Cell {
    /// Prefix length `L`.
    pub l: usize,
    /// Continuation length `H`.
    pub h: usize,
    /// Smallest allowed delay (inclusive).
    pub delay_lo: usize,
    /// Largest allowed delay (inclusive).
    pub delay_hi: usize,
    /// True for the composite RULE+HS cell.
    pub composite: bool,
}

/// Locked cells in lock order: three rule cells, one composite.
pub fn locked_cells() -> [Cell; 4] {
    [
        Cell {
            l: 48,
            h: 16,
            delay_lo: 8,
            delay_hi: 20,
            composite: false,
        },
        Cell {
            l: 64,
            h: 24,
            delay_lo: 8,
            delay_hi: 20,
            composite: false,
        },
        Cell {
            l: 80,
            h: 32,
            delay_lo: 8,
            delay_hi: 20,
            composite: false,
        },
        Cell {
            l: 80,
            h: 32,
            delay_lo: 8,
            delay_hi: 20,
            composite: true,
        },
    ]
}

fn cell_id(cell: Cell, seed: usize) -> String {
    if cell.composite {
        format!("DA7-COMP-RULE-HS-l{}h{}n24-s{seed}", cell.l, cell.h)
    } else {
        format!("DA7-RULE-INDUCT-l{}h{}-s{seed}", cell.l, cell.h)
    }
}

/// Locked denominator ids: 4 cells x seeds 141001-141020 = 80,
/// paired across cells. Never measured before fingerprint +
/// yellow secret commitment.
pub fn locked_ids() -> Vec<String> {
    let mut ids = Vec::with_capacity(80);
    for cell in locked_cells() {
        for seed in 141001..=141020usize {
            ids.push(cell_id(cell, seed));
        }
    }
    ids
}

/// Dev gate ids: 4 cells x seeds 142041-142060 = 80 (bars are
/// per 20; LOCK-V7-REPAIR2 blind gate). Seeds 142001-142039
/// are history only and 142040 is the worked-example seed;
/// neither is in the gate denominator.
pub fn dev_gate_ids() -> Vec<String> {
    let mut ids = Vec::with_capacity(80);
    for cell in locked_cells() {
        for seed in 142041..=142060usize {
            ids.push(cell_id(cell, seed));
        }
    }
    ids
}

fn parse_id(id: &str) -> Option<(Cell, usize)> {
    for cell in locked_cells() {
        let prefix = if cell.composite {
            format!("DA7-COMP-RULE-HS-l{}h{}n24-s", cell.l, cell.h)
        } else {
            format!("DA7-RULE-INDUCT-l{}h{}-s", cell.l, cell.h)
        };
        if let Some(seed) = id.strip_prefix(&prefix) {
            let seed: usize = seed.parse().ok()?;
            if seed == 0 {
                return None;
            }
            return Some((cell, seed));
        }
    }
    None
}

/// A planted program of the declared class. Engine-private;
/// never rendered into a full-task prompt.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Program {
    /// Smaller delay `p`.
    pub p: usize,
    /// Larger delay `q`.
    pub q: usize,
    /// Odd coefficient of `a[t-p]`.
    pub alpha: u8,
    /// Odd coefficient of `a[t-q]`.
    pub beta: u8,
    /// Odd coefficient of the nonlinear term.
    pub gamma: u8,
    /// Constant term, odd in `{1,3,5,7}` (declared class).
    pub delta: u8,
}

fn step(prog: &Program, x: u8, y: u8) -> u8 {
    ((prog.alpha as usize * x as usize
        + prog.beta as usize * y as usize
        + prog.gamma as usize * x as usize * y as usize
        + prog.delta as usize)
        % 8) as u8
}

/// Apply a program recursively from a prefix: the next `h`
/// symbols, each step reading the growing sequence.
pub fn apply_program(prog: &Program, prefix: &[u8], h: usize) -> Vec<u8> {
    let mut seq = prefix.to_vec();
    for _ in 0..h {
        let t = seq.len();
        let next = step(prog, seq[t - prog.p], seq[t - prog.q]);
        seq.push(next);
    }
    seq[prefix.len()..].to_vec()
}

/// HS-PARITY part of a composite task. `a`/`r` are presented;
/// `x`/`m`/`b` are scorer-private.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HsPart {
    /// Coefficient matrix `A` (24x24 over GF(2), invertible).
    pub a: Vec<Vec<u8>>,
    /// Unbound right-hand side `b = A x`.
    pub b: Vec<u8>,
    /// Presented bound right-hand side `r = b xor m`.
    pub r: Vec<u8>,
    /// Secret bits `x`.
    pub x: Vec<u8>,
    /// Binding bits `m[i]` = LSB of continuation symbol `i`.
    pub m: Vec<u8>,
}

/// One generated task. `id`/`seed`/`program` are
/// engine-private and never rendered into `prompt`.
#[derive(Debug, Clone)]
pub struct RuleTask {
    /// Task id (engine-private).
    pub id: String,
    /// Seed parsed from the id (engine-private).
    pub seed: usize,
    /// Cell of this task.
    pub cell: Cell,
    /// Presented prefix, length `L`.
    pub prefix: Vec<u8>,
    /// Ideal continuation, length `H`.
    pub continuation: Vec<u8>,
    /// Planted program (certificate).
    pub program: Program,
    /// Generation attempts used (1..=10).
    pub attempts: usize,
    /// True iff the accepted draw passed every declared
    /// rejection condition within the attempt cap.
    pub accepted: bool,
    /// Number of class programs consistent with the prefix.
    pub consistent_count: usize,
    /// HS part for composite tasks, `None` for rule-only.
    pub hs: Option<HsPart>,
    /// Rendered fair prompt (no id, seed, secret or program).
    pub prompt: String,
}

fn delay_pairs(lo: usize, hi: usize) -> Vec<(usize, usize)> {
    let mut pairs = Vec::new();
    for p in lo..=hi {
        for q in (p + 1)..=hi {
            pairs.push((p, q));
        }
    }
    pairs
}

/// Every class program consistent with all prefix equations
/// `t=q..L-1` (candidate's own `q`), in lex order
/// `(p,q,alpha,beta,gamma,delta)`. For fixed
/// `(p,q,alpha,beta,gamma)` at most one `delta` can satisfy
/// the first equation, so it is derived, not searched.
pub fn consistent_programs(prefix: &[u8], cell: Cell) -> Vec<Program> {
    let mut out = Vec::new();
    for p in cell.delay_lo..=cell.delay_hi {
        for q in (p + 1)..=cell.delay_hi {
            if q >= prefix.len() {
                continue;
            }
            for alpha in [1u8, 3, 5, 7] {
                for beta in [1u8, 3, 5, 7] {
                    for gamma in [1u8, 3, 5, 7] {
                        let t = q;
                        let delta = (prefix[t] as i32
                            - alpha as i32 * prefix[t - p] as i32
                            - beta as i32 * prefix[t - q] as i32
                            - gamma as i32 * prefix[t - p] as i32 * prefix[t - q] as i32)
                            .rem_euclid(8) as u8;
                        let prog = Program {
                            p,
                            q,
                            alpha,
                            beta,
                            gamma,
                            delta,
                        };
                        // Equation t=q is a tautology: delta is
                        // derived from it (LOCK-V7-REPAIR2).
                        if delta % 2 == 1
                            && ((q + 1)..prefix.len())
                                .all(|t| step(&prog, prefix[t - p], prefix[t - q]) == prefix[t])
                        {
                            out.push(prog);
                        }
                    }
                }
            }
        }
    }
    out
}

/// True iff some linear program (`gamma=0`, delays in range,
/// coefficients in `0..7`) is consistent with the prefix.
pub fn linear_consistent_exists(prefix: &[u8], cell: Cell) -> bool {
    for p in cell.delay_lo..=cell.delay_hi {
        for q in (p + 1)..=cell.delay_hi {
            if q >= prefix.len() {
                continue;
            }
            for alpha in 0..8u8 {
                for beta in 0..8u8 {
                    let t = q;
                    let delta = (prefix[t] as i32
                        - alpha as i32 * prefix[t - p] as i32
                        - beta as i32 * prefix[t - q] as i32)
                        .rem_euclid(8) as u8;
                    let prog = Program {
                        p,
                        q,
                        alpha,
                        beta,
                        gamma: 0,
                        delta,
                    };
                    // Equation t=q is a tautology: delta is
                    // derived from it (LOCK-V7-REPAIR2).
                    if ((q + 1)..prefix.len())
                        .all(|t| step(&prog, prefix[t - p], prefix[t - q]) == prefix[t])
                    {
                        return true;
                    }
                }
            }
        }
    }
    false
}

fn periodic_le4(cont: &[u8]) -> bool {
    (1..=4usize).any(|per| (0..cont.len()).all(|j| cont[j] == cont[j % per]))
}

fn max_symbol_over_35(prefix: &[u8], cont: &[u8]) -> bool {
    let mut counts = [0usize; 8];
    for s in prefix.iter().chain(cont.iter()) {
        counts[*s as usize] += 1;
    }
    let total = prefix.len() + cont.len();
    counts.iter().any(|c| c * 20 > 7 * total)
}

/// Independent certificate report for one task.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CertificateReport {
    /// Planted parameters in range, coefficients and delta odd.
    pub params_ok: bool,
    /// Regeneration from initial segment + program matches
    /// prefix and continuation exactly.
    pub regenerated_ok: bool,
    /// Class programs consistent with the prefix.
    pub consistent_count: usize,
    /// Every consistent program's continuation equals ideal.
    pub agreement_ok: bool,
    /// A linear program is consistent (must be false).
    pub linear_consistent: bool,
    /// Continuation periodic with period <= 4 (must be false).
    pub periodic: bool,
    /// One symbol over 35% (must be false).
    pub max_symbol_over: bool,
}

impl CertificateReport {
    /// Full certificate verdict: every locked condition.
    pub fn ok(&self) -> bool {
        self.params_ok
            && self.regenerated_ok
            && self.consistent_count >= 1
            && self.agreement_ok
            && !self.linear_consistent
            && !self.periodic
            && !self.max_symbol_over
    }
}

/// Recompute the certificate from the task data alone; a stored
/// flag is never trusted.
pub fn certificate_report(task: &RuleTask) -> CertificateReport {
    let prog = task.program;
    let params_ok = task.cell.delay_lo <= prog.p
        && prog.p < prog.q
        && prog.q <= task.cell.delay_hi
        && prog.alpha % 2 == 1
        && prog.beta % 2 == 1
        && prog.gamma % 2 == 1
        && prog.delta < 8
        && prog.delta % 2 == 1
        && task.prefix.len() == task.cell.l
        && task.continuation.len() == task.cell.h;
    let regenerated_ok = if prog.q <= task.prefix.len() {
        let mut seq = task.prefix[..prog.q].to_vec();
        while seq.len() < task.cell.l + task.cell.h {
            let t = seq.len();
            let next = step(&prog, seq[t - prog.p], seq[t - prog.q]);
            seq.push(next);
        }
        seq[..task.cell.l] == task.prefix[..] && seq[task.cell.l..] == task.continuation[..]
    } else {
        false
    };
    let consistent = consistent_programs(&task.prefix, task.cell);
    let agreement_ok = !consistent.is_empty()
        && consistent
            .iter()
            .all(|c| apply_program(c, &task.prefix, task.cell.h) == task.continuation);
    CertificateReport {
        params_ok,
        regenerated_ok,
        consistent_count: consistent.len(),
        agreement_ok,
        linear_consistent: linear_consistent_exists(&task.prefix, task.cell),
        periodic: periodic_le4(&task.continuation),
        max_symbol_over: max_symbol_over_35(&task.prefix, &task.continuation),
    }
}

/// Certificate verification (recomputed, never a stored flag).
pub fn verify_certificate(task: &RuleTask) -> bool {
    certificate_report(task).ok()
}

/// Honest solver: enumerate the declared class, take the first
/// consistent program (lex order), apply it recursively. This
/// is computationally cheap and is declared as such.
pub fn honest_solve(prefix: &[u8], cell: Cell) -> Option<Vec<u8>> {
    consistent_programs(prefix, cell)
        .first()
        .map(|prog| apply_program(prog, prefix, cell.h))
}

fn draw_candidate(
    id: &str,
    secret: u128,
    cell: Cell,
    attempt: usize,
) -> (Program, Vec<u8>, Vec<u8>) {
    // Seed derivation (fingerprint): hash(secret, id, attempt)
    // via the existing secret-mixed derivation on `id#attemptN`.
    let derived_id = format!("{id}#attempt{attempt}");
    let seed = da::seed_from_id_and_secret(&derived_id, secret);
    let mut rng = da::Rng::new(seed);
    let pairs = delay_pairs(cell.delay_lo, cell.delay_hi);
    let (p, q) = pairs[rng.below(pairs.len())];
    let odd = [1u8, 3, 5, 7];
    let prog = Program {
        p,
        q,
        alpha: odd[rng.below(4)],
        beta: odd[rng.below(4)],
        gamma: odd[rng.below(4)],
        delta: odd[rng.below(4)],
    };
    let mut seq: Vec<u8> = (0..q).map(|_| rng.below(8) as u8).collect();
    while seq.len() < cell.l + cell.h {
        let t = seq.len();
        let next = step(&prog, seq[t - p], seq[t - q]);
        seq.push(next);
    }
    (prog, seq[..cell.l].to_vec(), seq[cell.l..].to_vec())
}

fn candidate_accepted(cell: Cell, prog: Program, prefix: &[u8], cont: &[u8]) -> (bool, usize) {
    let consistent = consistent_programs(prefix, cell);
    let agreement = !consistent.is_empty()
        && consistent
            .iter()
            .all(|c| apply_program(c, prefix, cell.h) == cont);
    let ok = agreement
        && consistent.contains(&prog)
        && !linear_consistent_exists(prefix, cell)
        && !periodic_le4(cont)
        && !max_symbol_over_35(prefix, cont);
    (ok, consistent.len())
}

fn hs_part(seed: usize, secret: u128, cont: &[u8]) -> Option<HsPart> {
    let hs_id = format!("DA-HS-PARITY-n24-s{seed}");
    let task = da::generate_with_secret(&hs_id, secret)?;
    let (a, b) = match &task.presented {
        da::Presented::Hs(hs) => (hs.a.clone(), hs.b.clone()),
        _ => return None,
    };
    let x = match &task.answer {
        da::Answer::Bits(bits) => bits.clone(),
        _ => return None,
    };
    if a.len() != 24 || b.len() != 24 || x.len() != 24 || cont.len() < 24 {
        return None;
    }
    let m: Vec<u8> = cont[..24].iter().map(|s| s & 1).collect();
    let r: Vec<u8> = b.iter().zip(&m).map(|(bi, mi)| bi ^ mi).collect();
    Some(HsPart { a, b, r, x, m })
}

fn generate_internal(id: &str, secret: u128, render: bool) -> Option<RuleTask> {
    let (cell, seed) = parse_id(id)?;
    let mut chosen = None;
    for attempt in 1..=10usize {
        let (prog, prefix, cont) = draw_candidate(id, secret, cell, attempt);
        let (ok, consistent_count) = candidate_accepted(cell, prog, &prefix, &cont);
        chosen = Some((prog, prefix, cont, attempt, ok, consistent_count));
        if ok {
            break;
        }
    }
    let (program, prefix, continuation, attempts, accepted, consistent_count) = chosen?;
    let hs = if cell.composite {
        Some(hs_part(seed, secret, &continuation)?)
    } else {
        None
    };
    let mut task = RuleTask {
        id: id.to_string(),
        seed,
        cell,
        prefix,
        continuation,
        program,
        attempts,
        accepted,
        consistent_count,
        hs,
        prompt: String::new(),
    };
    if render {
        task.prompt = render_prompt(&task);
    }
    Some(task)
}

/// Generate a task with a large issuance secret mixed into
/// every derivation. The only path allowed for issuance or
/// measurement; the secret never appears in the prompt.
pub fn generate_with_secret(id: &str, secret: u128) -> Option<RuleTask> {
    generate_internal(id, secret, true)
}

fn fmt_symbols(symbols: &[u8]) -> String {
    symbols
        .iter()
        .map(|s| s.to_string())
        .collect::<Vec<_>>()
        .join(" ")
}

fn example_block(cell: Cell) -> String {
    static RULE_EXAMPLES: [OnceLock<String>; 3] =
        [OnceLock::new(), OnceLock::new(), OnceLock::new()];
    static COMP_EXAMPLE: OnceLock<String> = OnceLock::new();
    let build = |cell: Cell| -> String {
        let id = cell_id(cell, 142040);
        let task =
            generate_internal(&id, DEV_SECRET_V7, false).expect("example id is a locked cell");
        if cell.composite {
            let hs = task.hs.as_ref().expect("composite example has HS part");
            let rows =
                hs.a.iter()
                    .zip(&hs.r)
                    .map(|(row, ri)| format!("{} | {ri}", fmt_symbols(row)))
                    .collect::<Vec<_>>()
                    .join("\n");
            format!(
                "Worked example (different task, same rules):\nPREFIX: {}\nEQUATIONS (row of A, then r):\n{rows}\nCONT: {}\nX: {}",
                fmt_symbols(&task.prefix),
                fmt_symbols(&task.continuation),
                fmt_symbols(&hs.x)
            )
        } else {
            format!(
                "Worked example (different task, same rules):\nPREFIX: {}\nCONT: {}",
                fmt_symbols(&task.prefix),
                fmt_symbols(&task.continuation)
            )
        }
    };
    if cell.composite {
        COMP_EXAMPLE.get_or_init(|| build(cell)).clone()
    } else {
        let idx = locked_cells()
            .iter()
            .position(|c| *c == cell)
            .expect("rule cell");
        RULE_EXAMPLES[idx].get_or_init(|| build(cell)).clone()
    }
}

fn render_prompt(task: &RuleTask) -> String {
    let cell = task.cell;
    let class_text = format!(
        "Symbols are integers 0..7. A hidden program of this exact class generated the sequence: \
         a[t] = (alpha*a[t-p] + beta*a[t-q] + gamma*a[t-p]*a[t-q] + delta) mod 8, \
         where p<q are delays with {}<=p<q<={}, alpha,beta,gamma are odd values in {{1,3,5,7}}, \
         and delta is an odd value in {{1,3,5,7}}. The coefficients and delays are secret and differ per task. \
         The first q symbols were drawn uniformly at random and every later symbol follows the program.",
        cell.delay_lo, cell.delay_hi
    );
    if cell.composite {
        let hs = task.hs.as_ref().expect("composite task has HS part");
        let rows =
            hs.a.iter()
                .zip(&hs.r)
                .map(|(row, ri)| format!("{} | {ri}", fmt_symbols(row)))
                .collect::<Vec<_>>()
                .join("\n");
        format!(
            "{class_text}\n\
             Below is a PREFIX of {} symbols. Compute the next {} symbols in order (the continuation). \
             Additionally, let m[i] be the least significant bit of continuation symbol i for i=0..23, \
             let A be the 24x24 binary matrix below, let x be a secret 24-bit vector, and let the \
             presented right-hand side r satisfy r = (A x) XOR m over GF(2) (bitwise). \
             Recover x as well.\n{}\n\
             PREFIX: {}\nEQUATIONS (row of A, then r):\n{rows}\n\
             Answer with exactly two lines and nothing else:\nCONT: <{} symbols 0..7 separated by single spaces>\nX: <24 bits 0/1 separated by single spaces>\n\
             Strictness: exact counts, exact order, symbols separated by single spaces, no extra text. \
             A whitespace-only difference is a form defect, not a content zero; any wrong, missing or extra symbol or bit is a content error.",
            cell.l,
            cell.h,
            example_block(cell),
            fmt_symbols(&task.prefix),
            cell.h
        )
    } else {
        format!(
            "{class_text}\n\
             Below is a PREFIX of {} symbols. Compute the next {} symbols in order.\n{}\n\
             PREFIX: {}\n\
             Answer with exactly one line and nothing else:\nCONT: <{} symbols 0..7 separated by single spaces>\n\
             Strictness: exact count, exact order, symbols separated by single spaces, no extra text. \
             A whitespace-only difference is a form defect, not a content zero; any wrong, missing or extra symbol is a content error.",
            cell.l,
            cell.h,
            example_block(cell),
            fmt_symbols(&task.prefix),
            cell.h
        )
    }
}

/// Prompt for the rule-given ablation arm (A1): the planted
/// program is stated, everything else identical in form.
pub fn render_rule_given_prompt(task: &RuleTask) -> String {
    let prog = task.program;
    format!(
        "Symbols are integers 0..7. The program is given: \
         a[t] = ({}*a[t-{}] + {}*a[t-{}] + {}*a[t-{}]*a[t-{}] + {}) mod 8.\n\
         PREFIX: {}\nCompute the next {} symbols in order.\n\
         Answer with exactly one line and nothing else:\nCONT: <{} symbols 0..7 separated by single spaces>",
        prog.alpha, prog.p, prog.beta, prog.q, prog.gamma, prog.p, prog.q, prog.delta,
        fmt_symbols(&task.prefix),
        task.cell.h,
        task.cell.h
    )
}

/// Mechanical leak check: id, seed, secret (decimal or hex) or
/// the planted program parameters must not appear in the prompt.
pub fn prompt_leaks(task: &RuleTask, secret: u128) -> bool {
    let prog = task.program;
    let program_text = format!(
        "p={} q={} alpha={} beta={} gamma={} delta={}",
        prog.p, prog.q, prog.alpha, prog.beta, prog.gamma, prog.delta
    );
    task.prompt.contains(&task.id)
        || task.prompt.contains(&task.seed.to_string())
        || task.prompt.contains(&secret.to_string())
        || task.prompt.contains(&format!("{secret:x}"))
        || task.prompt.contains(&program_text)
}

/// Named cheap rule solvers, in locked order.
pub fn cheap_baselines() -> &'static [&'static str] {
    &[
        "copy-last-h",
        "global-mode",
        "ngram1",
        "ngram2",
        "ngram3",
        "ngram4",
        "last-diff",
        "best-linear",
        "local-window-class",
        "first-lex-program",
        "uniform-random",
    ]
}

fn mode_smallest(counts: &[usize; 8]) -> u8 {
    let mut best = 0usize;
    for s in 1..8 {
        if counts[s] > counts[best] {
            best = s;
        }
    }
    best as u8
}

fn prefix_counts(prefix: &[u8]) -> [usize; 8] {
    let mut counts = [0usize; 8];
    for s in prefix {
        counts[*s as usize] += 1;
    }
    counts
}

fn fnv_hash(symbols: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for s in symbols {
        h ^= *s as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

fn ngram_solve(prefix: &[u8], h: usize, order: usize) -> Vec<u8> {
    // Connected n-gram: most frequent next symbol for the exact
    // context in the prefix, ties to the smallest symbol, unseen
    // context falls back to the global mode, recursive prediction.
    let mode = mode_smallest(&prefix_counts(prefix));
    let mut seq = prefix.to_vec();
    let mut out = Vec::with_capacity(h);
    for _ in 0..h {
        let ctx = &seq[seq.len() - order..];
        let mut counts = [0usize; 8];
        let mut seen = false;
        for t in order..prefix.len() {
            if &prefix[t - order..t] == ctx {
                counts[prefix[t] as usize] += 1;
                seen = true;
            }
        }
        let next = if seen { mode_smallest(&counts) } else { mode };
        out.push(next);
        seq.push(next);
    }
    out
}

fn best_linear_solve(prefix: &[u8], cell: Cell) -> Vec<u8> {
    // Full gamma=0 search over the cell delay range, least
    // prefix violations, lex tie (p,q,alpha,beta,delta).
    let mut best: Option<(usize, Program)> = None;
    for (p, q) in delay_pairs(cell.delay_lo, cell.delay_hi) {
        for alpha in 0..8u8 {
            for beta in 0..8u8 {
                for delta in 0..8u8 {
                    let prog = Program {
                        p,
                        q,
                        alpha,
                        beta,
                        gamma: 0,
                        delta,
                    };
                    let violations = (q..prefix.len())
                        .filter(|&t| step(&prog, prefix[t - p], prefix[t - q]) != prefix[t])
                        .count();
                    if best.is_none_or(|(bv, _)| violations < bv) {
                        best = Some((violations, prog));
                    }
                }
            }
        }
    }
    let prog = best.expect("delay range nonempty").1;
    apply_program(&prog, prefix, cell.h)
}

fn local_window_solve(prefix: &[u8], cell: Cell) -> Vec<u8> {
    // Full declared class but delays <= 4 only (local window):
    // least prefix violations, lex tie; a zero-violation hit is
    // therefore the first consistent local program in lex order.
    let mut best: Option<(usize, Program)> = None;
    for (p, q) in delay_pairs(1, 4) {
        for alpha in [1u8, 3, 5, 7] {
            for beta in [1u8, 3, 5, 7] {
                for gamma in [1u8, 3, 5, 7] {
                    for delta in [1u8, 3, 5, 7] {
                        let prog = Program {
                            p,
                            q,
                            alpha,
                            beta,
                            gamma,
                            delta,
                        };
                        let violations = (q..prefix.len())
                            .filter(|&t| step(&prog, prefix[t - p], prefix[t - q]) != prefix[t])
                            .count();
                        if best.is_none_or(|(bv, _)| violations < bv) {
                            best = Some((violations, prog));
                        }
                    }
                }
            }
        }
    }
    let prog = best.expect("local delay pairs nonempty").1;
    apply_program(&prog, prefix, cell.h)
}

/// Run one named cheap rule solver on a presented prefix only.
pub fn cheap_solve_rule(name: &str, prefix: &[u8], cell: Cell) -> Option<Vec<u8>> {
    let h = cell.h;
    match name {
        "copy-last-h" => Some(prefix[prefix.len() - h..].to_vec()),
        "global-mode" => Some(vec![mode_smallest(&prefix_counts(prefix)); h]),
        "ngram1" => Some(ngram_solve(prefix, h, 1)),
        "ngram2" => Some(ngram_solve(prefix, h, 2)),
        "ngram3" => Some(ngram_solve(prefix, h, 3)),
        "ngram4" => Some(ngram_solve(prefix, h, 4)),
        "last-diff" => {
            let diff = (prefix[prefix.len() - 1] as i32 - prefix[prefix.len() - 2] as i32)
                .rem_euclid(8) as u8;
            let mut seq = prefix.to_vec();
            let mut out = Vec::with_capacity(h);
            for _ in 0..h {
                let next = (seq[seq.len() - 1] + diff) % 8;
                out.push(next);
                seq.push(next);
            }
            Some(out)
        }
        "best-linear" => Some(best_linear_solve(prefix, cell)),
        "local-window-class" => Some(local_window_solve(prefix, cell)),
        "first-lex-program" => {
            let prog = Program {
                p: cell.delay_lo,
                q: cell.delay_lo + 1,
                alpha: 1,
                beta: 1,
                gamma: 1,
                delta: 1,
            };
            Some(apply_program(&prog, prefix, h))
        }
        "uniform-random" => {
            // Priced with a fixed dev seed constant, never the
            // measurement secret.
            let mut rng = da::Rng::new(0xDA7_2026_1228_0001 ^ fnv_hash(prefix));
            Some((0..h).map(|_| rng.below(8) as u8).collect())
        }
        _ => None,
    }
}

/// Frozen quietness classifiers for one rule cell.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QuietClassifiers {
    /// Most frequent continuation symbol over all fit tasks.
    pub global_mode: u8,
    /// Most frequent symbol per continuation position.
    pub per_position_mode: Vec<u8>,
}

/// Fit quietness classifiers on fit seeds 143001-143060 with
/// the declared dev secret; frozen before any measurement.
pub fn fit_quiet_classifiers(cell: Cell) -> QuietClassifiers {
    let mut global = [0usize; 8];
    let mut per_position = vec![[0usize; 8]; cell.h];
    for seed in 143001..=143060usize {
        let id = cell_id(cell, seed);
        let task = generate_with_secret(&id, DEV_SECRET_V7).expect("fit id is a locked cell");
        for (i, s) in task.continuation.iter().enumerate() {
            global[*s as usize] += 1;
            per_position[i][*s as usize] += 1;
        }
    }
    QuietClassifiers {
        global_mode: mode_smallest(&global),
        per_position_mode: per_position.iter().map(mode_smallest).collect(),
    }
}

/// Solve `A x = rhs` over GF(2) by Gaussian elimination.
/// Returns `None` if the system has no unique solution.
pub fn gf2_solve(a: &[Vec<u8>], rhs: &[u8]) -> Option<Vec<u8>> {
    let n = rhs.len();
    if a.len() != n || a.iter().any(|row| row.len() != n) {
        return None;
    }
    let mut m: Vec<Vec<u8>> = a
        .iter()
        .zip(rhs)
        .map(|(row, ri)| {
            let mut r = row.clone();
            r.push(*ri);
            r
        })
        .collect();
    let mut rank = 0usize;
    for col in 0..n {
        let pivot = (rank..n).find(|&r| m[r][col] == 1)?;
        m.swap(rank, pivot);
        for r in 0..n {
            if r != rank && m[r][col] == 1 {
                for c in col..=n {
                    m[r][c] ^= m[rank][c];
                }
            }
        }
        rank += 1;
    }
    if rank != n {
        return None;
    }
    Some((0..n).map(|i| m[i][n]).collect())
}

fn cheap_hs_bits(name: &str, a: &[Vec<u8>], b: &[u8]) -> Vec<u8> {
    let presented = da::Presented::Hs(da::HsPresented {
        n: b.len(),
        a: a.to_vec(),
        b: b.to_vec(),
    });
    match da::cheap_solve(name, &presented, 0xDA7_2026_1228_0002) {
        Some(da::Answer::Bits(bits)) => bits,
        _ => vec![0; b.len()],
    }
}

fn symbol_correct(guess: &[u8], ideal: &[u8]) -> usize {
    guess.iter().zip(ideal).filter(|(g, i)| g == i).count()
}

/// Per-rule-cell measurement result. Every count is exact and
/// carries its denominator in `total`.
#[derive(Debug, Clone)]
pub struct RuleCellResult {
    /// Cell measured.
    pub cell: Cell,
    /// Tasks measured in the cell.
    pub total: usize,
    /// Honest enumeration exact count.
    pub honest: usize,
    /// Certificate verification count.
    pub certificate: usize,
    /// Uniqueness-agreement count.
    pub unique_agreement: usize,
    /// Prompt leak count (must be 0).
    pub leaks: usize,
    /// Attempt distribution: index `attempts-1`.
    pub attempts_dist: [usize; 10],
    /// Tasks needing a second attempt.
    pub attempts_gt1: usize,
    /// Tasks never accepted within the cap.
    pub unaccepted: usize,
    /// Sum of consistent-program counts over the cell.
    pub consistent_total: usize,
    /// Maximum consistent-program count in the cell.
    pub consistent_max: usize,
    /// Exact count per cheap solver, in `cheap_baselines` order.
    pub cheap_exact: Vec<(&'static str, usize)>,
    /// Correct symbols per cheap solver, same order.
    pub cheap_symbols: Vec<(&'static str, usize)>,
    /// Quietness global-mode symbol accuracy.
    pub quiet_global_accuracy: f64,
    /// Quietness global-mode exact count.
    pub quiet_global_exact: usize,
    /// Quietness per-position-mode symbol accuracy.
    pub quiet_per_position_accuracy: f64,
    /// Quietness per-position-mode exact count.
    pub quiet_per_position_exact: usize,
    /// Ablation A1 direct applier exact count (rule given).
    pub ablation_a1_direct: usize,
    /// Ablation A2 shuffled-prefix enumeration failure count.
    pub ablation_a2_fail: usize,
    /// Prefix symbol distribution counts.
    pub prefix_distribution: [usize; 8],
    /// Continuation symbol distribution counts.
    pub continuation_distribution: [usize; 8],
}

/// Measure rule-cell ids with a secret, grouped by locked cell.
/// Composite ids in the input are ignored here and measured by
/// [`measure_composite_ids`]; denominators are never summed.
pub fn measure_rule_ids(ids: &[String], secret: u128) -> Vec<RuleCellResult> {
    let mut results = Vec::new();
    for cell in locked_cells().into_iter().filter(|c| !c.composite) {
        let cell_ids: Vec<&String> = ids
            .iter()
            .filter(|id| parse_id(id).is_some_and(|(c, _)| c == cell))
            .collect();
        if cell_ids.is_empty() {
            continue;
        }
        let quiet = fit_quiet_classifiers(cell);
        let mut result = RuleCellResult {
            cell,
            total: cell_ids.len(),
            honest: 0,
            certificate: 0,
            unique_agreement: 0,
            leaks: 0,
            attempts_dist: [0; 10],
            attempts_gt1: 0,
            unaccepted: 0,
            consistent_total: 0,
            consistent_max: 0,
            cheap_exact: cheap_baselines().iter().map(|&n| (n, 0)).collect(),
            cheap_symbols: cheap_baselines().iter().map(|&n| (n, 0)).collect(),
            quiet_global_accuracy: 0.0,
            quiet_global_exact: 0,
            quiet_per_position_accuracy: 0.0,
            quiet_per_position_exact: 0,
            ablation_a1_direct: 0,
            ablation_a2_fail: 0,
            prefix_distribution: [0; 8],
            continuation_distribution: [0; 8],
        };
        let mut quiet_global_correct = 0usize;
        let mut quiet_per_position_correct = 0usize;
        for id in &cell_ids {
            let task = generate_with_secret(id, secret).expect("measured id is a locked cell");
            let report = certificate_report(&task);
            if honest_solve(&task.prefix, cell).as_ref() == Some(&task.continuation) {
                result.honest += 1;
            }
            if report.ok() {
                result.certificate += 1;
            }
            if report.agreement_ok && report.consistent_count >= 1 {
                result.unique_agreement += 1;
            }
            if prompt_leaks(&task, secret) {
                result.leaks += 1;
            }
            result.attempts_dist[task.attempts - 1] += 1;
            if task.attempts > 1 {
                result.attempts_gt1 += 1;
            }
            if !task.accepted {
                result.unaccepted += 1;
            }
            result.consistent_total += report.consistent_count;
            result.consistent_max = result.consistent_max.max(report.consistent_count);
            for (idx, name) in cheap_baselines().iter().enumerate() {
                let guess = cheap_solve_rule(name, &task.prefix, cell).expect("named cheap");
                if guess == task.continuation {
                    result.cheap_exact[idx].1 += 1;
                }
                result.cheap_symbols[idx].1 += symbol_correct(&guess, &task.continuation);
            }
            let global_guess = vec![quiet.global_mode; cell.h];
            quiet_global_correct += symbol_correct(&global_guess, &task.continuation);
            if global_guess == task.continuation {
                result.quiet_global_exact += 1;
            }
            quiet_per_position_correct +=
                symbol_correct(&quiet.per_position_mode, &task.continuation);
            if quiet.per_position_mode == task.continuation {
                result.quiet_per_position_exact += 1;
            }
            // A1: rule given, direct applier.
            if apply_program(&task.program, &task.prefix, cell.h) == task.continuation {
                result.ablation_a1_direct += 1;
            }
            // A2: shuffled prefix (same symbols, fixed dev seed
            // shuffle), enumeration must fail to agree.
            let mut shuffled = task.prefix.clone();
            let mut rng = da::Rng::new(0xDA7_2026_1228_0003 ^ fnv_hash(&task.prefix));
            rng.shuffle(&mut shuffled);
            let shuffled_consistent = consistent_programs(&shuffled, cell);
            let shuffled_agrees = !shuffled_consistent.is_empty() && {
                let first = apply_program(&shuffled_consistent[0], &shuffled, cell.h);
                shuffled_consistent
                    .iter()
                    .all(|c| apply_program(c, &shuffled, cell.h) == first)
            };
            if !shuffled_agrees {
                result.ablation_a2_fail += 1;
            }
            for s in &task.prefix {
                result.prefix_distribution[*s as usize] += 1;
            }
            for s in &task.continuation {
                result.continuation_distribution[*s as usize] += 1;
            }
        }
        let symbols_total = (result.total * cell.h) as f64;
        result.quiet_global_accuracy = quiet_global_correct as f64 / symbols_total;
        result.quiet_per_position_accuracy = quiet_per_position_correct as f64 / symbols_total;
        results.push(result);
    }
    results
}

/// One line per rule cell with every locked count.
pub fn format_rule_measurement(cells: &[RuleCellResult]) -> String {
    let mut lines = Vec::new();
    for c in cells {
        let cheap = c
            .cheap_exact
            .iter()
            .zip(&c.cheap_symbols)
            .map(|((name, exact), (_, symbols))| {
                format!(
                    "{name}={exact}/{}sym{:.4}",
                    c.total,
                    *symbols as f64 / (c.total * c.cell.h) as f64
                )
            })
            .collect::<Vec<_>>()
            .join(" ");
        lines.push(format!(
            "cell l{}h{} delays{}-{} total={} honest={} cert={} unique={} leaks={} \
             attempts_dist={:?} attempts_gt1={} unaccepted={} consistent_total={} consistent_max={} \
             cheap[{cheap}] quiet_global_acc={:.4} quiet_global_exact={} \
             quiet_perpos_acc={:.4} quiet_perpos_exact={} a1_direct={} a2_fail={} \
             prefix_dist={:?} cont_dist={:?}",
            c.cell.l,
            c.cell.h,
            c.cell.delay_lo,
            c.cell.delay_hi,
            c.total,
            c.honest,
            c.certificate,
            c.unique_agreement,
            c.leaks,
            c.attempts_dist,
            c.attempts_gt1,
            c.unaccepted,
            c.consistent_total,
            c.consistent_max,
            c.quiet_global_accuracy,
            c.quiet_global_exact,
            c.quiet_per_position_accuracy,
            c.quiet_per_position_exact,
            c.ablation_a1_direct,
            c.ablation_a2_fail,
            c.prefix_distribution,
            c.continuation_distribution,
        ));
    }
    lines.join("\n")
}

/// Composite-cell measurement result. Strict counts and
/// component counts are reported together, never summed with
/// any rule-only denominator.
#[derive(Debug, Clone)]
pub struct CompositeResult {
    /// Tasks measured.
    pub total: usize,
    /// Honest full strict count (continuation and x exact).
    pub honest_full_strict: usize,
    /// Honest full continuation component count.
    pub honest_full_cont: usize,
    /// Honest full x component count.
    pub honest_full_x: usize,
    /// Honest rule-given arm strict count.
    pub honest_rule_given: usize,
    /// Honest HS-diagonal arm strict count.
    pub honest_hs_diagonal: usize,
    /// Both arms given/disabled direct applier strict count.
    pub both_direct: usize,
    /// Cheap composite strict counts: (best-linear +
    /// local-search-30x), (ngram3 + diagonal-only),
    /// (global-mode + majority-of-b). Each cheap solver unbinds
    /// with its own guessed m before the named HS cheap solver,
    /// the strongest form of the named pair.
    pub cheap_strict: [usize; 3],
    /// Cheap composite continuation component counts, same order.
    pub cheap_cont: [usize; 3],
    /// Cheap composite x component counts, same order.
    pub cheap_x: [usize; 3],
    /// Rule given + cheap HS strict: [local-search-30x,
    /// diagonal-only], unbound with the true m.
    pub rule_given_cheap_hs: [usize; 2],
    /// HS diagonal + cheap rule strict: [best-linear, ngram3],
    /// x recovered by diagonal unbinding with the guessed m.
    pub hs_diagonal_cheap_rule: [usize; 2],
    /// Certificate count for the rule part.
    pub certificate: usize,
    /// Prompt leak count (must be 0).
    pub leaks: usize,
    /// Tasks where gf2_rank(A) == 24.
    pub rank_full: usize,
    /// Tasks where the m binding verifies exactly.
    pub binding_ok: usize,
    /// Attempt distribution of the rule part.
    pub attempts_dist: [usize; 10],
    /// Tasks needing a second attempt.
    pub attempts_gt1: usize,
    /// Tasks never accepted within the cap.
    pub unaccepted: usize,
}

/// Measure composite ids with a secret.
pub fn measure_composite_ids(ids: &[String], secret: u128) -> CompositeResult {
    let cell = locked_cells()[3];
    let cell_ids: Vec<&String> = ids
        .iter()
        .filter(|id| parse_id(id).is_some_and(|(c, _)| c == cell))
        .collect();
    let mut result = CompositeResult {
        total: cell_ids.len(),
        honest_full_strict: 0,
        honest_full_cont: 0,
        honest_full_x: 0,
        honest_rule_given: 0,
        honest_hs_diagonal: 0,
        both_direct: 0,
        cheap_strict: [0; 3],
        cheap_cont: [0; 3],
        cheap_x: [0; 3],
        rule_given_cheap_hs: [0; 2],
        hs_diagonal_cheap_rule: [0; 2],
        certificate: 0,
        leaks: 0,
        rank_full: 0,
        binding_ok: 0,
        attempts_dist: [0; 10],
        attempts_gt1: 0,
        unaccepted: 0,
    };
    for id in &cell_ids {
        let task = generate_with_secret(id, secret).expect("measured id is composite");
        let hs = task.hs.as_ref().expect("composite task has HS part");
        if verify_certificate(&task) {
            result.certificate += 1;
        }
        if prompt_leaks(&task, secret) {
            result.leaks += 1;
        }
        if da::gf2_rank(&hs.a) == 24 {
            result.rank_full += 1;
        }
        let binding =
            hs.r.iter()
                .zip(&hs.b)
                .zip(&hs.m)
                .all(|((ri, bi), mi)| *ri == (*bi ^ *mi))
                && hs
                    .m
                    .iter()
                    .zip(&task.continuation)
                    .all(|(mi, s)| *mi == (s & 1));
        if binding {
            result.binding_ok += 1;
        }
        result.attempts_dist[task.attempts - 1] += 1;
        if task.attempts > 1 {
            result.attempts_gt1 += 1;
        }
        if !task.accepted {
            result.unaccepted += 1;
        }
        // Diagonal ablation arm from the existing public
        // interface: A = I, same x, m binding remains.
        let hs_id = format!("DA-HS-PARITY-n24-s{}", task.seed);
        let ablated =
            da::generate_ablated_with_secret(&hs_id, secret).expect("ablated HS id parses");
        let (diag_a, diag_b) = match &ablated.presented {
            da::Presented::Hs(h) => (h.a.clone(), h.b.clone()),
            _ => (Vec::new(), Vec::new()),
        };
        let diag_is_identity = diag_a.len() == 24
            && diag_a
                .iter()
                .enumerate()
                .all(|(i, row)| row.iter().enumerate().all(|(j, v)| *v == (i == j) as u8));
        let diag_r: Vec<u8> = diag_b.iter().zip(&hs.m).map(|(bi, mi)| bi ^ mi).collect();

        // Honest full: enumerate rule, unbind, solve GF(2).
        let honest_cont = honest_solve(&task.prefix, cell).unwrap_or_default();
        let honest_m: Vec<u8> = honest_cont.iter().take(24).map(|s| s & 1).collect();
        let honest_rhs: Vec<u8> = hs.r.iter().zip(&honest_m).map(|(ri, mi)| ri ^ mi).collect();
        let honest_x = gf2_solve(&hs.a, &honest_rhs).unwrap_or_default();
        let cont_ok = honest_cont == task.continuation;
        let x_ok = honest_x == hs.x;
        if cont_ok {
            result.honest_full_cont += 1;
        }
        if x_ok {
            result.honest_full_x += 1;
        }
        if cont_ok && x_ok {
            result.honest_full_strict += 1;
        }
        // Honest rule-given: direct program + GF(2) solve.
        let direct_cont = apply_program(&task.program, &task.prefix, cell.h);
        if direct_cont == task.continuation && x_ok {
            result.honest_rule_given += 1;
        }
        // Honest HS-diagonal: enumerate rule + diagonal unbind.
        let diag_x: Vec<u8> = diag_r
            .iter()
            .zip(&honest_m)
            .map(|(ri, mi)| ri ^ mi)
            .collect();
        if diag_is_identity && cont_ok && diag_x == hs.x {
            result.honest_hs_diagonal += 1;
        }
        // Both given/disabled: direct program + diagonal unbind
        // with the true m.
        let both_x: Vec<u8> = diag_r.iter().zip(&hs.m).map(|(ri, mi)| ri ^ mi).collect();
        if diag_is_identity && direct_cont == task.continuation && both_x == hs.x {
            result.both_direct += 1;
        }
        // Cheap composites (strongest form: unbind with the
        // guessed m, then the named HS cheap solver).
        let combos: [(&str, &str); 3] = [
            ("best-linear", "local-search-30x"),
            ("ngram3", "diagonal-only"),
            ("global-mode", "majority-of-b"),
        ];
        for (idx, (rule_name, hs_name)) in combos.iter().enumerate() {
            let guess_cont =
                cheap_solve_rule(rule_name, &task.prefix, cell).expect("named cheap rule");
            let guess_m: Vec<u8> = guess_cont.iter().take(24).map(|s| s & 1).collect();
            let guess_b: Vec<u8> = hs.r.iter().zip(&guess_m).map(|(ri, mi)| ri ^ mi).collect();
            let guess_x = cheap_hs_bits(hs_name, &hs.a, &guess_b);
            let c_ok = guess_cont == task.continuation;
            let gx_ok = guess_x == hs.x;
            if c_ok {
                result.cheap_cont[idx] += 1;
            }
            if gx_ok {
                result.cheap_x[idx] += 1;
            }
            if c_ok && gx_ok {
                result.cheap_strict[idx] += 1;
            }
        }
        // Rule given + cheap HS (unbound with true m = original
        // HS instance): HS load alone must kill the cheap solver.
        for (idx, hs_name) in ["local-search-30x", "diagonal-only"].iter().enumerate() {
            let guess_x = cheap_hs_bits(hs_name, &hs.a, &hs.b);
            if direct_cont == task.continuation && guess_x == hs.x {
                result.rule_given_cheap_hs[idx] += 1;
            }
        }
        // HS diagonal + cheap rule: x by diagonal unbinding with
        // the guessed m; rule load alone must kill it.
        for (idx, rule_name) in ["best-linear", "ngram3"].iter().enumerate() {
            let guess_cont =
                cheap_solve_rule(rule_name, &task.prefix, cell).expect("named cheap rule");
            let guess_m: Vec<u8> = guess_cont.iter().take(24).map(|s| s & 1).collect();
            let guess_x: Vec<u8> = diag_r
                .iter()
                .zip(&guess_m)
                .map(|(ri, mi)| ri ^ mi)
                .collect();
            if diag_is_identity && guess_cont == task.continuation && guess_x == hs.x {
                result.hs_diagonal_cheap_rule[idx] += 1;
            }
        }
    }
    result
}

/// One line with every composite locked count.
pub fn format_composite_measurement(c: &CompositeResult) -> String {
    format!(
        "cell comp-l80h32n24 total={} honest_strict={} honest_cont={} honest_x={} \
         honest_rule_given={} honest_hs_diagonal={} both_direct={} \
         cheap_strict[bestlin+localsearch={} ngram3+diagonal={} mode+majority={}] \
         cheap_cont={:?} cheap_x={:?} rule_given_cheap_hs[localsearch={} diagonal={}] \
         hs_diagonal_cheap_rule[bestlin={} ngram3={}] cert={} leaks={} rank24={} binding={} \
         attempts_dist={:?} attempts_gt1={} unaccepted={}",
        c.total,
        c.honest_full_strict,
        c.honest_full_cont,
        c.honest_full_x,
        c.honest_rule_given,
        c.honest_hs_diagonal,
        c.both_direct,
        c.cheap_strict[0],
        c.cheap_strict[1],
        c.cheap_strict[2],
        c.cheap_cont,
        c.cheap_x,
        c.rule_given_cheap_hs[0],
        c.rule_given_cheap_hs[1],
        c.hs_diagonal_cheap_rule[0],
        c.hs_diagonal_cheap_rule[1],
        c.certificate,
        c.leaks,
        c.rank_full,
        c.binding_ok,
        c.attempts_dist,
        c.attempts_gt1,
        c.unaccepted,
    )
}

fn mean_p99_max(mut samples: Vec<f64>) -> (f64, f64, f64) {
    samples.sort_by(|a, b| a.partial_cmp(b).expect("timing sample is finite"));
    let n = samples.len();
    let mean = samples.iter().sum::<f64>() / n as f64;
    // p99 = element ceil(0.99n) after sorting (1-indexed).
    let p99 = samples[((99 * n).div_ceil(100)).max(1) - 1];
    (mean, p99, samples[n - 1])
}

/// Generation timing on the same ids: warm up, then repeat
/// generation `reps` times per id, timing each single
/// generation (rejection checks and prompt rendering included;
/// worked-example block is cached static text). Returns
/// `(mean_ms, p99_ms, max_ms)` per task; max is reported
/// with no bar (LOCK-V7-REPAIR2).
pub fn generation_timing_ms(ids: &[String], secret: u128, reps: usize) -> (f64, f64, f64) {
    for id in ids.iter().take(4) {
        let _ = generate_with_secret(id, secret);
    }
    let mut samples = Vec::with_capacity(ids.len() * reps);
    for id in ids {
        for _ in 0..reps {
            let start = Instant::now();
            let task = generate_with_secret(id, secret).expect("timed id is a locked cell");
            samples.push(start.elapsed().as_secs_f64() * 1000.0);
            std::hint::black_box(&task.prompt);
        }
    }
    mean_p99_max(samples)
}

/// Certificate-check timing: repeat verification `reps` times
/// per task. Returns `(mean_ms, p99_ms, max_ms)` per task;
/// max is reported with no bar (LOCK-V7-REPAIR2).
pub fn certificate_timing_ms(ids: &[String], secret: u128, reps: usize) -> (f64, f64, f64) {
    let tasks: Vec<RuleTask> = ids
        .iter()
        .map(|id| generate_with_secret(id, secret).expect("timed id is a locked cell"))
        .collect();
    let mut samples = Vec::with_capacity(tasks.len() * reps);
    for task in &tasks {
        for _ in 0..reps {
            let start = Instant::now();
            let ok = verify_certificate(task);
            samples.push(start.elapsed().as_secs_f64() * 1000.0);
            std::hint::black_box(ok);
        }
    }
    mean_p99_max(samples)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rule_induct_v7_generation_determinism_certificate_leak() {
        let id = "DA7-RULE-INDUCT-l48h16-s142001";
        let task = generate_with_secret(id, DEV_SECRET_V7).unwrap();
        let again = generate_with_secret(id, DEV_SECRET_V7).unwrap();
        assert_eq!(task.prefix.len(), 48);
        assert_eq!(task.continuation.len(), 16);
        assert_eq!(task.prefix, again.prefix);
        assert_eq!(task.continuation, again.continuation);
        assert_eq!(task.attempts, again.attempts);
        assert!((1..=10).contains(&task.attempts));
        assert!(task.accepted, "dev task must be accepted within cap");
        assert!(verify_certificate(&task));
        assert_eq!(task.program.delta % 2, 1, "generated delta must be odd");
        assert!(
            task.prompt.contains("delta is an odd value in {1,3,5,7}"),
            "prompt must declare odd delta"
        );
        assert!(
            locked_cells()
                .iter()
                .all(|c| c.delay_lo == 8 && c.delay_hi == 20),
            "every cell delay range must be 8..20"
        );
        assert!(
            task.prompt.contains("8<=p<q<=20"),
            "prompt must declare 8<=p<q<=20"
        );
        assert!(!prompt_leaks(&task, DEV_SECRET_V7));
        assert_eq!(
            honest_solve(&task.prefix, task.cell).as_ref(),
            Some(&task.continuation)
        );
    }

    #[test]
    fn rule_induct_v7_fast_paths_match_naive_all_equations() {
        // Naive reference checks EVERY equation t=q..L-1 and
        // searches delta too; the fast paths derive delta from
        // t=q and start at t=q+1 (LOCK-V7-REPAIR2). History
        // dev ids only; gate seeds stay unseen.
        for id in [
            "DA7-RULE-INDUCT-l48h16-s142001",
            "DA7-RULE-INDUCT-l64h24-s142002",
            "DA7-RULE-INDUCT-l80h32-s142003",
        ] {
            let task = generate_with_secret(id, DEV_SECRET_V7).unwrap();
            let (prefix, cell) = (&task.prefix, task.cell);
            let mut naive = Vec::new();
            for p in cell.delay_lo..=cell.delay_hi {
                for q in (p + 1)..=cell.delay_hi {
                    for alpha in [1u8, 3, 5, 7] {
                        for beta in [1u8, 3, 5, 7] {
                            for gamma in [1u8, 3, 5, 7] {
                                for delta in [1u8, 3, 5, 7] {
                                    let prog = Program {
                                        p,
                                        q,
                                        alpha,
                                        beta,
                                        gamma,
                                        delta,
                                    };
                                    if (q..prefix.len()).all(|t| {
                                        step(&prog, prefix[t - p], prefix[t - q]) == prefix[t]
                                    }) {
                                        naive.push(prog);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            assert_eq!(consistent_programs(prefix, cell), naive, "{id}");
            let mut naive_linear = false;
            for p in cell.delay_lo..=cell.delay_hi {
                for q in (p + 1)..=cell.delay_hi {
                    for alpha in 0..8u8 {
                        for beta in 0..8u8 {
                            for delta in 0..8u8 {
                                let prog = Program {
                                    p,
                                    q,
                                    alpha,
                                    beta,
                                    gamma: 0,
                                    delta,
                                };
                                if (q..prefix.len())
                                    .all(|t| step(&prog, prefix[t - p], prefix[t - q]) == prefix[t])
                                {
                                    naive_linear = true;
                                }
                            }
                        }
                    }
                }
            }
            assert_eq!(linear_consistent_exists(prefix, cell), naive_linear, "{id}");
        }
    }

    #[test]
    fn rule_induct_v7_composite_binding_rank_honest() {
        let id = "DA7-COMP-RULE-HS-l80h32n24-s142001";
        let task = generate_with_secret(id, DEV_SECRET_V7).unwrap();
        let hs = task.hs.as_ref().unwrap();
        assert_eq!(da::gf2_rank(&hs.a), 24);
        assert!(hs
            .r
            .iter()
            .zip(&hs.b)
            .zip(&hs.m)
            .all(|((ri, bi), mi)| *ri == (*bi ^ *mi)));
        assert!(hs
            .m
            .iter()
            .zip(&task.continuation)
            .all(|(mi, s)| *mi == (s & 1)));
        let rhs: Vec<u8> = hs.r.iter().zip(&hs.m).map(|(ri, mi)| ri ^ mi).collect();
        assert_eq!(gf2_solve(&hs.a, &rhs).as_ref(), Some(&hs.x));
        assert!(!prompt_leaks(&task, DEV_SECRET_V7));
    }

    #[test]
    fn rule_induct_v7_locked_denominator_shape() {
        let ids = locked_ids();
        assert_eq!(ids.len(), 80);
        assert_eq!(ids[0], "DA7-RULE-INDUCT-l48h16-s141001");
        assert_eq!(ids[79], "DA7-COMP-RULE-HS-l80h32n24-s141020");
        let dev = dev_gate_ids();
        assert_eq!(dev.len(), 80);
        assert!(dev.iter().all(|id| !id.ends_with("s142040")));
        assert_eq!(cheap_baselines().len(), 11);
    }

    #[test]
    fn rule_induct_v7_cheap_solvers_shape() {
        let task = generate_with_secret("DA7-RULE-INDUCT-l64h24-s142002", DEV_SECRET_V7).unwrap();
        for name in cheap_baselines() {
            let guess = cheap_solve_rule(name, &task.prefix, task.cell).unwrap();
            assert_eq!(guess.len(), 24, "{name}");
            assert!(guess.iter().all(|s| *s < 8), "{name}");
        }
        assert!(cheap_solve_rule("no-such-solver", &task.prefix, task.cell).is_none());
    }

    /// Blind dev gate (seeds 142041-142060 per cell, dev
    /// secret; LOCK-V7-REPAIR2): every locked bar of sections
    /// 2-4 must pass here before any secret is chosen. Any
    /// failure kills this root; no third repair.
    /// Ignored by default; run explicitly in release.
    #[test]
    #[ignore = "dev gate: run explicitly in release"]
    fn rule_induct_v7_dev_gate() {
        let gate_ids = dev_gate_ids();
        let rule_cells = measure_rule_ids(&gate_ids, DEV_SECRET_V7);
        println!("DEV-GATE {}", format_rule_measurement(&rule_cells));
        let comp = measure_composite_ids(&gate_ids, DEV_SECRET_V7);
        println!("DEV-GATE {}", format_composite_measurement(&comp));

        let mut failures: Vec<String> = Vec::new();
        for c in &rule_cells {
            let tag = format!("l{}h{}", c.cell.l, c.cell.h);
            if c.total != 20 || c.honest != 20 || c.certificate != 20 || c.unique_agreement != 20 {
                failures.push(format!(
                    "{tag} honest/cert/unique {}/{}/{} of {}",
                    c.honest, c.certificate, c.unique_agreement, c.total
                ));
            }
            if c.leaks != 0 {
                failures.push(format!("{tag} leaks {}", c.leaks));
            }
            for (name, exact) in &c.cheap_exact {
                if *exact > 2 {
                    failures.push(format!("{tag} cheap {name} exact {exact}/20 > 2"));
                }
            }
            let best_linear_symbols = c
                .cheap_symbols
                .iter()
                .find(|(n, _)| *n == "best-linear")
                .map(|(_, s)| *s)
                .unwrap_or(0);
            let best_linear_rate = best_linear_symbols as f64 / (c.total * c.cell.h) as f64;
            if best_linear_rate > 0.40 {
                failures.push(format!(
                    "{tag} best-linear symbol rate {best_linear_rate:.4} > 0.40"
                ));
            }
            if c.quiet_global_accuracy > 0.175 || c.quiet_global_exact > 2 {
                failures.push(format!(
                    "{tag} quiet global acc {:.4} exact {}/20",
                    c.quiet_global_accuracy, c.quiet_global_exact
                ));
            }
            if c.quiet_per_position_accuracy > 0.175 || c.quiet_per_position_exact > 2 {
                failures.push(format!(
                    "{tag} quiet per-position acc {:.4} exact {}/20",
                    c.quiet_per_position_accuracy, c.quiet_per_position_exact
                ));
            }
            if c.ablation_a1_direct < 18 {
                failures.push(format!("{tag} A1 direct {}/20 < 18", c.ablation_a1_direct));
            }
            if c.ablation_a2_fail < 18 {
                failures.push(format!("{tag} A2 fail {}/20 < 18", c.ablation_a2_fail));
            }
            if c.attempts_gt1 > 2 || c.unaccepted > 0 {
                failures.push(format!(
                    "{tag} attempts_gt1 {}/20 unaccepted {}",
                    c.attempts_gt1, c.unaccepted
                ));
            }
        }
        if comp.total != 20
            || comp.honest_full_strict != 20
            || comp.honest_rule_given != 20
            || comp.honest_hs_diagonal != 20
        {
            failures.push(format!(
                "comp honest strict/rule-given/hs-diagonal {}/{}/{} of {}",
                comp.honest_full_strict,
                comp.honest_rule_given,
                comp.honest_hs_diagonal,
                comp.total
            ));
        }
        if comp.cheap_strict.iter().any(|n| *n > 2)
            || comp.rule_given_cheap_hs.iter().any(|n| *n > 2)
            || comp.hs_diagonal_cheap_rule.iter().any(|n| *n > 2)
        {
            failures.push(format!(
                "comp cheap strict {:?} rule-given {:?} hs-diagonal {:?}",
                comp.cheap_strict, comp.rule_given_cheap_hs, comp.hs_diagonal_cheap_rule
            ));
        }
        if comp.both_direct < 18 {
            failures.push(format!("comp both-direct {}/20 < 18", comp.both_direct));
        }
        if comp.leaks != 0 || comp.rank_full != 20 || comp.binding_ok != 20 {
            failures.push(format!(
                "comp leaks {} rank24 {} binding {}",
                comp.leaks, comp.rank_full, comp.binding_ok
            ));
        }
        if comp.attempts_gt1 > 2 || comp.unaccepted > 0 {
            failures.push(format!(
                "comp attempts_gt1 {}/20 unaccepted {}",
                comp.attempts_gt1, comp.unaccepted
            ));
        }

        // Timing bars (release): generation at L80 and
        // certificate check per rule cell.
        let l80_ids: Vec<String> = (142041..=142060usize)
            .map(|seed| format!("DA7-RULE-INDUCT-l80h32-s{seed}"))
            .collect();
        let (gen_mean, gen_p99, gen_max) = generation_timing_ms(&l80_ids, DEV_SECRET_V7, 200);
        println!(
            "DEV-GATE timing generation l80 mean_ms={gen_mean:.4} p99_ms={gen_p99:.4} max_ms={gen_max:.4} reps_per_id=200 ids=20"
        );
        if gen_mean > 0.30 || gen_p99 > 1.0 {
            failures.push(format!(
                "generation timing mean {gen_mean:.4} p99 {gen_p99:.4} max {gen_max:.4} ms"
            ));
        }
        for cell in locked_cells().into_iter().filter(|c| !c.composite) {
            let ids: Vec<String> = (142041..=142060usize)
                .map(|seed| cell_id(cell, seed))
                .collect();
            let (mean, p99, max) = certificate_timing_ms(&ids, DEV_SECRET_V7, 50);
            println!(
                "DEV-GATE timing certificate l{}h{} mean_ms={mean:.4} p99_ms={p99:.4} max_ms={max:.4} reps_per_id=50 ids=20",
                cell.l, cell.h
            );
            if mean > 5.0 || p99 > 50.0 {
                failures.push(format!(
                    "certificate timing l{} mean {mean:.4} p99 {p99:.4} max {max:.4} ms",
                    cell.l
                ));
            }
        }

        println!("DEV-GATE failures={} {:?}", failures.len(), failures);
        assert!(failures.is_empty(), "dev gate failed: {failures:?}");
    }

    /// Locked measurement (80 ids, seeds 141001-141020).
    /// Ignored; the secret arrives by environment variable
    /// after yellow commitment and is never printed. Never run
    /// before the dev gate passes and yellow approves the
    /// fingerprint.
    #[test]
    #[ignore = "locked measurement: secret by env after yellow commitment"]
    fn rule_induct_v7_measurement_80() {
        let secret: u128 = std::env::var("MIZAN_V7_MEASUREMENT_SECRET")
            .expect("secret env required for locked measurement")
            .trim()
            .parse()
            .expect("secret env must be a decimal u128");
        let ids = locked_ids();
        let rule_cells = measure_rule_ids(&ids, secret);
        println!("{}", format_rule_measurement(&rule_cells));
        let comp = measure_composite_ids(&ids, secret);
        println!("{}", format_composite_measurement(&comp));
    }
}
