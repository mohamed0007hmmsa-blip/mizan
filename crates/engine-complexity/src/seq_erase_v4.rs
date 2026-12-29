//! SEQ-ERASE (difficulty v4R, diagnostic only).
//!
//! Locked design (yellow/LOCK-V4.md + LOCK-V4-AMENDMENT.md,
//! `difficulty-v4R`): `r = 8`
//! registers `R0..R7`, values `0..7` (`q = 8`), a planted initial
//! state **given in the prompt** (without it the final state is
//! not determined by the prompt — red pre-attack dilemma, resolved
//! in the lock by declaring the initial state), then `T` operations
//! applied top to bottom, all arithmetic modulo 8. The question is
//! the full final state in order. An exact simulator solves every
//! task deterministically (honest ceiling); no general computational
//! hardness is claimed. The declared load is only coupled state
//! carried across time with irreversible erase, for a restricted
//! solver / a model without intermediate writing.
//!
//! Cells: `T in {24, 48, 96}` x erase ratio `e in {0.25, 0.50}`
//! (6 cells). Erase count is exactly `e*T`, half `ERASE-ADD` and
//! half `ERASE-FOLD`; `COND` count is exactly `t/4` (v4R blind
//! repair: COND dose no longer halves as erase doubles);
//! `rest = t - erase - cond` alternates `SWAP`/`ADD`/`SUB`.
//! Counts erase/COND/rest: t24e25 6/6/12, t24e50 12/6/6,
//! t48e25 12/12/24, t48e50 24/12/12, t96e25 24/24/48,
//! t96e50 48/24/24. Operation-type order is
//! shuffled by seed+secret. Targets are one permuted cycle of
//! `0..7` repeated (each register targeted `floor(T/8)` or
//! `ceil(T/8)` times); sources/condition are distinct from the
//! target and from each other; `c in 0..7` from the same PRNG.
//! No rejection or regeneration for any reason: generation attempts
//! = 1 per task, checked and reported. Seed derivation is the
//! existing `seed_from_id_and_secret` (hash of secret and id); the
//! secret is never rendered in the prompt (mechanically checked).
//!
//! Certificate: initial state + operation list + final state +
//! hash. An independent checker re-parses the operations **from the
//! prompt text itself**, replays them, and matches the final state
//! and hash. Uniqueness is by determinism of replay from the
//! prompt. Prompt fairness: every operation, modulo, order, the
//! initial state, a complete worked example from dev seeds
//! (`t24e25-s93001`, dev secret; disjoint from dev/fit/locked
//! seeds), the exact answer skeleton, and every scorer strictness
//! are stated literally; whitespace-only difference is a form
//! defect, not a content zero. No id/seed/secret in the prompt.
//!
//! Cheap battery (lock §3), hard budget `30*T` step-state units
//! per task per solver, every candidate evaluation / decomposed
//! step counted 1, starts and randomness inside the budget, cheap
//! seeds fixed constants (never the measurement secret): marginal
//! mode per register and a wide frozen signature classifier (both
//! fitted only on fit seeds 92001-92060 with the declared dev
//! secret), coupling-dropped partial simulation (sources at their
//! initial values), condition-dropped simulation (always the else
//! branch), erase-dropped simulation (old value kept),
//! greedy last-touch equation with stale (initial) sources, local
//! hill-climbing on a signature/last-touch objective only
//! (one-register changes, first improvement, priced random
//! restarts), backward inversion from the marginal guess through
//! reversible operations stopping at the first erase, copying the
//! initial state, and priced uniform random. Counting is generous
//! to the attacker where declared (beam counts output-value
//! evaluations per written register, not inner convolution pairs;
//! signature/marginal count one unit per register prediction), so
//! a cheap failure is not an artifact of stingy counting. The full
//! exact simulation is the honest ceiling, never a cheap solver;
//! any wider search would be diagnostic, priced, outside the bar.
//! Honest ceiling beside the ten cheap solvers (yellow amendment
//! section 1): decomposed per-register beam width 4 and 16. With
//! the initial state given, every per-register marginal stays a
//! point mass, so beam propagation is exact replay in distribution
//! form — an honest simulator in disguise
//! under the lock's classification rule, reported separately as
//! `honest_ceiling_beam[beam4=.. beam16=..]`, never hidden, never
//! weakened, excluded from the cheap bar and from `units_max`.
//! No resistance to exact marginal propagation is claimed.
//! Bars (not lowered): each of the ten cheap solvers `<= 2/20` exact
//! per cell; marginal and signature quietness per-register accuracy
//! `<= 0.175` (= 1/8 + 0.050) and exact `<= 2/20` per cell; honest
//! / certificate / uniqueness `20/20`, leaks `0/20`, attempts 1.
//!
//! Ablation gate A1 (separate): same operations/targets/order but
//! every source read replaced by the operation constant `c`
//! (registers decoupled; declared ablated semantics in
//! `ablated_final`). The independent per-register tracker must
//! reach `>= 18/20` on the ablated variant and `<= 2/20` on the
//! full variant per cell, else no load separation.
//!
//! Diagnostics reported beside the bars, never as the claim:
//! per-register backward dependency-cone size (effective `T` per
//! asked register; the union cone is `T` by construction since all
//! registers are asked), untouched-register count, last-write-is-
//! erase count, final-value distribution counts, maximum budget
//! units used, and generation timing (release bar at `t96`: mean
//! `<= 0.10` ms/task, max `<= 1.0` ms, measured by repeating
//! generation on the same ids after measurement; generation is
//! `O(T)` operations + `O(r)` state with no search rejection, and
//! the worked-example block is cached static text).
//!
//! Diagnostic only; headline stays refused (memorization ruler
//! pass 0/11, fail 11/11) regardless. No AI-difficulty sentence,
//! no Rust = Lean equality, follows from this module alone. The
//! locked denominator (120 ids, seeds 82001-82020) is never
//! measured before fingerprint + yellow secret commitment; the
//! ignored measurement test reads the secret from the environment
//! and never prints it.

use crate::difficulty_asymmetry::{seed_from_id, seed_from_id_and_secret, Rng};
use crate::exact_cover_planning::{fit_logistic, SignatureClassifier};
use std::sync::OnceLock;
use std::time::Instant;

/// Number of registers (`r` in the lock).
pub const REGISTERS: usize = 8;
/// Register modulus (`q` in the lock); values are `0..7`.
pub const MODULUS: u8 = 8;
/// Declared dev secret for dev/fit/prompt-dev seeds only. Never
/// used for the locked denominator.
pub const DEV_SECRET_V4: u128 = 0xDA4_2026_1228_DE71_0001_0002_0003_0004;

/// Locked cells `(T, erase percent)`, in lock order.
pub fn locked_cells() -> [(usize, usize); 6] {
    [(24, 25), (24, 50), (48, 25), (48, 50), (96, 25), (96, 50)]
}

/// Locked denominator ids: 6 cells x seeds 82001-82020 = 120.
/// Never measured before fingerprint + yellow secret commitment.
pub fn locked_seq_erase_ids() -> Vec<String> {
    let mut ids = Vec::with_capacity(120);
    for (t, e) in locked_cells() {
        for seed in 82001..=82020usize {
            ids.push(format!("DA4-SEQ-ERASE-r8q8-t{t}e{e}-s{seed}"));
        }
    }
    ids
}

/// Operation kinds, locked set.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OpKind {
    /// `SWAP i j`: exchange `Ri` and `Rj` simultaneously.
    Swap,
    /// `ADD i j c`: `Ri := (Ri + Rj + c) mod 8`.
    Add,
    /// `SUB i j`: `Ri := (Ri - Rj) mod 8`.
    Sub,
    /// `COND i j k`: if `Rk` even swap `Ri,Rj`, else
    /// `Ri := (Ri + Rj) mod 8`.
    Cond,
    /// `ERASE-ADD i a b c`: `Ri := (Ra + Rb + c) mod 8`, old `Ri`
    /// discarded (many-to-one).
    EraseAdd,
    /// `ERASE-FOLD i a b c`:
    /// `Ri := (2*(Ra mod 4) + (Rb mod 2) + c) mod 8`, old `Ri`
    /// discarded (many-to-one).
    EraseFold,
}

impl OpKind {
    fn name(self) -> &'static str {
        match self {
            OpKind::Swap => "SWAP",
            OpKind::Add => "ADD",
            OpKind::Sub => "SUB",
            OpKind::Cond => "COND",
            OpKind::EraseAdd => "ERASE-ADD",
            OpKind::EraseFold => "ERASE-FOLD",
        }
    }
    fn index(self) -> usize {
        match self {
            OpKind::Swap => 0,
            OpKind::Add => 1,
            OpKind::Sub => 2,
            OpKind::Cond => 3,
            OpKind::EraseAdd => 4,
            OpKind::EraseFold => 5,
        }
    }
    /// Whether this kind is an erase (old target value discarded).
    pub fn is_erase(self) -> bool {
        matches!(self, OpKind::EraseAdd | OpKind::EraseFold)
    }
}

/// One operation. Field meaning by kind: `i` is always the target;
/// `j` is the second register (`SWAP`/`ADD`/`SUB`/`COND`) or first
/// erase source `a`; `k` is the condition register (`COND`) or
/// second erase source `b`, and `usize::MAX` when unused; `c` is
/// the constant in `0..7`, drawn for every operation but rendered
/// in the prompt only for `ADD`/`ERASE-ADD`/`ERASE-FOLD` (the
/// ablated variant presents it as the constant source).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Op {
    /// Operation kind.
    pub kind: OpKind,
    /// Target register.
    pub i: usize,
    /// Second register / first erase source.
    pub j: usize,
    /// Condition register / second erase source, or `usize::MAX`.
    pub k: usize,
    /// Constant `0..7`.
    pub c: u8,
}

impl Op {
    /// Registers this operation writes.
    pub fn writes(&self) -> Vec<usize> {
        match self.kind {
            OpKind::Swap | OpKind::Cond => vec![self.i, self.j],
            _ => vec![self.i],
        }
    }
    /// Registers this operation reads (excluding the target's own
    /// old value where it is also read; see `reads_old_target`).
    pub fn sources(&self) -> Vec<usize> {
        match self.kind {
            OpKind::Swap | OpKind::Add | OpKind::Sub => vec![self.j],
            OpKind::Cond | OpKind::EraseAdd | OpKind::EraseFold => vec![self.j, self.k],
        }
    }
    fn render_into(&self, out: &mut String) {
        // Byte-identical to the declared prompt operation lines;
        // manual digit pushes avoid per-operation allocation
        // (generation-cost bar, dev tuning decision recorded in
        // the fingerprint).
        let digit = |out: &mut String, v: usize| {
            out.push((b'0' + v as u8) as char);
        };
        out.push_str(self.kind.name());
        out.push(' ');
        digit(out, self.i);
        out.push(' ');
        digit(out, self.j);
        match self.kind {
            OpKind::Add => {
                out.push(' ');
                digit(out, self.c as usize);
            }
            OpKind::Cond => {
                out.push(' ');
                digit(out, self.k);
            }
            OpKind::EraseAdd | OpKind::EraseFold => {
                out.push(' ');
                digit(out, self.k);
                out.push(' ');
                digit(out, self.c as usize);
            }
            OpKind::Swap | OpKind::Sub => {}
        }
    }
}

/// A generated SEQ-ERASE task. `id` is engine-private and never
/// rendered in `prompt`.
#[derive(Debug, Clone)]
pub struct SeqEraseTask {
    /// Engine-private task id (never in the prompt).
    pub id: String,
    /// Operation count `T`.
    pub t: usize,
    /// Erase percent (25 or 50).
    pub erase_pct: usize,
    /// Planted initial state, given in the prompt.
    pub initial: [u8; REGISTERS],
    /// Operations in presented order.
    pub ops: Vec<Op>,
    /// Unique final state by deterministic replay.
    pub final_state: [u8; REGISTERS],
    /// Fair prompt text (no id/seed/secret).
    pub prompt: String,
    /// Certificate hash over initial + operations + final.
    pub certificate_hash: u64,
    /// Generation attempts; always 1 (no rejection, by lock).
    pub attempts: usize,
}

fn parse_id(id: &str) -> Option<(usize, usize, usize)> {
    // DA4-SEQ-ERASE-r8q8-t<T>e<E>-s<seed>
    let rest = id.strip_prefix("DA4-SEQ-ERASE-r8q8-t")?;
    let (t_str, rest) = rest.split_once('e')?;
    let (e_str, seed_str) = rest.split_once("-s")?;
    let t: usize = t_str.parse().ok()?;
    let e: usize = e_str.parse().ok()?;
    let seed: usize = seed_str.parse().ok()?;
    if !locked_cells().contains(&(t, e)) {
        return None;
    }
    Some((t, e, seed))
}

/// Exact operation-kind counts for a cell: erase exactly `e*T`
/// (half add, half fold), `COND` exactly `t/4` (v4R), and
/// `rest = t - erase - cond` alternating `SWAP`/`ADD`/`SUB`
/// starting with `SWAP` (counts differ by at most one).
pub fn op_kind_counts(t: usize, erase_pct: usize) -> [(OpKind, usize); 6] {
    let erase = t * erase_pct / 100;
    let erase_add = erase / 2;
    let erase_fold = erase - erase_add;
    let cond = t / 4;
    let rest = t - erase - cond;
    let mut counts = [0usize; 3];
    for n in 0..rest {
        counts[n % 3] += 1;
    }
    [
        (OpKind::Swap, counts[0]),
        (OpKind::Add, counts[1]),
        (OpKind::Sub, counts[2]),
        (OpKind::Cond, cond),
        (OpKind::EraseAdd, erase_add),
        (OpKind::EraseFold, erase_fold),
    ]
}

/// Apply one operation to a state (exact semantics as rendered in
/// the prompt: reads see values just before the operation, writes
/// take effect immediately).
pub fn apply_op(state: &mut [u8; REGISTERS], op: &Op) {
    let m = MODULUS as i32;
    match op.kind {
        OpKind::Swap => state.swap(op.i, op.j),
        OpKind::Add => {
            state[op.i] = ((state[op.i] as i32 + state[op.j] as i32 + op.c as i32) % m) as u8;
        }
        OpKind::Sub => {
            state[op.i] = ((state[op.i] as i32 - state[op.j] as i32).rem_euclid(m)) as u8;
        }
        OpKind::Cond => {
            if state[op.k] % 2 == 0 {
                state.swap(op.i, op.j);
            } else {
                state[op.i] = ((state[op.i] as i32 + state[op.j] as i32) % m) as u8;
            }
        }
        OpKind::EraseAdd => {
            state[op.i] = ((state[op.j] as i32 + state[op.k] as i32 + op.c as i32) % m) as u8;
        }
        OpKind::EraseFold => {
            state[op.i] = ((2 * (state[op.j] % 4) + (state[op.k] % 2) + op.c) % MODULUS) as u8;
        }
    }
}

/// Exact simulator (honest ceiling): replay all operations.
pub fn simulate(initial: [u8; REGISTERS], ops: &[Op]) -> [u8; REGISTERS] {
    let mut state = initial;
    for op in ops {
        apply_op(&mut state, op);
    }
    state
}

fn certificate_hash(initial: &[u8; REGISTERS], ops: &[Op], fin: &[u8; REGISTERS]) -> u64 {
    // FNV-1a over a canonical rendering; integrity tag, not a
    // cryptographic boundary (declared).
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let mut feed = |bytes: &[u8]| {
        for &b in bytes {
            h ^= b as u64;
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        }
    };
    feed(initial);
    for op in ops {
        feed(op.kind.name().as_bytes());
        feed(&[op.i as u8, op.j as u8, op.k as u8, op.c]);
    }
    feed(fin);
    h
}

fn generate_raw(id: &str, secret: u128) -> Option<(usize, usize, [u8; REGISTERS], Vec<Op>)> {
    let (t, e, _seed) = parse_id(id)?;
    let mut rng = Rng::new(seed_from_id_and_secret(id, secret));
    let mut initial = [0u8; REGISTERS];
    for v in initial.iter_mut() {
        *v = rng.below(MODULUS as usize) as u8;
    }
    // Operation kinds with exact locked counts, order shuffled.
    let mut kinds: Vec<OpKind> = Vec::with_capacity(t);
    for (kind, n) in op_kind_counts(t, e) {
        kinds.extend(std::iter::repeat(kind).take(n));
    }
    rng.shuffle(&mut kinds);
    // Targets: one permuted cycle of 0..7 repeated.
    let mut perm: Vec<usize> = (0..REGISTERS).collect();
    rng.shuffle(&mut perm);
    let mut ops = Vec::with_capacity(t);
    for (idx, kind) in kinds.into_iter().enumerate() {
        let i = perm[idx % REGISTERS];
        let need = match kind {
            OpKind::Swap | OpKind::Add | OpKind::Sub => 1,
            _ => 2,
        };
        let mut pool = [0usize; REGISTERS - 1];
        let mut filled = 0;
        for x in 0..REGISTERS {
            if x != i {
                pool[filled] = x;
                filled += 1;
            }
        }
        rng.shuffle(&mut pool);
        let j = pool[0];
        let k = if need == 2 { pool[1] } else { usize::MAX };
        let c = rng.below(MODULUS as usize) as u8;
        ops.push(Op { kind, i, j, k, c });
    }
    Some((t, e, initial, ops))
}

fn state_line(state: &[u8; REGISTERS]) -> String {
    let mut s = String::with_capacity(REGISTERS * 5);
    for r in 0..REGISTERS {
        if r > 0 {
            s.push(' ');
        }
        s.push('R');
        s.push((b'0' + r as u8) as char);
        s.push('=');
        s.push((b'0' + state[r]) as char);
    }
    s
}

fn task_block(initial: &[u8; REGISTERS], ops: &[Op]) -> String {
    let mut s = String::with_capacity(64 + ops.len() * 24);
    s.push_str("Initial: ");
    s.push_str(&state_line(initial));
    s.push_str("\nOperations:\n");
    for (n, op) in ops.iter().enumerate() {
        // Operation numbering, byte-identical to "{n}. {op}\n".
        let num = n + 1;
        if num >= 10 {
            s.push((b'0' + (num / 10) as u8) as char);
        }
        s.push((b'0' + (num % 10) as u8) as char);
        s.push_str(". ");
        op.render_into(&mut s);
        s.push('\n');
    }
    s
}

fn example_block() -> &'static str {
    static EXAMPLE: OnceLock<String> = OnceLock::new();
    EXAMPLE.get_or_init(|| {
        // Complete worked example from prompt-dev seeds (93001),
        // dev secret; disjoint from dev/fit/locked denominators.
        let (_t, _e, initial, ops) =
            generate_raw("DA4-SEQ-ERASE-r8q8-t24e25-s93001", DEV_SECRET_V4)
                .expect("example id is a locked cell");
        let fin = simulate(initial, &ops);
        format!(
            "EXAMPLE (solved):\n{}Final: {}\n",
            task_block(&initial, &ops),
            state_line(&fin)
        )
    })
}

fn render_prompt(initial: &[u8; REGISTERS], ops: &[Op]) -> String {
    format!(
        "There are 8 registers R0 R1 R2 R3 R4 R5 R6 R7. Each register holds one digit from 0 to 7. \
All arithmetic is modulo 8, so every result is a digit from 0 to 7. \
Apply the operations in the listed order, from the first to the last. \
Each operation reads the register values as they are just before that operation, \
and its writes take effect immediately for the next operation. \
Registers an operation does not write keep their values.\n\
Operation meanings (i, j, k, a, b are register numbers, c is a digit from 0 to 7):\n\
SWAP i j: Ri and Rj exchange values at the same time.\n\
ADD i j c: Ri becomes (Ri + Rj + c) modulo 8. Rj is unchanged.\n\
SUB i j: Ri becomes (Ri - Rj) modulo 8, as a digit from 0 to 7. Rj is unchanged.\n\
COND i j k: if Rk is even, Ri and Rj exchange values at the same time; \
otherwise Ri becomes (Ri + Rj) modulo 8 and Rj is unchanged. Rk is unchanged either way.\n\
ERASE-ADD i a b c: Ri becomes (Ra + Rb + c) modulo 8. The old value of Ri is discarded \
and does not affect the result. Ra and Rb are unchanged.\n\
ERASE-FOLD i a b c: Ri becomes (2*(Ra modulo 4) + (Rb modulo 2) + c) modulo 8. \
The old value of Ri is discarded and does not affect the result. Ra and Rb are unchanged.\n\
{example}\
TASK:\n{task}\
Answer with exactly one line in exactly this form: R0=<d> R1=<d> R2=<d> R3=<d> R4=<d> R5=<d> R6=<d> R7=<d> \
where each <d> is the final digit of that register. No extra text. \
A difference only in whitespace is a form defect, not a content error; \
any wrong digit is a content error.\n",
        example = example_block(),
        task = task_block(initial, ops),
    )
}

/// Generate a task from an id and secret. No rejection: exactly
/// one attempt, always succeeds for a locked-cell id.
pub fn generate_seq_erase_with_secret(id: &str, secret: u128) -> Option<SeqEraseTask> {
    let (t, e, initial, ops) = generate_raw(id, secret)?;
    let final_state = simulate(initial, &ops);
    let prompt = render_prompt(&initial, &ops);
    let hash = certificate_hash(&initial, &ops, &final_state);
    Some(SeqEraseTask {
        id: id.to_string(),
        t,
        erase_pct: e,
        initial,
        ops,
        final_state,
        prompt,
        certificate_hash: hash,
        attempts: 1,
    })
}

/// Independent prompt parser: reads the initial state and the
/// operation list from the TASK section of the prompt text itself
/// (never from generator internals).
pub fn parse_prompt(prompt: &str) -> Option<([u8; REGISTERS], Vec<Op>)> {
    let task_section = prompt.split("\nTASK:\n").nth(1)?;
    let mut initial = [0u8; REGISTERS];
    let mut ops = Vec::new();
    let mut in_ops = false;
    for line in task_section.lines() {
        let line = line.trim();
        if let Some(rest) = line.strip_prefix("Initial:") {
            for part in rest.split_whitespace() {
                let (name, value) = part.split_once('=')?;
                let r: usize = name.strip_prefix('R')?.parse().ok()?;
                if r >= REGISTERS {
                    return None;
                }
                initial[r] = value.parse().ok()?;
            }
        } else if line == "Operations:" {
            in_ops = true;
        } else if in_ops {
            if line.is_empty() || line.starts_with("Answer") {
                break;
            }
            // Strip the "N. " numbering.
            let body = match line.split_once(". ") {
                Some((num, rest)) if num.chars().all(|ch| ch.is_ascii_digit()) => rest,
                _ => line,
            };
            let parts: Vec<&str> = body.split_whitespace().collect();
            let num = |s: &str| s.parse::<usize>().ok();
            let op = match parts.as_slice() {
                ["SWAP", i, j] => Op {
                    kind: OpKind::Swap,
                    i: num(i)?,
                    j: num(j)?,
                    k: usize::MAX,
                    c: 0,
                },
                ["ADD", i, j, c] => Op {
                    kind: OpKind::Add,
                    i: num(i)?,
                    j: num(j)?,
                    k: usize::MAX,
                    c: c.parse().ok()?,
                },
                ["SUB", i, j] => Op {
                    kind: OpKind::Sub,
                    i: num(i)?,
                    j: num(j)?,
                    k: usize::MAX,
                    c: 0,
                },
                ["COND", i, j, k] => Op {
                    kind: OpKind::Cond,
                    i: num(i)?,
                    j: num(j)?,
                    k: num(k)?,
                    c: 0,
                },
                ["ERASE-ADD", i, a, b, c] => Op {
                    kind: OpKind::EraseAdd,
                    i: num(i)?,
                    j: num(a)?,
                    k: num(b)?,
                    c: c.parse().ok()?,
                },
                ["ERASE-FOLD", i, a, b, c] => Op {
                    kind: OpKind::EraseFold,
                    i: num(i)?,
                    j: num(a)?,
                    k: num(b)?,
                    c: c.parse().ok()?,
                },
                _ => return None,
            };
            if op.i >= REGISTERS || op.j >= REGISTERS || (op.k != usize::MAX && op.k >= REGISTERS) {
                return None;
            }
            ops.push(op);
        }
    }
    if ops.is_empty() {
        return None;
    }
    Some((initial, ops))
}

/// Certificate check: re-parse the prompt, replay, and match the
/// final state and certificate hash. The parsed operations must
/// also match the generated ones on every rendered field (`c` of
/// `SWAP`/`SUB`/`COND` is not rendered and is excluded).
pub fn verify_certificate(task: &SeqEraseTask) -> bool {
    let Some((initial, ops)) = parse_prompt(&task.prompt) else {
        return false;
    };
    if initial != task.initial || ops.len() != task.ops.len() {
        return false;
    }
    for (parsed, generated) in ops.iter().zip(&task.ops) {
        if parsed.kind != generated.kind
            || parsed.i != generated.i
            || parsed.j != generated.j
            || parsed.k != generated.k
        {
            return false;
        }
        if matches!(
            parsed.kind,
            OpKind::Add | OpKind::EraseAdd | OpKind::EraseFold
        ) && parsed.c != generated.c
        {
            return false;
        }
    }
    let replayed = simulate(initial, &ops);
    replayed == task.final_state
        && certificate_hash(&task.initial, &task.ops, &task.final_state) == task.certificate_hash
}

/// Automated leak check on the prompt text: task id, seed, or
/// secret (decimal or hex) appearing anywhere is a leak.
pub fn prompt_leaks(task: &SeqEraseTask, secret: u128) -> bool {
    let seed = parse_id(&task.id).map(|(_, _, s)| s.to_string());
    task.prompt.contains(&task.id)
        || task.prompt.contains("DA4")
        || seed.map_or(false, |s| task.prompt.contains(&s))
        || task.prompt.contains(&secret.to_string())
        || task.prompt.contains(&format!("{secret:x}"))
}

/// Ablated final state (gate A1): same operations/targets/order,
/// but every source read is replaced by the operation constant
/// `c`, so registers are decoupled. Declared semantics: `SWAP`
/// sets both written registers to `c`; `ADD` is `Ri := Ri + c + c`;
/// `SUB` is `Ri := Ri - c`; `COND` branches on the parity of `c`
/// (even: both written registers become `c`; odd: `Ri := Ri + c`);
/// `ERASE-ADD` is `Ri := c + c + c`; `ERASE-FOLD` is
/// `Ri := (2*(c mod 4) + (c mod 2) + c) mod 8`. All modulo 8.
pub fn ablated_final(task: &SeqEraseTask) -> [u8; REGISTERS] {
    let mut state = task.initial;
    for op in &task.ops {
        apply_ablated(&mut state, op);
    }
    state
}

fn apply_ablated(state: &mut [u8; REGISTERS], op: &Op) {
    let c = op.c;
    match op.kind {
        OpKind::Swap => {
            state[op.i] = c;
            state[op.j] = c;
        }
        OpKind::Add => state[op.i] = (state[op.i] + c + c) % MODULUS,
        OpKind::Sub => state[op.i] = (state[op.i] + MODULUS - c) % MODULUS,
        OpKind::Cond => {
            if c % 2 == 0 {
                state[op.i] = c;
                state[op.j] = c;
            } else {
                state[op.i] = (state[op.i] + c) % MODULUS;
            }
        }
        OpKind::EraseAdd => state[op.i] = (c + c + c) % MODULUS,
        OpKind::EraseFold => {
            state[op.i] = (2 * (c % 4) + (c % 2) + c) % MODULUS;
        }
    }
}

/// Independent per-register tracker for the ablated variant: each
/// register is tracked using only operations that write it, its
/// own old value, and the constants. On the full variant the same
/// tracker output is compared against the coupled final state.
pub fn independent_tracker(task: &SeqEraseTask) -> [u8; REGISTERS] {
    let mut out = task.initial;
    for r in 0..REGISTERS {
        let mut value = task.initial[r];
        for op in &task.ops {
            if !op.writes().contains(&r) {
                continue;
            }
            let mut single = [0u8; REGISTERS];
            single[r] = value;
            // Apply the ablated semantics to a state holding only
            // this register's tracked value; ablated writes depend
            // only on the written register's own value and `c`.
            apply_ablated(&mut single, op);
            value = single[r];
        }
        out[r] = value;
    }
    out
}

/// Backward dependency-cone diagnostic: for each final register,
/// the number of operations that can affect it (backward slicing).
/// Also returns the union cone size over all registers.
pub fn dependency_cones(task: &SeqEraseTask) -> ([usize; REGISTERS], usize) {
    let mut per_register = [0usize; REGISTERS];
    let mut union = vec![false; task.ops.len()];
    for r in 0..REGISTERS {
        let mut needed = [false; REGISTERS];
        needed[r] = true;
        let mut cone = 0usize;
        for (idx, op) in task.ops.iter().enumerate().rev() {
            let writes = op.writes();
            if !writes.iter().any(|&w| needed[w]) {
                continue;
            }
            cone += 1;
            union[idx] = true;
            match op.kind {
                OpKind::Swap => {
                    // New Ri = old Rj and new Rj = old Ri.
                    let need_i = needed[op.i];
                    let need_j = needed[op.j];
                    needed[op.i] = need_j;
                    needed[op.j] = need_i;
                }
                OpKind::Add | OpKind::Sub => {
                    // Old Ri and Rj both needed.
                    needed[op.j] = true;
                }
                OpKind::Cond => {
                    // Either branch may occur: old Ri, Rj, Rk all
                    // potentially needed (conservative, declared).
                    needed[op.i] = true;
                    needed[op.j] = true;
                    needed[op.k] = true;
                }
                OpKind::EraseAdd | OpKind::EraseFold => {
                    // Old Ri discarded: no longer needed.
                    needed[op.i] = false;
                    needed[op.j] = true;
                    needed[op.k] = true;
                }
            }
        }
        per_register[r] = cone;
    }
    (per_register, union.iter().filter(|&&u| u).count())
}

/// Frozen per-cell classifiers: marginal mode per register and
/// wide signature logistic classifiers (one per value, pooled
/// over registers), fitted only on fit seeds 92001-92060 with the
/// declared dev secret.
pub struct FrozenClassifiers {
    /// Modal final value per register on the fit set.
    pub marginal_mode: [u8; REGISTERS],
    /// One-vs-rest logistic classifier per final value.
    pub signature: Vec<SignatureClassifier>,
}

/// Signature features for one register from the presented initial
/// state and operations only: register and initial-value one-hots,
/// last-touch and last-write operation kinds, per-kind target
/// counts, touch/write counts, distances since last touch/write,
/// last-erase source initial values and constant, last constants,
/// erase-write count. All scaled to roughly `[0, 1]`.
pub fn signature_features(task: &SeqEraseTask, r: usize) -> Vec<f64> {
    let t = task.t as f64;
    let mut f = vec![0f64; 8 + 8 + 7 + 7 + 6 + 2 + 2 + 5 + 2 + 1];
    f[r] = 1.0;
    f[8 + task.initial[r] as usize] = 1.0;
    let mut last_touch: Option<usize> = None;
    let mut last_write: Option<usize> = None;
    let mut last_erase_write: Option<usize> = None;
    let mut target_counts = [0usize; 6];
    let mut touches = 0usize;
    let mut writes = 0usize;
    let mut erase_writes = 0usize;
    for (idx, op) in task.ops.iter().enumerate() {
        let touched = op.i == r || op.j == r || op.k == r;
        if touched {
            last_touch = Some(idx);
            touches += 1;
        }
        if op.writes().contains(&r) {
            last_write = Some(idx);
            writes += 1;
        }
        if op.i == r {
            target_counts[op.kind.index()] += 1;
            if op.kind.is_erase() {
                last_erase_write = Some(idx);
                erase_writes += 1;
            }
        }
    }
    let kind_slot = |idx: Option<usize>| match idx {
        Some(n) => task.ops[n].kind.index(),
        None => 6,
    };
    f[16 + kind_slot(last_touch)] = 1.0;
    f[23 + kind_slot(last_write)] = 1.0;
    for (n, &count) in target_counts.iter().enumerate() {
        f[30 + n] = count as f64 / t;
    }
    f[36] = touches as f64 / t;
    f[37] = writes as f64 / t;
    let distance = |idx: Option<usize>| match idx {
        Some(n) => (task.t - 1 - n) as f64 / t,
        None => 1.0,
    };
    f[38] = distance(last_touch);
    f[39] = distance(last_write);
    // Last-erase source initial values / constant / distance.
    match last_erase_write {
        Some(n) => {
            let op = &task.ops[n];
            f[40] = 1.0;
            f[41] = task.initial[op.j] as f64 / 7.0;
            f[42] = task.initial[op.k] as f64 / 7.0;
            f[43] = op.c as f64 / 7.0;
            f[44] = distance(Some(n));
        }
        None => {
            f[44] = 1.0;
        }
    }
    f[45] = last_touch.map_or(0.0, |n| task.ops[n].c as f64 / 7.0);
    f[46] = last_write.map_or(0.0, |n| task.ops[n].c as f64 / 7.0);
    f[47] = erase_writes as f64 / t;
    f
}

/// Fit the frozen classifiers for one cell on fit seeds
/// 92001-92060 with the declared dev secret.
pub fn fit_classifiers(t: usize, erase_pct: usize) -> FrozenClassifiers {
    let mut mode_counts = [[0usize; MODULUS as usize]; REGISTERS];
    let mut xs: Vec<Vec<f64>> = Vec::new();
    let mut ys: Vec<[f64; MODULUS as usize]> = Vec::new();
    for seed in 92001..=92060usize {
        let id = format!("DA4-SEQ-ERASE-r8q8-t{t}e{erase_pct}-s{seed}");
        let task =
            generate_seq_erase_with_secret(&id, DEV_SECRET_V4).expect("fit id is a locked cell");
        for r in 0..REGISTERS {
            mode_counts[r][task.final_state[r] as usize] += 1;
            xs.push(signature_features(&task, r));
            let mut y = [0f64; MODULUS as usize];
            y[task.final_state[r] as usize] = 1.0;
            ys.push(y);
        }
    }
    let mut marginal_mode = [0u8; REGISTERS];
    for r in 0..REGISTERS {
        marginal_mode[r] = (0..MODULUS as usize)
            .max_by_key(|&v| (mode_counts[r][v], std::cmp::Reverse(v)))
            .unwrap() as u8;
    }
    let signature = (0..MODULUS as usize)
        .map(|v| {
            let y: Vec<f64> = ys.iter().map(|row| row[v]).collect();
            fit_logistic(&xs, &y)
        })
        .collect();
    FrozenClassifiers {
        marginal_mode,
        signature,
    }
}

impl FrozenClassifiers {
    /// Signature score per value for one register.
    pub fn signature_scores(&self, task: &SeqEraseTask, r: usize) -> [f64; MODULUS as usize] {
        let features = signature_features(task, r);
        let mut scores = [0f64; MODULUS as usize];
        for (v, clf) in self.signature.iter().enumerate() {
            scores[v] = clf.score(&features);
        }
        scores
    }
    /// Signature prediction (argmax score) for the full state.
    pub fn signature_predict(&self, task: &SeqEraseTask) -> [u8; REGISTERS] {
        let mut out = [0u8; REGISTERS];
        for r in 0..REGISTERS {
            let scores = self.signature_scores(task, r);
            out[r] = (0..MODULUS as usize)
                .max_by(|&a, &b| scores[a].partial_cmp(&scores[b]).unwrap().then(b.cmp(&a)))
                .unwrap() as u8;
        }
        out
    }
}

/// Named cheap solvers in lock order: the ten information-
/// dropping solvers under the cheap bar (v4R; beam excluded).
pub fn cheap_baselines() -> &'static [&'static str] {
    &[
        "marginal-mode",
        "signature",
        "partial-coupling-drop",
        "drop-cond",
        "drop-erase",
        "greedy-last-touch",
        "local-search",
        "backward-marginal",
        "copy-initial",
        "random",
    ]
}

/// Honest-ceiling beam solvers (exact marginal propagation),
/// reported separately, never under the cheap bar.
pub fn beam_ceiling_baselines() -> &'static [&'static str] {
    &["beam4", "beam16"]
}

fn partial_coupling_drop(task: &SeqEraseTask) -> [u8; REGISTERS] {
    // Sources read at their initial values; only the target's own
    // old value is tracked.
    let init = task.initial;
    let mut state = init;
    for op in &task.ops {
        match op.kind {
            OpKind::Swap => {
                state[op.i] = init[op.j];
                state[op.j] = init[op.i];
            }
            OpKind::Add => {
                state[op.i] = (state[op.i] + init[op.j] + op.c) % MODULUS;
            }
            OpKind::Sub => {
                state[op.i] = (state[op.i] + MODULUS - init[op.j]) % MODULUS;
            }
            OpKind::Cond => {
                if init[op.k] % 2 == 0 {
                    state[op.i] = init[op.j];
                    state[op.j] = init[op.i];
                } else {
                    state[op.i] = (state[op.i] + init[op.j]) % MODULUS;
                }
            }
            OpKind::EraseAdd => {
                state[op.i] = (init[op.j] + init[op.k] + op.c) % MODULUS;
            }
            OpKind::EraseFold => {
                state[op.i] = (2 * (init[op.j] % 4) + (init[op.k] % 2) + op.c) % MODULUS;
            }
        }
    }
    state
}

fn drop_cond(task: &SeqEraseTask) -> [u8; REGISTERS] {
    let mut state = task.initial;
    for op in &task.ops {
        if op.kind == OpKind::Cond {
            state[op.i] = (state[op.i] + state[op.j]) % MODULUS;
        } else {
            apply_op(&mut state, op);
        }
    }
    state
}

fn drop_erase(task: &SeqEraseTask) -> [u8; REGISTERS] {
    let mut state = task.initial;
    for op in &task.ops {
        if !op.kind.is_erase() {
            apply_op(&mut state, op);
        }
    }
    state
}

fn beam(task: &SeqEraseTask, width: usize) -> ([u8; REGISTERS], usize) {
    // Decomposed per-register distributions, independence assumed,
    // truncated to the top `width` values after each write.
    let mut dist = [[0f64; MODULUS as usize]; REGISTERS];
    for r in 0..REGISTERS {
        dist[r][task.initial[r] as usize] = 1.0;
    }
    let mut units = 0usize;
    let truncate = |d: &mut [f64; MODULUS as usize]| {
        if width >= MODULUS as usize {
            return;
        }
        let mut order: Vec<usize> = (0..MODULUS as usize).collect();
        order.sort_by(|&a, &b| d[b].partial_cmp(&d[a]).unwrap().then(a.cmp(&b)));
        for &v in order.iter().skip(width) {
            d[v] = 0.0;
        }
        let sum: f64 = d.iter().sum();
        if sum > 0.0 {
            for v in d.iter_mut() {
                *v /= sum;
            }
        }
    };
    for op in &task.ops {
        units += 8 * op.writes().len();
        match op.kind {
            OpKind::Swap => dist.swap(op.i, op.j),
            OpKind::Add | OpKind::Sub => {
                let (di, dj) = (dist[op.i], dist[op.j]);
                let mut new = [0f64; MODULUS as usize];
                for a in 0..8 {
                    for b in 0..8 {
                        let v = if op.kind == OpKind::Add {
                            (a + b + op.c as usize) % 8
                        } else {
                            (a + 8 - b) % 8
                        };
                        new[v] += di[a] * dj[b];
                    }
                }
                dist[op.i] = new;
            }
            OpKind::Cond => {
                let (di, dj, dk) = (dist[op.i], dist[op.j], dist[op.k]);
                let p_even: f64 = (0..8).filter(|v| v % 2 == 0).map(|v| dk[v]).sum();
                let mut add = [0f64; MODULUS as usize];
                for a in 0..8 {
                    for b in 0..8 {
                        add[(a + b) % 8] += di[a] * dj[b];
                    }
                }
                let mut new_i = [0f64; MODULUS as usize];
                let mut new_j = [0f64; MODULUS as usize];
                for v in 0..8 {
                    new_i[v] = p_even * dj[v] + (1.0 - p_even) * add[v];
                    new_j[v] = p_even * di[v] + (1.0 - p_even) * dj[v];
                }
                dist[op.i] = new_i;
                dist[op.j] = new_j;
            }
            OpKind::EraseAdd | OpKind::EraseFold => {
                let (da, db) = (dist[op.j], dist[op.k]);
                let mut new = [0f64; MODULUS as usize];
                for a in 0..8 {
                    for b in 0..8 {
                        let v = if op.kind == OpKind::EraseAdd {
                            (a + b + op.c as usize) % 8
                        } else {
                            (2 * (a % 4) + (b % 2) + op.c as usize) % 8
                        };
                        new[v] += da[a] * db[b];
                    }
                }
                dist[op.i] = new;
            }
        }
        for w in op.writes() {
            let mut d = dist[w];
            truncate(&mut d);
            dist[w] = d;
        }
    }
    let mut out = [0u8; REGISTERS];
    for r in 0..REGISTERS {
        out[r] = (0..8)
            .max_by(|&a, &b| dist[r][a].partial_cmp(&dist[r][b]).unwrap().then(b.cmp(&a)))
            .unwrap() as u8;
    }
    (out, units)
}

fn greedy_last_touch(task: &SeqEraseTask) -> [u8; REGISTERS] {
    // Best value for each register's last-write equation with
    // stale (initial) source values.
    let init = task.initial;
    let mut out = init;
    for r in 0..REGISTERS {
        let Some(op) = task.ops.iter().rev().find(|op| op.writes().contains(&r)) else {
            continue;
        };
        out[r] = match op.kind {
            OpKind::Swap => init[if r == op.i { op.j } else { op.i }],
            OpKind::Add => (init[op.i] + init[op.j] + op.c) % MODULUS,
            OpKind::Sub => (init[op.i] + MODULUS - init[op.j]) % MODULUS,
            OpKind::Cond => {
                if init[op.k] % 2 == 0 {
                    init[if r == op.i { op.j } else { op.i }]
                } else if r == op.i {
                    (init[op.i] + init[op.j]) % MODULUS
                } else {
                    init[op.j]
                }
            }
            OpKind::EraseAdd => (init[op.j] + init[op.k] + op.c) % MODULUS,
            OpKind::EraseFold => (2 * (init[op.j] % 4) + (init[op.k] % 2) + op.c) % MODULUS,
        };
    }
    out
}

fn local_search(
    task: &SeqEraseTask,
    frozen: &FrozenClassifiers,
    budget: usize,
) -> ([u8; REGISTERS], usize) {
    // Hill-climbing on a signature/last-touch objective only
    // (computable from the prompt; no answer oracle). Objective is
    // separable per register, declared: sum of log signature
    // scores plus a last-touch agreement bonus.
    let greedy = greedy_last_touch(task);
    let scores: Vec<[f64; MODULUS as usize]> = (0..REGISTERS)
        .map(|r| frozen.signature_scores(task, r))
        .collect();
    let objective = |state: &[u8; REGISTERS]| -> f64 {
        (0..REGISTERS)
            .map(|r| {
                (scores[r][state[r] as usize] + 1e-9).ln()
                    + if state[r] == greedy[r] { 0.5 } else { 0.0 }
            })
            .sum()
    };
    let mut rng = Rng::new(seed_from_id(&task.id) ^ 0xDA4_10CA_1);
    let mut units = 0usize;
    let mut best: Option<([u8; REGISTERS], f64)> = None;
    let mut start = frozen.signature_predict(task);
    loop {
        let mut state = start;
        let mut value = objective(&state);
        units += 1;
        'climb: loop {
            for r in 0..REGISTERS {
                for v in 0..MODULUS {
                    if v == state[r] || units >= budget {
                        continue;
                    }
                    let mut candidate = state;
                    candidate[r] = v;
                    let candidate_value = objective(&candidate);
                    units += 1;
                    if candidate_value > value {
                        state = candidate;
                        value = candidate_value;
                        // First improvement: restart the scan.
                        continue 'climb;
                    }
                }
            }
            break;
        }
        if best.map_or(true, |(_, bv)| value > bv) {
            best = Some((state, value));
        }
        if units >= budget {
            break;
        }
        // Priced random restart.
        for v in start.iter_mut() {
            *v = rng.below(MODULUS as usize) as u8;
        }
    }
    (best.unwrap().0, units)
}

fn backward_marginal(task: &SeqEraseTask, frozen: &FrozenClassifiers) -> ([u8; REGISTERS], usize) {
    // Invert reversible operations backward from the marginal
    // guess; stop at the first erase met from the back (its old
    // target value is unrecoverable) and output the state reached.
    let mut state = frozen.marginal_mode;
    let mut units = REGISTERS;
    for op in task.ops.iter().rev() {
        if op.kind.is_erase() {
            break;
        }
        units += 1;
        match op.kind {
            OpKind::Swap => state.swap(op.i, op.j),
            OpKind::Add => {
                state[op.i] = (state[op.i] + 2 * MODULUS - state[op.j] - op.c) % MODULUS;
            }
            OpKind::Sub => {
                state[op.i] = (state[op.i] + state[op.j]) % MODULUS;
            }
            OpKind::Cond => {
                if state[op.k] % 2 == 0 {
                    state.swap(op.i, op.j);
                } else {
                    state[op.i] = (state[op.i] + MODULUS - state[op.j]) % MODULUS;
                }
            }
            _ => unreachable!(),
        }
    }
    (state, units)
}

/// Run one named cheap solver. Returns the guessed final state
/// and budget units used (hard cap `30*T`, asserted by callers).
/// Cheap randomness uses fixed seeds derived from the id only,
/// never the measurement secret.
pub fn cheap_solve(
    name: &str,
    task: &SeqEraseTask,
    frozen: &FrozenClassifiers,
) -> Option<([u8; REGISTERS], usize)> {
    let budget = 30 * task.t;
    let (guess, units) = match name {
        "marginal-mode" => (frozen.marginal_mode, REGISTERS),
        "signature" => (frozen.signature_predict(task), REGISTERS),
        "partial-coupling-drop" => (partial_coupling_drop(task), task.t),
        "drop-cond" => (drop_cond(task), task.t),
        "drop-erase" => (drop_erase(task), task.t),
        "beam4" => beam(task, 4),
        "beam16" => beam(task, 16),
        "greedy-last-touch" => (greedy_last_touch(task), REGISTERS),
        "local-search" => local_search(task, frozen, budget),
        "backward-marginal" => backward_marginal(task, frozen),
        "copy-initial" => (task.initial, 1),
        "random" => {
            // Priced uniform random: the full budget of draws is
            // spent; with no fitness oracle the first draw is the
            // answer (declared; selection would be arbitrary).
            let mut rng = Rng::new(seed_from_id(&task.id) ^ 0xDA4_9A11_D0);
            let mut first = [0u8; REGISTERS];
            for draw in 0..budget {
                let mut state = [0u8; REGISTERS];
                for v in state.iter_mut() {
                    *v = rng.below(MODULUS as usize) as u8;
                }
                if draw == 0 {
                    first = state;
                }
            }
            (first, budget)
        }
        _ => return None,
    };
    debug_assert!(units <= budget, "{name} units {units} > budget {budget}");
    Some((guess, units))
}

/// Per-cell measurement result.
#[derive(Debug, Clone)]
pub struct SeqEraseCellResult {
    /// Operation count `T`.
    pub t: usize,
    /// Erase percent.
    pub erase_pct: usize,
    /// Tasks measured in the cell.
    pub total: usize,
    /// Honest exact simulator (from prompt parse) exact count.
    pub honest: usize,
    /// Certificate verification count.
    pub certificate: usize,
    /// Uniqueness count (regeneration identical + replay unique).
    pub unique: usize,
    /// Prompt leak count.
    pub leaks: usize,
    /// Maximum generation attempts over the cell (must be 1).
    pub attempts_max: usize,
    /// Exact count per cheap solver (ten), in `cheap_baselines` order.
    pub cheap_exact: Vec<(&'static str, usize)>,
    /// Exact count per honest-ceiling beam solver, reported apart.
    pub beam_exact: Vec<(&'static str, usize)>,
    /// Maximum budget units used by any of the ten cheap solvers/task.
    pub units_max: usize,
    /// Marginal classifier per-register accuracy.
    pub marginal_accuracy: f64,
    /// Marginal classifier exact count.
    pub marginal_exact: usize,
    /// Signature classifier per-register accuracy.
    pub signature_accuracy: f64,
    /// Signature classifier exact count.
    pub signature_exact: usize,
    /// Independent tracker exact on the ablated variant.
    pub ablation_ablated: usize,
    /// Independent tracker exact on the full variant.
    pub ablation_full: usize,
    /// Mean per-register dependency-cone size.
    pub cone_mean: f64,
    /// Minimum per-register cone size over the cell.
    pub cone_min: usize,
    /// Maximum per-register cone size over the cell.
    pub cone_max: usize,
    /// Mean union cone size (all registers asked).
    pub cone_union_mean: f64,
    /// Registers never written, summed over the cell.
    pub untouched: usize,
    /// Registers whose last write is an erase, summed.
    pub erase_last: usize,
    /// Final-value distribution counts over all registers/tasks.
    pub final_distribution: [usize; MODULUS as usize],
}

/// Measure a set of ids with a secret, grouped by locked cell.
/// Classifiers are the frozen fit-seed ones for every cell.
pub fn measure_seq_erase_ids(ids: &[String], secret: u128) -> Vec<SeqEraseCellResult> {
    let mut results = Vec::new();
    for (t, e) in locked_cells() {
        let cell_ids: Vec<&String> = ids
            .iter()
            .filter(|id| parse_id(id).map_or(false, |(ct, ce, _)| ct == t && ce == e))
            .collect();
        if cell_ids.is_empty() {
            continue;
        }
        let frozen = fit_classifiers(t, e);
        let mut result = SeqEraseCellResult {
            t,
            erase_pct: e,
            total: cell_ids.len(),
            honest: 0,
            certificate: 0,
            unique: 0,
            leaks: 0,
            attempts_max: 0,
            cheap_exact: cheap_baselines().iter().map(|&n| (n, 0)).collect(),
            beam_exact: beam_ceiling_baselines().iter().map(|&n| (n, 0)).collect(),
            units_max: 0,
            marginal_accuracy: 0.0,
            marginal_exact: 0,
            signature_accuracy: 0.0,
            signature_exact: 0,
            ablation_ablated: 0,
            ablation_full: 0,
            cone_mean: 0.0,
            cone_min: usize::MAX,
            cone_max: 0,
            cone_union_mean: 0.0,
            untouched: 0,
            erase_last: 0,
            final_distribution: [0; MODULUS as usize],
        };
        let mut marginal_correct = 0usize;
        let mut signature_correct = 0usize;
        let mut cone_sum = 0usize;
        let mut cone_union_sum = 0usize;
        for id in &cell_ids {
            let task =
                generate_seq_erase_with_secret(id, secret).expect("measured id is a locked cell");
            result.attempts_max = result.attempts_max.max(task.attempts);
            // Honest: exact simulation from the prompt parse.
            if let Some((initial, ops)) = parse_prompt(&task.prompt) {
                if simulate(initial, &ops) == task.final_state {
                    result.honest += 1;
                }
            }
            if verify_certificate(&task) {
                result.certificate += 1;
            }
            // Uniqueness: regeneration identical and replay from
            // the prompt gives the one final state.
            let again =
                generate_seq_erase_with_secret(id, secret).expect("measured id is a locked cell");
            if again.prompt == task.prompt && again.final_state == task.final_state {
                result.unique += 1;
            }
            if prompt_leaks(&task, secret) {
                result.leaks += 1;
            }
            for (name, count) in result.cheap_exact.iter_mut() {
                let (guess, units) = cheap_solve(name, &task, &frozen).expect("named cheap solver");
                assert!(
                    units <= 30 * task.t,
                    "{name} units {units} exceed budget {}",
                    30 * task.t
                );
                result.units_max = result.units_max.max(units);
                if guess == task.final_state {
                    *count += 1;
                }
            }
            for (name, count) in result.beam_exact.iter_mut() {
                let (guess, units) = cheap_solve(name, &task, &frozen).expect("named beam solver");
                assert!(
                    units <= 30 * task.t,
                    "{name} units {units} exceed budget {}",
                    30 * task.t
                );
                if guess == task.final_state {
                    *count += 1;
                }
            }
            let signature_guess = frozen.signature_predict(&task);
            for r in 0..REGISTERS {
                if frozen.marginal_mode[r] == task.final_state[r] {
                    marginal_correct += 1;
                }
                if signature_guess[r] == task.final_state[r] {
                    signature_correct += 1;
                }
                result.final_distribution[task.final_state[r] as usize] += 1;
            }
            if frozen.marginal_mode == task.final_state {
                result.marginal_exact += 1;
            }
            if signature_guess == task.final_state {
                result.signature_exact += 1;
            }
            let tracker = independent_tracker(&task);
            if tracker == ablated_final(&task) {
                result.ablation_ablated += 1;
            }
            if tracker == task.final_state {
                result.ablation_full += 1;
            }
            let (cones, union) = dependency_cones(&task);
            for &cone in &cones {
                cone_sum += cone;
                result.cone_min = result.cone_min.min(cone);
                result.cone_max = result.cone_max.max(cone);
            }
            cone_union_sum += union;
            for r in 0..REGISTERS {
                match task.ops.iter().rev().find(|op| op.writes().contains(&r)) {
                    None => result.untouched += 1,
                    Some(op) if op.kind.is_erase() && op.i == r => {
                        result.erase_last += 1;
                    }
                    _ => {}
                }
            }
        }
        let registers_total = (result.total * REGISTERS) as f64;
        result.marginal_accuracy = marginal_correct as f64 / registers_total;
        result.signature_accuracy = signature_correct as f64 / registers_total;
        result.cone_mean = cone_sum as f64 / registers_total;
        result.cone_union_mean = cone_union_sum as f64 / result.total as f64;
        results.push(result);
    }
    results
}

/// One line per cell with every locked count and diagnostic.
pub fn format_seq_erase_measurement(cells: &[SeqEraseCellResult]) -> String {
    let mut lines = Vec::new();
    for c in cells {
        let cheap = c
            .cheap_exact
            .iter()
            .map(|(name, n)| format!("{name}={n}"))
            .collect::<Vec<_>>()
            .join(" ");
        let beam = c
            .beam_exact
            .iter()
            .map(|(name, n)| format!("{name}={n}"))
            .collect::<Vec<_>>()
            .join(" ");
        lines.push(format!(
            "cell t{}e{} total={} honest={} cert={} unique={} leaks={} attempts_max={} \
             cheap[{cheap}] honest_ceiling_beam[{beam}] units_max={} budget={} \
             quiet_marginal_acc={:.4} quiet_marginal_exact={} \
             quiet_signature_acc={:.4} quiet_signature_exact={} \
             ablation_ablated={} ablation_full={} \
             cone_mean={:.2} cone_min={} cone_max={} cone_union_mean={:.2} \
             untouched={} erase_last={} final_dist={:?}",
            c.t,
            c.erase_pct,
            c.total,
            c.honest,
            c.certificate,
            c.unique,
            c.leaks,
            c.attempts_max,
            c.units_max,
            30 * c.t,
            c.marginal_accuracy,
            c.marginal_exact,
            c.signature_accuracy,
            c.signature_exact,
            c.ablation_ablated,
            c.ablation_full,
            c.cone_mean,
            c.cone_min,
            c.cone_max,
            c.cone_union_mean,
            c.untouched,
            c.erase_last,
            c.final_distribution,
        ));
    }
    lines.join("\n")
}

/// Generation timing on the same ids (lock §2): warm up, then
/// repeat generation `reps` times per id, timing each single
/// generation (prompt rendering and certificate included; the
/// worked-example block is cached static text). Returns
/// `(mean_ms, max_ms)` per task.
pub fn generation_timing_ms(ids: &[String], secret: u128, reps: usize) -> (f64, f64) {
    for id in ids.iter().take(4) {
        let _ = generate_seq_erase_with_secret(id, secret);
    }
    let mut total_ms = 0f64;
    let mut max_ms = 0f64;
    let mut n = 0usize;
    for id in ids {
        for _ in 0..reps {
            let start = Instant::now();
            let task =
                generate_seq_erase_with_secret(id, secret).expect("timed id is a locked cell");
            let elapsed = start.elapsed().as_secs_f64() * 1000.0;
            std::hint::black_box(&task.prompt);
            total_ms += elapsed;
            max_ms = max_ms.max(elapsed);
            n += 1;
        }
    }
    (total_ms / n as f64, max_ms)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn seq_erase_v4_generation_counts_and_determinism() {
        for (t, e) in locked_cells() {
            let id = format!("DA4-SEQ-ERASE-r8q8-t{t}e{e}-s91101");
            let task = generate_seq_erase_with_secret(&id, DEV_SECRET_V4).unwrap();
            assert_eq!(task.ops.len(), t);
            assert_eq!(task.attempts, 1);
            for (kind, expected) in op_kind_counts(t, e) {
                assert_eq!(
                    task.ops.iter().filter(|op| op.kind == kind).count(),
                    expected,
                    "t{t}e{e} {kind:?}"
                );
            }
            // Targets: permuted cycle, counts differ by at most 1.
            let mut target_counts = [0usize; REGISTERS];
            for op in &task.ops {
                target_counts[op.i] += 1;
                assert_ne!(op.j, op.i);
                if op.k != usize::MAX {
                    assert_ne!(op.k, op.i);
                    assert_ne!(op.k, op.j);
                }
            }
            assert!(target_counts.iter().max().unwrap() - target_counts.iter().min().unwrap() <= 1);
            let again = generate_seq_erase_with_secret(&id, DEV_SECRET_V4).unwrap();
            assert_eq!(task.prompt, again.prompt);
            assert_eq!(task.final_state, again.final_state);
            let other = generate_seq_erase_with_secret(&id, DEV_SECRET_V4 ^ 0xFFFF).unwrap();
            assert_ne!(task.prompt, other.prompt);
        }
    }

    #[test]
    fn seq_erase_v4_prompt_roundtrip_certificate_no_leak() {
        for (t, e) in locked_cells() {
            let id = format!("DA4-SEQ-ERASE-r8q8-t{t}e{e}-s91102");
            let task = generate_seq_erase_with_secret(&id, DEV_SECRET_V4).unwrap();
            let (initial, ops) = parse_prompt(&task.prompt).expect("prompt parses");
            assert_eq!(initial, task.initial);
            assert_eq!(ops.len(), t);
            assert_eq!(simulate(initial, &ops), task.final_state);
            assert!(verify_certificate(&task));
            assert!(!prompt_leaks(&task, DEV_SECRET_V4));
            assert!(task.prompt.contains("R0=<d> R1=<d>"));
        }
    }

    #[test]
    fn seq_erase_v4_op_semantics_hand_examples() {
        let mut s = [1u8, 2, 3, 4, 5, 6, 7, 0];
        // ERASE-ADD discards old target: R0 := 2+3+1 = 6.
        apply_op(
            &mut s,
            &Op {
                kind: OpKind::EraseAdd,
                i: 0,
                j: 1,
                k: 2,
                c: 1,
            },
        );
        assert_eq!(s[0], 6);
        // ERASE-FOLD: R0 := 2*(6 mod 4)+(7 mod 2)+0 = 5.
        apply_op(
            &mut s,
            &Op {
                kind: OpKind::EraseFold,
                i: 0,
                j: 6,
                k: 7,
                c: 0,
            },
        );
        // R6=7: 2*(7 mod 4)=6, R7=0: +0 => 6.
        assert_eq!(s[0], 6);
        // COND with even condition swaps.
        let before = s;
        apply_op(
            &mut s,
            &Op {
                kind: OpKind::Cond,
                i: 1,
                j: 2,
                k: 3,
                c: 0,
            },
        );
        assert_eq!((s[1], s[2]), (before[2], before[1]));
        // SUB wraps modulo 8.
        apply_op(
            &mut s,
            &Op {
                kind: OpKind::Sub,
                i: 7,
                j: 6,
                k: usize::MAX,
                c: 0,
            },
        );
        assert_eq!(s[7], (0 + 8 - 7) % 8);
    }

    #[test]
    fn seq_erase_v4_cheap_battery_within_budget_dev() {
        let frozen = fit_classifiers(24, 25);
        let task =
            generate_seq_erase_with_secret("DA4-SEQ-ERASE-r8q8-t24e25-s91103", DEV_SECRET_V4)
                .unwrap();
        for name in cheap_baselines() {
            let (_guess, units) = cheap_solve(name, &task, &frozen).unwrap();
            assert!(units <= 30 * task.t, "{name} units {units}");
        }
    }

    #[test]
    fn seq_erase_v4_ablation_tracker_dev() {
        let mut ablated_ok = 0;
        let mut full_ok = 0;
        for seed in 91101..=91120usize {
            let id = format!("DA4-SEQ-ERASE-r8q8-t48e50-s{seed}");
            let task = generate_seq_erase_with_secret(&id, DEV_SECRET_V4).unwrap();
            if independent_tracker(&task) == ablated_final(&task) {
                ablated_ok += 1;
            }
            if independent_tracker(&task) == task.final_state {
                full_ok += 1;
            }
        }
        assert!(ablated_ok >= 18, "ablation dev {ablated_ok}/20");
        assert!(full_ok <= 2, "tracker on full dev {full_ok}/20");
    }

    #[test]
    fn seq_erase_v4_dependency_cone_dev() {
        let task =
            generate_seq_erase_with_secret("DA4-SEQ-ERASE-r8q8-t96e50-s91104", DEV_SECRET_V4)
                .unwrap();
        let (cones, union) = dependency_cones(&task);
        assert!(cones.iter().all(|&c| c <= task.t));
        assert!(union <= task.t);
        // Every register is targeted, so no register is untouched
        // and each cone contains at least its last write.
        assert!(cones.iter().all(|&c| c >= 1));
    }

    /// Dev measurement (seeds 91101-91120, dev secret): tuning
    /// evidence only, never a locked denominator or a claim.
    #[test]
    #[ignore = "measurement/dev gate: run explicitly with --ignored, never counted in default denominator"]
    fn seq_erase_v4_dev_measurement() {
        let mut ids = Vec::new();
        for (t, e) in locked_cells() {
            for seed in 91101..=91120usize {
                ids.push(format!("DA4-SEQ-ERASE-r8q8-t{t}e{e}-s{seed}"));
            }
        }
        let cells = measure_seq_erase_ids(&ids, DEV_SECRET_V4);
        println!("DEV {}", format_seq_erase_measurement(&cells));
        for (t, e) in locked_cells() {
            let cell_ids: Vec<String> = (91101..=91120usize)
                .map(|seed| format!("DA4-SEQ-ERASE-r8q8-t{t}e{e}-s{seed}"))
                .collect();
            let (mean_ms, max_ms) = generation_timing_ms(&cell_ids, DEV_SECRET_V4, 200);
            println!(
                "DEV timing t{t}e{e} mean_ms={mean_ms:.4} max_ms={max_ms:.4} reps_per_id=200 ids=20"
            );
        }
    }

    /// Locked measurement (120 ids, seeds 82001-82020). Ignored by
    /// default: run only after fingerprint + yellow secret
    /// commitment, with the secret in `MIZAN_DIFFICULTY_V4_SECRET`
    /// (decimal u128, never printed).
    #[test]
    #[ignore = "measurement/dev gate: run explicitly with --ignored, never counted in default denominator"]
    fn seq_erase_v4_measurement_120() {
        let secret: u128 = std::env::var("MIZAN_DIFFICULTY_V4_SECRET")
            .expect("secret env required for locked measurement")
            .parse()
            .expect("secret must be a decimal u128");
        let ids = locked_seq_erase_ids();
        let cells = measure_seq_erase_ids(&ids, secret);
        println!("{}", format_seq_erase_measurement(&cells));
        for (t, e) in [(96usize, 25usize), (96, 50)] {
            let cell_ids: Vec<String> = (82001..=82020usize)
                .map(|seed| format!("DA4-SEQ-ERASE-r8q8-t{t}e{e}-s{seed}"))
                .collect();
            let (mean_ms, max_ms) = generation_timing_ms(&cell_ids, secret, 200);
            println!(
                "timing t{t}e{e} mean_ms={mean_ms:.4} max_ms={max_ms:.4} reps_per_id=200 ids=20"
            );
        }
        assert_eq!(cells.len(), 6);
        for c in &cells {
            assert_eq!(c.total, 20);
        }
    }
}
