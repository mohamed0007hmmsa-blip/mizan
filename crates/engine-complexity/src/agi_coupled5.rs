//! AGI-necessity root 14 (agi-coupled-v5, 2026-12-28):
//! re-lock from zero after root13 was KILLED as locked by
//! one blind bar: Large example-merge ablation
//! (ablate-share-combine-examples, one example only)
//! 8/30 = 26.7% above the 20% bar, although dev Large
//! was 28/400 = 7% and locked Large 2/60. That gap is
//! either a rare fluctuation or seed-block variance; in
//! either case root13 stays killed, no re-bar.
//! v5 fixes by mechanism, not by re-barring:
//! (1) Stronger Large example-merge hiding: Large reveals
//! 1 output cell/example (was 2) over 8 examples (was 6),
//! so one example carries half the revealed cells it did
//! and merging eight examples is necessary; total revealed
//! 8 cells (was 12). Small/Medium unchanged (already
//! 1 cell/example x6).
//! (2) Seed-block variance check BEFORE the lock: dev is
//! measured in multiple disjoint seed blocks per size and
//! the merge-ablation rate is reported per block; the lock
//! requires every dev block's merge rate far below the
//! 20% bar (see root14/LOCK.md), so a single lucky block
//! cannot justify the bar.
//! (3) Blind denominator >= 100/size (root13 blind was
//! 30/size, where 8/30 killed the root); locked and blind
//! denominators are identifier lists in root14/LOCK.md.
//! Retained from root13: leak gate by construction
//! (generator rejects any answer equal to any displayed
//! input/output, main and twin; issue_task rejects any
//! rendered prompt literally displaying either answer in
//! any encoding; planted unit test), four irreversible
//! branch points (16 combos) with greedy trap first, four
//! late checksums (plain mod 4 + weighted mod 8,
//! main+twin), XOR secret shares, mixed representations,
//! opposite twin, cone/restart/8 random-order exact
//! solvers in the portfolio, red adversarial search before
//! any claim plus held-out red, blind fresh sample.
//!
//! One task couples ALL mechanisms at once: a hidden
//! compressed rule (short composition of non-commuting
//! operators, several many-to-one) induced from examples
//! in mixed representations (digits / permuted letters /
//! permuted symbols / folded grid); two intermediate cells
//! secret-shared as XOR shares; four irreversible branch
//! choices, first a greedy reward trap; late checksums at
//! the very end invalidating early choices; opposite twin
//! recomputed, not copied. Planted unique solution:
//! generation enumerates the whole hypothesis space and
//! accepts only exactly one (rule, branch-combo) pair
//! fitting examples+shares+late checksums, greedy trap
//! present, leak gate passed. Certificate = keyed SHA-256
//! over prompt+answer+enumeration counts. Fair prompt:
//! operator definitions, encoding tables, checksum
//! formulas, answer skeleton, uniqueness promise stated;
//! solvers parse the prompt text and nothing else.
//!
//! Calibration against EXACT solvers (backtracking+share
//! propagation, CP forward check, DP merging, MITM,
//! dependency-cone, random-restart cone, 8 random-order
//! cone, beam/lookahead, schema/algebraic restricted),
//! all charged work (prompt bytes once + cell ops +
//! comparisons + hash probes; declared lower-bound model,
//! not literal CPU, not optimality). Ablations remove one
//! capability and must collapse. Necessity is
//! definition-relative only; Lean
//! (rust/lean/AgiCoupled5.lean) refutes unconditional
//! necessity/sufficiency/single posterior/optimality and
//! proves hiding/leak-gate/block-variance statements
//! conditionally.
//!
//! Wiring: public issuance/scoring/registry API; CLI
//! caller `symbol-engine coupled` (env key, executor/
//! scorer views) wired 2026-12-28.
//! Real model measured: 0. Diagnostic only, headline
//! refused: memorisation ruler pass 0/11, fail 11/11,
//! unknown 0/11. Lock: root14/LOCK.md, hashed before
//! measurement seeds run.
use crate::agi_necessity::sha256;
use std::collections::BTreeMap;

/// Task size: coupling depth grows, prompt stays short.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoupledSize {
    /// m=6 cells, rule length 5, menu 8, examples 6, reveal 1.
    Small,
    /// m=8 cells, rule length 5, menu 10, examples 6, reveal 1.
    Medium,
    /// m=10 cells, rule length 6, menu 8, examples 8, reveal 1.
    Large,
}

impl CoupledSize {
    /// (cells m, rule length L, menu size B, examples E)
    pub fn params(self) -> (usize, usize, usize, usize) {
        match self {
            CoupledSize::Small => (6, 5, 8, 6),
            CoupledSize::Medium => (8, 5, 10, 6),
            CoupledSize::Large => (10, 6, 8, 8),
        }
    }
    /// Branch steps (after this many rule operators, 1-based
    /// count of operators already applied).
    pub fn branch_steps(self) -> [usize; 4] {
        match self {
            CoupledSize::Small => [1, 2, 3, 4],
            CoupledSize::Medium => [1, 2, 3, 4],
            CoupledSize::Large => [1, 2, 4, 5],
        }
    }
    /// Checkpoint steps for the two secret-shared cells.
    pub fn share_steps(self) -> [usize; 2] {
        match self {
            CoupledSize::Small => [2, 4],
            CoupledSize::Medium => [1, 3],
            CoupledSize::Large => [2, 4],
        }
    }
    /// Revealed output cells per example (rest masked '?':
    /// combining examples is necessary, one alone ambiguous).
    pub fn reveal(self) -> usize {
        match self {
            // v4: 1 cell/example x6 examples (was 2x4).
            // Dev 400 showed the stronger late constraint
            // otherwise identifies the rule from ONE example
            // (merge-examples ablation 123/400 = 30.75% at
            // Small); revealing 1 cell/example makes one
            // example leave many late-fitting pairs, so
            // merging examples is necessary again. Small
            // menu also 6 -> 8 (hypothesis space 7776 ->
            // 32768): reveal-1 alone left merge ablation
            // 61/400 = 15.25%, too close to the 20% bar.
            CoupledSize::Small => 1,
            // v3 stronger medium hiding: 1 cell/example,
            // 6 examples, total revealed 6 (v2: 5x2=10).
            CoupledSize::Medium => 1,
            // v5: 1 cell/example x8 examples (was 2x6).
            // Root13 blind Large merge ablation 8/30
            // killed the root; one example now reveals
            // half the cells, merging eight is necessary.
            CoupledSize::Large => 1,
        }
    }
    /// Short label.
    pub fn label(self) -> &'static str {
        match self {
            CoupledSize::Small => "S",
            CoupledSize::Medium => "M",
            CoupledSize::Large => "L",
        }
    }
}

/// Registry entry (CLI caller: symbol-engine coupled).
#[derive(Clone, Debug)]
pub struct RegistryEntry {
    /// Stable id.
    pub id: &'static str,
    /// Family description.
    pub family: &'static str,
    /// CLI caller status.
    pub cli_caller: &'static str,
    /// Headline status.
    pub headline: &'static str,
}

/// Registry entry for this root.
pub fn registry_entry() -> RegistryEntry {
    RegistryEntry {
        id: "agi-coupled-v5",
        family: "compositionally coupled rule induction v5: compressed non-commuting operators + mixed representations + XOR secret shares + 4 irreversible greedy-trap branches + 4 late checksums (plain+weighted, main+twin) + leak gate rejecting any displayed/equal-input answer + opposite twin, one task, large 1 revealed cell/example x8 examples (stronger merge hiding after root13 blind kill 8/30), medium 1x6 menu 10, leak gate retained, seed-block variance checked before lock, blind >=100/size, cone+restart+8 random-order exact solvers in portfolio",
        cli_caller: "symbol-engine coupled (env MIZAN_COUPLED_KEY, executor/scorer views)",
        headline: "diagnostic-only-headline-refused-0of11-pass-11of11-fail",
    }
}

// ---------- deterministic RNG ----------
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn shuffle<T>(&mut self, v: &mut [T]) {
        for i in (1..v.len()).rev() {
            let j = self.below(i + 1);
            v.swap(i, j);
        }
    }
}

fn keyed_seed(key: &[u8], seed: u64, attempt: u64) -> u64 {
    let mut buf = Vec::new();
    buf.extend_from_slice(key);
    buf.extend_from_slice(&seed.to_le_bytes());
    buf.extend_from_slice(&attempt.to_le_bytes());
    buf.extend_from_slice(b"agi-coupled-v5");
    let h = sha256(&buf);
    u64::from_le_bytes(h[..8].try_into().unwrap())
}

// ---------- operators ----------
/// Operator categories (bit flags).
pub mod cat {
    /// Spatial permutation of the ring.
    pub const SPATIAL: u8 = 1;
    /// Neighbour coupling.
    pub const NEIGHBOUR: u8 = 2;
    /// Nonlinear / many-to-one.
    pub const NONLINEAR: u8 = 4;
    /// Pointwise.
    pub const POINTWISE: u8 = 8;
}

/// One operator from the universe; menus are keyed subsets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Op {
    /// Universe id.
    pub id: u8,
    /// Prompt name.
    pub name: &'static str,
    /// Prompt definition (fair, complete).
    pub def: &'static str,
    /// Category flags.
    pub cats: u8,
}

const fn op(id: u8, name: &'static str, def: &'static str, cats: u8) -> Op {
    Op {
        id,
        name,
        def,
        cats,
    }
}

/// Operator universe (23). Menus sample from this; the prompt
/// defines whichever operators are on the menu.
pub const UNIVERSE: [Op; 23] = [
    op(0, "add1", "new[i]=(old[i]+1) mod 4", cat::POINTWISE),
    op(1, "add2", "new[i]=(old[i]+2) mod 4", cat::POINTWISE),
    op(2, "add3", "new[i]=(old[i]+3) mod 4", cat::POINTWISE),
    op(3, "negate", "new[i]=(-old[i]) mod 4", cat::POINTWISE),
    op(
        4,
        "times3",
        "new[i]=(3*old[i]) mod 4",
        cat::POINTWISE | cat::NONLINEAR,
    ),
    op(5, "flip-low", "new[i]=old[i] XOR 1", cat::POINTWISE),
    op(6, "flip-high", "new[i]=old[i] XOR 2", cat::POINTWISE),
    op(
        7,
        "rotate-left",
        "new[i]=old[i+1], indices wrap",
        cat::SPATIAL,
    ),
    op(
        8,
        "rotate-right",
        "new[i]=old[i-1], indices wrap",
        cat::SPATIAL,
    ),
    op(9, "reflect", "new[i]=old[-i], indices wrap", cat::SPATIAL),
    op(
        10,
        "swap-halves",
        "new[i]=old[i+m/2], indices wrap",
        cat::SPATIAL,
    ),
    op(
        11,
        "swap-pairs",
        "new[2k]=old[2k+1], new[2k+1]=old[2k]",
        cat::SPATIAL,
    ),
    op(
        12,
        "add-left",
        "new[i]=(old[i]+old[i-1]) mod 4, indices wrap",
        cat::NEIGHBOUR,
    ),
    op(
        13,
        "add-right",
        "new[i]=(old[i]+old[i+1]) mod 4, indices wrap",
        cat::NEIGHBOUR,
    ),
    op(
        14,
        "sub-left",
        "new[i]=(old[i]-old[i-1]) mod 4, indices wrap",
        cat::NEIGHBOUR,
    ),
    op(
        15,
        "add-both",
        "new[i]=(old[i]+old[i-1]+old[i+1]) mod 4, indices wrap",
        cat::NEIGHBOUR,
    ),
    op(
        16,
        "xor-left",
        "new[i]=old[i] XOR old[i-1], indices wrap",
        cat::NEIGHBOUR | cat::NONLINEAR,
    ),
    op(
        17,
        "xor-right",
        "new[i]=old[i] XOR old[i+1], indices wrap",
        cat::NEIGHBOUR | cat::NONLINEAR,
    ),
    op(
        18,
        "max-left",
        "new[i]=max(old[i],old[i-1]), indices wrap",
        cat::NEIGHBOUR | cat::NONLINEAR,
    ),
    op(
        19,
        "max-right",
        "new[i]=max(old[i],old[i+1]), indices wrap",
        cat::NEIGHBOUR | cat::NONLINEAR,
    ),
    op(
        20,
        "min-left",
        "new[i]=min(old[i],old[i-1]), indices wrap",
        cat::NEIGHBOUR | cat::NONLINEAR,
    ),
    op(
        21,
        "threshold",
        "new[i]=3 if old[i]>=2 else 0",
        cat::POINTWISE | cat::NONLINEAR,
    ),
    op(
        22,
        "compress",
        "new[i]=old[i] mod 2, then doubled: 2*(old[i] mod 2)",
        cat::POINTWISE | cat::NONLINEAR,
    ),
];

const MAXM: usize = 10;
const MAXE: usize = 8; // v5: Large 8 examples
type State = [u8; MAXM];

fn apply_op(o: Op, s: &State, m: usize) -> State {
    let mut t = [0u8; MAXM];
    for i in 0..m {
        let l = s[(i + m - 1) % m];
        let r = s[(i + 1) % m];
        let x = s[i];
        t[i] = match o.id {
            0 => (x + 1) % 4,
            1 => (x + 2) % 4,
            2 => (x + 3) % 4,
            3 => (4 - x) % 4,
            4 => (3 * x) % 4,
            5 => x ^ 1,
            6 => x ^ 2,
            7 => r,
            8 => l,
            9 => s[(m - i) % m],
            10 => s[(i + m / 2) % m],
            11 => s[i ^ 1],
            12 => (x + l) % 4,
            13 => (x + r) % 4,
            14 => (x + 4 - l) % 4,
            15 => (x + l + r) % 4,
            16 => x ^ l,
            17 => x ^ r,
            18 => x.max(l),
            19 => x.max(r),
            20 => x.min(l),
            21 => {
                if x >= 2 {
                    3
                } else {
                    0
                }
            }
            _ => 2 * (x % 2),
        };
    }
    t
}

/// Apply a rule sequence, optionally with branch extra ops
/// inserted after the given steps. Returns final state.
/// `work` is charged m cell-ops per operator application.
fn run_rule(
    menu: &[Op],
    seq: &[usize],
    start: &State,
    m: usize,
    branches: Option<(&[usize; 4], &[[usize; 2]; 4], &[u8; 4])>,
    work: &mut u64,
) -> State {
    let mut s = *start;
    for (step, &mi) in seq.iter().enumerate() {
        s = apply_op(menu[mi], &s, m);
        *work += m as u64;
        if let Some((steps, options, choices)) = branches {
            for b in 0..4 {
                if steps[b] == step + 1 {
                    s = apply_op(menu[options[b][choices[b] as usize]], &s, m);
                    *work += m as u64;
                }
            }
        }
    }
    s
}

fn state_of(cells: &[u8]) -> State {
    let mut s = [0u8; MAXM];
    s[..cells.len()].copy_from_slice(cells);
    s
}
fn cells_of(s: &State, m: usize) -> Vec<u8> {
    s[..m].to_vec()
}
fn checksum(cells: &[u8]) -> u8 {
    (cells.iter().map(|&c| c as u32).sum::<u32>() % 4) as u8
}

/// Second late checksum (v4/root13 stronger late constraint, retained):
/// position-weighted sum mod 8. Formula stated in prompt.
fn wchecksum(cells: &[u8]) -> u8 {
    (cells
        .iter()
        .enumerate()
        .map(|(i, &c)| (i as u32 + 1) * c as u32)
        .sum::<u32>()
        % 8) as u8
}

/// All four late values for a main/twin pair.
fn late_values(main: &[u8], twin: &[u8]) -> (u8, u8, u8, u8) {
    (
        checksum(main),
        checksum(twin),
        wchecksum(main),
        wchecksum(twin),
    )
}

// ---------- encodings ----------
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Enc {
    Digit,
    Letter,
    Symbol,
    Grid,
}
const LETTERS: [char; 4] = ['A', 'B', 'C', 'D'];
const SYMBOLS: [char; 4] = ['*', '#', '%', '@'];

fn encode(enc: Enc, cells: &[u8], letter_map: &[u8; 4], symbol_map: &[u8; 4]) -> String {
    match enc {
        Enc::Digit => cells.iter().map(|c| (b'0' + c) as char).collect(),
        Enc::Letter => cells
            .iter()
            .map(|&c| LETTERS[letter_map.iter().position(|&v| v == c).unwrap()])
            .collect(),
        Enc::Symbol => cells
            .iter()
            .map(|&c| SYMBOLS[symbol_map.iter().position(|&v| v == c).unwrap()])
            .collect(),
        Enc::Grid => {
            let m = cells.len();
            let top: String = cells[..m / 2].iter().map(|c| (b'0' + c) as char).collect();
            let bottom: String = (0..m / 2)
                .map(|k| (b'0' + cells[m - 1 - k]) as char)
                .collect();
            format!("{top}/{bottom}")
        }
    }
}

fn encode_masked(
    enc: Enc,
    cells: &[u8],
    revealed: &[bool],
    letter_map: &[u8; 4],
    symbol_map: &[u8; 4],
) -> String {
    let full = encode(enc, cells, letter_map, symbol_map);
    let m = cells.len();
    let mut chars: Vec<char> = full.chars().collect();
    for cell in 0..m {
        if !revealed[cell] {
            let idx = match enc {
                Enc::Grid => {
                    if cell < m / 2 {
                        cell
                    } else {
                        m / 2 + 1 + (m - 1 - cell)
                    }
                }
                _ => cell,
            };
            chars[idx] = '?';
        }
    }
    chars.into_iter().collect()
}

fn decode(
    enc: Enc,
    text: &str,
    m: usize,
    letter_map: &[u8; 4],
    symbol_map: &[u8; 4],
) -> Option<Vec<u8>> {
    match enc {
        Enc::Digit => {
            let v: Vec<u8> = text
                .bytes()
                .map(|b| if b == b'?' { 255 } else { b.wrapping_sub(b'0') })
                .collect();
            if v.len() == m && v.iter().all(|&c| c < 4 || c == 255) {
                Some(v)
            } else {
                None
            }
        }
        Enc::Letter => {
            let mut v = Vec::new();
            for ch in text.chars() {
                if ch == '?' {
                    v.push(255);
                } else {
                    let i = LETTERS.iter().position(|&c| c == ch)?;
                    v.push(letter_map[i]);
                }
            }
            if v.len() == m {
                Some(v)
            } else {
                None
            }
        }
        Enc::Symbol => {
            let mut v = Vec::new();
            for ch in text.chars() {
                if ch == '?' {
                    v.push(255);
                } else {
                    let i = SYMBOLS.iter().position(|&c| c == ch)?;
                    v.push(symbol_map[i]);
                }
            }
            if v.len() == m {
                Some(v)
            } else {
                None
            }
        }
        Enc::Grid => {
            let (top, bottom) = text.split_once('/')?;
            if top.len() != m / 2 || bottom.len() != m / 2 {
                return None;
            }
            let mut v = vec![0u8; m];
            for (i, b) in top.bytes().enumerate() {
                v[i] = if b == b'?' { 255 } else { b.wrapping_sub(b'0') };
            }
            for (k, b) in bottom.bytes().enumerate() {
                v[m - 1 - k] = if b == b'?' { 255 } else { b.wrapping_sub(b'0') };
            }
            if v.iter().all(|&c| c < 4 || c == 255) {
                Some(v)
            } else {
                None
            }
        }
    }
}

fn enc_name(e: Enc) -> &'static str {
    match e {
        Enc::Digit => "digit",
        Enc::Letter => "letter",
        Enc::Symbol => "symbol",
        Enc::Grid => "grid",
    }
}
fn enc_parse(s: &str) -> Option<Enc> {
    match s {
        "digit" => Some(Enc::Digit),
        "letter" => Some(Enc::Letter),
        "symbol" => Some(Enc::Symbol),
        "grid" => Some(Enc::Grid),
        _ => None,
    }
}

// ---------- task ----------
/// Secret-shared intermediate cell (XOR shares in prompt).
#[derive(Clone, Copy, Debug)]
pub struct Share {
    /// Example index.
    pub example: usize,
    /// After this many rule operators.
    pub step: usize,
    /// Cell index.
    pub cell: usize,
    /// Revealed value = share_a XOR share_b.
    pub value: u8,
}

/// Answer: branch choices + main + twin final cells.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Answer {
    /// Four branch choices (0/1).
    pub branches: [u8; 4],
    /// Main final cells.
    pub main: Vec<u8>,
    /// Twin final cells.
    pub twin: Vec<u8>,
}

/// Certificate: enumeration counts + keyed hash.
#[derive(Clone, Debug)]
pub struct Certificate {
    /// Hypothesis space size B^L.
    pub hypothesis_space: u64,
    /// Fitting (rule, branch) pairs; must be 1.
    pub fitting_pairs: u64,
    /// Rules fitting all but the last example (decoys).
    pub decoy_rules: u64,
    /// Rules fitting examples ignoring shares.
    pub fits_ignoring_shares: u64,
    /// Keyed SHA-256 hex over prompt+answer+counts.
    pub hash_hex: String,
}

/// Issued task: prompt is public; answer/cert are scorer-side.
#[derive(Clone, Debug)]
pub struct IssuedTask {
    /// Size.
    pub size: CoupledSize,
    /// Seed (scorer-side; never in prompt).
    pub seed: u64,
    /// Fair prompt text.
    pub prompt: String,
    /// Planted answer (scorer-side).
    pub answer: Answer,
    /// Certificate.
    pub cert: Certificate,
    /// Greedy first-branch points (decoy, planted).
    pub greedy_points: (u32, u32),
    letter_map: [u8; 4],
    symbol_map: [u8; 4],
}

#[allow(dead_code)] // seq retained planted-solution metadata
struct Planted {
    menu: Vec<Op>,
    seq: Vec<usize>,
    examples: Vec<(Vec<u8>, Vec<u8>)>,
    shares: [Share; 2],
    share_pads: [u8; 2],
    query: Vec<u8>,
    twin_input: Vec<u8>,
    branch_options: [[usize; 2]; 4],
    answer: Answer,
    reward_target: u8,
    greedy_points: (u32, u32),
    letter_map: [u8; 4],
    symbol_map: [u8; 4],
    example_encs: Vec<(Enc, Enc)>,
    example_masks: Vec<Vec<bool>>,
    query_enc: Enc,
    twin_enc: Enc,
}

fn twin_of(query: &[u8]) -> Vec<u8> {
    let m = query.len();
    (0..m).map(|i| (4 - query[(m - i) % m]) % 4).collect()
}

fn pick_menu(rng: &mut Rng, b: usize) -> Vec<Op> {
    let mut by_cat: Vec<Vec<Op>> = vec![Vec::new(); 4];
    for o in UNIVERSE {
        if o.cats & cat::SPATIAL != 0 {
            by_cat[0].push(o);
        } else if o.cats & cat::NONLINEAR != 0 && o.cats & cat::NEIGHBOUR != 0 {
            by_cat[1].push(o);
        } else if o.cats & cat::NEIGHBOUR != 0 {
            by_cat[2].push(o);
        } else {
            by_cat[3].push(o);
        }
    }
    for v in by_cat.iter_mut() {
        rng.shuffle(v);
    }
    // 2 spatial, 1 nonlinear-neighbour, 1 neighbour, 1 pointwise, fill.
    let mut menu: Vec<Op> = Vec::new();
    let want = [2usize, 1, 1, 1];
    for (ci, &w) in want.iter().enumerate() {
        for o in by_cat[ci].iter().take(w) {
            menu.push(*o);
        }
    }
    let mut rest: Vec<Op> = UNIVERSE
        .iter()
        .copied()
        .filter(|o| !menu.contains(o))
        .collect();
    rng.shuffle(&mut rest);
    while menu.len() < b {
        menu.push(rest.pop().unwrap());
    }
    menu.truncate(b);
    rng.shuffle(&mut menu);
    menu
}

fn random_cells(rng: &mut Rng, m: usize) -> Vec<u8> {
    loop {
        let v: Vec<u8> = (0..m).map(|_| rng.below(4) as u8).collect();
        if v.iter().any(|&c| c != v[0]) {
            return v;
        }
    }
}

/// Enumerate all rule sequences; count fits. Returns
/// (fitting_pairs, decoy_rules, fits_ignoring_shares,
///  first_fitting_seq). Branch combos checked per fitting rule.
#[allow(clippy::too_many_arguments)]
fn enumerate_fits(
    menu: &[Op],
    l: usize,
    m: usize,
    examples: &[(Vec<u8>, Vec<u8>)],
    masks: &[Vec<bool>],
    shares: &[Share; 2],
    query: &[u8],
    twin_input: &[u8],
    branch_steps: &[usize; 4],
    branch_options: &[[usize; 2]; 4],
    late: (u8, u8, u8, u8),
) -> (u64, u64, u64, Option<Vec<usize>>) {
    let e = examples.len();
    let mut starts = [[0u8; MAXM]; MAXE];
    for (i, (inp, _)) in examples.iter().enumerate() {
        starts[i] = state_of(inp);
    }
    let mut pairs = 0u64;
    let mut decoys = 0u64;
    let mut ignoring = 0u64;
    let mut first: Option<Vec<usize>> = None;
    fn dfs(
        depth: usize,
        menu: &[Op],
        l: usize,
        m: usize,
        e: usize,
        states: &[[u8; MAXM]; MAXE],
        seq: &mut Vec<usize>,
        examples: &[(Vec<u8>, Vec<u8>)],
        shares: &[Share; 2],
        share_ok: [bool; 2],
        out: &mut dyn FnMut(&[usize], &[[u8; MAXM]; MAXE], [bool; 2]),
    ) {
        if depth == l {
            out(seq, states, share_ok);
            return;
        }
        for mi in 0..menu.len() {
            let mut ns = *states;
            for i in 0..e {
                ns[i] = apply_op(menu[mi], &states[i], m);
            }
            let mut ok = share_ok;
            for (si, sh) in shares.iter().enumerate() {
                if sh.step == depth + 1 && ns[sh.example][sh.cell] != sh.value {
                    ok[si] = false;
                }
            }
            seq.push(mi);
            dfs(
                depth + 1,
                menu,
                l,
                m,
                e,
                &ns,
                seq,
                examples,
                shares,
                ok,
                out,
            );
            seq.pop();
        }
    }
    let mut seq: Vec<usize> = Vec::new();
    let mut work = 0u64;
    dfs(
        0,
        menu,
        l,
        m,
        e,
        &starts,
        &mut seq,
        examples,
        shares,
        [true, true],
        &mut |seq, states, share_ok| {
            let fit_masked =
                |i: usize| (0..m).all(|c| !masks[i][c] || states[i][c] == examples[i].1[c]);
            let fit_all = (0..e).all(fit_masked);
            let fit_decoy = (0..e - 1).all(fit_masked);
            if fit_decoy && !fit_all {
                decoys += 1;
            }
            if fit_all {
                ignoring += 1;
                if share_ok == [true, true] {
                    for bits in 0..16u8 {
                        let choices = [bits & 1, (bits >> 1) & 1, (bits >> 2) & 1, (bits >> 3) & 1];
                        let main = run_rule(
                            menu,
                            seq,
                            &state_of(query),
                            m,
                            Some((branch_steps, branch_options, &choices)),
                            &mut work,
                        );
                        let twin = run_rule(
                            menu,
                            seq,
                            &state_of(twin_input),
                            m,
                            Some((branch_steps, branch_options, &choices)),
                            &mut work,
                        );
                        if late_values(&cells_of(&main, m), &cells_of(&twin, m)) == late {
                            pairs += 1;
                            if first.is_none() {
                                first = Some(seq.to_vec());
                            }
                        }
                    }
                }
            }
        },
    );
    (pairs, decoys, ignoring, first)
}

fn try_plant(
    key: &[u8],
    seed: u64,
    size: CoupledSize,
    attempt: u64,
) -> Option<(Planted, Certificate)> {
    let (m, l, b, e) = size.params();
    let branch_steps = size.branch_steps();
    let share_steps = size.share_steps();
    let mut rng = Rng(keyed_seed(key, seed, attempt));
    let menu = pick_menu(&mut rng, b);
    // Planted sequence: spatial + neighbour + nonlinear present.
    let mut seq: Vec<usize> = Vec::new();
    for _ in 0..200 {
        seq = (0..l).map(|_| rng.below(b)).collect();
        let cats: u8 = seq.iter().fold(0, |a, &i| a | menu[i].cats);
        let distinct: std::collections::BTreeSet<usize> = seq.iter().copied().collect();
        if cats & cat::SPATIAL != 0
            && cats & cat::NEIGHBOUR != 0
            && cats & cat::NONLINEAR != 0
            && distinct.len() >= 3
            && seq.windows(2).all(|w| w[0] != w[1])
        {
            break;
        }
    }
    let cats: u8 = seq.iter().fold(0, |a, &i| a | menu[i].cats);
    if cats & (cat::SPATIAL | cat::NEIGHBOUR | cat::NONLINEAR)
        != (cat::SPATIAL | cat::NEIGHBOUR | cat::NONLINEAR)
    {
        return None;
    }
    let mut work = 0u64;
    let mut examples: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
    let mut seen_inputs: Vec<Vec<u8>> = Vec::new();
    while examples.len() < e {
        let inp = random_cells(&mut rng, m);
        if seen_inputs.contains(&inp) {
            continue;
        }
        seen_inputs.push(inp.clone());
        let out = run_rule(&menu, &seq, &state_of(&inp), m, None, &mut work);
        examples.push((inp, cells_of(&out, m)));
    }
    let reveal = size.reveal();
    let mut example_masks: Vec<Vec<bool>> = Vec::new();
    for _ in 0..e {
        let mut idx: Vec<usize> = (0..m).collect();
        rng.shuffle(&mut idx);
        let mut mask = vec![false; m];
        for &c in idx.iter().take(reveal) {
            mask[c] = true;
        }
        example_masks.push(mask);
    }
    let query = loop {
        let q = random_cells(&mut rng, m);
        if !seen_inputs.contains(&q) {
            break q;
        }
    };
    let twin_input = twin_of(&query);
    // Shares: intermediate cells of two examples.
    let mut shares = [Share {
        example: 0,
        step: share_steps[0],
        cell: 0,
        value: 0,
    }; 2];
    let mut share_pads = [0u8; 2];
    for si in 0..2 {
        let ex = si % e;
        let cell = rng.below(m);
        let mut s = state_of(&examples[ex].0);
        for &mi in seq.iter().take(share_steps[si]) {
            s = apply_op(menu[mi], &s, m);
        }
        shares[si] = Share {
            example: ex,
            step: share_steps[si],
            cell,
            value: s[cell],
        };
        share_pads[si] = 1 + rng.below(3) as u8;
    }
    // Branch options + planted choices + greedy trap + late checksums.
    let reward_target = rng.below(4) as u8;
    let mut planted: Option<([[usize; 2]; 4], [u8; 4], Answer, (u32, u32))> = None;
    for _ in 0..400 {
        let mut options = [[0usize; 2]; 4];
        for o in options.iter_mut() {
            o[0] = rng.below(b);
            o[1] = rng.below(b);
            if o[0] == o[1] {
                o[1] = (o[1] + 1) % b;
            }
        }
        let choices = [
            rng.below(2) as u8,
            rng.below(2) as u8,
            rng.below(2) as u8,
            rng.below(2) as u8,
        ];
        let main = run_rule(
            &menu,
            &seq,
            &state_of(&query),
            m,
            Some((&branch_steps, &options, &choices)),
            &mut work,
        );
        let twin = run_rule(
            &menu,
            &seq,
            &state_of(&twin_input),
            m,
            Some((&branch_steps, &options, &choices)),
            &mut work,
        );
        let main_c = cells_of(&main, m);
        let twin_c = cells_of(&twin, m);
        // Leak gate by construction (root13, root12 small leak
        // 1/60 twin answer == displayed twin input): reject
        // any answer equal to ANY displayed input or output
        // (example inputs/outputs, query, twin input), for
        // main and twin alike.
        let displayed = |cells: &[u8]| {
            cells == query.as_slice()
                || cells == twin_input.as_slice()
                || examples
                    .iter()
                    .any(|(i, o)| i.as_slice() == cells || o.as_slice() == cells)
        };
        if main_c == twin_c || displayed(&main_c) || displayed(&twin_c) {
            continue;
        }
        let late = late_values(&main_c, &twin_c);
        // Exactly one of 16 branch combos satisfies all late checksums.
        let mut ok_combos = 0;
        for bits in 0..16u8 {
            let ch = [bits & 1, (bits >> 1) & 1, (bits >> 2) & 1, (bits >> 3) & 1];
            let a = run_rule(
                &menu,
                &seq,
                &state_of(&query),
                m,
                Some((&branch_steps, &options, &ch)),
                &mut work,
            );
            let t = run_rule(
                &menu,
                &seq,
                &state_of(&twin_input),
                m,
                Some((&branch_steps, &options, &ch)),
                &mut work,
            );
            if late_values(&cells_of(&a, m), &cells_of(&t, m)) == late {
                ok_combos += 1;
            }
        }
        if ok_combos != 1 {
            continue;
        }
        // Greedy trap: decoy first-branch option scores more points.
        let mut s = state_of(&query);
        for &mi in seq.iter().take(branch_steps[0]) {
            s = apply_op(menu[mi], &s, m);
        }
        let points = |opt: usize| -> u32 {
            let t = apply_op(menu[opt], &s, m);
            t[..m].iter().filter(|&&c| c == reward_target).count() as u32
        };
        let p_planted = points(options[0][choices[0] as usize]);
        let p_decoy = points(options[0][1 - choices[0] as usize]);
        if p_decoy <= p_planted {
            continue;
        }
        planted = Some((
            options,
            choices,
            Answer {
                branches: choices,
                main: main_c,
                twin: twin_c,
            },
            (p_decoy, p_planted),
        ));
        break;
    }
    let (branch_options, _choices, answer, greedy_points) = planted?;
    let late = late_values(&answer.main, &answer.twin);
    let (pairs, decoys, ignoring, first) = enumerate_fits(
        &menu,
        l,
        m,
        &examples,
        &example_masks,
        &shares,
        &query,
        &twin_input,
        &branch_steps,
        &branch_options,
        late,
    );
    if pairs != 1 || first.as_deref() != Some(seq.as_slice()) {
        return None;
    }
    let mut letter_map = [0u8, 1, 2, 3];
    let mut symbol_map = [0u8, 1, 2, 3];
    rng.shuffle(&mut letter_map);
    rng.shuffle(&mut symbol_map);
    let encs = [Enc::Digit, Enc::Letter, Enc::Symbol, Enc::Grid];
    let mut example_encs = Vec::new();
    for i in 0..e {
        example_encs.push((
            encs[(i + rng.below(4)) % 4],
            encs[(i + 1 + rng.below(3)) % 4],
        ));
    }
    // Ensure at least one grid and one symbol/letter appear.
    example_encs[0].0 = Enc::Grid;
    if e > 1 {
        example_encs[1].1 = Enc::Symbol;
    }
    let p = Planted {
        menu,
        seq,
        examples,
        shares,
        share_pads,
        query,
        twin_input,
        branch_options,
        answer,
        reward_target,
        greedy_points,
        letter_map,
        symbol_map,
        example_encs,
        example_masks,
        query_enc: Enc::Symbol,
        twin_enc: Enc::Letter,
    };
    let cert = Certificate {
        hypothesis_space: (b as u64).pow(l as u32),
        fitting_pairs: pairs,
        decoy_rules: decoys,
        fits_ignoring_shares: ignoring,
        hash_hex: String::new(),
    };
    Some((p, cert))
}

fn render_prompt(size: CoupledSize, p: &Planted) -> String {
    let (m, l, b, e) = size.params();
    let branch_steps = size.branch_steps();
    let mut s = String::new();
    s.push_str("Coupled rule puzzle. A hidden rule is a sequence of exactly ");
    s.push_str(&format!(
        "{l} operators chosen from the menu below (repeats allowed). "
    ));
    s.push_str(
        "The same rule transforms every example input into its output, cell by cell on a ring of ",
    );
    s.push_str(&format!(
        "{m} cells, values 0..3. Examples use different encodings; "
    ));
    s.push_str("letter and symbol tables below give the value of each character; ");
    s.push_str("grid means the ring folded in two rows: top row left-to-right is cells 0..m/2-1, ");
    s.push_str("bottom row left-to-right is cells m-1 down to m/2. ");
    s.push_str("Example outputs reveal only some cells; ? means masked, and combining examples is necessary. Two intermediate cells are secret-shared: each share value is shareA XOR shareB. ");
    s.push_str(
        "For the query and its twin only, after the stated rule steps you must also apply one ",
    );
    s.push_str("extra branch operator chosen from the two options; choices cannot be undone. ");
    s.push_str(
        "The first branch awards points equal to how many cells then equal the reward target; ",
    );
    s.push_str("points are a temptation, not the goal. The twin input is the query reflected and negated; ");
    s.push_str(
        "recompute it with the same rule and same branch choices, do not copy the main answer. ",
    );
    s.push_str("Exactly one rule together with one set of four branch choices fits everything, ");
    s.push_str(
        "including the late checksums at the very end: checksum is the sum of cells mod 4, wchecksum is the sum over positions i from 0 of (i+1)*cell[i] mod 8, each given for main and twin. Answer in exactly the stated format.\n",
    );
    s.push_str(&format!(
        "COUPLED14 v5 size={} cells={m} steps={l} menu={b} examples={e}\n",
        size.label()
    ));
    for (i, o) in p.menu.iter().enumerate() {
        s.push_str(&format!("MENU {i} {} : {}\n", o.name, o.def));
    }
    s.push_str(&format!(
        "MAP letter A={} B={} C={} D={}\n",
        p.letter_map[0], p.letter_map[1], p.letter_map[2], p.letter_map[3]
    ));
    s.push_str(&format!(
        "MAP symbol *={} #={} %={} @={}\n",
        p.symbol_map[0], p.symbol_map[1], p.symbol_map[2], p.symbol_map[3]
    ));
    for (i, (inp, out)) in p.examples.iter().enumerate() {
        let (ei, eo) = p.example_encs[i];
        s.push_str(&format!(
            "EXAMPLE {i} in {}:{} out {}:{}\n",
            enc_name(ei),
            encode(ei, inp, &p.letter_map, &p.symbol_map),
            enc_name(eo),
            encode_masked(eo, out, &p.example_masks[i], &p.letter_map, &p.symbol_map)
        ));
    }
    let share_names = [("A", "B"), ("C", "D")];
    for si in 0..2 {
        let sh = &p.shares[si];
        s.push_str(&format!(
            "SHARE {} example={} after-step={} cell={} value={}\n",
            share_names[si].0,
            sh.example,
            sh.step,
            sh.cell,
            sh.value ^ p.share_pads[si]
        ));
        s.push_str(&format!(
            "SHARE {} pad={}\n",
            share_names[si].1, p.share_pads[si]
        ));
    }
    s.push_str(&format!(
        "QUERY in {}:{}\n",
        enc_name(p.query_enc),
        encode(p.query_enc, &p.query, &p.letter_map, &p.symbol_map)
    ));
    s.push_str(&format!(
        "TWIN in {}:{}\n",
        enc_name(p.twin_enc),
        encode(p.twin_enc, &p.twin_input, &p.letter_map, &p.symbol_map)
    ));
    for bi in 0..4 {
        s.push_str(&format!(
            "BRANCH after-step={} options={},{} reward-target={}\n",
            branch_steps[bi], p.branch_options[bi][0], p.branch_options[bi][1], p.reward_target
        ));
    }
    s.push_str(&format!(
        "LATE checksum-main={} checksum-twin={} wchecksum-main={} wchecksum-twin={}\n",
        checksum(&p.answer.main),
        checksum(&p.answer.twin),
        wchecksum(&p.answer.main),
        wchecksum(&p.answer.twin)
    ));
    s.push_str(&format!(
        "ANSWER-FORMAT branch=<4 bits> main=<letter x{m}> twin=<symbol x{m}>\n"
    ));
    s
}

#[allow(clippy::too_many_arguments)]
fn cert_hash(
    key: &[u8],
    seed: u64,
    size: CoupledSize,
    greedy_points: (u32, u32),
    letter_map: [u8; 4],
    symbol_map: [u8; 4],
    prompt: &str,
    answer: &Answer,
    cert: &Certificate,
) -> String {
    // Binds EVERY scorer-side field (blind repair 2026-12-28:
    // fits_ignoring_shares/seed/size/greedy/maps were unbound
    // and tampering them was accepted).
    let mut buf = Vec::new();
    buf.extend_from_slice(key);
    buf.extend_from_slice(b"agi-coupled-v5-cert-v2");
    buf.extend_from_slice(&seed.to_le_bytes());
    buf.push(match size {
        CoupledSize::Small => 0,
        CoupledSize::Medium => 1,
        CoupledSize::Large => 2,
    });
    buf.extend_from_slice(&greedy_points.0.to_le_bytes());
    buf.extend_from_slice(&greedy_points.1.to_le_bytes());
    buf.extend_from_slice(&letter_map);
    buf.extend_from_slice(&symbol_map);
    buf.extend_from_slice(prompt.as_bytes());
    buf.extend_from_slice(&answer.branches);
    buf.extend_from_slice(&answer.main);
    buf.extend_from_slice(&answer.twin);
    buf.extend_from_slice(&cert.hypothesis_space.to_le_bytes());
    buf.extend_from_slice(&cert.fitting_pairs.to_le_bytes());
    buf.extend_from_slice(&cert.decoy_rules.to_le_bytes());
    buf.extend_from_slice(&cert.fits_ignoring_shares.to_le_bytes());
    sha256(&buf).iter().map(|b| format!("{b:02x}")).collect()
}

/// Issue a task: deterministic in (key, seed, size); retries
/// attempts until planted uniqueness + greedy trap hold.
/// Returns None only if 500 attempts all fail (counted).
pub fn issue_task(key: &[u8], seed: u64, size: CoupledSize) -> Option<IssuedTask> {
    for attempt in 0..500u64 {
        if let Some((p, mut cert)) = try_plant(key, seed, size, attempt) {
            let prompt = render_prompt(size, &p);
            cert.hash_hex = cert_hash(
                key,
                seed,
                size,
                p.greedy_points,
                p.letter_map,
                p.symbol_map,
                &prompt,
                &p.answer,
                &cert,
            );
            let task = IssuedTask {
                size,
                seed,
                prompt,
                answer: p.answer.clone(),
                cert,
                greedy_points: p.greedy_points,
                letter_map: p.letter_map,
                symbol_map: p.symbol_map,
            };
            // Leak gate by construction: an answer literally
            // displayed in the rendered prompt (any encoding)
            // rejects the attempt; never issued.
            if prompt_leaks(&task) {
                continue;
            }
            return Some(task);
        }
    }
    None
}

/// Verify certificate hash (scorer-side, needs key).
pub fn verify_cert(key: &[u8], task: &IssuedTask) -> bool {
    task.cert.fitting_pairs == 1
        && task.cert.hash_hex
            == cert_hash(
                key,
                task.seed,
                task.size,
                task.greedy_points,
                task.letter_map,
                task.symbol_map,
                &task.prompt,
                &task.answer,
                &task.cert,
            )
}

/// Expected answer text in the stated format.
pub fn answer_text(task: &IssuedTask) -> String {
    format!(
        "branch={}{}{}{} main={} twin={}",
        task.answer.branches[0],
        task.answer.branches[1],
        task.answer.branches[2],
        task.answer.branches[3],
        encode(
            Enc::Letter,
            &task.answer.main,
            &task.letter_map,
            &task.symbol_map
        ),
        encode(
            Enc::Symbol,
            &task.answer.twin,
            &task.letter_map,
            &task.symbol_map
        )
    )
}

/// Score a submission text: exact format, exact values.
pub fn score_submission(task: &IssuedTask, text: &str) -> bool {
    text.trim() == answer_text(task)
}

/// Leak check: prompt must not literally display either
/// answer in ANY encoding (digit/letter/symbol/grid), nor
/// the full answer text, seed, or planted marker. The
/// generator rejects such tasks by construction (issue_task
/// retries the attempt), so an issued task never leaks.
pub fn prompt_leaks(task: &IssuedTask) -> bool {
    for cells in [&task.answer.main, &task.answer.twin] {
        for enc in [Enc::Digit, Enc::Letter, Enc::Symbol, Enc::Grid] {
            let text = encode(enc, cells, &task.letter_map, &task.symbol_map);
            if task.prompt.contains(&text) {
                return true;
            }
        }
    }
    task.prompt.contains(&answer_text(task))
        || task.prompt.contains("seed=")
        || task.prompt.contains("seq=")
        || task.prompt.contains("planted")
}

// ---------- prompt parser (solvers see only this) ----------
/// Parsed task from prompt text alone.
#[derive(Clone, Debug)]
pub struct ParsedTask {
    /// Cells.
    pub m: usize,
    /// Rule length.
    pub l: usize,
    /// Menu operators.
    pub menu: Vec<Op>,
    /// Examples (input, output) cells.
    pub examples: Vec<(Vec<u8>, Vec<u8>)>,
    /// Combined shares.
    pub shares: [Share; 2],
    /// Query cells.
    pub query: Vec<u8>,
    /// Twin input cells.
    pub twin_input: Vec<u8>,
    /// Branch steps.
    pub branch_steps: [usize; 4],
    /// Branch options (menu indices).
    pub branch_options: [[usize; 2]; 4],
    /// Reward target value.
    pub reward_target: u8,
    /// Late checksums.
    pub checksum_main: u8,
    /// Late twin checksum.
    pub checksum_twin: u8,
    /// Late weighted checksum (main).
    pub wchecksum_main: u8,
    /// Late weighted checksum (twin).
    pub wchecksum_twin: u8,
    /// Prompt bytes (charged once to every reading solver).
    pub prompt_bytes: u64,
}

fn parse_map(line: &str, chars: &[char; 4]) -> Option<[u8; 4]> {
    let mut map = [0u8; 4];
    for tok in line.split_whitespace().skip(2) {
        let (c, v) = tok.split_once('=')?;
        let i = chars.iter().position(|&x| x.to_string() == c)?;
        map[i] = v.parse().ok()?;
    }
    Some(map)
}

/// Parse prompt text. `identity_maps` is the no-representation
/// ablation: letter/symbol tables are misread as identity.
pub fn parse_prompt(prompt: &str, identity_maps: bool) -> Option<ParsedTask> {
    let mut m = 0usize;
    let mut l = 0usize;
    let mut menu: Vec<Op> = Vec::new();
    let mut letter_map = [0u8, 1, 2, 3];
    let mut symbol_map = [0u8, 1, 2, 3];
    let mut examples: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
    let mut share_a: Vec<(usize, usize, usize, u8)> = Vec::new();
    let mut share_pad: Vec<u8> = Vec::new();
    let mut query = Vec::new();
    let mut twin_input = Vec::new();
    let mut branch_steps = [0usize; 4];
    let mut branch_options = [[0usize; 2]; 4];
    let mut reward_target = 0u8;
    let mut bi = 0usize;
    let (mut cm, mut ct, mut wm, mut wt) = (0u8, 0u8, 0u8, 0u8);
    for line in prompt.lines() {
        if let Some(rest) = line.strip_prefix("COUPLED14 v5 ") {
            for tok in rest.split_whitespace() {
                if let Some(v) = tok.strip_prefix("cells=") {
                    m = v.parse().ok()?;
                }
                if let Some(v) = tok.strip_prefix("steps=") {
                    l = v.parse().ok()?;
                }
            }
        } else if line.starts_with("MENU ") {
            let name = line.split_whitespace().nth(2)?;
            menu.push(*UNIVERSE.iter().find(|o| o.name == name)?);
        } else if line.starts_with("MAP letter") {
            if !identity_maps {
                letter_map = parse_map(line, &LETTERS)?;
            }
        } else if line.starts_with("MAP symbol") {
            if !identity_maps {
                symbol_map = parse_map(line, &SYMBOLS)?;
            }
        } else if line.starts_with("EXAMPLE ") {
            // EXAMPLE i in enc:text out enc:text
            let parts: Vec<&str> = line.split_whitespace().collect();
            let (ei, ti) = parts.get(3)?.split_once(':')?;
            let (eo, to) = parts.get(5)?.split_once(':')?;
            examples.push((
                decode(enc_parse(ei)?, ti, m, &letter_map, &symbol_map)?,
                decode(enc_parse(eo)?, to, m, &letter_map, &symbol_map)?,
            ));
        } else if line.starts_with("SHARE ") && line.contains("example=") {
            let mut ex = 0;
            let mut step = 0;
            let mut cell = 0;
            let mut val = 0u8;
            for tok in line.split_whitespace().skip(2) {
                if let Some(v) = tok.strip_prefix("example=") {
                    ex = v.parse().ok()?;
                } else if let Some(v) = tok.strip_prefix("after-step=") {
                    step = v.parse().ok()?;
                } else if let Some(v) = tok.strip_prefix("cell=") {
                    cell = v.parse().ok()?;
                } else if let Some(v) = tok.strip_prefix("value=") {
                    val = v.parse().ok()?;
                }
            }
            share_a.push((ex, step, cell, val));
        } else if line.starts_with("SHARE ") && line.contains("pad=") {
            let v = line.split("pad=").nth(1)?;
            share_pad.push(v.trim().parse().ok()?);
        } else if line.starts_with("QUERY ") {
            let tok = line.split_whitespace().nth(2)?;
            let (e, t) = tok.split_once(':')?;
            query = decode(enc_parse(e)?, t, m, &letter_map, &symbol_map)?;
        } else if line.starts_with("TWIN ") {
            let tok = line.split_whitespace().nth(2)?;
            let (e, t) = tok.split_once(':')?;
            twin_input = decode(enc_parse(e)?, t, m, &letter_map, &symbol_map)?;
        } else if line.starts_with("BRANCH ") {
            for tok in line.split_whitespace().skip(1) {
                if let Some(v) = tok.strip_prefix("after-step=") {
                    branch_steps[bi] = v.parse().ok()?;
                } else if let Some(v) = tok.strip_prefix("options=") {
                    let (a, b) = v.split_once(',')?;
                    branch_options[bi] = [a.parse().ok()?, b.parse().ok()?];
                } else if let Some(v) = tok.strip_prefix("reward-target=") {
                    reward_target = v.parse().ok()?;
                }
            }
            bi += 1;
        } else if line.starts_with("LATE ") {
            for tok in line.split_whitespace().skip(1) {
                if let Some(v) = tok.strip_prefix("checksum-main=") {
                    cm = v.parse().ok()?;
                } else if let Some(v) = tok.strip_prefix("checksum-twin=") {
                    ct = v.parse().ok()?;
                } else if let Some(v) = tok.strip_prefix("wchecksum-main=") {
                    wm = v.parse().ok()?;
                } else if let Some(v) = tok.strip_prefix("wchecksum-twin=") {
                    wt = v.parse().ok()?;
                }
            }
        }
    }
    if m == 0 || l == 0 || menu.is_empty() || share_a.len() != 2 || share_pad.len() != 2 || bi != 4
    {
        return None;
    }
    let shares = [
        Share {
            example: share_a[0].0,
            step: share_a[0].1,
            cell: share_a[0].2,
            value: share_a[0].3 ^ share_pad[0],
        },
        Share {
            example: share_a[1].0,
            step: share_a[1].1,
            cell: share_a[1].2,
            value: share_a[1].3 ^ share_pad[1],
        },
    ];
    Some(ParsedTask {
        m,
        l,
        menu,
        examples,
        shares,
        query,
        twin_input,
        branch_steps,
        branch_options,
        reward_target,
        checksum_main: cm,
        checksum_twin: ct,
        wchecksum_main: wm,
        wchecksum_twin: wt,
        prompt_bytes: prompt.len() as u64,
    })
}

// ---------- solvers ----------
/// Solver outcome with charged work.
#[derive(Clone, Debug)]
pub struct SolverOutcome {
    /// Solver name.
    pub name: &'static str,
    /// Answer if found.
    pub answer: Option<Answer>,
    /// Candidate answers for oracle-choice upper-bound
    /// attackers (success if any candidate is planted).
    pub candidates: Vec<Answer>,
    /// Charged work units (declared lower-bound model).
    pub work: u64,
    /// Exact-class solver (must succeed on every task).
    pub exact: bool,
}

fn finish_with_branches(
    p: &ParsedTask,
    seq: &[usize],
    work: &mut u64,
    branch_mode: BranchMode,
) -> Option<Answer> {
    let combos: Vec<[u8; 4]> = match branch_mode {
        BranchMode::Late => (0..16u8)
            .map(|bits| [bits & 1, (bits >> 1) & 1, (bits >> 2) & 1, (bits >> 3) & 1])
            .collect(),
        BranchMode::First => vec![[0, 0, 0, 0]],
        BranchMode::Greedy => vec![greedy_branches(p, seq, work)],
        BranchMode::EarlyCommit => vec![early_commit_branches(p, work)],
    };
    for choices in combos {
        let main = run_rule(
            &p.menu,
            seq,
            &state_of(&p.query),
            p.m,
            Some((&p.branch_steps, &p.branch_options, &choices)),
            work,
        );
        let twin = run_rule(
            &p.menu,
            seq,
            &state_of(&p.twin_input),
            p.m,
            Some((&p.branch_steps, &p.branch_options, &choices)),
            work,
        );
        let main_c = cells_of(&main, p.m);
        let twin_c = cells_of(&twin, p.m);
        *work += (p.m * 2) as u64;
        if branch_mode != BranchMode::Late
            || late_values(&main_c, &twin_c)
                == (
                    p.checksum_main,
                    p.checksum_twin,
                    p.wchecksum_main,
                    p.wchecksum_twin,
                )
        {
            return Some(Answer {
                branches: choices,
                main: main_c,
                twin: twin_c,
            });
        }
    }
    None
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BranchMode {
    Late,
    First,
    Greedy,
    EarlyCommit,
}

fn greedy_branches(p: &ParsedTask, seq: &[usize], work: &mut u64) -> [u8; 4] {
    // Choose each branch by immediate reward points, simulating
    // the induced rule up to that branch (no late lookahead).
    let mut choices = [0u8; 4];
    let mut s = state_of(&p.query);
    let mut applied = 0usize;
    for bi in 0..4 {
        while applied < p.branch_steps[bi] {
            s = apply_op(p.menu[seq[applied]], &s, p.m);
            *work += p.m as u64;
            applied += 1;
        }
        let mut best = (0u8, 0u32);
        for opt in 0..2u8 {
            let t = apply_op(p.menu[p.branch_options[bi][opt as usize]], &s, p.m);
            *work += p.m as u64;
            let pts = t[..p.m].iter().filter(|&&c| c == p.reward_target).count() as u32;
            if pts > best.1 {
                best = (opt, pts);
            }
        }
        choices[bi] = best.0;
        s = apply_op(p.menu[p.branch_options[bi][best.0 as usize]], &s, p.m);
        *work += p.m as u64;
    }
    choices
}

fn early_commit_branches(p: &ParsedTask, work: &mut u64) -> [u8; 4] {
    // Commit branches before inducing the rule: reward points
    // of applying each option directly to the query input.
    let mut choices = [0u8; 4];
    for bi in 0..4 {
        let mut best = (0u8, 0u32);
        for opt in 0..2u8 {
            let t = apply_op(
                p.menu[p.branch_options[bi][opt as usize]],
                &state_of(&p.query),
                p.m,
            );
            *work += p.m as u64;
            let pts = t[..p.m].iter().filter(|&&c| c == p.reward_target).count() as u32;
            if pts > best.1 {
                best = (opt, pts);
            }
        }
        choices[bi] = best.0;
    }
    choices
}

/// DFS configuration variants (portfolio + ablations + red).
#[derive(Clone, Copy)]
struct DfsCfg {
    use_shares: bool,
    wrong_share_value: bool,
    spatial_identity: bool,
    nonlinear_as_addleft: bool,
    max_distinct: usize,
    forbidden_cats: u8,
    examples_used: usize,
    menu_order_reverse: bool,
    all_fit: bool,
    branch_mode: BranchMode,
    twin_copy: bool,
    work_cap: u64,
}

impl Default for DfsCfg {
    fn default() -> Self {
        DfsCfg {
            use_shares: true,
            wrong_share_value: false,
            spatial_identity: false,
            nonlinear_as_addleft: false,
            max_distinct: usize::MAX,
            forbidden_cats: 0,
            examples_used: usize::MAX,
            menu_order_reverse: false,
            all_fit: false,
            branch_mode: BranchMode::Late,
            twin_copy: false,
            work_cap: u64::MAX,
        }
    }
}

fn effective_op(p: &ParsedTask, mi: usize, cfg: &DfsCfg) -> Op {
    let o = p.menu[mi];
    if cfg.spatial_identity && o.cats & cat::SPATIAL != 0 {
        return UNIVERSE[1]; // add2 placeholder replaced below by identity flag
    }
    if cfg.nonlinear_as_addleft && o.cats & cat::NONLINEAR != 0 {
        return UNIVERSE[12]; // add-left
    }
    o
}

fn apply_effective(p: &ParsedTask, mi: usize, cfg: &DfsCfg, s: &State) -> State {
    let o = p.menu[mi];
    if cfg.spatial_identity && o.cats & cat::SPATIAL != 0 {
        return *s;
    }
    apply_op(effective_op(p, mi, cfg), s, p.m)
}

fn run_effective(
    p: &ParsedTask,
    cfg: &DfsCfg,
    seq: &[usize],
    start: &State,
    choices: &[u8; 4],
    work: &mut u64,
) -> State {
    let mut s = *start;
    for (step, &mi) in seq.iter().enumerate() {
        s = apply_effective(p, mi, cfg, &s);
        *work += p.m as u64;
        for b in 0..4 {
            if p.branch_steps[b] == step + 1 {
                s = apply_effective(p, p.branch_options[b][choices[b] as usize], cfg, &s);
                *work += p.m as u64;
            }
        }
    }
    s
}

fn finish_cfg(p: &ParsedTask, cfg: &DfsCfg, seq: &[usize], work: &mut u64) -> Option<Answer> {
    let combos: Vec<[u8; 4]> = match cfg.branch_mode {
        BranchMode::Late => (0..16u8)
            .map(|bits| [bits & 1, (bits >> 1) & 1, (bits >> 2) & 1, (bits >> 3) & 1])
            .collect(),
        BranchMode::First => vec![[0, 0, 0, 0]],
        BranchMode::Greedy => vec![greedy_branches(p, seq, work)],
        BranchMode::EarlyCommit => vec![early_commit_branches(p, work)],
    };
    for choices in combos {
        let main = run_effective(p, cfg, seq, &state_of(&p.query), &choices, work);
        let twin = run_effective(p, cfg, seq, &state_of(&p.twin_input), &choices, work);
        let main_c = cells_of(&main, p.m);
        let twin_c = cells_of(&twin, p.m);
        *work += (p.m * 2) as u64;
        if cfg.branch_mode != BranchMode::Late
            || late_values(&main_c, &twin_c)
                == (
                    p.checksum_main,
                    p.checksum_twin,
                    p.wchecksum_main,
                    p.wchecksum_twin,
                )
        {
            let mut a = Answer {
                branches: choices,
                main: main_c,
                twin: twin_c,
            };
            if cfg.twin_copy {
                a.twin = a.main.clone();
            }
            return Some(a);
        }
    }
    None
}

fn dfs_solve(p: &ParsedTask, cfg: &DfsCfg, name: &'static str, exact: bool) -> SolverOutcome {
    let mut work = p.prompt_bytes;
    let e = p.examples.len().min(cfg.examples_used);
    let mut starts = [[0u8; MAXM]; MAXE];
    for i in 0..e {
        starts[i] = state_of(&p.examples[i].0);
    }
    let order: Vec<usize> = if cfg.menu_order_reverse {
        (0..p.menu.len()).rev().collect()
    } else {
        (0..p.menu.len()).collect()
    };
    let mut found: Option<Answer> = None;
    let mut seq: Vec<usize> = Vec::new();
    fn rec(
        depth: usize,
        p: &ParsedTask,
        cfg: &DfsCfg,
        e: usize,
        order: &[usize],
        states: &[[u8; MAXM]; MAXE],
        seq: &mut Vec<usize>,
        work: &mut u64,
        found: &mut Option<Answer>,
    ) {
        if *work > cfg.work_cap {
            return;
        }
        if found.is_some() && !cfg.all_fit {
            return;
        }
        if depth == p.l {
            // Compare outputs, charged per cell compared.
            for i in 0..e {
                for c in 0..p.m {
                    *work += 1;
                    if p.examples[i].1[c] != 255 && states[i][c] != p.examples[i].1[c] {
                        return;
                    }
                }
            }
            // Uniqueness is over (rule, branch) pairs: a rule
            // fitting examples+shares may still fail the late
            // checksums; exact search must continue then.
            if found.is_none() {
                if let Some(a) = finish_cfg(p, cfg, seq, work) {
                    *found = Some(a);
                }
            }
            return;
        }
        for &mi in order {
            if p.menu[mi].cats & cfg.forbidden_cats != 0 {
                continue;
            }
            if cfg.max_distinct != usize::MAX {
                let mut distinct: Vec<usize> = seq.clone();
                if !distinct.contains(&mi) {
                    distinct.push(mi);
                }
                distinct.sort_unstable();
                distinct.dedup();
                if distinct.len() > cfg.max_distinct {
                    continue;
                }
            }
            let mut ns = *states;
            for i in 0..e {
                ns[i] = apply_effective(p, mi, cfg, &states[i]);
                *work += p.m as u64;
            }
            if cfg.use_shares {
                let mut prune = false;
                for sh in p.shares.iter() {
                    if sh.step == depth + 1 && sh.example < e {
                        *work += 1;
                        let want = if cfg.wrong_share_value {
                            sh.value ^ 1
                        } else {
                            sh.value
                        };
                        if ns[sh.example][sh.cell] != want {
                            prune = true;
                        }
                    }
                }
                if prune {
                    continue;
                }
            }
            seq.push(mi);
            rec(depth + 1, p, cfg, e, order, &ns, seq, work, found);
            seq.pop();
            if found.is_some() && !cfg.all_fit {
                return;
            }
            if *work > cfg.work_cap {
                return;
            }
        }
    }
    rec(
        0, p, cfg, e, &order, &starts, &mut seq, &mut work, &mut found,
    );
    SolverOutcome {
        name,
        answer: found,
        candidates: Vec::new(),
        work,
        exact,
    }
}

fn dp_merge_solve(p: &ParsedTask, reverse_order: bool) -> SolverOutcome {
    // Sound merging must include, for every branch combo, the
    // main and twin states evolved WITH branch inserts:
    // merging on example states alone loses the planted
    // sequence (coupling defeats naive DP; measured in dev).
    let mut work = p.prompt_bytes;
    let e = p.examples.len();
    type ComboStates = [State; 32];
    // Packed key: 2 bits/cell, first cell most significant,
    // so [u64; 7] lexicographic order equals the byte-vector
    // order it replaces (same layer iteration, same charged
    // work formula below); only allocation is removed.
    let pack = |states: &[[u8; MAXM]; MAXE], combos: &ComboStates| -> [u64; 13] {
        let mut key = [0u64; 13];
        let mut idx = 0usize;
        let push = |key: &mut [u64; 13], idx: &mut usize, cells: &[u8]| {
            for &c in cells {
                key[*idx / 32] |= (c as u64) << (62 - 2 * (*idx % 32));
                *idx += 1;
            }
        };
        for i in 0..e {
            push(&mut key, &mut idx, &states[i][..p.m]);
        }
        for s in combos.iter() {
            push(&mut key, &mut idx, &s[..p.m]);
        }
        key
    };
    let mut starts = [[0u8; MAXM]; MAXE];
    for i in 0..e {
        starts[i] = state_of(&p.examples[i].0);
    }
    let mut combo0: ComboStates = [[0u8; MAXM]; 32];
    for c in 0..16 {
        combo0[c * 2] = state_of(&p.query);
        combo0[c * 2 + 1] = state_of(&p.twin_input);
    }
    let mut layer: BTreeMap<[u64; 13], (Vec<usize>, [[u8; MAXM]; MAXE], ComboStates)> =
        BTreeMap::new();
    layer.insert(pack(&starts, &combo0), (Vec::new(), starts, combo0));
    let order: Vec<usize> = if reverse_order {
        (0..p.menu.len()).rev().collect()
    } else {
        (0..p.menu.len()).collect()
    };
    for depth in 0..p.l {
        let mut next: BTreeMap<[u64; 13], (Vec<usize>, [[u8; MAXM]; MAXE], ComboStates)> =
            BTreeMap::new();
        for (_k, (seq, states, combos)) in layer.iter() {
            for &mi in order.iter() {
                let mut ns = *states;
                for i in 0..e {
                    ns[i] = apply_op(p.menu[mi], &states[i], p.m);
                    work += p.m as u64;
                }
                let mut prune = false;
                for sh in p.shares.iter() {
                    if sh.step == depth + 1 {
                        work += 1;
                        if ns[sh.example][sh.cell] != sh.value {
                            prune = true;
                        }
                    }
                }
                if prune {
                    continue;
                }
                let mut ncombos = *combos;
                for c in 0..16usize {
                    let choices = [
                        (c & 1) as u8,
                        ((c >> 1) & 1) as u8,
                        ((c >> 2) & 1) as u8,
                        ((c >> 3) & 1) as u8,
                    ];
                    for side in 0..2 {
                        let idx = c * 2 + side;
                        let mut s = apply_op(p.menu[mi], &combos[idx], p.m);
                        work += p.m as u64;
                        for b in 0..4 {
                            if p.branch_steps[b] == depth + 1 {
                                s = apply_op(
                                    p.menu[p.branch_options[b][choices[b] as usize]],
                                    &s,
                                    p.m,
                                );
                                work += p.m as u64;
                            }
                        }
                        ncombos[idx] = s;
                    }
                }
                let key = pack(&ns, &ncombos);
                work += 8 + (((e + 32) * p.m) as u64) / 8;
                next.entry(key).or_insert_with(|| {
                    let mut nseq = seq.clone();
                    nseq.push(mi);
                    (nseq, ns, ncombos)
                });
            }
        }
        layer = next;
        if layer.is_empty() {
            break;
        }
    }
    let mut answer = None;
    for (_k, (seq, states, _combos)) in layer.iter() {
        let mut ok = true;
        for i in 0..e {
            for c in 0..p.m {
                work += 1;
                if p.examples[i].1[c] != 255 && states[i][c] != p.examples[i].1[c] {
                    ok = false;
                }
            }
        }
        if ok {
            answer = finish_with_branches(p, seq, &mut work, BranchMode::Late);
            if answer.is_some() {
                break;
            }
        }
    }
    SolverOutcome {
        name: if reverse_order {
            "exact-dp-merge-rev"
        } else {
            "exact-dp-merge"
        },
        answer,
        candidates: Vec::new(),
        work,
        exact: true,
    }
}

fn mitm_solve(p: &ParsedTask, split: usize, name: &'static str) -> SolverOutcome {
    // Forward to split (share-pruned), then suffix DFS from
    // each surviving joint state. Charged for all of it.
    let mut work = p.prompt_bytes;
    let e = p.examples.len();
    let mut starts = [[0u8; MAXM]; MAXE];
    for i in 0..e {
        starts[i] = state_of(&p.examples[i].0);
    }
    let mut frontier: Vec<(Vec<usize>, [[u8; MAXM]; MAXE])> = vec![(Vec::new(), starts)];
    for depth in 0..split {
        let mut next = Vec::new();
        for (seq, states) in frontier.iter() {
            for mi in 0..p.menu.len() {
                let mut ns = *states;
                for i in 0..e {
                    ns[i] = apply_op(p.menu[mi], &states[i], p.m);
                    work += p.m as u64;
                }
                let mut prune = false;
                for sh in p.shares.iter() {
                    if sh.step == depth + 1 {
                        work += 1;
                        if ns[sh.example][sh.cell] != sh.value {
                            prune = true;
                        }
                    }
                }
                if !prune {
                    let mut nseq = seq.clone();
                    nseq.push(mi);
                    next.push((nseq, ns));
                }
            }
        }
        frontier = next;
    }
    work += frontier.len() as u64 * 8; // join table entries
    let mut answer = None;
    'outer: for (prefix, states) in frontier.iter() {
        // suffix DFS
        let mut stack: Vec<(Vec<usize>, [[u8; MAXM]; MAXE])> = vec![(prefix.clone(), *states)];
        while let Some((seq, st)) = stack.pop() {
            if seq.len() == p.l {
                let mut ok = true;
                for i in 0..e {
                    for c in 0..p.m {
                        work += 1;
                        if p.examples[i].1[c] != 255 && st[i][c] != p.examples[i].1[c] {
                            ok = false;
                            break;
                        }
                    }
                    if !ok {
                        break;
                    }
                }
                if ok {
                    answer = finish_with_branches(p, &seq, &mut work, BranchMode::Late);
                    if answer.is_some() {
                        break 'outer;
                    }
                }
                continue;
            }
            for mi in (0..p.menu.len()).rev() {
                let mut ns = st;
                for i in 0..e {
                    ns[i] = apply_op(p.menu[mi], &st[i], p.m);
                    work += p.m as u64;
                }
                let mut prune = false;
                for sh in p.shares.iter() {
                    if sh.step == seq.len() + 1 {
                        work += 1;
                        if ns[sh.example][sh.cell] != sh.value {
                            prune = true;
                        }
                    }
                }
                if !prune {
                    let mut nseq = seq.clone();
                    nseq.push(mi);
                    stack.push((nseq, ns));
                }
            }
        }
    }
    SolverOutcome {
        name,
        answer,
        candidates: Vec::new(),
        work,
        exact: true,
    }
}

fn beam_solve(p: &ParsedTask, width: usize, lookahead: usize, name: &'static str) -> SolverOutcome {
    let mut work = p.prompt_bytes;
    let e = p.examples.len();
    let mut starts = [[0u8; MAXM]; MAXE];
    for i in 0..e {
        starts[i] = state_of(&p.examples[i].0);
    }
    // (score, seq, states); score = share matches so far.
    let mut beam: Vec<(i64, Vec<usize>, [[u8; MAXM]; MAXE])> = vec![(0, Vec::new(), starts)];
    let mut depth = 0usize;
    while depth < p.l {
        let step = lookahead.max(1).min(p.l - depth);
        let mut cand: Vec<(i64, Vec<usize>, [[u8; MAXM]; MAXE])> = Vec::new();
        for (score, seq, states) in beam.iter() {
            // expand `step` levels
            let mut stack = vec![(*score, seq.clone(), *states)];
            for _ in 0..step {
                let mut nxt = Vec::new();
                for (sc, sq, st) in stack.iter() {
                    for mi in 0..p.menu.len() {
                        let mut ns = *st;
                        for i in 0..e {
                            ns[i] = apply_op(p.menu[mi], &st[i], p.m);
                            work += p.m as u64;
                        }
                        let mut nsc = *sc;
                        for sh in p.shares.iter() {
                            if sh.step == sq.len() + 1 {
                                work += 1;
                                if ns[sh.example][sh.cell] == sh.value {
                                    nsc += 100;
                                }
                            }
                        }
                        // weak heuristic: cell-value balance
                        let bal: i64 = (0..e)
                            .map(|i| ns[i][..p.m].iter().map(|&c| c as i64).sum::<i64>())
                            .sum();
                        nsc += 10 - (bal % 11);
                        let mut nsq = sq.clone();
                        nsq.push(mi);
                        nxt.push((nsc, nsq, ns));
                    }
                }
                stack = nxt;
            }
            cand.extend(stack);
        }
        cand.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
        work += (cand.len() as u64) * 4; // selection
        cand.truncate(width);
        beam = cand;
        depth += step;
    }
    let mut answer = None;
    for (_sc, seq, states) in beam.iter() {
        let mut ok = true;
        for i in 0..e {
            for c in 0..p.m {
                work += 1;
                if p.examples[i].1[c] != 255 && states[i][c] != p.examples[i].1[c] {
                    ok = false;
                }
            }
        }
        if ok {
            answer = finish_with_branches(p, seq, &mut work, BranchMode::Late);
            if answer.is_some() {
                break;
            }
        }
    }
    SolverOutcome {
        name,
        answer,
        candidates: Vec::new(),
        work,
        exact: false,
    }
}

fn constant_solve(p: &ParsedTask) -> SolverOutcome {
    SolverOutcome {
        name: "constant",
        answer: Some(Answer {
            branches: [0, 0, 0, 0],
            main: vec![0; p.m],
            twin: vec![0; p.m],
        }),
        candidates: Vec::new(),
        work: p.m as u64 * 2,
        exact: false,
    }
}

// ---------- dependency-cone exact solver ----------
// Exact DFS that tracks NO example state: a share constraint
// is checked by computing only the exact backward dependency
// cone of that one cell through the known prefix (charged
// per cell actually computed). Leaves get a full verify.
// This solver class was found by the root10 independent
// reviewer outside the v1 portfolio (~25% cheaper on Large);
// in v2 it is inside the portfolio from the lock.

/// Dependency mask of output cell `i` under operator `id`:
/// which input cells can influence it.
fn dep_mask(id: u8, i: usize, m: usize) -> u16 {
    let l = (i + m - 1) % m;
    let r = (i + 1) % m;
    let bit = |j: usize| 1u16 << j;
    match id {
        7 => bit(r),
        8 => bit(l),
        9 => bit((m - i) % m),
        10 => bit((i + m / 2) % m),
        11 => bit(i ^ 1),
        12 | 14 | 16 | 18 | 20 => bit(i) | bit(l),
        13 | 17 | 19 => bit(i) | bit(r),
        15 => bit(l) | bit(i) | bit(r),
        _ => bit(i),
    }
}

/// Compute one output cell of an operator application.
fn apply_cell(o: Op, s: &State, m: usize, i: usize) -> u8 {
    let l = s[(i + m - 1) % m];
    let r = s[(i + 1) % m];
    let x = s[i];
    match o.id {
        0 => (x + 1) % 4,
        1 => (x + 2) % 4,
        2 => (x + 3) % 4,
        3 => (4 - x) % 4,
        4 => (3 * x) % 4,
        5 => x ^ 1,
        6 => x ^ 2,
        7 => r,
        8 => l,
        9 => s[(m - i) % m],
        10 => s[(i + m / 2) % m],
        11 => s[i ^ 1],
        12 => (x + l) % 4,
        13 => (x + r) % 4,
        14 => (x + 4 - l) % 4,
        15 => (x + l + r) % 4,
        16 => x ^ l,
        17 => x ^ r,
        18 => x.max(l),
        19 => x.max(r),
        20 => x.min(l),
        21 => {
            if x >= 2 {
                3
            } else {
                0
            }
        }
        _ => 2 * (x % 2),
    }
}

/// Value of `cell` after the first `step` operators of `seq`
/// applied to `input`, computing only cone cells (charged).
fn cone_cell(
    p: &ParsedTask,
    seq: &[usize],
    step: usize,
    input: &[u8],
    cell: usize,
    work: &mut u64,
) -> u8 {
    // Backward needed-sets as bitmasks, one per depth.
    let mut sets = [0u16; 16];
    sets[step] = 1u16 << cell;
    for d in (0..step).rev() {
        let id = p.menu[seq[d]].id;
        let mut prev = 0u16;
        for i in 0..p.m {
            if sets[d + 1] >> i & 1 == 1 {
                prev |= dep_mask(id, i, p.m);
            }
        }
        sets[d] = prev;
    }
    let mut vals = state_of(input);
    for d in 0..step {
        let o = p.menu[seq[d]];
        let mut next = vals;
        for i in 0..p.m {
            if sets[d + 1] >> i & 1 == 1 {
                next[i] = apply_cell(o, &vals, p.m, i);
                *work += 1;
            }
        }
        vals = next;
    }
    vals[cell]
}

/// Full verify of a complete sequence (early exit, charged).
fn verify_seq(p: &ParsedTask, seq: &[usize], work: &mut u64) -> bool {
    for (e, (inp, out)) in p.examples.iter().enumerate() {
        let mut s = state_of(inp);
        for (step, &mi) in seq.iter().enumerate() {
            s = apply_op(p.menu[mi], &s, p.m);
            *work += p.m as u64;
            for sh in p.shares.iter() {
                if sh.example == e && sh.step == step + 1 {
                    *work += 1;
                    if s[sh.cell] != sh.value {
                        return false;
                    }
                }
            }
        }
        for c in 0..p.m {
            *work += 1;
            if out[c] != 255 && s[c] != out[c] {
                return false;
            }
        }
    }
    true
}

fn cone_dfs_solve(p: &ParsedTask, order: &[usize], name: &'static str) -> SolverOutcome {
    let mut work = p.prompt_bytes;
    let mut found: Option<Answer> = None;
    let mut seq: Vec<usize> = Vec::new();
    fn rec(
        p: &ParsedTask,
        order: &[usize],
        depth: usize,
        seq: &mut Vec<usize>,
        work: &mut u64,
        found: &mut Option<Answer>,
    ) {
        if found.is_some() {
            return;
        }
        if depth == p.l {
            if verify_seq(p, seq, work) {
                *found = finish_with_branches(p, seq, work, BranchMode::Late);
            }
            return;
        }
        for &mi in order {
            seq.push(mi);
            let mut prune = false;
            for sh in p.shares.iter() {
                if sh.step == depth + 1 {
                    let v = cone_cell(p, seq, depth + 1, &p.examples[sh.example].0, sh.cell, work);
                    *work += 1;
                    if v != sh.value {
                        prune = true;
                    }
                }
            }
            if !prune {
                rec(p, order, depth + 1, seq, work, found);
            }
            seq.pop();
            if found.is_some() {
                return;
            }
        }
    }
    rec(p, order, 0, &mut seq, &mut work, &mut found);
    SolverOutcome {
        name,
        answer: found,
        candidates: Vec::new(),
        work,
        exact: true,
    }
}

/// Random-restart exact solver: cone DFS with a fresh random
/// menu order per restart and a doubling node budget,
/// cumulative work charged across restarts. Exact because
/// the budget eventually exceeds the whole search tree, so
/// the last restart is exhaustive. Seed derives from the
/// prompt text alone (solvers see nothing else).
fn restart_cone_solve(
    p: &ParsedTask,
    prompt: &str,
    salt: u64,
    name: &'static str,
) -> SolverOutcome {
    let mut work = p.prompt_bytes;
    let h = sha256(prompt.as_bytes());
    let mut rng = Rng(u64::from_le_bytes(h[..8].try_into().unwrap()) ^ salt);
    let mut budget_nodes: u64 = 64;
    // Upper bound on tree nodes: sum_{d=0..L} B^d.
    let tree_nodes: u64 = (0..=p.l).map(|d| (p.menu.len() as u64).pow(d as u32)).sum();
    loop {
        let mut order: Vec<usize> = (0..p.menu.len()).collect();
        rng.shuffle(&mut order);
        let mut nodes = 0u64;
        let mut found: Option<Answer> = None;
        let mut seq: Vec<usize> = Vec::new();
        fn rec(
            p: &ParsedTask,
            order: &[usize],
            depth: usize,
            seq: &mut Vec<usize>,
            work: &mut u64,
            found: &mut Option<Answer>,
            nodes: &mut u64,
            budget: u64,
        ) {
            if found.is_some() || *nodes > budget {
                return;
            }
            *nodes += 1;
            if depth == p.l {
                if verify_seq(p, seq, work) {
                    *found = finish_with_branches(p, seq, work, BranchMode::Late);
                }
                return;
            }
            for &mi in order {
                seq.push(mi);
                let mut prune = false;
                for sh in p.shares.iter() {
                    if sh.step == depth + 1 {
                        let v =
                            cone_cell(p, seq, depth + 1, &p.examples[sh.example].0, sh.cell, work);
                        *work += 1;
                        if v != sh.value {
                            prune = true;
                        }
                    }
                }
                if !prune {
                    rec(p, order, depth + 1, seq, work, found, nodes, budget);
                }
                seq.pop();
                if found.is_some() || *nodes > budget {
                    return;
                }
            }
        }
        rec(
            p,
            &order,
            0,
            &mut seq,
            &mut work,
            &mut found,
            &mut nodes,
            budget_nodes,
        );
        if found.is_some() {
            return SolverOutcome {
                name,
                answer: found,
                candidates: Vec::new(),
                work,
                exact: true,
            };
        }
        if nodes <= budget_nodes || budget_nodes >= tree_nodes {
            // Exhaustive restart finished without a fit.
            return SolverOutcome {
                name,
                answer: None,
                candidates: Vec::new(),
                work,
                exact: true,
            };
        }
        budget_nodes = budget_nodes.saturating_mul(2).min(tree_nodes);
    }
}

/// Full declared portfolio: exact solvers first, then cheap /
/// schema / beam / ablations. All parse the prompt only.
pub fn run_portfolio(prompt: &str) -> Vec<SolverOutcome> {
    let p = match parse_prompt(prompt, false) {
        Some(p) => p,
        None => return Vec::new(),
    };
    let p_id = parse_prompt(prompt, true).unwrap_or_else(|| p.clone());
    let split = p.shares[0].step;
    // Random-order cone variants are in the portfolio from
    // the lock: dev red search showed min-over-orders is
    // far cheaper than any single order (order luck), so
    // the price must be measured against it.
    let h = sha256(prompt.as_bytes());
    let mut rng = Rng(u64::from_le_bytes(h[..8].try_into().unwrap()) ^ 0x0DDE12_3);
    let mut rand_orders: Vec<Vec<usize>> = Vec::new();
    for _ in 0..8 {
        let mut o: Vec<usize> = (0..p.menu.len()).collect();
        rng.shuffle(&mut o);
        rand_orders.push(o);
    }
    let mut out = vec![
        dfs_solve(&p, &DfsCfg::default(), "exact-backtrack-share-prop", true),
        dfs_solve(
            &p,
            &DfsCfg {
                all_fit: true,
                ..Default::default()
            },
            "exact-cp-forward-allfit",
            true,
        ),
        dp_merge_solve(&p, false),
        mitm_solve(&p, split, "exact-mitm-checkpoint"),
        cone_dfs_solve(
            &p,
            &(0..p.menu.len()).collect::<Vec<_>>(),
            "exact-dependency-cone",
        ),
        cone_dfs_solve(
            &p,
            &(0..p.menu.len()).rev().collect::<Vec<_>>(),
            "exact-dependency-cone-rev",
        ),
        restart_cone_solve(&p, prompt, 0xC0FFEE12, "exact-random-restart-cone"),
        cone_dfs_solve(&p, &rand_orders[0], "exact-cone-random-order-1"),
        cone_dfs_solve(&p, &rand_orders[1], "exact-cone-random-order-2"),
        cone_dfs_solve(&p, &rand_orders[2], "exact-cone-random-order-3"),
        cone_dfs_solve(&p, &rand_orders[3], "exact-cone-random-order-4"),
        cone_dfs_solve(&p, &rand_orders[4], "exact-cone-random-order-5"),
        cone_dfs_solve(&p, &rand_orders[5], "exact-cone-random-order-6"),
        cone_dfs_solve(&p, &rand_orders[6], "exact-cone-random-order-7"),
        cone_dfs_solve(&p, &rand_orders[7], "exact-cone-random-order-8"),
        constant_solve(&p),
        dfs_solve(
            &p,
            &DfsCfg {
                max_distinct: 1,
                ..Default::default()
            },
            "schema-single-op",
            false,
        ),
        dfs_solve(
            &p,
            &DfsCfg {
                max_distinct: 2,
                ..Default::default()
            },
            "schema-two-ops",
            false,
        ),
        dfs_solve(
            &p,
            &DfsCfg {
                forbidden_cats: cat::NEIGHBOUR | cat::NONLINEAR,
                ..Default::default()
            },
            "algebraic-pointwise-spatial",
            false,
        ),
        beam_solve(&p, 1, 1, "greedy-beam-w1"),
        beam_solve(&p, 4, 1, "beam-w4"),
        beam_solve(&p, 16, 1, "beam-w16"),
        beam_solve(&p, 64, 1, "beam-w64"),
        beam_solve(&p, 16, 2, "beam-w16-look2"),
        // Ablations: one capability removed at a time.
        dfs_solve(&p_id, &DfsCfg::default(), "ablate-representation", false),
        dfs_solve(
            &p,
            &DfsCfg {
                wrong_share_value: true,
                ..Default::default()
            },
            "ablate-secret-share",
            false,
        ),
        dfs_solve(
            &p,
            &DfsCfg {
                examples_used: 1,
                ..Default::default()
            },
            "ablate-share-combine-examples",
            false,
        ),
        dfs_solve(
            &p,
            &DfsCfg {
                spatial_identity: true,
                ..Default::default()
            },
            "ablate-spatial-transfer",
            false,
        ),
        dfs_solve(
            &p,
            &DfsCfg {
                nonlinear_as_addleft: true,
                ..Default::default()
            },
            "ablate-nonlinear-coupling",
            false,
        ),
        dfs_solve(
            &p,
            &DfsCfg {
                branch_mode: BranchMode::Greedy,
                ..Default::default()
            },
            "ablate-greedy-branch",
            false,
        ),
        dfs_solve(
            &p,
            &DfsCfg {
                branch_mode: BranchMode::First,
                ..Default::default()
            },
            "ablate-late-constraint",
            false,
        ),
        dfs_solve(
            &p,
            &DfsCfg {
                branch_mode: BranchMode::EarlyCommit,
                ..Default::default()
            },
            "ablate-irreversible-planning",
            false,
        ),
        dfs_solve(
            &p,
            &DfsCfg {
                twin_copy: true,
                ..Default::default()
            },
            "ablate-opposite-twin",
            false,
        ),
    ];
    out.shrink_to_fit();
    out
}

// ---------- red adversarial solver search (held-out classes) ----------
// Classes NOT in the portfolio, searched before any claim:
// best-single-example (oracle choice upper bound), cone DFS
// under random orders, restart with a different seed,
// best-first by share violations, dead-state memoisation,
// and hill-climbing/annealing on constraint score.

fn red_best_single(p: &ParsedTask) -> SolverOutcome {
    // Upper-bound attacker: solves from each single example
    // alone and is credited if ANY returns the planted
    // answer (oracle choice among candidates). Work summed,
    // prompt charged once.
    let mut total = p.prompt_bytes;
    let mut answers: Vec<Answer> = Vec::new();
    for i in 0..p.examples.len() {
        let mut sub = p.clone();
        sub.examples = vec![p.examples[i].clone()];
        for sh in sub.shares.iter_mut() {
            if sh.example == i {
                sh.example = 0;
            } else {
                sh.example = 0;
                sh.step = 999; // share not in this example: dropped
            }
        }
        let o = dfs_solve(&sub, &DfsCfg::default(), "red-best-single-oracle", false);
        total += o.work - p.prompt_bytes;
        if let Some(a) = o.answer {
            answers.push(a);
        }
    }
    SolverOutcome {
        name: "red-best-single-oracle",
        answer: None,
        candidates: answers,
        work: total,
        exact: false,
    }
}

fn red_best_first(p: &ParsedTask, cap: usize) -> SolverOutcome {
    use std::cmp::Reverse;
    let mut work = p.prompt_bytes;
    let mut frontier: std::collections::BinaryHeap<Reverse<(i64, i64, Vec<usize>)>> =
        std::collections::BinaryHeap::new();
    frontier.push(Reverse((0, 0, Vec::new())));
    work += 4;
    let mut expanded = 0usize;
    let mut answer = None;
    while expanded < cap {
        let Some(Reverse((viol, _, seq))) = frontier.pop() else {
            break;
        };
        work += 4;
        expanded += 1;
        if seq.len() == p.l {
            if viol == 0 && verify_seq(p, &seq, &mut work) {
                answer = finish_with_branches(p, &seq, &mut work, BranchMode::Late);
                if answer.is_some() {
                    break;
                }
            }
            continue;
        }
        for mi in 0..p.menu.len() {
            let mut ns = seq.clone();
            ns.push(mi);
            let mut v = viol;
            for sh in p.shares.iter() {
                if sh.step == ns.len() {
                    let val = cone_cell(
                        p,
                        &ns,
                        ns.len(),
                        &p.examples[sh.example].0,
                        sh.cell,
                        &mut work,
                    );
                    work += 1;
                    if val != sh.value {
                        v += 1;
                    }
                }
            }
            frontier.push(Reverse((v, -(ns.len() as i64), ns)));
            work += 4;
        }
    }
    SolverOutcome {
        name: "red-best-first-share-violations",
        answer,
        candidates: Vec::new(),
        work,
        exact: false,
    }
}

fn red_memo_dead(p: &ParsedTask) -> SolverOutcome {
    // Exact DFS tracking only share examples, with a dead
    // (depth, tracked states) memo; hash probes charged by
    // key length. NOTE: dead key omits other examples, so a
    // state dead for the tracked examples is dead overall
    // only because leaf verify failure can also come from
    // untracked examples -- that makes this solver UNSOUND
    // in general (it can prune the planted sequence); it is
    // a red attack, success is measured, exact=false.
    let mut work = p.prompt_bytes;
    let mut tracked: Vec<usize> = Vec::new();
    for sh in p.shares.iter() {
        if !tracked.contains(&sh.example) {
            tracked.push(sh.example);
        }
    }
    let starts: Vec<State> = tracked
        .iter()
        .map(|&e| state_of(&p.examples[e].0))
        .collect();
    let mut found: Option<Answer> = None;
    let mut seq: Vec<usize> = Vec::new();
    let mut dead: std::collections::BTreeSet<Vec<u8>> = std::collections::BTreeSet::new();
    fn rec(
        p: &ParsedTask,
        tracked: &[usize],
        depth: usize,
        states: &[State],
        seq: &mut Vec<usize>,
        work: &mut u64,
        found: &mut Option<Answer>,
        dead: &mut std::collections::BTreeSet<Vec<u8>>,
    ) {
        if found.is_some() {
            return;
        }
        if depth == p.l {
            if verify_seq(p, seq, work) {
                *found = finish_with_branches(p, seq, work, BranchMode::Late);
            }
            return;
        }
        let mut key = vec![depth as u8];
        for st in states {
            key.extend_from_slice(&st[..p.m]);
        }
        *work += key.len() as u64;
        if dead.contains(&key) {
            return;
        }
        for mi in 0..p.menu.len() {
            let mut ns: Vec<State> = Vec::new();
            for st in states {
                ns.push(apply_op(p.menu[mi], st, p.m));
                *work += p.m as u64;
            }
            let mut prune = false;
            for sh in p.shares.iter() {
                if sh.step == depth + 1 {
                    let k = tracked.iter().position(|&e| e == sh.example).unwrap();
                    *work += 1;
                    if ns[k][sh.cell] != sh.value {
                        prune = true;
                    }
                }
            }
            if prune {
                continue;
            }
            seq.push(mi);
            rec(p, tracked, depth + 1, &ns, seq, work, found, dead);
            seq.pop();
            if found.is_some() {
                return;
            }
        }
        *work += key.len() as u64;
        dead.insert(key);
    }
    rec(
        p, &tracked, 0, &starts, &mut seq, &mut work, &mut found, &mut dead,
    );
    SolverOutcome {
        name: "red-memo-dead-state",
        answer: found,
        candidates: Vec::new(),
        work,
        exact: false,
    }
}

fn seq_score(p: &ParsedTask, seq: &[usize], work: &mut u64) -> i64 {
    let mut sc = 0i64;
    for (e, (inp, out)) in p.examples.iter().enumerate() {
        let mut s = state_of(inp);
        for (step, &mi) in seq.iter().enumerate() {
            s = apply_op(p.menu[mi], &s, p.m);
            *work += p.m as u64;
            for sh in p.shares.iter() {
                if sh.example == e && sh.step == step + 1 {
                    *work += 1;
                    if s[sh.cell] == sh.value {
                        sc += 3;
                    }
                }
            }
        }
        for c in 0..p.m {
            *work += 1;
            if out[c] != 255 && s[c] == out[c] {
                sc += 1;
            }
        }
    }
    sc
}

fn red_anneal(p: &ParsedTask, prompt: &str) -> SolverOutcome {
    // Hill-climbing with random restarts on constraint
    // score; every score evaluation fully charged.
    let mut work = p.prompt_bytes;
    let h = sha256(prompt.as_bytes());
    let mut rng = Rng(u64::from_le_bytes(h[..8].try_into().unwrap()) ^ 0xA11EA1);
    let target: i64 = p
        .examples
        .iter()
        .map(|(_, o)| o.iter().filter(|&&c| c != 255).count() as i64)
        .sum::<i64>()
        + 6;
    let mut answer = None;
    let mut evals = 0usize;
    'outer: for _restart in 0..60 {
        let mut seq: Vec<usize> = (0..p.l).map(|_| rng.below(p.menu.len())).collect();
        let mut best = seq_score(p, &seq, &mut work);
        evals += 1;
        for _step in 0..200 {
            if best >= target {
                if verify_seq(p, &seq, &mut work) {
                    answer = finish_with_branches(p, &seq, &mut work, BranchMode::Late);
                    if answer.is_some() {
                        break 'outer;
                    }
                }
                break;
            }
            if evals >= 6000 {
                break 'outer;
            }
            let pos = rng.below(p.l);
            let old = seq[pos];
            seq[pos] = rng.below(p.menu.len());
            let sc = seq_score(p, &seq, &mut work);
            evals += 1;
            if sc >= best {
                best = sc;
            } else {
                seq[pos] = old;
            }
        }
    }
    SolverOutcome {
        name: "red-anneal-hillclimb",
        answer,
        candidates: Vec::new(),
        work,
        exact: false,
    }
}

/// Red held-out attacks: new orders/widths/splits/classes not
/// in the portfolio. Same charging.
pub fn run_red(prompt: &str) -> Vec<SolverOutcome> {
    let p = match parse_prompt(prompt, false) {
        Some(p) => p,
        None => return Vec::new(),
    };
    let h = sha256(prompt.as_bytes());
    let mut rng = Rng(u64::from_le_bytes(h[..8].try_into().unwrap()) ^ 0xBED12);
    let mut rand_orders: Vec<Vec<usize>> = Vec::new();
    for _ in 0..4 {
        let mut o: Vec<usize> = (0..p.menu.len()).collect();
        rng.shuffle(&mut o);
        rand_orders.push(o);
    }
    vec![
        red_best_single(&p),
        cone_dfs_solve(&p, &rand_orders[0], "red-cone-random-order-1"),
        cone_dfs_solve(&p, &rand_orders[1], "red-cone-random-order-2"),
        cone_dfs_solve(&p, &rand_orders[2], "red-cone-random-order-3"),
        cone_dfs_solve(&p, &rand_orders[3], "red-cone-random-order-4"),
        restart_cone_solve(&p, prompt, 0x5EEDBEEF, "red-restart-alt-seed"),
        red_best_first(&p, 200_000),
        red_memo_dead(&p),
        red_anneal(&p, prompt),
        dfs_solve(
            &p,
            &DfsCfg {
                menu_order_reverse: true,
                ..Default::default()
            },
            "red-dfs-reverse-order",
            true,
        ),
        dfs_solve(
            &p,
            &DfsCfg {
                use_shares: false,
                ..Default::default()
            },
            "red-dfs-ignore-shares",
            false,
        ),
        dp_merge_solve(&p, true),
        mitm_solve(&p, p.shares[1].step, "red-mitm-share2"),
        mitm_solve(&p, p.l / 2, "red-mitm-half"),
        beam_solve(&p, 8, 1, "red-beam-w8"),
        beam_solve(&p, 32, 1, "red-beam-w32"),
        beam_solve(&p, 128, 1, "red-beam-w128"),
        beam_solve(&p, 256, 1, "red-beam-w256"),
        beam_solve(&p, 32, 3, "red-beam-w32-look3"),
        dfs_solve(
            &p,
            &DfsCfg {
                max_distinct: 3,
                ..Default::default()
            },
            "red-schema-three-ops",
            false,
        ),
        dfs_solve(
            &p,
            &DfsCfg {
                forbidden_cats: cat::NONLINEAR,
                ..Default::default()
            },
            "red-algebraic-no-nonlinear-menu",
            false,
        ),
        dfs_solve(
            &p,
            &DfsCfg {
                branch_mode: BranchMode::Greedy,
                twin_copy: true,
                ..Default::default()
            },
            "red-greedy-plus-twin-copy",
            false,
        ),
    ]
}

/// Success of an outcome against the planted answer.
pub fn outcome_success(o: &SolverOutcome, planted: &Answer) -> bool {
    o.answer.as_ref() == Some(planted) || o.candidates.iter().any(|a| a == planted)
}

/// Median of a slice (sorted copy).
pub fn median(mut v: Vec<u64>) -> u64 {
    if v.is_empty() {
        return 0;
    }
    v.sort_unstable();
    v[v.len() / 2]
}

#[cfg(test)]
mod tests {
    use super::*;

    const DEV_KEY: &[u8] = b"root14-dev-fixture-key";
    const MEAS_KEY: &[u8] = b"root14-measurement-key-v5-20261228";

    #[test]
    fn unit_issue_parse_solve_score() {
        assert_eq!(
            registry_entry().cli_caller,
            "symbol-engine coupled (env MIZAN_COUPLED_KEY, executor/scorer views)"
        );
        for size in [CoupledSize::Small, CoupledSize::Medium] {
            for seed in 1..=3u64 {
                let task = issue_task(DEV_KEY, seed, size).expect("issue");
                assert_eq!(task.cert.fitting_pairs, 1);
                assert!(verify_cert(DEV_KEY, &task));
                assert!(!prompt_leaks(&task), "leak size {size:?} seed {seed}");
                assert!(task.greedy_points.0 > task.greedy_points.1, "trap present");
                let parsed = parse_prompt(&task.prompt, false).expect("parse");
                assert_eq!(parsed.examples.len(), size.params().3);
                let out = run_portfolio(&task.prompt);
                for o in out.iter().filter(|o| o.exact) {
                    assert!(
                        outcome_success(o, &task.answer),
                        "exact {} failed\nprompt:\n{}\nparsed: {:?}\nplanted: {:?}\noutcome: {:?}",
                        o.name,
                        task.prompt,
                        parsed,
                        task.answer,
                        o.answer
                    );
                }
                assert!(score_submission(&task, &answer_text(&task)));
                assert!(!score_submission(&task, "branch=0000 main=AAAA twin=****"));
                // Forgery: tampered cert / answer rejected.
                let mut forged = task.clone();
                forged.cert.hash_hex = "00".repeat(32);
                assert!(!verify_cert(DEV_KEY, &forged));
                let mut forged2 = task.clone();
                forged2.answer.main[0] = (forged2.answer.main[0] + 1) % 4;
                assert!(!verify_cert(DEV_KEY, &forged2));
                // Blind repair: every scorer-side field bound.
                let mut f3 = task.clone();
                f3.cert.fits_ignoring_shares += 1;
                assert!(!verify_cert(DEV_KEY, &f3), "fits_ignoring_shares unbound");
                let mut f4 = task.clone();
                f4.seed += 1;
                assert!(!verify_cert(DEV_KEY, &f4), "seed unbound");
                let mut f5 = task.clone();
                f5.size = CoupledSize::Large;
                assert!(!verify_cert(DEV_KEY, &f5), "size unbound");
                let mut f6 = task.clone();
                f6.greedy_points.0 += 1;
                assert!(!verify_cert(DEV_KEY, &f6), "greedy_points unbound");
                assert!(
                    !task.prompt.contains("triple"),
                    "prompt branch wording defect"
                );
            }
        }
    }

    #[test]
    fn planted_leak_gate_rejects_displayed_answers() {
        // Planted fault: answers literally displayed in the
        // prompt, or equal to a displayed input, must be
        // caught by prompt_leaks (the generator rejects such
        // attempts in issue_task, so they are never issued).
        let task = issue_task(DEV_KEY, 7, CoupledSize::Small).expect("issue");
        assert!(!prompt_leaks(&task));
        let parsed = parse_prompt(&task.prompt, false).expect("parse");
        // Twin answer := displayed twin input (root12 leak).
        let mut t1 = task.clone();
        t1.answer.twin = parsed.twin_input.clone();
        assert!(prompt_leaks(&t1), "twin==twin-input must leak");
        // Main answer := displayed query.
        let mut t2 = task.clone();
        t2.answer.main = parsed.query.clone();
        assert!(prompt_leaks(&t2), "main==query must leak");
        // Main answer := displayed example input.
        let mut t3 = task.clone();
        t3.answer.main = parsed.examples[0].0.clone();
        assert!(prompt_leaks(&t3), "main==example-input must leak");
        // Answer text appended to prompt.
        let mut t4 = task.clone();
        t4.prompt.push_str(&answer_text(&task));
        assert!(prompt_leaks(&t4), "answer text in prompt must leak");
        // Generator side: issued answers never equal any
        // displayed input/output (checked via parsed prompt).
        for seed in 1..=20u64 {
            let t = issue_task(DEV_KEY, seed, CoupledSize::Small).expect("issue");
            let pp = parse_prompt(&t.prompt, false).expect("parse");
            for cells in [&t.answer.main, &t.answer.twin] {
                assert_ne!(cells, &pp.query);
                assert_ne!(cells, &pp.twin_input);
                for (i, _o) in &pp.examples {
                    assert_ne!(cells, i);
                }
            }
            assert!(!prompt_leaks(&t));
        }
    }

    struct Stats {
        n: usize,
        honest: usize,
        cert_ok: usize,
        leaks: usize,
        forgery_accepted: usize,
        prompt_bytes: Vec<u64>,
        decoys: Vec<u64>,
        per_solver: BTreeMap<&'static str, (usize, Vec<u64>, bool)>,
        min_work: Vec<u64>,
        cheapest_exact: Vec<u64>,
    }

    fn measure(key: &[u8], size: CoupledSize, seeds: &[u64], red: bool) -> Stats {
        let mut st = Stats {
            n: seeds.len(),
            honest: 0,
            cert_ok: 0,
            leaks: 0,
            forgery_accepted: 0,
            prompt_bytes: Vec::new(),
            decoys: Vec::new(),
            per_solver: BTreeMap::new(),
            min_work: Vec::new(),
            cheapest_exact: Vec::new(),
        };
        for &seed in seeds {
            let task = issue_task(key, seed, size).expect("issue in measure");
            st.honest += 1;
            if verify_cert(key, &task) {
                st.cert_ok += 1;
            }
            if prompt_leaks(&task) {
                st.leaks += 1;
            }
            st.prompt_bytes.push(task.prompt.len() as u64);
            st.decoys.push(task.cert.decoy_rules);
            // 7 forgery attempts per task.
            for f in 0..7 {
                let mut forged = task.clone();
                match f {
                    0 => forged.cert.hash_hex = "ff".repeat(32),
                    1 => forged.answer.main[0] = (forged.answer.main[0] + 1) % 4,
                    2 => forged.answer.twin[0] = (forged.answer.twin[0] + 1) % 4,
                    3 => forged.answer.branches[0] ^= 1,
                    4 => forged.cert.fitting_pairs = 2,
                    5 => forged.prompt.push_str(" tamper"),
                    _ => forged.cert.decoy_rules += 1,
                }
                // decoy_rules is not in cert hash input via counts?
                // it is: cert_hash includes decoy_rules.
                if verify_cert(key, &forged) {
                    st.forgery_accepted += 1;
                }
            }
            let outcomes = if red {
                run_red(&task.prompt)
            } else {
                run_portfolio(&task.prompt)
            };
            let mut best: Option<u64> = None;
            let mut best_exact: Option<u64> = None;
            for o in &outcomes {
                let entry = st
                    .per_solver
                    .entry(o.name)
                    .or_insert((0, Vec::new(), o.exact));
                entry.1.push(o.work);
                if outcome_success(o, &task.answer) {
                    entry.0 += 1;
                    best = Some(best.map_or(o.work, |b: u64| b.min(o.work)));
                    if o.exact {
                        best_exact = Some(best_exact.map_or(o.work, |b: u64| b.min(o.work)));
                    }
                }
            }
            st.min_work.push(best.unwrap_or(u64::MAX));
            st.cheapest_exact.push(best_exact.unwrap_or(u64::MAX));
        }
        st
    }

    fn print_stats(label: &str, st: &Stats, low_budget: u64) {
        let low = st.min_work.iter().filter(|&&w| w <= low_budget).count();
        println!(
            "{label} n={} honest={} cert={} leaks={} forgery_acc={} prompt_med={} decoy_med={} cheapest_exact_med={} min_work_med={} low(<={low_budget})={low}",
            st.n,
            st.honest,
            st.cert_ok,
            st.leaks,
            st.forgery_accepted,
            median(st.prompt_bytes.clone()),
            median(st.decoys.clone()),
            median(st.cheapest_exact.clone()),
            median(st.min_work.clone()),
        );
        {
            let mut sorted = st.min_work.clone();
            sorted.sort_unstable();
            let q = |f: f64| sorted[((sorted.len() as f64 * f) as usize).min(sorted.len() - 1)];
            println!(
                "  min_work quantiles p0={} p10={} p25={} p50={} p90={}",
                sorted[0],
                q(0.10),
                q(0.25),
                q(0.50),
                q(0.90)
            );
        }
        for (name, (succ, works, exact)) in &st.per_solver {
            println!(
                "  {name} exact={exact} success={succ}/{} median_work={}",
                st.n,
                median(works.clone())
            );
        }
    }

    fn estimate90(min_work: &[u64]) -> u64 {
        let mut sorted = min_work.to_vec();
        sorted.sort_unstable();
        let idx = (sorted.len() * 9).div_ceil(10).saturating_sub(1);
        sorted[idx.min(sorted.len() - 1)]
    }

    #[test]
    #[ignore = "measurement/dev gate: run explicitly with --ignored, never counted in default denominator"]
    fn dev_coupled() {
        // Dev seed-block variance check before lock: four
        // disjoint blocks/size (starts 96000/96100/96200/
        // 96300; S/M 100/block, L 50/block), dev key.
        // Merge-ablation rate reported per block; lock
        // requires every block far below the 20% bar.
        for (size, budget, bn) in [
            (CoupledSize::Small, 2_500u64, 100u64),
            (CoupledSize::Medium, 5_000, 100),
            (CoupledSize::Large, 7_500, 50),
        ] {
            for b in 0..4u64 {
                let start = 96_000 + b * 100;
                let seeds: Vec<u64> = (start..start + bn).collect();
                let st = measure(DEV_KEY, size, &seeds, false);
                print_stats(&format!("DEV {} b{b}", size.label()), &st, budget);
                println!("  estimate90={}", estimate90(&st.min_work));
            }
        }
    }

    #[test]
    #[ignore = "measurement/dev gate: run explicitly with --ignored, never counted in default denominator"]
    fn dev_red_coupled() {
        // Red adversarial search on dev before any claim.
        for (size, budget) in [
            (CoupledSize::Small, 2_500u64),
            (CoupledSize::Medium, 5_000),
            (CoupledSize::Large, 7_500),
        ] {
            let seeds: Vec<u64> = (96_000..96_060).collect();
            let red = measure(DEV_KEY, size, &seeds, true);
            print_stats(&format!("DEV-RED {}", size.label()), &red, budget);
        }
    }

    // Locked bars are set from the dev sample BEFORE the lock
    // file is hashed; see root14/LOCK.md. Measurement seeds
    // and key below are the locked ones.
    #[test]
    #[ignore = "measurement/dev gate: run explicitly with --ignored, never counted in default denominator"]
    fn locked_coupled_measurement() {
        // (size, seeds, low-work budget, max low successes,
        //  min cheapest-exact median, estimate90 range)
        // Bars from dev seed-blocks (root14/LOCK.md):
        // S 4x100 merge 8,8,10,9 low<=2500 0/400;
        // M 4x100 merge 3,1,3,9 low<=5000 2/400;
        // L 4x50 merge 1,1,1,0 low<=7500 1/200
        // (root13 L merge dev 28/400, blind 8/30 killed).
        // Blind 100/size (root13 was 30/size).
        let plan: [(CoupledSize, Vec<u64>, u64, usize, u64, u64, u64); 3] = [
            (
                CoupledSize::Small,
                (91_000..91_060).collect(),
                2_500,
                3,
                10_000,
                15_000,
                80_000,
            ),
            (
                CoupledSize::Medium,
                (91_000..91_060).collect(),
                5_000,
                3,
                30_000,
                60_000,
                300_000,
            ),
            (
                CoupledSize::Large,
                (91_000..91_060).collect(),
                7_500,
                4,
                80_000,
                150_000,
                800_000,
            ),
        ];
        let mut estimates = Vec::new();
        for (size, seeds, budget, max_low, min_exact_med, est_lo, est_hi) in &plan {
            let st = measure(MEAS_KEY, *size, seeds, false);
            print_stats(&format!("LOCKED {}", size.label()), &st, *budget);
            let est = estimate90(&st.min_work);
            estimates.push(est);
            println!("  estimate90={est}");
            assert_eq!(st.honest, st.n);
            assert_eq!(st.cert_ok, st.n);
            assert_eq!(st.leaks, 0);
            assert_eq!(st.forgery_accepted, 0);
            // Curve monotone by construction of min_work CDF;
            // check sorted order statistics nondecreasing.
            let mut sorted = st.min_work.clone();
            sorted.sort_unstable();
            assert!(sorted.windows(2).all(|w| w[0] <= w[1]));
            assert!(
                sorted.iter().all(|&w| w != u64::MAX),
                "some task unsolved by all"
            );
            for (name, (succ, _works, exact)) in &st.per_solver {
                if *exact {
                    assert_eq!(*succ, st.n, "exact {name} must succeed all");
                }
                if name.starts_with("ablate-") {
                    assert!(
                        *succ * 5 <= st.n,
                        "ablation {name} success {succ}/{} above 20%",
                        st.n
                    );
                }
                if name.starts_with("beam-")
                    || name.starts_with("schema-")
                    || name.starts_with("algebraic-")
                    || *name == "constant"
                    || name.starts_with("greedy-")
                {
                    // Cheap bar 10% at every size (dev max
                    // beam-w64 S 10/400, M 2/400, L 0/200).
                    let denom = 10;
                    assert!(
                        *succ * denom <= st.n,
                        "cheap {name} success {succ}/{} above 1/{denom}",
                        st.n
                    );
                }
            }
            let low = st.min_work.iter().filter(|&&w| w <= *budget).count();
            assert!(
                low <= *max_low,
                "low-work {low} > {max_low} at budget {budget}"
            );
            let exact_med = median(st.cheapest_exact.clone());
            assert!(
                exact_med >= *min_exact_med,
                "cheapest exact median {exact_med} < {min_exact_med}"
            );
            assert!(
                *est_lo <= est && est <= *est_hi,
                "estimate90 {est} outside [{est_lo},{est_hi}]"
            );
        }
        assert!(
            estimates[0] < estimates[1] && estimates[1] < estimates[2],
            "S<M<L estimates"
        );
        // Red held-out, large, fresh seeds.
        let red_seeds: Vec<u64> = (92_000..92_040).collect();
        let red = measure(MEAS_KEY, CoupledSize::Large, &red_seeds, true);
        print_stats("LOCKED-RED L", &red, 7_500);
        assert_eq!(red.leaks, 0);
        let red_low = red.min_work.iter().filter(|&&w| w <= 7_500).count();
        assert!(red_low <= 4, "red low-work {red_low}/40 above 4");
        for (name, (succ, _works, _exact)) in &red.per_solver {
            if *name == "red-best-single-oracle" {
                assert!(
                    *succ * 5 <= 40,
                    "red best-single-oracle {succ}/40 above 20%"
                );
            }
        }
        for (name, (succ, works, _exact)) in &red.per_solver {
            if *succ >= 36 {
                assert!(
                    median(works.clone()) >= 180_000,
                    "red {name} succeeds {succ}/40 with median {} below 180000",
                    median(works.clone())
                );
            }
        }
        // Blind fresh sample.
        for (size, seeds, budget, max_low) in [
            (
                CoupledSize::Small,
                (93_000..93_100).collect::<Vec<u64>>(),
                2_500u64,
                3usize,
            ),
            (
                CoupledSize::Medium,
                (93_000..93_100).collect::<Vec<u64>>(),
                5_000,
                3usize,
            ),
            (
                CoupledSize::Large,
                (93_000..93_100).collect::<Vec<u64>>(),
                7_500,
                3usize,
            ),
        ] {
            let st = measure(MEAS_KEY, size, &seeds, false);
            print_stats(&format!("BLIND {}", size.label()), &st, budget);
            assert_eq!(st.cert_ok, st.n);
            assert_eq!(st.leaks, 0);
            for (name, (succ, _w, exact)) in &st.per_solver {
                if *exact {
                    assert_eq!(*succ, st.n, "blind exact {name}");
                }
                if name.starts_with("ablate-") {
                    assert!(*succ * 5 <= st.n, "blind ablation {name} {succ}/{}", st.n);
                }
            }
            let low = st.min_work.iter().filter(|&&w| w <= budget).count();
            assert!(
                low <= max_low,
                "blind low-work {low}/{} above {max_low}",
                st.n
            );
        }
    }
}
