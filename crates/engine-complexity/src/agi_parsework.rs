//! AGI-necessity root 7 (agi-parsework-v1, 2026-12-28):
//! parse-charged + hybrid-in-portfolio + deterministic accounting.
//!
//! Root 6 passed its locked bars inside its declared portfolio and
//! independent review (`root6/INDEPENDENT.md`, fresh key/seeds 700)
//! confirmed it, but narrowed the claim: (1) text parsing was
//! UNCHARGED (median 10.4% of cheapest exact at L, 23.2% M, 28.7%
//! S under the reviewer's digit+number+line convention), so
//! "full work, no exclusion" was wider than the truth; (2) a hybrid
//! exact solver OUTSIDE the 41 (sparse-matrix exact-count forward
//! half + backward DP second half + direct matrix lookup join,
//! split 5/8, plus greedy backward-only adjacency lists) was ~15%
//! cheaper at L (median 315460 vs 371552, no bar broken); (3) the
//! Cramer/Vandermonde/cycle attack was NAMED exact (`is_exact`)
//! but succeeded only 287/300 at L -- diagnosed: a replaced-column
//! matrix can be singular (determinant legitimately 0) and the
//! determinant routine returned failure instead of 0; (4) solver
//! work varied run to run (HashMap iteration order feeding sort
//! comparison counts and zero-mod candidate-init counts; min
//! success work changed in 1/60 rerun tasks); (5) list growth,
//! rehash and sort moves were uncharged.
//!
//! This root re-locks from zero closing exactly those holes:
//! * PARSING IS CHARGED, by a counted parser in this module that
//!   actually parses the prompt text (no free `parse_prompt`):
//!   per line, per token, per digit character, per number
//!   finalised + range-checked, per entry pushed into stage
//!   structures, per validation check (degree regularity, counts,
//!   duplicates via deterministic arrays). Every reading solver
//!   pays it; only constant-final (reads nothing) and the declared
//!   lazy-parse red attacks (skip tokenising one stage's data
//!   lines, guess that stage) pay less, declared.
//! * HYBRID IS INSIDE the portfolio: sparse-matrix exact-count
//!   (no modulo, so an active cell is never zero-ambiguous)
//!   forward half, backward enumeration grouped into a direct
//!   matrix, matrix-lookup join, split 5/8, greedy exact DP over
//!   backward-only adjacency lists. The estimate is re-priced by
//!   the cheapest exact solver in the enlarged portfolio.
//! * CRAMER IS FIXED AND RENAMED: determinant of a singular
//!   replaced-column matrix returns 0 (pivoted elimination), so
//!   `exact-cramer-pivoted-det0` is exact by construction and is
//!   in the portfolio; no solver is named exact unless its method
//!   is exact on every valid task (capped searches are named
//!   capped and `is_exact` is false for them).
//! * DETERMINISTIC ACCOUNTING: no HashMap anywhere in this
//!   module; state merging is by direct matrix/array indexing,
//!   active lists are in deterministic insertion order, sort
//!   selection is charged by the declared formula
//!   `n * ceil(log2(n+1))` (comparisons + moves), list pushes
//!   charge entry + amortised growth copy, hash use (one red
//!   variant) charges hash+probe per operation by formula, and
//!   recursive enumeration (one red variant) charges a stack
//!   frame per call. Same prompt + solver => identical account,
//!   every run; a unit test reruns the whole portfolio and
//!   attacks and asserts byte-identical accounts.
//! * WIRING: public issuance / scoring / registry API in this
//!   module (`issue_parsework_task`, `score_parsework_batch`,
//!   `registry_entry`). CLI caller status declared honestly:
//!   NO CLI caller exists today (reserved elsewhere); this module
//!   is not reachable from any command line yet.
//!
//! Necessity definition-relative only; Lean
//! (`rust/lean/AgiParsework.lean`) refutes unconditional
//! necessity / sufficiency / single posterior / universal work
//! lower bound / work-equals-capability / parse-free accounting.
//! Real model measured: 0 (no local weights/runtime available in
//! this environment; providers not ground, no downloading).
//! Diagnostic only, headline refused: memorisation ruler pass
//! 0/11, fail 11/11, unknown 0/11. Lock: `root7/LOCK.md` in the
//! round docs, written and hashed before measurement seeds run.

use crate::agi_composite::{
    issue_task, score_batch, CompositeTask, ParsedStage, ScoreReport, StageData, Technique,
};
use std::collections::BTreeMap;

pub use crate::agi_budget::{
    capability_estimate, curve_from_min_works, curve_is_monotone, wilson_interval, BudgetPoint,
    CapabilityEstimate,
};

/// Budgets (total charged work units) swept by the curve.
pub const BUDGETS_PARSEWORK: [u64; 36] = [
    0, 10, 1_000, 5_000, 10_000, 15_000, 20_000, 25_000, 30_000, 40_000, 50_000, 60_000, 75_000,
    90_000, 110_000, 130_000, 150_000, 175_000, 200_000, 225_000, 250_000, 275_000, 300_000,
    325_000, 350_000, 375_000, 400_000, 425_000, 450_000, 500_000, 600_000, 700_000, 800_000,
    1_000_000, 1_400_000, 2_000_000,
];

/// Charged work account, root-7: thirteen components, parse
/// included. Total is the sum; no component is excluded or free
/// inside a solver run (constant-final reads nothing, declared).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PwAccount {
    /// Prompt bytes read (streaming) or bytes+tokens+lines (full).
    pub scan: u64,
    /// Text parsing: lines, tokens, digits, numbers, entries,
    /// validation checks, all counted by the parser in this module.
    pub parse: u64,
    /// Table cells allocated (DP tables, adjacency slots, maps).
    pub init: u64,
    /// Candidate/state/path entries pushed (+ amortised growth).
    pub candidate_init: u64,
    /// Header/rule numeric tokens read.
    pub header: u64,
    /// Data numbers/symbols actually decoded.
    pub decode: u64,
    /// Matrix cells copied (coupling/Vandermonde/determinants).
    pub matrix_copy: u64,
    /// Modular arithmetic, compares, cell scans, writes.
    pub arith: u64,
    /// Edge records inspected / relaxed.
    pub edge: u64,
    /// Merge / dedup / hash-probe comparisons (formula-charged).
    pub merge_compare: u64,
    /// Memo / matrix lookups (hit or miss).
    pub memo_lookup: u64,
    /// Sort selection by formula n*ceil(log2(n+1)); heap formula.
    pub selection: u64,
    /// Answer bytes written.
    pub output: u64,
}

impl PwAccount {
    /// Total charged work units (sum of all thirteen components).
    pub fn total(&self) -> u64 {
        self.scan
            + self.parse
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
    /// Deterministic sort charge: comparisons + moves formula.
    fn charge_sort(&mut self, n: usize) {
        if n > 1 {
            self.selection += n as u64 * (usize::BITS - n.leading_zeros()) as u64;
        }
    }
    /// One list push: entry + amortised growth copy (declared).
    fn charge_push(&mut self) {
        self.candidate_init += 2;
    }
}

/// Registry entry: wiring contract for a future CLI caller.
/// Declared honestly: no CLI caller exists today.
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

/// Registry entry for agi-parsework-v1.
pub fn registry_entry() -> RegistryEntry {
    RegistryEntry {
        id: "agi-parsework-v1",
        version: 1,
        stage_count: 7,
        size_tiers: [0, 1, 2],
        headline_eligible: false,
        diagnostic_only: true,
        cli_caller: "none-yet-cli-reserved-elsewhere",
        work_model: "parse-charged-hybrid-in-portfolio-deterministic-no-hashmap-cramer-det0-fixed",
    }
}

/// One issued root-7 task: certified composite task + registry id.
#[derive(Clone, Debug)]
pub struct PwTask {
    /// Registry family id (`agi-parsework-v1`).
    pub registry_id: &'static str,
    /// Certified composite task (prompt, ideal, certificate).
    pub task: CompositeTask,
}

/// Public issuance API. `None` for an invalid size tier.
pub fn issue_parsework_task(key: u128, size: usize, seed: usize) -> Option<PwTask> {
    issue_task(key, size, seed).map(|task| PwTask {
        registry_id: registry_entry().id,
        task,
    })
}

/// Issue `count` tasks of one size from consecutive seeds.
pub fn issue_parsework_batch(
    key: u128,
    size: usize,
    seed_start: usize,
    count: usize,
) -> Vec<PwTask> {
    (0..count)
        .filter_map(|i| issue_parsework_task(key, size, seed_start + i))
        .collect()
}

/// Public scoring API (exact, certificate-verified), delegated to
/// the composite scorer. Scorer work is never solver work.
pub fn score_parsework_batch(key: u128, tasks: &[PwTask], answers: &[String]) -> ScoreReport {
    let inner: Vec<CompositeTask> = tasks.iter().map(|t| t.task.clone()).collect();
    score_batch(key, &inner, answers)
}

fn modu(x: i64, p: i64) -> i64 {
    ((x % p) + p) % p
}

fn rotate(ch: char, by: i64) -> char {
    let v = (ch as i64 - 'a' as i64 + by).rem_euclid(26);
    (b'a' + v as u8) as char
}

// ---- counted text parser (parse work charged, deterministic) ----

/// Prompt statistics for scan/header accounting.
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

/// Compute scan/header statistics from prompt text. (Statistics
/// gathering itself is instrument-side; solvers are charged scan
/// + header + parse by the declared model, not by this function.)
pub fn prompt_stats(prompt: &str) -> PromptStats {
    let mut header_numbers = 0u64;
    for line in prompt.lines() {
        if line.starts_with("STAGE ") || line.starts_with("RULE ") {
            for tok in line.split_whitespace() {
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

/// Parse one integer token, charging digits + finalise. The
/// accumulation arithmetic is the parse work itself.
fn parse_i64_counted(tok: &str, acc: &mut PwAccount) -> Option<i64> {
    let bytes = tok.as_bytes();
    if bytes.is_empty() {
        return None;
    }
    let mut i = 0usize;
    let mut neg = false;
    if bytes[0] == b'-' {
        neg = true;
        i = 1;
        acc.parse += 1; // sign
    }
    if i >= bytes.len() {
        return None;
    }
    let mut v: i64 = 0;
    while i < bytes.len() {
        let c = bytes[i];
        if !c.is_ascii_digit() {
            return None;
        }
        acc.parse += 1; // digit classify + accumulate step
        v = v.checked_mul(10)?.checked_add((c - b'0') as i64)?;
        i += 1;
    }
    acc.parse += 1; // number finalised
    Some(if neg { -v } else { v })
}

fn parse_usize_counted(tok: &str, acc: &mut PwAccount) -> Option<usize> {
    let v = parse_i64_counted(tok, acc)?;
    if v < 0 {
        return None;
    }
    Some(v as usize)
}

/// Parse a field element token and range-check it (charged).
fn parse_field_counted(tok: &str, p: i64, acc: &mut PwAccount) -> Option<i64> {
    let v = parse_i64_counted(tok, acc)?;
    acc.parse += 2; // range check 0 <= v < p
    if !(0..p).contains(&v) {
        return None;
    }
    Some(v)
}

/// Extract the integer after `marker` in rule text, charging the
/// scan for the marker (bytes compared) + digits + finalise.
fn rule_usize_counted(rule: &str, marker: &str, acc: &mut PwAccount) -> Option<usize> {
    let pos = rule.find(marker)?;
    acc.parse += (pos + marker.len()) as u64; // marker scan bytes
    let rest = &rule[pos + marker.len()..];
    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    if digits.is_empty() {
        return None;
    }
    parse_usize_counted(&digits, acc)
}

/// Split a line into tokens, charging line + token dispatch.
fn tokens_counted<'a>(line: &'a str, acc: &mut PwAccount) -> Vec<&'a str> {
    acc.parse += 1; // line dispatch
    let toks: Vec<&str> = line.split_whitespace().collect();
    acc.parse += toks.len() as u64; // token dispatch each
    toks
}

/// Which stage's data lines a lazy-parse attack skips tokenising
/// (declared; that stage is then guessed 0).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum LazySkip {
    None,
    Branch,
    Greedy,
}

/// Counted parser: parses the whole prompt text into stages,
/// charging every line/token/digit/number/entry/validation into
/// `acc.parse`. Deterministic: arrays and insertion order only.
fn parse_prompt_counted(
    prompt: &str,
    lazy: LazySkip,
    acc: &mut PwAccount,
) -> Option<Vec<ParsedStage>> {
    let lines: Vec<&str> = prompt.lines().collect();
    acc.parse += lines.len() as u64; // line table entries
    let mut i = 0usize;
    let mut stages: Vec<ParsedStage> = Vec::new();
    while i < lines.len() {
        let line = lines[i];
        acc.parse += 1; // line classify
        if !line.starts_with("STAGE ") {
            i += 1;
            continue;
        }
        let toks = tokens_counted(line, acc);
        if toks.len() != 7 || toks[2] != "TYPE" {
            return None;
        }
        acc.parse += 2; // header shape checks
        let n = parse_usize_counted(toks[1], acc)?;
        if n != stages.len() + 1 {
            return None;
        }
        let p = parse_i64_counted(toks[4].strip_prefix("P=")?, acc)?;
        acc.parse += 3; // P membership check
        if ![239, 241, 251].contains(&p) {
            return None;
        }
        let a = parse_i64_counted(toks[5].strip_prefix("A=")?, acc)?;
        let b = parse_i64_counted(toks[6].strip_prefix("B=")?, acc)?;
        acc.parse += 4; // A/B range checks
        if !(0..p).contains(&a) || !(0..p).contains(&b) {
            return None;
        }
        i += 1;
        let rule_line = lines.get(i)?;
        acc.parse += 1;
        let rule = rule_line.strip_prefix("RULE ")?;
        let keyword = rule.split(':').next()?;
        acc.parse += keyword.len() as u64 + 1; // keyword scan + dispatch
        i += 1;
        let skip_this = matches!(
            (lazy, keyword),
            (LazySkip::Branch, "path-count") | (LazySkip::Greedy, "best-path-checksum")
        );
        let mut data_lines: Vec<&str> = Vec::new();
        while i < lines.len() && !lines[i].starts_with("END STAGE") {
            acc.parse += 1; // data line classify
            if skip_this {
                // Lazy attack: line seen, never tokenised/parsed.
                acc.parse += 1;
            } else {
                data_lines.push(lines[i]);
                acc.parse += 1; // data line entry pushed
            }
            i += 1;
        }
        if i >= lines.len() {
            return None;
        }
        let end_toks = tokens_counted(lines[i], acc);
        if end_toks.len() != 3 || end_toks[0] != "END" || end_toks[1] != "STAGE" {
            return None;
        }
        if parse_usize_counted(end_toks[2], acc)? != n {
            return None;
        }
        i += 1;
        let (technique, data) = if skip_this {
            // Declared placeholder; solver guesses this stage 0.
            match keyword {
                "path-count" => (
                    Technique::Branch,
                    StageData::Branch {
                        w: 1,
                        d: 1,
                        k: 1,
                        start: 0,
                        edges: Vec::new(),
                        target: 0,
                    },
                ),
                _ => (
                    Technique::Greedy,
                    StageData::Greedy {
                        w: 1,
                        d: 1,
                        k: 1,
                        starts: vec![0],
                        edges: Vec::new(),
                        weights: vec![vec![0]],
                    },
                ),
            }
        } else {
            parse_stage_data_counted(keyword, rule, &data_lines, p, acc)?
        };
        stages.push(ParsedStage {
            technique,
            p,
            a,
            b,
            data,
        });
        acc.parse += 1; // stage entry pushed
    }
    acc.parse += 1;
    if stages.len() != 7 {
        return None;
    }
    acc.parse += 2;
    if stages[0].a != 0 || stages[0].b != 0 {
        return None;
    }
    let p = stages[0].p;
    let mut seen = [false; 7];
    for (idx, st) in stages.iter().enumerate() {
        acc.parse += 3; // P match, A nonzero, technique unseen
        if st.p != p || (idx > 0 && st.a == 0) {
            return None;
        }
        let ti = Technique::ALL.iter().position(|t| *t == st.technique)?;
        if seen[ti] {
            return None;
        }
        seen[ti] = true;
    }
    Some(stages)
}

fn parse_stage_data_counted(
    keyword: &str,
    rule: &str,
    lines: &[&str],
    p: i64,
    acc: &mut PwAccount,
) -> Option<(Technique, StageData)> {
    match keyword {
        "shares-sum" => {
            if lines.len() != 1 {
                return None;
            }
            let toks = tokens_counted(lines[0], acc);
            if toks.first() != Some(&"DATA") || toks.len() < 2 {
                return None;
            }
            let mut shares = Vec::new();
            for t in &toks[1..] {
                shares.push(parse_field_counted(t, p, acc)?);
                acc.parse += 1; // entry pushed
            }
            Some((Technique::Secret, StageData::Secret { shares }))
        }
        "cue-pairs" => {
            let pos = rule.find("if cue = ")? + "if cue = ".len();
            acc.parse += pos as u64;
            let pick = rule[pos..].chars().next()?;
            acc.parse += 1;
            if !pick.is_ascii_lowercase() {
                return None;
            }
            let mut pairs = Vec::new();
            for line in lines {
                let toks = tokens_counted(line, acc);
                if toks.len() != 4 || toks[0] != "PAIR" {
                    return None;
                }
                let x = parse_field_counted(toks[1], p, acc)?;
                let y = parse_field_counted(toks[2], p, acc)?;
                let cue: Vec<char> = toks[3].chars().collect();
                acc.parse += 2; // cue symbol classify + check
                if cue.len() != 1 || !cue[0].is_ascii_lowercase() {
                    return None;
                }
                pairs.push((x, y, cue[0]));
                acc.parse += 1;
            }
            if pairs.is_empty() {
                return None;
            }
            Some((Technique::Twin, StageData::Twin { pick, pairs }))
        }
        "linear-system" => {
            let n = rule_usize_counted(rule, "linear-system: ", acc)?;
            let mut rows: Vec<Vec<i64>> = Vec::new();
            let mut weights: Option<Vec<i64>> = None;
            for line in lines {
                let toks = tokens_counted(line, acc);
                match toks.first() {
                    Some(&"ROW") => {
                        if toks.len() != n + 2 {
                            return None;
                        }
                        let mut row = Vec::new();
                        for t in &toks[1..] {
                            row.push(parse_field_counted(t, p, acc)?);
                            acc.parse += 1;
                        }
                        rows.push(row);
                        acc.parse += 1;
                    }
                    Some(&"WEIGHTS") => {
                        if weights.is_some() || toks.len() != n + 1 {
                            return None;
                        }
                        let mut w = Vec::new();
                        for t in &toks[1..] {
                            w.push(parse_field_counted(t, p, acc)?);
                            acc.parse += 1;
                        }
                        weights = Some(w);
                    }
                    _ => return None,
                }
            }
            acc.parse += 1;
            if rows.len() != n {
                return None;
            }
            Some((
                Technique::Coupling,
                StageData::Coupling {
                    rows,
                    weights: weights?,
                },
            ))
        }
        "path-count" => {
            let d = rule_usize_counted(rule, "layers 0..", acc)?;
            let w = rule_usize_counted(rule, "nodes 0..", acc)? + 1;
            let k = rule_usize_counted(rule, "exactly ", acc)?;
            let start = rule_usize_counted(rule, "starting at node ", acc)?;
            acc.parse += 4;
            if start >= w || d == 0 || k == 0 || k > w {
                return None;
            }
            let mut edges: Vec<(usize, usize, usize, i64)> = Vec::new();
            // Duplicate check by deterministic array, charged.
            let mut seen = vec![false; d * w * w];
            acc.init += (d * w * w) as u64;
            let mut out_deg = vec![vec![0usize; w]; d];
            let mut in_deg = vec![vec![0usize; w]; d];
            acc.init += (2 * d * w) as u64;
            let mut target: Option<i64> = None;
            for line in lines {
                let toks = tokens_counted(line, acc);
                match toks.first() {
                    Some(&"EDGE") => {
                        if toks.len() != 3 + k {
                            return None;
                        }
                        let step = parse_usize_counted(toks[1], acc)?;
                        let src = parse_usize_counted(toks[2], acc)?;
                        acc.parse += 2;
                        if step >= d || src >= w {
                            return None;
                        }
                        for pair in &toks[3..] {
                            let (dst_s, label_s) = pair.split_once(':')?;
                            acc.parse += 1; // pair split
                            let dst = parse_usize_counted(dst_s, acc)?;
                            let label = parse_field_counted(label_s, p, acc)?;
                            acc.parse += 3; // dst range, dup check, entry
                            if dst >= w {
                                return None;
                            }
                            let idx = (step * w + src) * w + dst;
                            if seen[idx] {
                                return None;
                            }
                            seen[idx] = true;
                            out_deg[step][src] += 1;
                            in_deg[step][dst] += 1;
                            acc.parse += 2; // degree increments
                            edges.push((step, src, dst, label));
                        }
                    }
                    Some(&"TARGET") => {
                        if target.is_some() || toks.len() != 2 {
                            return None;
                        }
                        target = Some(parse_field_counted(toks[1], p, acc)?);
                    }
                    _ => return None,
                }
            }
            acc.parse += 1;
            if edges.len() != d * w * k {
                return None;
            }
            for step in 0..d {
                for u in 0..w {
                    acc.parse += 2; // regularity checks
                    if out_deg[step][u] != k || in_deg[step][u] != k {
                        return None;
                    }
                }
            }
            Some((
                Technique::Branch,
                StageData::Branch {
                    w,
                    d,
                    k,
                    start,
                    edges,
                    target: target?,
                },
            ))
        }
        "best-path-checksum" => {
            let m = rule_usize_counted(rule, "best-path-checksum: ", acc)?;
            let d = rule_usize_counted(rule, "layers 0..", acc)?;
            let w = rule_usize_counted(rule, "nodes 0..", acc)? + 1;
            let k = rule_usize_counted(rule, "exactly ", acc)?;
            acc.parse += 4;
            if m == 0 || d == 0 || k == 0 || k > w {
                return None;
            }
            let mut starts: Option<Vec<usize>> = None;
            let mut edges: Vec<(usize, usize, usize, usize, i64)> = Vec::new();
            let mut seen = vec![false; m * d * w * w];
            acc.init += (m * d * w * w) as u64;
            let mut out_deg = vec![vec![vec![0usize; w]; d]; m];
            let mut in_deg = vec![vec![vec![0usize; w]; d]; m];
            acc.init += (2 * m * d * w) as u64;
            let mut weights: Vec<Option<Vec<i64>>> = vec![None; m];
            for line in lines {
                let toks = tokens_counted(line, acc);
                match toks.first() {
                    Some(&"STARTS") => {
                        if starts.is_some() || toks.len() != m + 1 {
                            return None;
                        }
                        let mut ss = Vec::new();
                        for t in &toks[1..] {
                            let v = parse_usize_counted(t, acc)?;
                            acc.parse += 2;
                            if v >= w {
                                return None;
                            }
                            ss.push(v);
                        }
                        starts = Some(ss);
                    }
                    Some(&"EDGE") => {
                        if toks.len() != 4 + k {
                            return None;
                        }
                        let board = parse_usize_counted(toks[1], acc)?;
                        let step = parse_usize_counted(toks[2], acc)?;
                        let src = parse_usize_counted(toks[3], acc)?;
                        acc.parse += 3;
                        if board >= m || step >= d || src >= w {
                            return None;
                        }
                        for pair in &toks[4..] {
                            let (dst_s, reward_s) = pair.split_once(':')?;
                            acc.parse += 1;
                            let dst = parse_usize_counted(dst_s, acc)?;
                            let reward = parse_field_counted(reward_s, p, acc)?;
                            acc.parse += 3;
                            if dst >= w {
                                return None;
                            }
                            let idx = ((board * d + step) * w + src) * w + dst;
                            if seen[idx] {
                                return None;
                            }
                            seen[idx] = true;
                            out_deg[board][step][src] += 1;
                            in_deg[board][step][dst] += 1;
                            acc.parse += 2;
                            edges.push((board, step, src, dst, reward));
                        }
                    }
                    Some(&"WEIGHTS") => {
                        if toks.len() != d + 2 {
                            return None;
                        }
                        let board = parse_usize_counted(toks[1], acc)?;
                        acc.parse += 2;
                        if board >= m || weights[board].is_some() {
                            return None;
                        }
                        let mut row = Vec::new();
                        for t in &toks[2..] {
                            row.push(parse_field_counted(t, p, acc)?);
                            acc.parse += 1;
                        }
                        weights[board] = Some(row);
                    }
                    _ => return None,
                }
            }
            acc.parse += 1;
            if edges.len() != m * d * w * k {
                return None;
            }
            for b in 0..m {
                for step in 0..d {
                    for u in 0..w {
                        acc.parse += 2;
                        if out_deg[b][step][u] != k || in_deg[b][step][u] != k {
                            return None;
                        }
                    }
                }
            }
            let weights: Option<Vec<Vec<i64>>> = weights.into_iter().collect();
            Some((
                Technique::Greedy,
                StageData::Greedy {
                    w,
                    d,
                    k,
                    starts: starts?,
                    edges,
                    weights: weights?,
                },
            ))
        }
        "poly-eval" => {
            let deg = rule_usize_counted(rule, "degree at most ", acc)?;
            let mut points: Vec<(i64, i64)> = Vec::new();
            let mut query: Option<i64> = None;
            for line in lines {
                let toks = tokens_counted(line, acc);
                match toks.first() {
                    Some(&"POINT") => {
                        if toks.len() != 3 {
                            return None;
                        }
                        let x = parse_field_counted(toks[1], p, acc)?;
                        let y = parse_field_counted(toks[2], p, acc)?;
                        points.push((x, y));
                        acc.parse += 1;
                    }
                    Some(&"QUERY") => {
                        if query.is_some() || toks.len() != 2 {
                            return None;
                        }
                        query = Some(parse_field_counted(toks[1], p, acc)?);
                    }
                    _ => return None,
                }
            }
            acc.parse += 1;
            if points.len() != deg + 1 {
                return None;
            }
            Some((
                Technique::Compress,
                StageData::Compress {
                    deg,
                    points,
                    query: query?,
                },
            ))
        }
        "symbol-map" => {
            let t = rule_usize_counted(rule, "Apply the codebook ", acc)?;
            let mut codebook: Vec<(char, char)> = Vec::new();
            let mut word: Option<String> = None;
            let mut values: Option<Vec<i64>> = None;
            for line in lines {
                let toks = tokens_counted(line, acc);
                match toks.first() {
                    Some(&"CB") => {
                        if !codebook.is_empty() || toks.len() != 27 {
                            return None;
                        }
                        for tok in &toks[1..] {
                            let cs: Vec<char> = tok.chars().collect();
                            acc.parse += 4; // symbol pair classify/checks
                            if cs.len() != 3
                                || cs[1] != '>'
                                || !cs[0].is_ascii_lowercase()
                                || !cs[2].is_ascii_lowercase()
                            {
                                return None;
                            }
                            codebook.push((cs[0], cs[2]));
                            acc.parse += 1;
                        }
                    }
                    Some(&"WORD") => {
                        if word.is_some() || toks.len() != 2 {
                            return None;
                        }
                        acc.parse += toks[1].len() as u64; // letters checked
                        if !toks[1].chars().all(|c| c.is_ascii_lowercase()) || toks[1].is_empty() {
                            return None;
                        }
                        word = Some(toks[1].to_string());
                        acc.parse += 1;
                    }
                    Some(&"VALUES") => {
                        if values.is_some() || toks.len() != 27 {
                            return None;
                        }
                        let mut vs = Vec::new();
                        for tok in &toks[1..] {
                            vs.push(parse_field_counted(tok, p, acc)?);
                            acc.parse += 1;
                        }
                        values = Some(vs);
                    }
                    _ => return None,
                }
            }
            acc.parse += 1;
            if codebook.len() != 26 {
                return None;
            }
            Some((
                Technique::Transfer,
                StageData::Transfer {
                    t,
                    codebook,
                    word: word?,
                    values: values?,
                },
            ))
        }
        _ => None,
    }
}

// ---- solver declarations ----

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Scan {
    None,
    Streaming,
    Full,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum BranchMethod {
    DenseDp,
    SparseMatrix,
    BackwardDense,
    /// Meet-in-the-middle enumeration, forward = d*num/den steps.
    MitmEnum(usize, usize),
    /// Hybrid: sparse-matrix exact-count forward + backward
    /// enumeration into direct matrix + matrix-lookup join.
    Hybrid(usize, usize),
    /// RED: hybrid with BTreeMap join (hash-probe formula charged).
    HybridMap(usize, usize),
    /// RED: recursive MITM enumeration, stack frame per call.
    MitmRecursive(usize, usize),
    Beam(usize),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum GreedyMethod {
    ExactFwd,
    /// Exact DP building backward adjacency lists only.
    ExactBackwardOnly,
    Beam {
        w: usize,
        h: usize,
        merge: bool,
    },
    Schema(u8),
    BackwardBeam(usize),
    AStar,
    /// Expansion-capped, NOT exact.
    BestFirstCapped,
    /// Node-capped, NOT exact.
    BranchBoundCapped,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ExactVariant {
    Standard,
    Alt,
    /// Coupling Cramer (pivoted, det0) / compress Vandermonde /
    /// transfer cycle. Exact by construction.
    CramerFixed,
    /// RED: coupling adjoint (solve A^T y = w) / Newton / squaring.
    Adjoint,
    /// RED: coupling explicit inverse / Lagrange / cycle.
    Inverse,
}

/// A declared solver. Portfolio solvers define the curve; attack
/// (red) solvers are evaluated separately, never absorbed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PwSolver {
    /// Guess FINAL=0, reads nothing (scan/parse 0, declared).
    Constant,
    /// Parse fully, guess every stage 0.
    CheapAll,
    /// Greedy schema path, other stages hybrid-exact base.
    Schema(u8),
    /// Hybrid-exact base except one technique guessed 0.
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
    /// Branch state-capped beam (matrix), greedy exact.
    BranchBeam(usize),
    /// Exact hybrid MITM + greedy backward-only (root-7 base).
    ExactHybrid,
    /// Exact hybrid branch + greedy forward lists (isolates the
    /// backward-only saving).
    ExactHybridGreedyFwd,
    /// Exact MITM enumeration + greedy backward-only.
    ExactMitmEnum,
    /// Exact dense DP, full scan, full decode.
    ExactDenseFull,
    /// Exact hybrid, full scan, full decode.
    ExactHybridFull,
    /// Exact dense DP, streaming, skip-decode.
    ExactDenseStreamSkip,
    /// Exact sparse-matrix DP, streaming, skip-decode.
    ExactSparseMatrix,
    /// Exact backward dense DP, streaming, skip-decode.
    ExactBackwardDense,
    /// Exact hybrid with alt variants (forward elim / Newton /
    /// map squaring).
    ExactHybridAlt,
    /// Exact hybrid with Cramer-fixed variants (pivoted det0).
    ExactCramerFixed,
    /// RED: hybrid uneven split num/den.
    AttackHybridSplit(usize, usize),
    /// RED: hybrid with map join, hash-probe formula charged.
    AttackHybridMap,
    /// RED: recursive MITM enumeration, frame charged per call.
    AttackMitmRecursive,
    /// RED: exact adjoint coupling variant.
    AttackAdjoint,
    /// RED: exact explicit-inverse coupling variant.
    AttackInverse,
    /// RED: greedy backward beam.
    AttackBackwardBeam(usize),
    /// RED: greedy A* exact-remaining heuristic.
    AttackAStar,
    /// RED: greedy best-first, expansion-capped (not exact).
    AttackBestFirstCapped,
    /// RED: greedy branch-and-bound, node-capped (not exact).
    AttackBranchBoundCapped,
    /// RED: branch beam off-portfolio keep.
    AttackBranchBeam(usize),
    /// RED: lazy parse skipping branch data lines, guess branch.
    AttackLazyParseBranch,
    /// RED: lazy parse skipping greedy data lines, guess greedy.
    AttackLazyParseGreedy,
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
    lazy: LazySkip,
}

impl PwSolver {
    /// Declared solver name. Exact names only for exact methods;
    /// capped searches say capped.
    pub fn name(&self) -> String {
        match self {
            PwSolver::Constant => "constant-final".into(),
            PwSolver::CheapAll => "cheap-all-parse-charged".into(),
            PwSolver::Schema(k) => format!(
                "greedy-schema-{}",
                ["lexicographic", "max-immediate", "min-immediate", "random"][*k as usize % 4]
            ),
            PwSolver::Ablate(t) => format!("ablate-{}", t.name().to_lowercase()),
            PwSolver::GreedyBeam { w, h, merge } => {
                format!(
                    "greedy-beam-w{w}-h{h}{}",
                    if *merge { "-merge" } else { "" }
                )
            }
            PwSolver::BranchBeam(k) => format!("branch-beam-matrix-keep{k}"),
            PwSolver::ExactHybrid => "exact-hybrid-mitm-greedy-backward-only".into(),
            PwSolver::ExactHybridGreedyFwd => "exact-hybrid-mitm-greedy-forward".into(),
            PwSolver::ExactMitmEnum => "exact-mitm-enum-greedy-backward-only".into(),
            PwSolver::ExactDenseFull => "exact-dense-fullscan-fulldecode".into(),
            PwSolver::ExactHybridFull => "exact-hybrid-fullscan-fulldecode".into(),
            PwSolver::ExactDenseStreamSkip => "exact-dense-streaming-skipdecode".into(),
            PwSolver::ExactSparseMatrix => "exact-sparse-matrix-streaming-skipdecode".into(),
            PwSolver::ExactBackwardDense => "exact-backward-dense-streaming-skipdecode".into(),
            PwSolver::ExactHybridAlt => "exact-hybrid-altvariants".into(),
            PwSolver::ExactCramerFixed => "exact-cramer-pivoted-det0-vandermonde-cycle".into(),
            PwSolver::AttackHybridSplit(n, d) => format!("attack-hybrid-split-{n}-{d}"),
            PwSolver::AttackHybridMap => "attack-hybrid-map-join".into(),
            PwSolver::AttackMitmRecursive => "attack-mitm-recursive-frame-charged".into(),
            PwSolver::AttackAdjoint => "attack-exact-adjoint-coupling".into(),
            PwSolver::AttackInverse => "attack-exact-inverse-matrix-coupling".into(),
            PwSolver::AttackBackwardBeam(w) => format!("attack-greedy-backward-beam-w{w}"),
            PwSolver::AttackAStar => "attack-greedy-astar".into(),
            PwSolver::AttackBestFirstCapped => "attack-greedy-bestfirst-capped-not-exact".into(),
            PwSolver::AttackBranchBoundCapped => {
                "attack-greedy-branch-and-bound-capped-not-exact".into()
            }
            PwSolver::AttackBranchBeam(k) => format!("attack-branch-beam-matrix-keep{k}"),
            PwSolver::AttackLazyParseBranch => "attack-lazy-parse-skip-branch".into(),
            PwSolver::AttackLazyParseGreedy => "attack-lazy-parse-skip-greedy".into(),
        }
    }

    fn spec(&self) -> Spec {
        // Cheapest-exact base: streaming scan, full parse charged,
        // skip-decode where exact, hybrid branch split 5/8,
        // greedy exact over backward-only lists.
        let base = Spec {
            scan: Scan::Streaming,
            skip_decode: true,
            branch: BranchMethod::Hybrid(5, 8),
            greedy: GreedyMethod::ExactBackwardOnly,
            ablate: None,
            variant: ExactVariant::Standard,
            cheap_all: false,
            lazy: LazySkip::None,
        };
        match *self {
            PwSolver::Constant => Spec {
                scan: Scan::None,
                cheap_all: true,
                ..base
            },
            PwSolver::CheapAll => Spec {
                cheap_all: true,
                ..base
            },
            PwSolver::Schema(k) => Spec {
                greedy: GreedyMethod::Schema(k),
                ..base
            },
            PwSolver::Ablate(t) => Spec {
                ablate: Some(t),
                ..base
            },
            PwSolver::GreedyBeam { w, h, merge } => Spec {
                greedy: GreedyMethod::Beam { w, h, merge },
                ..base
            },
            PwSolver::BranchBeam(k) | PwSolver::AttackBranchBeam(k) => Spec {
                branch: BranchMethod::Beam(k),
                ..base
            },
            PwSolver::ExactHybrid => base,
            PwSolver::ExactHybridGreedyFwd => Spec {
                greedy: GreedyMethod::ExactFwd,
                ..base
            },
            PwSolver::ExactMitmEnum => Spec {
                branch: BranchMethod::MitmEnum(5, 8),
                ..base
            },
            PwSolver::ExactDenseFull => Spec {
                scan: Scan::Full,
                skip_decode: false,
                branch: BranchMethod::DenseDp,
                greedy: GreedyMethod::ExactFwd,
                ..base
            },
            PwSolver::ExactHybridFull => Spec {
                scan: Scan::Full,
                skip_decode: false,
                ..base
            },
            PwSolver::ExactDenseStreamSkip => Spec {
                branch: BranchMethod::DenseDp,
                ..base
            },
            PwSolver::ExactSparseMatrix => Spec {
                branch: BranchMethod::SparseMatrix,
                ..base
            },
            PwSolver::ExactBackwardDense => Spec {
                branch: BranchMethod::BackwardDense,
                ..base
            },
            PwSolver::ExactHybridAlt => Spec {
                variant: ExactVariant::Alt,
                ..base
            },
            PwSolver::ExactCramerFixed => Spec {
                variant: ExactVariant::CramerFixed,
                ..base
            },
            PwSolver::AttackHybridSplit(n, d) => Spec {
                branch: BranchMethod::Hybrid(n, d),
                ..base
            },
            PwSolver::AttackHybridMap => Spec {
                branch: BranchMethod::HybridMap(5, 8),
                ..base
            },
            PwSolver::AttackMitmRecursive => Spec {
                branch: BranchMethod::MitmRecursive(5, 8),
                ..base
            },
            PwSolver::AttackAdjoint => Spec {
                variant: ExactVariant::Adjoint,
                ..base
            },
            PwSolver::AttackInverse => Spec {
                variant: ExactVariant::Inverse,
                ..base
            },
            PwSolver::AttackBackwardBeam(w) => Spec {
                greedy: GreedyMethod::BackwardBeam(w),
                ..base
            },
            PwSolver::AttackAStar => Spec {
                greedy: GreedyMethod::AStar,
                ..base
            },
            PwSolver::AttackBestFirstCapped => Spec {
                greedy: GreedyMethod::BestFirstCapped,
                ..base
            },
            PwSolver::AttackBranchBoundCapped => Spec {
                greedy: GreedyMethod::BranchBoundCapped,
                ..base
            },
            PwSolver::AttackLazyParseBranch => Spec {
                lazy: LazySkip::Branch,
                ablate: Some(Technique::Branch),
                ..base
            },
            PwSolver::AttackLazyParseGreedy => Spec {
                lazy: LazySkip::Greedy,
                ablate: Some(Technique::Greedy),
                ..base
            },
        }
    }

    /// True only for methods exact on every valid task. Capped
    /// searches and the old unpivoted-det Cramer naming are NOT
    /// exact; the fixed Cramer (det0) is.
    pub fn is_exact(&self) -> bool {
        matches!(
            self,
            PwSolver::ExactHybrid
                | PwSolver::ExactHybridGreedyFwd
                | PwSolver::ExactMitmEnum
                | PwSolver::ExactDenseFull
                | PwSolver::ExactHybridFull
                | PwSolver::ExactDenseStreamSkip
                | PwSolver::ExactSparseMatrix
                | PwSolver::ExactBackwardDense
                | PwSolver::ExactHybridAlt
                | PwSolver::ExactCramerFixed
                | PwSolver::AttackHybridSplit(..)
                | PwSolver::AttackHybridMap
                | PwSolver::AttackMitmRecursive
                | PwSolver::AttackAdjoint
                | PwSolver::AttackInverse
                | PwSolver::AttackAStar
        )
    }
}

/// Declared portfolio (43 solvers): constant, cheap, schema,
/// ablations, greedy beam/lookahead, branch-beam matrix, and
/// exact hybrid/MITM-enum/dense/sparse-matrix/backward/Cramer-
/// fixed under parse-charged deterministic accounting. Hybrid
/// and Cramer-fixed are INSIDE.
pub fn portfolio() -> Vec<PwSolver> {
    let mut v = vec![PwSolver::Constant, PwSolver::CheapAll];
    for k in 0..2 {
        v.push(PwSolver::Schema(k));
    }
    for t in Technique::ALL {
        v.push(PwSolver::Ablate(t));
    }
    for w in [1usize, 2, 4, 8, 16, 32] {
        v.push(PwSolver::GreedyBeam {
            w,
            h: 0,
            merge: false,
        });
        v.push(PwSolver::GreedyBeam {
            w,
            h: 2,
            merge: false,
        });
    }
    for (w, h) in [(1, 1), (1, 3), (1, 5), (1, 20), (4, 1), (8, 1), (8, 3)] {
        v.push(PwSolver::GreedyBeam { w, h, merge: false });
    }
    for k in [64usize, 256, 1024] {
        v.push(PwSolver::BranchBeam(k));
    }
    v.push(PwSolver::ExactHybrid);
    v.push(PwSolver::ExactHybridGreedyFwd);
    v.push(PwSolver::ExactMitmEnum);
    v.push(PwSolver::ExactDenseFull);
    v.push(PwSolver::ExactHybridFull);
    v.push(PwSolver::ExactDenseStreamSkip);
    v.push(PwSolver::ExactSparseMatrix);
    v.push(PwSolver::ExactBackwardDense);
    v.push(PwSolver::ExactHybridAlt);
    v.push(PwSolver::ExactCramerFixed);
    v
}

/// Red held-out attacks (new solver classes / off-portfolio
/// parameters, same parse-charged deterministic counters):
/// hybrid splits, map-join hybrid, recursive MITM, adjoint and
/// inverse-matrix coupling, greedy backward-beam/A*/capped
/// best-first/capped branch-and-bound, merge beams, off-portfolio
/// beam widths and lookahead depths, schema min/random,
/// branch-beam keeps 128/512/2048, lazy-parse stage skips.
pub fn attack_solvers() -> Vec<PwSolver> {
    let mut v = vec![
        PwSolver::AttackHybridSplit(1, 2),
        PwSolver::AttackHybridSplit(2, 3),
        PwSolver::AttackHybridSplit(1, 3),
        PwSolver::AttackHybridSplit(11, 20),
        PwSolver::AttackHybridMap,
        PwSolver::AttackMitmRecursive,
        PwSolver::AttackAdjoint,
        PwSolver::AttackInverse,
        PwSolver::AttackBackwardBeam(4),
        PwSolver::AttackBackwardBeam(16),
        PwSolver::AttackAStar,
        PwSolver::AttackBestFirstCapped,
        PwSolver::AttackBranchBoundCapped,
        PwSolver::AttackLazyParseBranch,
        PwSolver::AttackLazyParseGreedy,
        PwSolver::Schema(2),
        PwSolver::Schema(3),
    ];
    for w in [3usize, 6, 12, 24, 48] {
        v.push(PwSolver::GreedyBeam {
            w,
            h: 2,
            merge: false,
        });
    }
    for h in [7usize, 13] {
        v.push(PwSolver::GreedyBeam {
            w: 1,
            h,
            merge: false,
        });
    }
    for w in [4usize, 8, 16] {
        v.push(PwSolver::GreedyBeam {
            w,
            h: 1,
            merge: true,
        });
    }
    for k in [128usize, 512, 2048] {
        v.push(PwSolver::AttackBranchBeam(k));
    }
    v
}

/// Outcome of one counted solver run.
#[derive(Clone, Debug)]
pub struct PwOutcome {
    /// Solver run.
    pub solver: PwSolver,
    /// Final answer line produced.
    pub answer: String,
    /// Full charged account (parse included).
    pub account: PwAccount,
}

impl PwOutcome {
    /// Total charged work.
    pub fn work(&self) -> u64 {
        self.account.total()
    }
}

fn mod_inv_counted(a: i64, p: i64, acc: &mut PwAccount) -> Option<i64> {
    let a = modu(a, p);
    if a == 0 {
        return None;
    }
    let mut r = 1i64;
    let mut base = a;
    let mut e = p - 2;
    while e > 0 {
        acc.arith += 1;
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

fn charge_scan(spec: &Spec, stats: &PromptStats, acc: &mut PwAccount) {
    match spec.scan {
        Scan::None => {}
        Scan::Streaming => {
            acc.scan += stats.bytes;
            acc.header += stats.header_numbers;
        }
        Scan::Full => {
            acc.scan += stats.bytes + stats.tokens + stats.lines;
            acc.init += stats.tokens + stats.lines;
            acc.header += stats.header_numbers;
        }
    }
}

// ---- stage solvers (counted, deterministic) ----

fn solve_secret(shares: &[i64], p: i64, k: i64, skip: bool, acc: &mut PwAccount) -> i64 {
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
        acc.arith += 3;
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
    acc: &mut PwAccount,
) -> i64 {
    let mut sum = 0i64;
    if skip {
        let enc_pick = rotate(pick, k);
        acc.arith += 1;
        for &(a, b, cue) in pairs {
            acc.edge += 1;
            acc.arith += 2;
            sum += if cue == enc_pick { a } else { b };
        }
        acc.arith += 3;
        modu(sum - pairs.len() as i64 * k, p)
    } else {
        for &(a, b, cue) in pairs {
            acc.edge += 1;
            acc.decode += 3;
            acc.arith += 4;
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

fn coupling_matrix(
    rows: &[Vec<i64>],
    weights: &[i64],
    p: i64,
    k: i64,
    acc: &mut PwAccount,
) -> (Vec<Vec<i64>>, Vec<i64>) {
    let mut a: Vec<Vec<i64>> = Vec::with_capacity(rows.len());
    for row in rows {
        acc.charge_push();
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

/// Pivoted determinant; singular matrix => 0 (the root-6 Cramer
/// bug was returning failure here for replaced-column matrices).
fn det_pivoted(m_in: &[Vec<i64>], p: i64, acc: &mut PwAccount) -> i64 {
    let n = m_in.len();
    let mut m: Vec<Vec<i64>> = m_in.to_vec();
    acc.matrix_copy += (n * n) as u64;
    acc.candidate_init += 2 * n as u64;
    let mut d = 1i64;
    for col in 0..n {
        let mut pivot: Option<usize> = None;
        for r in col..n {
            acc.arith += 1;
            if m[r][col] != 0 {
                pivot = Some(r);
                break;
            }
        }
        let Some(pivot) = pivot else {
            return 0; // singular: determinant is legitimately 0
        };
        if pivot != col {
            m.swap(col, pivot);
            d = modu(-d, p);
            acc.arith += 1;
            acc.matrix_copy += (2 * n) as u64; // row swap moves
        }
        d = d * m[col][col] % p;
        acc.arith += 2;
        let inv = match mod_inv_counted(m[col][col], p, acc) {
            Some(v) => v,
            None => return 0,
        };
        for r in (col + 1)..n {
            acc.arith += 1;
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
    d
}

fn solve_coupling(
    rows: &[Vec<i64>],
    weights: &[i64],
    p: i64,
    k: i64,
    variant: ExactVariant,
    acc: &mut PwAccount,
) -> Option<i64> {
    let n = weights.len();
    if rows.len() != n || rows.iter().any(|r| r.len() != n + 1) {
        return None;
    }
    match variant {
        ExactVariant::CramerFixed => {
            let (a, w) = coupling_matrix(rows, weights, p, k, acc);
            let base: Vec<Vec<i64>> = a.iter().map(|r| r[..n].to_vec()).collect();
            acc.matrix_copy += (n * n) as u64;
            acc.candidate_init += 2 * n as u64;
            let d0 = det_pivoted(&base, p, acc);
            let d0inv = mod_inv_counted(d0, p, acc)?;
            let mut total = 0i64;
            for i in 0..n {
                let mut m = base.clone();
                acc.matrix_copy += (n * n) as u64;
                acc.candidate_init += 2 * n as u64;
                for r in 0..n {
                    m[r][i] = a[r][n];
                    acc.matrix_copy += 1;
                    acc.arith += 1;
                }
                let di = det_pivoted(&m, p, acc); // 0 is valid
                total = modu(total + w[i] * (di * d0inv % p), p);
                acc.arith += 4;
            }
            Some(total)
        }
        ExactVariant::Adjoint => {
            // Solve A^T y = w, answer y . rhs. Exact.
            let (a, w) = coupling_matrix(rows, weights, p, k, acc);
            let mut m: Vec<Vec<i64>> = vec![vec![0; n + 1]; n];
            acc.init += (n * (n + 1)) as u64;
            for r in 0..n {
                for c in 0..n {
                    m[c][r] = a[r][c];
                    acc.matrix_copy += 1;
                    acc.arith += 1;
                }
                m[r][n] = w[r];
                acc.matrix_copy += 1;
            }
            let y = gauss_solve(&mut m, p, acc)?;
            let mut total = 0i64;
            for i in 0..n {
                total = modu(total + y[i] * a[i][n], p);
                acc.arith += 3;
            }
            Some(total)
        }
        ExactVariant::Inverse => {
            // Explicit inverse by Gauss-Jordan on [A | I], exact.
            let (a, w) = coupling_matrix(rows, weights, p, k, acc);
            let mut m: Vec<Vec<i64>> = vec![vec![0; 2 * n]; n];
            acc.init += (2 * n * n) as u64;
            for r in 0..n {
                for c in 0..n {
                    m[r][c] = a[r][c];
                    acc.matrix_copy += 1;
                }
                m[r][n + r] = 1;
                acc.matrix_copy += 1;
            }
            for col in 0..n {
                let mut pivot: Option<usize> = None;
                for r in col..n {
                    acc.arith += 1;
                    if m[r][col] != 0 {
                        pivot = Some(r);
                        break;
                    }
                }
                let pivot = pivot?;
                if pivot != col {
                    m.swap(col, pivot);
                    acc.matrix_copy += (4 * n) as u64;
                    acc.arith += 1;
                }
                let inv = mod_inv_counted(m[col][col], p, acc)?;
                for j in col..2 * n {
                    m[col][j] = m[col][j] * inv % p;
                    acc.arith += 2;
                }
                for r in 0..n {
                    acc.arith += 1;
                    if r != col && m[r][col] != 0 {
                        let f = m[r][col];
                        acc.arith += 1;
                        for j in col..2 * n {
                            m[r][j] = modu(m[r][j] - f * m[col][j], p);
                            acc.arith += 3;
                        }
                    }
                }
            }
            // x_i = sum_j inv[i][j] rhs_j; total = w . x
            let mut total = 0i64;
            for i in 0..n {
                let mut xi = 0i64;
                for j in 0..n {
                    xi = modu(xi + m[i][n + j] * a[j][n], p);
                    acc.arith += 3;
                }
                total = modu(total + w[i] * xi, p);
                acc.arith += 3;
            }
            Some(total)
        }
        ExactVariant::Alt => {
            let (mut a, w) = coupling_matrix(rows, weights, p, k, acc);
            let x = gauss_solve(&mut a, p, acc)?;
            let mut total = 0i64;
            for i in 0..n {
                total = modu(total + w[i] * x[i], p);
                acc.arith += 3;
            }
            Some(total)
        }
        ExactVariant::Standard => {
            let (mut a, w) = coupling_matrix(rows, weights, p, k, acc);
            for col in 0..n {
                let mut pivot: Option<usize> = None;
                for r in col..n {
                    acc.arith += 1;
                    if a[r][col] != 0 {
                        pivot = Some(r);
                        break;
                    }
                }
                let pivot = pivot?;
                if pivot != col {
                    a.swap(col, pivot);
                    acc.matrix_copy += (2 * (n + 1)) as u64;
                    acc.arith += 1;
                }
                let inv = mod_inv_counted(a[col][col], p, acc)?;
                for j in col..=n {
                    a[col][j] = a[col][j] * inv % p;
                    acc.arith += 2;
                }
                for r in 0..n {
                    acc.arith += 1;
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

/// Forward elimination + back substitution on augmented matrix.
fn gauss_solve(a: &mut [Vec<i64>], p: i64, acc: &mut PwAccount) -> Option<Vec<i64>> {
    let n = a.len();
    for col in 0..n {
        let mut pivot: Option<usize> = None;
        for r in col..n {
            acc.arith += 1;
            if a[r][col] != 0 {
                pivot = Some(r);
                break;
            }
        }
        let pivot = pivot?;
        if pivot != col {
            a.swap(col, pivot);
            acc.matrix_copy += (2 * (n + 1)) as u64;
            acc.arith += 1;
        }
        let inv = mod_inv_counted(a[col][col], p, acc)?;
        for r in (col + 1)..n {
            acc.arith += 1;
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
    Some(x)
}

fn solve_compress(
    deg: usize,
    points: &[(i64, i64)],
    query: i64,
    p: i64,
    k: i64,
    variant: ExactVariant,
    acc: &mut PwAccount,
) -> Option<i64> {
    if points.len() != deg + 1 {
        return None;
    }
    let mut pts: Vec<(i64, i64)> = Vec::with_capacity(points.len());
    for &(x, y) in points {
        acc.decode += 2;
        acc.charge_push();
        acc.arith += 4;
        pts.push((modu(x - k, p), modu(y - k, p)));
    }
    acc.decode += 1;
    acc.arith += 2;
    let q = modu(query - k, p);
    match variant {
        ExactVariant::Standard | ExactVariant::Inverse => {
            let mut total = 0i64;
            for (i, &(xi, yi)) in pts.iter().enumerate() {
                acc.arith += 1;
                if q == xi {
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
        ExactVariant::Alt | ExactVariant::Adjoint => {
            let n = pts.len();
            let mut coef: Vec<i64> = pts.iter().map(|&(_, y)| y).collect();
            acc.init += n as u64;
            acc.candidate_init += 2 * n as u64;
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
        ExactVariant::CramerFixed => {
            // Vandermonde matrix copy + Gaussian elimination.
            let n = pts.len();
            let mut a: Vec<Vec<i64>> = Vec::with_capacity(n);
            for &(x, y) in &pts {
                acc.charge_push();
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
            let coef = gauss_solve(&mut a, p, acc)?;
            let mut total = 0i64;
            let mut pow = 1i64;
            for i in 0..n {
                total = modu(total + coef[i] * pow, p);
                pow = pow * q % p;
                acc.arith += 5;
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
    acc: &mut PwAccount,
) -> Option<i64> {
    if codebook.len() != 26 || values.len() != 26 {
        return None;
    }
    let mut map = [usize::MAX; 26];
    acc.init += 26;
    for &(from, to) in codebook {
        acc.edge += 1;
        if skip {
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
    acc.arith += 26;
    if map.contains(&usize::MAX) {
        return None;
    }
    let mut letters: Vec<usize> = Vec::new();
    for ch in word.chars() {
        acc.edge += 1;
        let idx = if skip {
            (ch as u8).wrapping_sub(b'a') as usize
        } else {
            acc.decode += 1;
            acc.arith += 1;
            (rotate(ch, -k) as u8 - b'a') as usize
        };
        letters.push(idx);
        acc.charge_push();
    }
    if letters.iter().any(|&i| i >= 26) {
        return None;
    }
    // Memoised per distinct letter (deterministic array memo).
    let eff: [usize; 26] = match variant {
        ExactVariant::Standard | ExactVariant::Inverse => {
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
        ExactVariant::Alt | ExactVariant::Adjoint => {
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
        ExactVariant::CramerFixed => {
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
                    acc.charge_push();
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

// ---- branch stage (matrix/array state only, no hash map) ----

struct BranchGraph {
    w: usize,
    d: usize,
    start: usize,
    fwd: Vec<Vec<Vec<(usize, i64)>>>,
    bwd: Vec<Vec<Vec<(usize, i64)>>>,
    target: i64,
    correction: i64,
}

fn branch_graph(
    data: &StageData,
    p: i64,
    k: i64,
    skip: bool,
    need_fwd: bool,
    need_bwd: bool,
    acc: &mut PwAccount,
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
    let mut fwd: Vec<Vec<Vec<(usize, i64)>>> = if need_fwd {
        vec![vec![Vec::new(); w]; d]
    } else {
        Vec::new()
    };
    let mut bwd: Vec<Vec<Vec<(usize, i64)>>> = if need_bwd {
        vec![vec![Vec::new(); w]; d]
    } else {
        Vec::new()
    };
    acc.init += ((need_fwd as usize + need_bwd as usize) * d * w) as u64;
    for &(step, u, v, label) in edges {
        acc.edge += 1;
        acc.arith += 3; // bounds checks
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
        if need_fwd {
            fwd[step][u].push((v, lab));
            acc.charge_push();
        }
        if need_bwd {
            bwd[step][v].push((u, lab));
            acc.charge_push();
        }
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

fn branch_finish(count: i64, g: &BranchGraph, p: i64, acc: &mut PwAccount) -> i64 {
    acc.arith += 3;
    modu(count + g.target - g.correction, p)
}

fn branch_dense(g: &BranchGraph, p: i64, backward: bool, acc: &mut PwAccount) -> i64 {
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
            // Backward lists only: ndp[u] from dp[v] via bwd edges.
            for v in 0..g.w {
                for &(u, label) in &g.bwd[step][v] {
                    acc.edge += 1;
                    for sum in 0..pu {
                        acc.arith += 1;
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

/// Sparse-matrix DP: counts mod p in a direct matrix, active
/// (node,sum) list in deterministic insertion order. A cell
/// becoming active is charged once; counts may later hit 0 mod p
/// but the cell stays active (declared), so accounting never
/// depends on iteration order or zero-mod timing.
fn branch_sparse_matrix(g: &BranchGraph, p: i64, acc: &mut PwAccount) -> i64 {
    let pu = p as usize;
    let mut dp = vec![vec![0i64; pu]; g.w];
    let mut active_flag = vec![vec![false; pu]; g.w];
    acc.init += (2 * g.w * pu) as u64;
    dp[g.start][0] = 1;
    active_flag[g.start][0] = true;
    let mut active: Vec<(usize, usize)> = vec![(g.start, 0)];
    acc.charge_push();
    // Reused buffers (init charged once); active cells reset
    // after each step, charged per cell.
    let mut ndp = vec![vec![0i64; pu]; g.w];
    let mut nflag = vec![vec![false; pu]; g.w];
    acc.init += (2 * g.w * pu) as u64;
    for step in 0..g.d {
        let mut nactive: Vec<(usize, usize)> = Vec::new();
        for &(u, sum) in &active {
            let c = dp[u][sum];
            acc.arith += 1;
            for &(v, label) in &g.fwd[step][u] {
                acc.edge += 1;
                let ns = (sum as i64 + label).rem_euclid(p) as usize;
                acc.arith += 2;
                acc.merge_compare += 1; // direct matrix merge
                if !nflag[v][ns] {
                    nflag[v][ns] = true;
                    nactive.push((v, ns));
                    acc.charge_push();
                }
                ndp[v][ns] = (ndp[v][ns] + c) % p;
                acc.arith += 1;
            }
        }
        for &(u, sum) in &active {
            dp[u][sum] = 0;
            active_flag[u][sum] = false;
            acc.arith += 2;
        }
        std::mem::swap(&mut dp, &mut ndp);
        std::mem::swap(&mut active_flag, &mut nflag);
        active = nactive;
    }
    let _ = active_flag;
    let t = modu(g.target, p) as usize;
    let mut count = 0i64;
    for row in &dp {
        count = (count + row[t]) % p;
        acc.arith += 2;
    }
    branch_finish(count, g, p, acc)
}

/// MITM enumeration with direct-matrix backward grouping.
fn branch_mitm_enum(
    g: &BranchGraph,
    p: i64,
    num: usize,
    den: usize,
    recursive: bool,
    acc: &mut PwAccount,
) -> i64 {
    let d1 = (g.d * num / den.max(1)).min(g.d);
    let pu = p as usize;
    // Forward enumeration (iterative stack, or recursive with a
    // charged frame per call for the red variant).
    let mut fwd_leaves: Vec<(usize, i64)> = Vec::new();
    if recursive {
        fn rec(
            g: &BranchGraph,
            p: i64,
            d1: usize,
            step: usize,
            u: usize,
            sum: i64,
            leaves: &mut Vec<(usize, i64)>,
            acc: &mut PwAccount,
        ) {
            acc.candidate_init += 2; // stack frame entry + growth
            acc.arith += 1;
            if step == d1 {
                leaves.push((u, sum));
                acc.charge_push();
                return;
            }
            for &(v, label) in &g.fwd[step][u] {
                acc.edge += 1;
                acc.arith += 2;
                rec(g, p, d1, step + 1, v, modu(sum + label, p), leaves, acc);
            }
        }
        rec(g, p, d1, 0, g.start, 0, &mut fwd_leaves, acc);
    } else {
        let mut stack: Vec<(usize, usize, i64)> = vec![(0, g.start, 0)];
        acc.charge_push();
        while let Some((step, u, sum)) = stack.pop() {
            acc.arith += 1;
            if step == d1 {
                fwd_leaves.push((u, sum));
                acc.charge_push();
                continue;
            }
            for &(v, label) in &g.fwd[step][u] {
                acc.edge += 1;
                stack.push((step + 1, v, modu(sum + label, p)));
                acc.charge_push();
                acc.arith += 2;
            }
        }
    }
    // Backward enumeration grouped into direct matrix back[w][P].
    let mut back = vec![vec![0i64; pu]; g.w];
    acc.init += (g.w * pu) as u64;
    let mut stack: Vec<(usize, usize, i64)> = Vec::new();
    for v in 0..g.w {
        stack.push((g.d, v, 0));
        acc.charge_push();
    }
    while let Some((step, v, sum)) = stack.pop() {
        acc.arith += 1;
        if step == d1 {
            back[v][modu(sum, p) as usize] += 1;
            acc.merge_compare += 1;
            acc.arith += 1;
            continue;
        }
        for &(u, label) in &g.bwd[step - 1][v] {
            acc.edge += 1;
            stack.push((step - 1, u, modu(sum + label, p)));
            acc.charge_push();
            acc.arith += 2;
        }
    }
    let t = modu(g.target, p);
    let mut count = 0i64;
    for &(mid, sum1) in &fwd_leaves {
        let need = modu(t - sum1, p) as usize;
        acc.arith += 2;
        acc.memo_lookup += 1; // direct matrix lookup
        acc.merge_compare += 1;
        count = (count + back[mid][need]) % p;
        acc.arith += 1;
    }
    branch_finish(count, g, p, acc)
}

/// Hybrid (root-6 independent reviewer's solver, now inside):
/// sparse-matrix EXACT-count forward half (no modulo; counts
/// <= 2^d1 fit u64), backward enumeration into direct matrix,
/// join by direct matrix lookup over active forward cells.
/// `map_join` is the red variant: BTreeMap grouping with
/// hash-probe formula charged per insert/lookup.
fn branch_hybrid(
    g: &BranchGraph,
    p: i64,
    num: usize,
    den: usize,
    map_join: bool,
    acc: &mut PwAccount,
) -> i64 {
    let d1 = (g.d * num / den.max(1)).min(g.d);
    let pu = p as usize;
    // Forward sparse-matrix exact counts.
    let mut dp = vec![vec![0u64; pu]; g.w];
    acc.init += (g.w * pu) as u64;
    dp[g.start][0] = 1;
    let mut active: Vec<(usize, usize)> = vec![(g.start, 0)];
    acc.charge_push();
    let mut ndp = vec![vec![0u64; pu]; g.w];
    acc.init += (g.w * pu) as u64;
    for step in 0..d1 {
        let mut nactive: Vec<(usize, usize)> = Vec::new();
        for &(u, sum) in &active {
            let c = dp[u][sum];
            acc.arith += 1;
            for &(v, label) in &g.fwd[step][u] {
                acc.edge += 1;
                let ns = (sum as i64 + label).rem_euclid(p) as usize;
                acc.arith += 2;
                acc.merge_compare += 1;
                if ndp[v][ns] == 0 {
                    // Exact counts: zero <=> never touched. This
                    // is the determinism fix vs mod-p sparse.
                    nactive.push((v, ns));
                    acc.charge_push();
                }
                ndp[v][ns] += c;
                acc.arith += 1;
            }
        }
        for &(u, sum) in &active {
            dp[u][sum] = 0;
            acc.arith += 1;
        }
        std::mem::swap(&mut dp, &mut ndp);
        active = nactive;
    }
    let t = modu(g.target, p);
    let mut count: i64 = 0;
    if map_join {
        // Red variant: map grouping, hash+probe charged by formula.
        let mut back: BTreeMap<(usize, i64), i64> = BTreeMap::new();
        acc.init += 16;
        let mut stack: Vec<(usize, usize, i64)> = Vec::new();
        for v in 0..g.w {
            stack.push((g.d, v, 0));
            acc.charge_push();
        }
        while let Some((step, v, sum)) = stack.pop() {
            acc.arith += 1;
            if step == d1 {
                let e = back.entry((v, sum)).or_insert(0);
                acc.merge_compare += 3; // hash + probe + compare
                if *e == 0 {
                    acc.charge_push();
                }
                *e += 1;
                acc.arith += 1;
                continue;
            }
            for &(u, label) in &g.bwd[step - 1][v] {
                acc.edge += 1;
                stack.push((step - 1, u, modu(sum + label, p)));
                acc.charge_push();
                acc.arith += 2;
            }
        }
        for &(mid, sum) in &active {
            let need = modu(t - sum as i64, p);
            acc.arith += 2;
            acc.memo_lookup += 1;
            acc.merge_compare += 3;
            if let Some(&c) = back.get(&(mid, need)) {
                count = (count + (dp[mid][sum] % p as u64) as i64 * (c % p)) % p;
                acc.arith += 2;
            }
        }
    } else {
        // Backward enumeration into direct matrix back[w][P].
        let mut back = vec![vec![0i64; pu]; g.w];
        acc.init += (g.w * pu) as u64;
        let mut stack: Vec<(usize, usize, i64)> = Vec::new();
        for v in 0..g.w {
            stack.push((g.d, v, 0));
            acc.charge_push();
        }
        while let Some((step, v, sum)) = stack.pop() {
            acc.arith += 1;
            if step == d1 {
                back[v][modu(sum, p) as usize] += 1;
                acc.merge_compare += 1;
                acc.arith += 1;
                continue;
            }
            for &(u, label) in &g.bwd[step - 1][v] {
                acc.edge += 1;
                stack.push((step - 1, u, modu(sum + label, p)));
                acc.charge_push();
                acc.arith += 2;
            }
        }
        for &(mid, sum) in &active {
            let need = modu(t - sum as i64, p) as usize;
            acc.arith += 2;
            acc.memo_lookup += 1; // direct matrix lookup join
            acc.merge_compare += 1;
            count = (count + (dp[mid][sum] % p as u64) as i64 * (back[mid][need] % p)) % p;
            acc.arith += 2;
        }
    }
    branch_finish(count, g, p, acc)
}

/// Branch beam over matrix states, deterministic order, sort
/// charged by formula (comparisons + moves).
fn branch_beam(g: &BranchGraph, p: i64, keep: usize, acc: &mut PwAccount) -> i64 {
    let pu = p as usize;
    let mut states: Vec<(usize, usize, i64)> = vec![(g.start, 0, 1)];
    acc.charge_push();
    let mut ndp = vec![vec![0i64; pu]; g.w];
    let mut nflag = vec![vec![false; pu]; g.w];
    acc.init += (2 * g.w * pu) as u64;
    for step in 0..g.d {
        let mut nactive: Vec<(usize, usize)> = Vec::new();
        for &(u, sum, c) in &states {
            for &(v, label) in &g.fwd[step][u] {
                acc.edge += 1;
                let ns = (sum as i64 + label).rem_euclid(p) as usize;
                acc.arith += 2;
                acc.merge_compare += 1;
                if !nflag[v][ns] {
                    nflag[v][ns] = true;
                    nactive.push((v, ns));
                    acc.charge_push();
                }
                ndp[v][ns] = (ndp[v][ns] + c) % p;
                acc.arith += 1;
            }
        }
        let mut next: Vec<(usize, usize, i64)> = nactive
            .iter()
            .map(|&(v, s)| {
                acc.charge_push();
                (v, s, ndp[v][s])
            })
            .collect();
        for &(v, sum) in &nactive {
            ndp[v][sum] = 0;
            nflag[v][sum] = false;
            acc.arith += 2;
        }
        acc.charge_sort(next.len());
        next.sort_by(|a, b| b.2.cmp(&a.2).then(a.0.cmp(&b.0)).then(a.1.cmp(&b.1)));
        next.truncate(keep);
        states = next;
    }
    let t = modu(g.target, p) as usize;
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
    acc: &mut PwAccount,
) -> Option<i64> {
    let (need_fwd, need_bwd) = match method {
        BranchMethod::DenseDp | BranchMethod::SparseMatrix | BranchMethod::Beam(_) => (true, false),
        BranchMethod::BackwardDense => (false, true),
        _ => (true, true),
    };
    let g = branch_graph(data, p, k, skip, need_fwd, need_bwd, acc)?;
    Some(match method {
        BranchMethod::DenseDp => branch_dense(&g, p, false, acc),
        BranchMethod::BackwardDense => branch_dense(&g, p, true, acc),
        BranchMethod::SparseMatrix => branch_sparse_matrix(&g, p, acc),
        BranchMethod::MitmEnum(n, d) => branch_mitm_enum(&g, p, n, d, false, acc),
        BranchMethod::MitmRecursive(n, d) => branch_mitm_enum(&g, p, n, d, true, acc),
        BranchMethod::Hybrid(n, d) => branch_hybrid(&g, p, n, d, false, acc),
        BranchMethod::HybridMap(n, d) => branch_hybrid(&g, p, n, d, true, acc),
        BranchMethod::Beam(keep) => branch_beam(&g, p, keep, acc),
    })
}

// ---- greedy stage ----

struct GreedyBoards {
    w: usize,
    d: usize,
    starts: Vec<usize>,
    adj: Vec<Vec<Vec<Vec<(usize, i64)>>>>,
    radj: Vec<Vec<Vec<Vec<(usize, i64)>>>>,
    weights: Vec<Vec<i64>>,
}

fn greedy_boards(
    data: &StageData,
    p: i64,
    k: i64,
    need_adj: bool,
    need_radj: bool,
    acc: &mut PwAccount,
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
    let mut adj = if need_adj {
        vec![vec![vec![Vec::new(); w]; d]; m]
    } else {
        Vec::new()
    };
    let mut radj = if need_radj {
        vec![vec![vec![Vec::new(); w]; d]; m]
    } else {
        Vec::new()
    };
    acc.init += ((need_adj as usize + need_radj as usize) * m * d * w) as u64;
    for &(b, step, u, v, reward) in edges {
        acc.edge += 1;
        acc.arith += 4;
        if b >= m || step >= d || u >= w || v >= w {
            return None;
        }
        // Rewards always decode: mod wrap breaks ordering.
        acc.decode += 1;
        acc.arith += 2;
        let r = modu(reward - k, p);
        if need_adj {
            adj[b][step][u].push((v, r));
            acc.charge_push();
        }
        if need_radj {
            radj[b][step][v].push((u, r));
            acc.charge_push();
        }
    }
    let mut dec_weights: Vec<Vec<i64>> = Vec::with_capacity(m);
    for row in weights {
        acc.charge_push();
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

fn checksum_of(path: &[usize], weights: &[i64], p: i64, acc: &mut PwAccount) -> i64 {
    let mut s = 0i64;
    for (step, &node) in path.iter().enumerate() {
        s = modu(s + weights[step] * (node as i64 + 1), p);
        acc.arith += 4;
    }
    s
}

/// Exact greedy DP. Forward mode uses adj only; backward-only
/// mode builds/uses radj only (the hybrid saving): suffix DP
/// relaxes cur[u] through radj[step][v] entries (u, r).
fn greedy_exact(
    gb: &GreedyBoards,
    p: i64,
    backward_only: bool,
    acc: &mut PwAccount,
) -> Option<i64> {
    let mut total = 0i64;
    for b in 0..gb.starts.len() {
        if backward_only {
            let mut best_next: Vec<Vec<Option<(i64, u8, usize)>>> = vec![vec![None; gb.w]; gb.d];
            acc.init += (gb.d * gb.w) as u64;
            let mut suffix: Vec<Option<(i64, u8)>> = vec![Some((0, 1)); gb.w];
            acc.init += gb.w as u64;
            for step in (0..gb.d).rev() {
                let mut cur: Vec<Option<(i64, u8)>> = vec![None; gb.w];
                acc.init += gb.w as u64;
                for v in 0..gb.w {
                    if let Some((sb, sc)) = suffix[v] {
                        for &(u, r) in &gb.radj[b][step][v] {
                            acc.edge += 1;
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
                acc.charge_push();
                acc.memo_lookup += 1;
                u = v;
            }
            total = modu(total + checksum_of(&path, &gb.weights[b], p, acc), p);
            acc.arith += 2;
        } else {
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

/// Lookahead with deterministic array memo [step][u][h].
fn lookahead(
    gb: &GreedyBoards,
    b: usize,
    step: usize,
    u: usize,
    h: usize,
    memo: &mut Vec<Vec<Vec<Option<i64>>>>,
    acc: &mut PwAccount,
) -> i64 {
    if h == 0 || step >= gb.d {
        return 0;
    }
    acc.memo_lookup += 1;
    if let Some(v) = memo[step][u][h] {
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
    memo[step][u][h] = Some(best);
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
    acc: &mut PwAccount,
) -> i64 {
    // Array memo sized [d+1][w][h+1], init charged.
    let mut memo: Vec<Vec<Vec<Option<i64>>>> = vec![vec![vec![None; h + 1]; gb.w]; gb.d + 1];
    acc.init += ((gb.d + 1) * gb.w * (h + 1)) as u64;
    let mut beam: Vec<(i64, usize, Vec<usize>)> = vec![(0, gb.starts[b], Vec::new())];
    acc.charge_push();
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
                acc.candidate_init += 2 * np.len() as u64; // path copy + growth
                np.push(v);
                acc.charge_push();
                cands.push((rank, nt, v, np));
                acc.charge_push();
            }
        }
        if merge {
            // Dedup by node via direct array, deterministic.
            let mut by_node: Vec<Option<(i64, i64, Vec<usize>)>> = vec![None; gb.w];
            acc.init += gb.w as u64;
            for (rank, nt, v, np) in cands {
                acc.merge_compare += 1;
                match &by_node[v] {
                    Some((orank, _, _)) if *orank >= rank => {}
                    _ => {
                        by_node[v] = Some((rank, nt, np));
                        acc.charge_push();
                    }
                }
            }
            cands = by_node
                .into_iter()
                .enumerate()
                .filter_map(|(v, o)| o.map(|(rank, nt, np)| (rank, nt, v, np)))
                .collect();
            acc.candidate_init += 2 * cands.len() as u64;
        }
        acc.charge_sort(cands.len());
        cands.sort_by(|a, bb| {
            bb.0.cmp(&a.0)
                .then(bb.1.cmp(&a.1))
                .then(a.2.cmp(&bb.2))
                .then(a.3.cmp(&bb.3))
        });
        cands.truncate(wdt.max(1));
        beam = cands
            .into_iter()
            .map(|(_, nt, v, np)| (nt, v, np))
            .collect();
        acc.candidate_init += 2 * beam.len() as u64;
    }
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

fn greedy_schema_board(gb: &GreedyBoards, b: usize, p: i64, kind: u8, acc: &mut PwAccount) -> i64 {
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
        acc.charge_push();
    }
    checksum_of(&path, &gb.weights[b], p, acc)
}

fn greedy_bestfirst_board(
    gb: &GreedyBoards,
    b: usize,
    p: i64,
    astar: bool,
    acc: &mut PwAccount,
) -> Option<i64> {
    use std::collections::BinaryHeap;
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
    let mut heap: BinaryHeap<(i64, i64, usize, usize, Vec<usize>)> = BinaryHeap::new();
    acc.init += 16;
    let start = gb.starts[b];
    heap.push((heur[0][start], 0, 0, start, Vec::new()));
    acc.charge_push();
    acc.charge_heap_op(heap.len());
    let mut best_final: Option<(i64, Vec<usize>)> = None;
    let mut expansions = 0usize;
    while let Some((_, total, step, u, path)) = heap.pop() {
        expansions += 1;
        if !astar && expansions > 50_000 {
            break; // declared cap; capped run is not exact
        }
        acc.charge_heap_op(heap.len());
        acc.arith += 1;
        if step == gb.d {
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
        for &(v, r) in &gb.adj[b][step][u] {
            acc.edge += 1;
            let nt = total + r;
            acc.arith += 1;
            let mut np = path.clone();
            acc.candidate_init += 2 * np.len() as u64;
            np.push(v);
            acc.charge_push();
            heap.push((nt + heur[step + 1][v], nt, step + 1, v, np));
            acc.charge_push();
            acc.charge_heap_op(heap.len());
        }
    }
    let (_, path) = best_final?;
    Some(checksum_of(&path, &gb.weights[b], p, acc))
}

fn greedy_branch_bound_board(gb: &GreedyBoards, b: usize, p: i64, acc: &mut PwAccount) -> i64 {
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
    acc.charge_push();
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
            acc.candidate_init += 2 * np.len() as u64;
            np.push(v);
            acc.charge_push();
            stack.push((step + 1, v, total + r, np));
            acc.charge_push();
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
    acc: &mut PwAccount,
) -> i64 {
    let mut beam: Vec<(i64, usize, Vec<usize>)> = (0..gb.w).map(|v| (0, v, Vec::new())).collect();
    acc.candidate_init += 2 * gb.w as u64;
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
                acc.candidate_init += 2 * (np.len() as u64 + 1);
                cands.push((nt, u, np));
                acc.charge_push();
            }
        }
        acc.charge_sort(cands.len());
        cands.sort_by(|a, bb| bb.0.cmp(&a.0).then(a.1.cmp(&bb.1)).then(a.2.cmp(&bb.2)));
        cands.truncate(wdt.max(1));
        beam = cands;
    }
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
    method: GreedyMethod,
    acc: &mut PwAccount,
) -> Option<i64> {
    let (need_adj, need_radj) = match method {
        GreedyMethod::ExactBackwardOnly | GreedyMethod::BackwardBeam(_) => (false, true),
        _ => (true, false),
    };
    let gb = greedy_boards(data, p, k, need_adj, need_radj, acc)?;
    match method {
        GreedyMethod::ExactFwd => greedy_exact(&gb, p, false, acc),
        GreedyMethod::ExactBackwardOnly => greedy_exact(&gb, p, true, acc),
        _ => {
            let mut total = 0i64;
            for b in 0..gb.starts.len() {
                let v = match method {
                    GreedyMethod::Beam { w, h, merge } => {
                        greedy_beam_board(&gb, b, p, w, h, merge, acc)
                    }
                    GreedyMethod::Schema(kind) => greedy_schema_board(&gb, b, p, kind, acc),
                    GreedyMethod::BestFirstCapped => greedy_bestfirst_board(&gb, b, p, false, acc)?,
                    GreedyMethod::AStar => greedy_bestfirst_board(&gb, b, p, true, acc)?,
                    GreedyMethod::BackwardBeam(w) => greedy_backward_beam_board(&gb, b, p, w, acc),
                    GreedyMethod::BranchBoundCapped => greedy_branch_bound_board(&gb, b, p, acc),
                    _ => unreachable!(),
                };
                total = modu(total + v, p);
                acc.arith += 2;
            }
            Some(total)
        }
    }
}

// ---- chain runner ----

fn run_spec(prompt: &str, stats: &PromptStats, solver: PwSolver) -> Option<PwOutcome> {
    let spec = solver.spec();
    let mut acc = PwAccount::default();
    charge_scan(&spec, stats, &mut acc);
    if spec.scan == Scan::None {
        acc.output += "FINAL=0".len() as u64;
        return Some(PwOutcome {
            solver,
            answer: "FINAL=0".into(),
            account: acc,
        });
    }
    // Parse charged here, by the counted parser, for every
    // reading solver (lazy attacks pay the declared skip).
    let stages = parse_prompt_counted(prompt, spec.lazy, &mut acc)?;
    if spec.cheap_all {
        acc.output += "FINAL=0".len() as u64;
        return Some(PwOutcome {
            solver,
            answer: "FINAL=0".into(),
            account: acc,
        });
    }
    let mut vprev = 0i64;
    for st in &stages {
        let k = modu(st.a * vprev + st.b, st.p);
        acc.arith += 3;
        if spec.ablate == Some(st.technique) {
            vprev = 0;
            continue;
        }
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
            StageData::Greedy { .. } => solve_greedy(&st.data, st.p, k, spec.greedy, &mut acc),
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
    Some(PwOutcome {
        solver,
        answer,
        account: acc,
    })
}

/// Run one declared solver on a prompt (parse charged + chain).
pub fn run_solver(prompt: &str, solver: PwSolver) -> Option<PwOutcome> {
    let stats = prompt_stats(prompt);
    run_spec(prompt, &stats, solver)
}

/// Per-task evaluation over the portfolio.
#[derive(Clone, Debug)]
pub struct TaskPw {
    /// All portfolio outcomes.
    pub outcomes: Vec<PwOutcome>,
    /// Minimum work among succeeding portfolio solvers.
    pub min_work_success: Option<u64>,
    /// Cheapest exact solver outcome work.
    pub cheapest_exact_work: Option<u64>,
}

/// Evaluate the portfolio on one task (success vs its ideal).
/// Each solver parses the prompt itself and pays parse work;
/// no parsed stage is shared for free between solvers.
pub fn evaluate_task(task: &CompositeTask) -> Option<TaskPw> {
    let stats = prompt_stats(&task.prompt);
    let mut outcomes = Vec::new();
    for solver in portfolio() {
        outcomes.push(run_spec(&task.prompt, &stats, solver)?);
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
    Some(TaskPw {
        outcomes,
        min_work_success,
        cheapest_exact_work,
    })
}

/// Evaluate red attack solvers on one task.
pub fn evaluate_attacks(task: &CompositeTask) -> Option<Vec<PwOutcome>> {
    let stats = prompt_stats(&task.prompt);
    let mut out = Vec::new();
    for solver in attack_solvers() {
        out.push(run_spec(&task.prompt, &stats, solver)?);
    }
    Some(out)
}

/// Success-vs-work curve over tasks at the given budgets.
pub fn measure_curve(tasks: &[PwTask], budgets: &[u64]) -> Vec<BudgetPoint> {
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
        key_fingerprint, parse_prompt, prompt_leaks, solve_prompt, verify_certificate,
        verify_with_seed,
    };

    const FIXTURE_KEY: u128 = 0x0123_4567_89ab_cdef_0fed_cba9_8765_4321;
    // Measurement key: fingerprint committed in root7/LOCK.md
    // before measurement seeds run; revealed here for rerun.
    const MEASUREMENT_KEY: u128 = 0x726f_6f74_372d_7061_7273_6577_6f72_6b21;

    fn median(mut v: Vec<u64>) -> u64 {
        v.sort_unstable();
        if v.is_empty() {
            0
        } else {
            v[v.len() / 2]
        }
    }

    #[test]
    fn registry_exact_parse_and_determinism() {
        let e = registry_entry();
        assert_eq!(e.id, "agi-parsework-v1");
        assert!(!e.headline_eligible && e.diagnostic_only);
        assert_eq!(e.cli_caller, "none-yet-cli-reserved-elsewhere");
        assert_eq!(portfolio().len(), 43);
        assert_eq!(attack_solvers().len(), 30);
        // No capped solver is named exact; Cramer-fixed is exact.
        assert!(!PwSolver::AttackBestFirstCapped.is_exact());
        assert!(!PwSolver::AttackBranchBoundCapped.is_exact());
        assert!(PwSolver::ExactCramerFixed.is_exact());
        for size in 0..3 {
            for seed in 9100..9110 {
                let task = issue_parsework_task(FIXTURE_KEY, size, seed).expect("task");
                assert_eq!(
                    solve_prompt(&task.task.prompt).as_deref(),
                    Some(task.task.ideal.as_str())
                );
                // Counted parser agrees with composite parser
                // (oracle in test only; solvers pay parse work).
                let mut acc = PwAccount::default();
                let mine = parse_prompt_counted(&task.task.prompt, LazySkip::None, &mut acc)
                    .expect("counted parse");
                let oracle = parse_prompt(&task.task.prompt).expect("oracle parse");
                assert_eq!(mine, oracle, "parser disagreement size{size} seed{seed}");
                assert!(acc.parse > 0, "parse must be charged");
                for solver in portfolio().into_iter().chain(attack_solvers()) {
                    let out = run_solver(&task.task.prompt, solver).expect("run");
                    if solver.is_exact() {
                        assert_eq!(out.answer, task.task.ideal, "{} size{size}", solver.name());
                    }
                    if solver != PwSolver::Constant {
                        assert!(out.account.parse > 0, "parse uncharged {}", solver.name());
                    }
                    // Determinism: identical account on rerun.
                    let out2 = run_solver(&task.task.prompt, solver).expect("rerun");
                    assert_eq!(out.account, out2.account, "variance {}", solver.name());
                    assert_eq!(out.answer, out2.answer);
                }
            }
        }
        // Cramer-fixed exact on a wider dev slice (root-6 bug:
        // singular replaced-column matrix returned failure).
        for size in 0..3 {
            for seed in 9100..9140 {
                let task = issue_parsework_task(FIXTURE_KEY, size, seed).expect("task");
                let out = run_solver(&task.task.prompt, PwSolver::ExactCramerFixed).expect("run");
                assert_eq!(out.answer, task.task.ideal, "cramer size{size} seed{seed}");
            }
        }
        let task = issue_parsework_task(FIXTURE_KEY, 2, 9100).expect("task");
        let hybrid = run_solver(&task.task.prompt, PwSolver::ExactHybrid).expect("run");
        assert!(
            hybrid.account.parse > 10_000,
            "parse {}",
            hybrid.account.parse
        );
        assert!(verify_certificate(FIXTURE_KEY, &task.task));
        assert!(!prompt_leaks(FIXTURE_KEY, &task.task));
        assert!(!verify_with_seed(FIXTURE_KEY, &task.task, 9101));
        println!(
            "measurement key fingerprint {}",
            key_fingerprint(MEASUREMENT_KEY)
        );
    }

    /// Development exploration ONLY: fixture key, dev seeds
    /// 9100..9139 per size. Bars are set from this + root-6 prior
    /// numbers, then locked in root7/LOCK.md before measurement.
    #[test]
    #[ignore = "dev exploration print-only: run explicitly, never counted as pass"]
    fn dev_exploration() {
        for size in 0..3 {
            let tasks = issue_parsework_batch(FIXTURE_KEY, size, 9100, 40);
            let mut mins = Vec::new();
            let mut per_solver: Vec<(String, usize, Vec<u64>, Vec<u64>)> = portfolio()
                .iter()
                .map(|s| (s.name(), 0usize, Vec::new(), Vec::new()))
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
                    per_solver[i].3.push(o.account.parse);
                }
            }
            let curve = curve_from_min_works(&mins, &BUDGETS_PARSEWORK);
            let est = capability_estimate(&curve, 9, 10);
            println!(
                "dev size{size} bytes_med {} cheapest_exact_med {} min_success_med {} estimate90 {:?} monotone {}",
                median(tasks.iter().map(|t| t.task.prompt.len() as u64).collect()),
                median(cheapest_exact),
                median(mins.iter().flatten().copied().collect()),
                est,
                curve_is_monotone(&curve)
            );
            for (name, succ, works, parses) in &per_solver {
                println!(
                    "  {name}: {succ}/40 median_work {} median_parse {}",
                    median(works.clone()),
                    median(parses.clone())
                );
            }
            print!("  curve:");
            for pt in &curve {
                print!(" B{}:{}/{}", pt.budget, pt.successes, pt.total);
            }
            println!();
        }
        let tasks = issue_parsework_batch(FIXTURE_KEY, 2, 9100, 40);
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
    // Locked bars (root7/LOCK.md, written before measurement run;
    // informed by dev fixture seeds 9100..9139 + root-6 numbers).
    const LOW_WORK: [u64; 3] = [40_000, 130_000, 450_000];
    const EST_RANGE: [(u64, u64); 3] = [(40_000, 90_000), (110_000, 250_000), (400_000, 800_000)];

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

    /// Locked measurement: denominator S300+M300+L400 = 1000,
    /// red L300, blind S150+M150+L300 = 600. Any bar failure is
    /// an explicit kill of this root's claim (assert = kill).
    #[test]
    #[ignore = "locked measurement/dev gate: run explicitly with --ignored; measurement bars and headline refusal unchanged, never counted in default denominator"]
    fn locked_parsework_measurement() {
        assert_eq!(
            key_fingerprint(MEASUREMENT_KEY),
            "1600c735719a5f5b0ef82b650cbaa41009a275c63e1457c54e1a6a4d11e24834"
        );
        let key = MEASUREMENT_KEY;
        let sizes = [(0usize, 300usize), (1, 300), (2, 400)];
        let mut honest = 0usize;
        let mut cert = 0usize;
        let mut leak = 0usize;
        let mut forgery = 0usize;
        let mut total_tasks = 0usize;
        let mut estimates = Vec::new();
        for (size, n) in sizes {
            let tasks = issue_parsework_batch(key, size, 50_000, n);
            assert_eq!(tasks.len(), n);
            // Scoring API wiring check on this batch.
            let ideals: Vec<String> = tasks.iter().map(|t| t.task.ideal.clone()).collect();
            let score = score_parsework_batch(key, &tasks, &ideals);
            assert_eq!(score.correct, n, "scoring API size{size}");
            assert_eq!(score.cert_failures, 0);
            let mut mins = Vec::new();
            let mut exact_succ = 0usize;
            let mut exact_total = 0usize;
            let mut cheapest_exact = Vec::new();
            let mut hybrid_works = Vec::new();
            let mut hybrid_parse = Vec::new();
            let mut per_solver: Vec<(String, usize, Vec<u64>)> = portfolio()
                .iter()
                .map(|s| (s.name(), 0usize, Vec::new()))
                .collect();
            for (idx, t) in tasks.iter().enumerate() {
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
                if idx % 100 == 0 {
                    // Determinism spot-check inside measurement.
                    let ev2 = evaluate_task(&t.task).expect("eval2");
                    for (o1, o2) in ev.outcomes.iter().zip(ev2.outcomes.iter()) {
                        assert_eq!(o1.account, o2.account, "variance {}", o1.solver.name());
                    }
                }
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
                    if o.solver == PwSolver::ExactHybrid {
                        hybrid_works.push(o.work());
                        hybrid_parse.push(o.account.parse);
                    }
                }
            }
            let curve = curve_from_min_works(&mins, &BUDGETS_PARSEWORK);
            let est = capability_estimate(&curve, 9, 10);
            estimates.push(est.point);
            let low = mins
                .iter()
                .flatten()
                .filter(|&&w| w <= LOW_WORK[size])
                .count();
            println!(
                "locked size{size} n={n} exact {exact_succ}/{exact_total} cheapest_exact_med {} hybrid_med {} hybrid_parse_med {} low_work(<={}) {low}/{n} estimate90 {:?} monotone {}",
                median(cheapest_exact),
                median(hybrid_works),
                median(hybrid_parse),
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
        assert_eq!(total_tasks, 1000);
        assert_eq!(honest, 1000);
        assert_eq!(cert, 1000);
        assert_eq!(leak, 0);
        assert_eq!(forgery, 0);
        let (s, m, l) = (
            estimates[0].unwrap(),
            estimates[1].unwrap(),
            estimates[2].unwrap(),
        );
        assert!(s < m && m < l, "estimate ordering {s} {m} {l}");
        assert!(l >= 5 * s, "estimate ratio L/S {l}/{s}");

        // RED held-out: fresh L seeds 51000..51299 (300), new
        // solver classes not in the portfolio.
        let red_tasks = issue_parsework_batch(key, 2, 51_000, 300);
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

        // BLIND fresh: S/M seeds 52000..52149, L 52000..52299.
        let mut blind_points = Vec::new();
        for (size, n) in [(0usize, 150usize), (1, 150), (2, 300)] {
            let tasks = issue_parsework_batch(key, size, 52_000, n);
            let mut mins = Vec::new();
            let mut exact_ok = 0usize;
            let mut cramer_ok = 0usize;
            for t in &tasks {
                let ev = evaluate_task(&t.task).expect("eval");
                mins.push(ev.min_work_success);
                for o in &ev.outcomes {
                    if o.solver == PwSolver::ExactHybrid && o.answer == t.task.ideal {
                        exact_ok += 1;
                    }
                    if o.solver == PwSolver::ExactCramerFixed && o.answer == t.task.ideal {
                        cramer_ok += 1;
                    }
                }
            }
            let curve = curve_from_min_works(&mins, &BUDGETS_PARSEWORK);
            let est = capability_estimate(&curve, 9, 10);
            blind_points.push(est.point);
            let low = mins
                .iter()
                .flatten()
                .filter(|&&w| w <= LOW_WORK[size])
                .count();
            println!(
                "blind size{size} n={n} hybrid_exact {exact_ok}/{n} cramer_exact {cramer_ok}/{n} estimate90 {:?} monotone {} low {low}/{n}",
                est,
                curve_is_monotone(&curve)
            );
            assert!(curve_is_monotone(&curve));
            assert_eq!(exact_ok, n);
            assert_eq!(cramer_ok, n);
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
