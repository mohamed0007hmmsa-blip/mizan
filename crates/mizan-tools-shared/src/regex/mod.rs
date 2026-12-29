//! A small backtracking regex engine covering the pattern subset
//! the two Python gates use, with Python `re` semantics:
//! leftmost-first alternation, greedy quantifiers, `^`/`$` (with
//! multiline), `\b`, character classes, capturing/non-capturing
//! groups, inline flags `(?i)` / `(?m:...)`, lookahead and
//! fixed-width lookbehind, case-insensitive matching, and Unicode
//! `\w`/`\s`/`\d` on `str`.
//!
//! This is deliberately not a general `re` replacement: no
//! backreferences, no possessive quantifiers, no variable-width
//! lookbehind (Python also rejects those), no named groups.  Every
//! pattern in check_premise_registry.py / audit_claims.py is inside
//! the supported subset; the differential harness exercises them
//! all against the real tree.

use crate::pytext::{is_py_digit, is_py_space, is_py_word};

/// Publish-tools state-set engine, preserved verbatim because its
/// semantics genuinely differ (see REPORT.md divergence D-RE1..D-RE4).
/// Do not use for new code; use [`Regex`] (gates-b engine) instead.
pub mod publish_state_set;
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Debug, Default)]
pub struct Flags {
    pub ignore_case: bool,
    pub multiline: bool,
    pub dotall: bool,
}
impl Flags {
    pub const I: Flags = Flags {
        ignore_case: true,
        multiline: false,
        dotall: false,
    };
    pub const M: Flags = Flags {
        ignore_case: false,
        multiline: true,
        dotall: false,
    };
}

#[derive(Clone, Debug)]
enum ClassItem {
    Range(char, char),
    Digit(bool),
    Space(bool),
    Word(bool),
}

#[derive(Clone, Debug)]
enum Node {
    Empty,
    Char(char, bool), // char, ignore_case
    Any(bool),        // dotall
    Class {
        negated: bool,
        items: Vec<ClassItem>,
        ignore_case: bool,
    },
    StartText,
    EndText,         // \Z
    StartLine(bool), // ^, multiline
    EndLine(bool),   // $, multiline
    WordBoundary(bool),
    Group(Option<usize>, Box<Node>),
    Alt(Vec<Node>),
    Concat(Vec<Node>),
    Repeat {
        node: Box<Node>,
        min: u32,
        max: Option<u32>,
        greedy: bool,
    },
    LookAhead {
        negated: bool,
        node: Box<Node>,
    },
    LookBehind {
        negated: bool,
        node: Box<Node>,
        width: usize,
    },
}

#[derive(Clone, Debug)]
enum Inst {
    Char(char, bool),
    Any(bool),
    Class {
        negated: bool,
        items: Vec<ClassItem>,
        ignore_case: bool,
    },
    Split(usize, usize),
    Jmp(usize),
    Save(usize),
    Assert(Assert),
    LookAhead {
        negated: bool,
        prog: Rc<Vec<Inst>>,
        groups: usize,
    },
    LookBehind {
        negated: bool,
        prog: Rc<Vec<Inst>>,
        groups: usize,
        width: usize,
    },
    Match,
}

#[derive(Clone, Copy, Debug)]
enum Assert {
    StartText,
    EndText,
    StartLine(bool),
    EndLine(bool),
    WordBoundary(bool),
}

pub struct Regex {
    prog: Vec<Inst>,
    groups: usize,
    /// Internal search prefilters (semantics-preserving): a match
    /// can only start at a line start, and/or with this first
    /// consuming instruction matching the start char.
    line_start_only: bool,
    first: Option<Inst>,
    /// Pure-literal alternatives (no captures): searched by direct
    /// scanning, leftmost-first, exactly as the VM would.
    literals: Option<Vec<Vec<(char, bool)>>>,
    /// Folded possible first chars, when the pattern cannot match
    /// empty and every branch starts with a literal char.
    first_set: Option<FirstSet>,
    /// Loop-head `Split`s (target of a back-edge `Jmp`): the
    /// repetition points where backtracking can revisit the
    /// same (pc, pos) state from many search starts.
    loop_splits: Vec<bool>,
    /// Whether failed loop-split states may be memoised across
    /// search starts (see `prog_failure_cache_info`).
    failure_cacheable: bool,
}

pub struct Match {
    pub start: usize, // char indices into the searched text
    pub end: usize,
    caps: Vec<Option<(usize, usize)>>,
    text: Rc<Vec<char>>,
}

impl Match {
    pub fn group(&self, i: usize) -> Option<String> {
        self.caps
            .get(i)
            .copied()
            .flatten()
            .filter(|(_, b)| *b != usize::MAX)
            .map(|(a, b)| self.text[a..b].iter().collect())
    }
    pub fn as_str(&self) -> String {
        self.text[self.start..self.end].iter().collect()
    }
}

struct Parser {
    chars: Vec<char>,
    pos: usize,
    groups: usize,
}

impl Regex {
    pub fn new(pattern: &str) -> Regex {
        Regex::with_flags(pattern, Flags::default())
    }
    pub fn with_flags(pattern: &str, flags: Flags) -> Regex {
        let mut parser = Parser {
            chars: pattern.chars().collect(),
            pos: 0,
            groups: 0,
        };
        let node = parser.parse_alt(flags);
        assert_eq!(
            parser.pos,
            parser.chars.len(),
            "unsupported regex syntax in {pattern:?} at {}",
            parser.pos
        );
        let mut prog = Vec::new();
        compile(&node, &mut prog);
        prog.push(Inst::Match);
        let line_start_only = matches!(
            prog.first(),
            Some(Inst::Assert(Assert::StartLine(true) | Assert::StartText))
        );
        // Skip zero-width Saves to find a mandatory first consumer.
        let first = prog
            .iter()
            .find(|inst| !matches!(inst, Inst::Save(_)))
            .filter(|inst| matches!(inst, Inst::Char(..) | Inst::Class { .. } | Inst::Any(_)))
            .cloned();
        // The prefilter is only sound if everything before that
        // consumer is zero-width Saves (no Split/Assert/Look).
        let first = if prog
            .iter()
            .take_while(|inst| !matches!(inst, Inst::Char(..) | Inst::Class { .. } | Inst::Any(_)))
            .all(|inst| matches!(inst, Inst::Save(_)))
        {
            first
        } else {
            None
        };
        let literals = literal_alternatives(&node);
        let first_set = if literals.is_some() || nullable(&node) {
            None
        } else {
            first_chars(&node).map(FirstSet::from_set)
        };
        let (failure_cacheable, loop_splits) = prog_failure_cache_info(&prog);
        Regex {
            prog,
            groups: parser.groups,
            line_start_only,
            first,
            literals,
            first_set,
            loop_splits,
            failure_cacheable,
        }
    }

    /// Failure cache for one search, or `None` when
    /// memoisation is unsound for this program (epsilon cycle;
    /// see `prog_failure_cache_info`). There is deliberately
    /// no text-length threshold: the old `text_len > 4096`
    /// gate was a product-reachable cliff (silent-green
    /// rung-6 held-out H-R1) — `audit_claims` applies stat
    /// patterns per line, so a 4096-char digit-run line took
    /// ~8.4 s unmemoised while 4097 chars took ~3 ms. The
    /// soundness argument never depended on length, and the
    /// cost on short texts is one small-buffer lookup per
    /// loop-split visit plus a join frame, with no allocation
    /// (see `FailSet`; patterns without a loop split are not
    /// cacheable and pay nothing). Always-on removes the
    /// cliff at every length instead of relocating it: even
    /// a 64-char threshold would leave `.*.*.*b` at ~0.4 s
    /// unmemoised just below it.
    fn cache_for<'a>(&'a self, set: &'a mut FailSet) -> Option<FailCache<'a>> {
        if self.failure_cacheable {
            Some(FailCache {
                set,
                loop_splits: &self.loop_splits,
            })
        } else {
            None
        }
    }

    fn run_at(
        &self,
        text: &Rc<Vec<char>>,
        start: usize,
        cache: Option<FailCache>,
    ) -> Option<Match> {
        // Empty caps when there are no groups: Save resizes, and
        // the common search path avoids an allocation per position.
        let caps = if self.groups == 0 {
            Vec::new()
        } else {
            vec![None; self.groups + 1]
        };
        let visited = Vec::new();
        let (end, mut caps) = run(&self.prog, 0, text, start, caps, &visited, cache)?;
        if caps.is_empty() {
            caps.push(None);
        }
        caps[0] = Some((start, end));
        Some(Match {
            start,
            end,
            caps,
            text: text.clone(),
        })
    }

    /// Python `pattern.search(text)`.
    pub fn search(&self, text: &str) -> Option<Match> {
        let chars: Rc<Vec<char>> = Rc::new(text.chars().collect());
        self.search_chars(&chars, 0)
    }
    pub fn search_chars(&self, text: &Rc<Vec<char>>, from: usize) -> Option<Match> {
        if let Some(literals) = &self.literals {
            let firsts: Vec<char> = literals
                .iter()
                .filter_map(|lit| lit.first().map(|(c, _)| fold_char(*c)))
                .collect();
            for start in from..=text.len() {
                if start < text.len() && !firsts.contains(&fold_char(text[start])) {
                    continue;
                }
                for lit in literals {
                    if start + lit.len() <= text.len()
                        && lit
                            .iter()
                            .enumerate()
                            .all(|(i, (c, icase))| char_eq(text[start + i], *c, *icase))
                    {
                        let mut caps = vec![None; self.groups + 1];
                        caps[0] = Some((start, start + lit.len()));
                        return Some(Match {
                            start,
                            end: start + lit.len(),
                            caps,
                            text: text.clone(),
                        });
                    }
                }
            }
            return None;
        }
        let mut cache_set = FailSet::default();
        for start in from..=text.len() {
            if let Some(set) = &self.first_set {
                if start >= text.len() || !set.contains(fold_char(text[start])) {
                    continue;
                }
            }
            if self.line_start_only
                && !(start == 0 || text.get(start.wrapping_sub(1)) == Some(&'\n'))
            {
                continue;
            }
            if let Some(first) = &self.first {
                if start >= text.len() {
                    continue;
                }
                let c = text[start];
                let ok = match first {
                    Inst::Char(want, icase) => char_eq(c, *want, *icase),
                    Inst::Any(dotall) => *dotall || c != '\n',
                    Inst::Class {
                        negated,
                        items,
                        ignore_case,
                    } => class_matches(items, *negated, c, *ignore_case),
                    _ => true,
                };
                if !ok {
                    continue;
                }
            }
            let cache = self.cache_for(&mut cache_set);
            if let Some(m) = self.run_at(text, start, cache) {
                return Some(m);
            }
        }
        None
    }
    pub fn is_match(&self, text: &str) -> bool {
        self.search(text).is_some()
    }
    pub fn is_match_chars(&self, text: &Rc<Vec<char>>) -> bool {
        self.search_chars(text, 0).is_some()
    }
    pub fn match_at_start_chars(&self, text: &Rc<Vec<char>>) -> Option<Match> {
        let mut cache_set = FailSet::default();
        let cache = self.cache_for(&mut cache_set);
        self.run_at(text, 0, cache)
    }
    pub fn find_iter_chars(&self, text: &Rc<Vec<char>>) -> Vec<Match> {
        let mut out = Vec::new();
        let mut from = 0usize;
        while from <= text.len() {
            let Some(m) = self.search_chars(text, from) else {
                break;
            };
            from = if m.end > m.start { m.end } else { m.end + 1 };
            out.push(m);
        }
        out
    }
    /// Python `pattern.match(text)` (anchored at 0, not full).
    pub fn match_at_start(&self, text: &str) -> Option<Match> {
        let chars: Rc<Vec<char>> = Rc::new(text.chars().collect());
        let mut cache_set = FailSet::default();
        let cache = self.cache_for(&mut cache_set);
        self.run_at(&chars, 0, cache)
    }
    /// Python `pattern.fullmatch(text)`.
    pub fn fullmatch(&self, text: &str) -> Option<Match> {
        let chars: Rc<Vec<char>> = Rc::new(text.chars().collect());
        let mut cache_set = FailSet::default();
        let cache = self.cache_for(&mut cache_set);
        let m = self.run_at(&chars, 0, cache)?;
        if m.end == chars.len() {
            Some(m)
        } else {
            None
        }
    }
    /// Python `pattern.finditer(text)`: non-overlapping, leftmost.
    /// Empty matches advance by one char (the gates' patterns never
    /// match empty in the positions they are used).
    pub fn find_iter(&self, text: &str) -> Vec<Match> {
        let chars: Rc<Vec<char>> = Rc::new(text.chars().collect());
        let mut out = Vec::new();
        let mut from = 0usize;
        while from <= chars.len() {
            let Some(m) = self.search_chars(&chars, from) else {
                break;
            };
            from = if m.end > m.start { m.end } else { m.end + 1 };
            out.push(m);
        }
        out
    }
    pub fn for_each_match_chars<F: FnMut(Match)>(&self, text: &Rc<Vec<char>>, mut f: F) {
        let mut from = 0usize;
        while from <= text.len() {
            let Some(m) = self.search_chars(text, from) else {
                break;
            };
            from = if m.end > m.start { m.end } else { m.end + 1 };
            f(m);
        }
    }
    pub fn find_count(&self, text: &str) -> usize {
        self.find_iter(text).len()
    }
}

type Caps = Vec<Option<(usize, usize)>>;

/// Memoised failed loop-split states for one search over one
/// text.  Sound only when `prog_failure_cache_info` allows it:
/// this engine has no backreferences, so whether the rest of
/// the program can match from (pc, pos) never depends on the
/// captures recorded so far; assertions and lookarounds depend
/// only on pos and text.  The one context that could change
/// the answer is the epsilon-loop guard (`visited`): a state
/// that failed because the guard blocked an epsilon cycle
/// might succeed with a different guard set.  Memoisation is
/// therefore enabled only when the program's epsilon graph
/// (Split/Jmp/Save/Assert/Look edges, i.e. transitions that
/// consume nothing) is acyclic, which proves the guard can
/// never block: revisiting an epsilon pc without consuming
/// would be a cycle in that graph.  Initial `visited` is
/// always empty at every `run` entry (search start or
/// lookaround).  Only loop-head splits are memoised: those
/// are the repetition states a search revisits from many
/// starts (e.g. `[\d,]*` over a 62,060-char digit run in
/// the product tree made plain backtracking quadratic in
/// the run length, on top of the stack overflow).
struct FailCache<'a> {
    set: &'a mut FailSet,
    loop_splits: &'a [bool],
}

/// Failure-cache set: inline small buffer, spilling to a
/// hash set. Always-on memoisation (H-R1) puts a lookup on
/// every loop-split visit, including short texts, where the
/// first insert would otherwise allocate a hash table per
/// search (measured: that allocation, not the hashing, was
/// the visible short-text cost). Short searches record only
/// a handful of failures, so they stay in the inline buffer
/// with a linear scan and never allocate; long searches
/// spill once and get O(1) lookups. The hash set uses a
/// fast non-cryptographic hasher: keys are internal
/// `(pc, pos)` integer pairs, never attacker-chosen strings,
/// so hash-flooding resistance is not needed here. This is
/// the rustc-hash FxHash multiply-rotate scheme, implemented
/// locally to stay std-only.
struct FailSet {
    small: [(usize, usize); 16],
    small_len: usize,
    large:
        Option<std::collections::HashSet<(usize, usize), std::hash::BuildHasherDefault<FxHasher>>>,
}

impl Default for FailSet {
    fn default() -> Self {
        FailSet {
            small: [(0, 0); 16],
            small_len: 0,
            large: None,
        }
    }
}

impl FailSet {
    fn contains(&self, key: &(usize, usize)) -> bool {
        match &self.large {
            Some(set) => set.contains(key),
            None => self.small[..self.small_len].contains(key),
        }
    }
    fn insert(&mut self, key: (usize, usize)) {
        if let Some(set) = &mut self.large {
            set.insert(key);
        } else if self.small_len < self.small.len() {
            if !self.small[..self.small_len].contains(&key) {
                self.small[self.small_len] = key;
                self.small_len += 1;
            }
        } else {
            let mut set: std::collections::HashSet<
                (usize, usize),
                std::hash::BuildHasherDefault<FxHasher>,
            > = self.small.iter().copied().collect();
            set.insert(key);
            self.large = Some(set);
        }
    }
}

#[derive(Default)]
struct FxHasher {
    hash: u64,
}

impl FxHasher {
    fn add(&mut self, word: u64) {
        // FxHash constant (golden-ratio derived, as in rustc-hash).
        self.hash = (self.hash.rotate_left(5) ^ word).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
    }
}

impl std::hash::Hasher for FxHasher {
    fn finish(&self) -> u64 {
        self.hash
    }
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut buf = [0u8; 8];
            buf[..chunk.len()].copy_from_slice(chunk);
            self.add(u64::from_le_bytes(buf));
        }
    }
    fn write_usize(&mut self, n: usize) {
        self.add(n as u64);
    }
    fn write_u64(&mut self, n: u64) {
        self.add(n);
    }
}

/// (memoisation sound?, per-pc loop-head-split flags)
fn prog_failure_cache_info(prog: &[Inst]) -> (bool, Vec<bool>) {
    let mut loop_splits = vec![false; prog.len()];
    for inst in prog {
        if let Inst::Jmp(target) = inst {
            if matches!(prog.get(*target), Some(Inst::Split(..))) {
                loop_splits[*target] = true;
            }
        }
    }
    // Iterative DFS cycle check on the epsilon graph.
    #[derive(Clone, Copy, PartialEq)]
    enum Mark {
        Open,
        Done,
    }
    let mut marks: Vec<Option<Mark>> = vec![None; prog.len()];
    let epsilon_edges = |pc: usize| -> Vec<usize> {
        match &prog[pc] {
            Inst::Split(a, b) => vec![*a, *b],
            Inst::Jmp(target) => vec![*target],
            Inst::Save(_) | Inst::Assert(_) | Inst::LookAhead { .. } | Inst::LookBehind { .. } => {
                vec![pc + 1]
            }
            Inst::Char(..) | Inst::Any(_) | Inst::Class { .. } | Inst::Match => Vec::new(),
        }
    };
    for root in 0..prog.len() {
        if marks[root].is_some() {
            continue;
        }
        // (pc, next edge index)
        let mut stack: Vec<(usize, usize)> = vec![(root, 0)];
        marks[root] = Some(Mark::Open);
        while let Some(&(pc, edge)) = stack.last() {
            let edges = epsilon_edges(pc);
            if edge >= edges.len() {
                marks[pc] = Some(Mark::Done);
                stack.pop();
                continue;
            }
            stack.last_mut().unwrap().1 += 1;
            let next = edges[edge];
            if next >= prog.len() {
                continue;
            }
            match marks[next] {
                Some(Mark::Open) => return (false, loop_splits),
                Some(Mark::Done) => {}
                None => {
                    marks[next] = Some(Mark::Open);
                    stack.push((next, 0));
                }
            }
        }
    }
    (loop_splits.iter().any(|b| *b), loop_splits)
}

fn run(
    prog: &[Inst],
    mut pc: usize,
    text: &[char],
    mut pos: usize,
    mut caps: Caps,
    visited: &[(usize, usize)],
    mut cache: Option<FailCache>,
) -> Option<(usize, Caps)> {
    // Iterative backtracking VM with an explicit heap stack.
    //
    // This used to recurse on every `Split`, so call-stack depth
    // grew with the number of repetitions consumed (`.*`,
    // `[\d,]*`, `\s*`, ... over a long line).  That overflowed
    // the main-thread stack in `audit_claims --write-facts` on
    // the product tree (single lines up to ~800k chars;
    // silent-green rung 6).  The explicit stack below is an
    // exact simulation of the recursive version: a `Split`
    // pushes its second branch (with snapshots of caps and the
    // epsilon-loop guard) and takes the first branch; any
    // failure pops the most recent pushed branch.  Leftmost-
    // first order, greediness, captures and guard semantics are
    // unchanged; only the depth bound moves from call stack to
    // heap.  Lookahead/lookbehind still call `run` recursively,
    // but that depth is bounded by lookaround nesting in the
    // pattern, never by text length.
    enum Frame {
        /// Second branch of a `Split`, to try on failure.
        Branch {
            pc: usize,
            pos: usize,
            caps: Caps,
            visited: Vec<(usize, usize)>,
        },
        /// Marker below a memoised loop-split's branch frame:
        /// popped only when both branches failed, recording
        /// the split state as failed in the cache.
        Join { pc: usize, pos: usize },
    }
    // Epsilon-loop guard: (pc, pos) pairs seen since the last
    // consumed char on this path.  Prevents `(?:)*`-style hangs.
    let mut visited: Vec<(usize, usize)> = visited.to_vec();
    let mut stack: Vec<Frame> = Vec::new();
    loop {
        let failed = match &prog[pc] {
            Inst::Match => return Some((pos, caps)),
            Inst::Char(c, icase) => {
                if pos < text.len() && char_eq(text[pos], *c, *icase) {
                    pos += 1;
                    pc += 1;
                    visited.clear();
                    false
                } else {
                    true
                }
            }
            Inst::Any(dotall) => {
                if pos < text.len() && (*dotall || text[pos] != '\n') {
                    pos += 1;
                    pc += 1;
                    visited.clear();
                    false
                } else {
                    true
                }
            }
            Inst::Class {
                negated,
                items,
                ignore_case,
            } => {
                if pos < text.len() && class_matches(items, *negated, text[pos], *ignore_case) {
                    pos += 1;
                    pc += 1;
                    visited.clear();
                    false
                } else {
                    true
                }
            }
            Inst::Split(a, b) => {
                let (a, b) = (*a, *b);
                let memoised = cache
                    .as_ref()
                    .is_some_and(|c| c.loop_splits.get(pc).copied().unwrap_or(false));
                if visited.contains(&(pc, pos)) {
                    true
                } else if memoised && cache.as_ref().is_some_and(|c| c.set.contains(&(pc, pos))) {
                    // Known-failed repetition state: prune.
                    true
                } else {
                    visited.push((pc, pos));
                    if memoised {
                        stack.push(Frame::Join { pc, pos });
                    }
                    stack.push(Frame::Branch {
                        pc: b,
                        pos,
                        caps: caps.clone(),
                        visited: visited.clone(),
                    });
                    pc = a;
                    false
                }
            }
            Inst::Jmp(target) => {
                let target = *target;
                if visited.contains(&(pc, pos)) {
                    true
                } else {
                    visited.push((pc, pos));
                    pc = target;
                    false
                }
            }
            Inst::Save(slot) => {
                let slot = *slot;
                if visited.contains(&(pc, pos)) {
                    true
                } else {
                    visited.push((pc, pos));
                    // Slots are 2*group (start) and 2*group+1 (end).
                    let group = slot / 2;
                    if group >= caps.len() {
                        caps.resize(group + 1, None);
                    }
                    if slot % 2 == 0 {
                        caps[group] = Some((pos, usize::MAX));
                    } else if let Some((start, _)) = caps[group] {
                        caps[group] = Some((start, pos));
                    }
                    pc += 1;
                    false
                }
            }
            Inst::Assert(kind) => {
                let kind = *kind;
                if visited.contains(&(pc, pos)) {
                    true
                } else {
                    visited.push((pc, pos));
                    if assert_ok(kind, text, pos) {
                        pc += 1;
                        false
                    } else {
                        true
                    }
                }
            }
            Inst::LookAhead {
                negated,
                prog: sub,
                groups,
            } => {
                let (negated, groups) = (*negated, *groups);
                if visited.contains(&(pc, pos)) {
                    true
                } else {
                    visited.push((pc, pos));
                    let sub_caps = vec![None; groups + 1];
                    // No length threshold here either (H-R1);
                    // the sub-cache is still fresh per search
                    // start, so lookahead-miss blowup across
                    // starts (rung-6 H-R4) is NOT fixed by this.
                    let (sub_cacheable, sub_loop_splits) = prog_failure_cache_info(sub);
                    let mut sub_set = FailSet::default();
                    let sub_cache = if sub_cacheable {
                        Some(FailCache {
                            set: &mut sub_set,
                            loop_splits: &sub_loop_splits,
                        })
                    } else {
                        None
                    };
                    let found = run(sub, 0, text, pos, sub_caps, &[], sub_cache);
                    // Captures inside a positive lookahead are kept by
                    // Python; none of the gates' patterns capture there.
                    if found.is_some() == negated {
                        true
                    } else {
                        pc += 1;
                        false
                    }
                }
            }
            Inst::LookBehind {
                negated,
                prog: sub,
                groups,
                width,
            } => {
                let (negated, groups, width) = (*negated, *groups, *width);
                if visited.contains(&(pc, pos)) {
                    true
                } else {
                    visited.push((pc, pos));
                    let found = if pos >= width {
                        let sub_caps = vec![None; groups + 1];
                        let (sub_cacheable, sub_loop_splits) = prog_failure_cache_info(sub);
                        let mut sub_set = FailSet::default();
                        let sub_cache = if sub_cacheable {
                            Some(FailCache {
                                set: &mut sub_set,
                                loop_splits: &sub_loop_splits,
                            })
                        } else {
                            None
                        };
                        match run(sub, 0, text, pos - width, sub_caps, &[], sub_cache) {
                            Some((end, _)) if end == pos => Some(()),
                            _ => None,
                        }
                    } else {
                        None
                    };
                    if found.is_some() == negated {
                        true
                    } else {
                        pc += 1;
                        false
                    }
                }
            }
        };
        if failed {
            loop {
                match stack.pop() {
                    Some(Frame::Branch {
                        pc: branch_pc,
                        pos: branch_pos,
                        caps: branch_caps,
                        visited: branch_visited,
                    }) => {
                        pc = branch_pc;
                        pos = branch_pos;
                        caps = branch_caps;
                        visited = branch_visited;
                        break;
                    }
                    Some(Frame::Join {
                        pc: join_pc,
                        pos: join_pos,
                    }) => {
                        // Both branches of this loop-split
                        // failed: memoise and keep failing.
                        if let Some(c) = cache.as_mut() {
                            c.set.insert((join_pc, join_pos));
                        }
                    }
                    None => return None,
                }
            }
        }
    }
}

fn assert_ok(kind: Assert, text: &[char], pos: usize) -> bool {
    match kind {
        Assert::StartText => pos == 0,
        Assert::EndText => pos == text.len(),
        Assert::StartLine(multiline) => pos == 0 || (multiline && text[pos - 1] == '\n'),
        Assert::EndLine(multiline) => {
            pos == text.len()
                || (multiline && text[pos] == '\n')
                || (pos + 1 == text.len() && text[pos] == '\n')
        }
        Assert::WordBoundary(want) => {
            let before = pos > 0 && is_py_word(text[pos - 1]);
            let after = pos < text.len() && is_py_word(text[pos]);
            (before != after) == want
        }
    }
}

fn char_eq(a: char, b: char, ignore_case: bool) -> bool {
    if a == b {
        return true;
    }
    if !ignore_case {
        return false;
    }
    // Python re IGNORECASE: Unicode simple case folding, plus the
    // four special characters İ ı ſ K (fold_char handles them).
    fold_char(a) == fold_char(b)
}

fn class_matches(items: &[ClassItem], negated: bool, c: char, ignore_case: bool) -> bool {
    let mut hit = items.iter().any(|item| match item {
        ClassItem::Range(lo, hi) => {
            (*lo <= c && c <= *hi)
                || (ignore_case
                    && c.to_lowercase()
                        .chain(c.to_uppercase())
                        .any(|v| *lo <= v && v <= *hi))
        }
        ClassItem::Digit(want) => is_py_digit(c) == *want,
        ClassItem::Space(want) => is_py_space(c) == *want,
        ClassItem::Word(want) => is_py_word(c) == *want,
    });
    if negated {
        hit = !hit;
    }
    hit
}

struct FirstSet {
    ascii: [bool; 128],
    other: Vec<char>,
}
impl FirstSet {
    fn from_set(set: std::collections::HashSet<char>) -> FirstSet {
        let mut ascii = [false; 128];
        let mut other = Vec::new();
        for c in set {
            if (c as u32) < 128 {
                ascii[c as usize] = true;
            } else {
                other.push(c);
            }
        }
        FirstSet { ascii, other }
    }
    fn contains(&self, c: char) -> bool {
        if (c as u32) < 128 {
            self.ascii[c as usize]
        } else {
            self.other.contains(&c)
        }
    }
}

fn fold_char(c: char) -> char {
    if c.is_ascii() {
        return c.to_ascii_lowercase();
    }
    match c {
        '\u{130}' | '\u{131}' => 'i',
        '\u{17f}' => 's',
        '\u{212a}' => 'k',
        c => c.to_lowercase().next().unwrap_or(c),
    }
}

fn nullable(node: &Node) -> bool {
    match node {
        Node::Empty
        | Node::StartText
        | Node::EndText
        | Node::StartLine(_)
        | Node::EndLine(_)
        | Node::WordBoundary(_)
        | Node::LookAhead { .. }
        | Node::LookBehind { .. } => true,
        Node::Char(..) | Node::Any(_) | Node::Class { .. } => false,
        Node::Group(_, inner) => nullable(inner),
        Node::Alt(branches) => branches.iter().any(nullable),
        Node::Concat(items) => items.iter().all(nullable),
        Node::Repeat { node, min, .. } => *min == 0 || nullable(node),
    }
}

fn first_chars(node: &Node) -> Option<std::collections::HashSet<char>> {
    match node {
        Node::Char(c, _) => Some([fold_char(*c)].into_iter().collect()),
        Node::Group(_, inner) => first_chars(inner),
        Node::Alt(branches) => {
            let mut set = std::collections::HashSet::new();
            for branch in branches {
                set.extend(first_chars(branch)?);
            }
            Some(set)
        }
        Node::Concat(items) => {
            let mut set = std::collections::HashSet::new();
            for item in items {
                set.extend(first_chars(item)?);
                if !nullable(item) {
                    return Some(set);
                }
            }
            Some(set)
        }
        Node::Repeat { node, min, .. } if *min > 0 => first_chars(node),
        // Zero-width assertions: the first consumed char comes from
        // whatever follows (handled by Concat); alone, no consumer.
        Node::StartText
        | Node::EndText
        | Node::StartLine(_)
        | Node::EndLine(_)
        | Node::WordBoundary(_)
        | Node::LookAhead { .. }
        | Node::LookBehind { .. }
        | Node::Empty => Some(std::collections::HashSet::new()),
        _ => None,
    }
}

fn literal_of(node: &Node) -> Option<Vec<(char, bool)>> {
    match node {
        Node::Char(c, icase) => Some(vec![(*c, *icase)]),
        Node::Group(None, inner) => literal_of(inner),
        Node::Concat(items) => {
            let mut out = Vec::new();
            for item in items {
                out.extend(literal_of(item)?);
            }
            Some(out)
        }
        Node::Empty => Some(Vec::new()),
        _ => None,
    }
}

fn literal_alternatives(node: &Node) -> Option<Vec<Vec<(char, bool)>>> {
    let branches: Vec<Vec<(char, bool)>> = match node {
        Node::Alt(branches) => branches.iter().map(literal_of).collect::<Option<_>>()?,
        other => vec![literal_of(other)?],
    };
    if branches.iter().any(|b| b.is_empty()) {
        return None;
    }
    Some(branches)
}

// ------------------------------------------------------------- compile
fn compile(node: &Node, prog: &mut Vec<Inst>) {
    match node {
        Node::Empty => {}
        Node::Char(c, icase) => prog.push(Inst::Char(*c, *icase)),
        Node::Any(dotall) => prog.push(Inst::Any(*dotall)),
        Node::Class {
            negated,
            items,
            ignore_case,
        } => prog.push(Inst::Class {
            negated: *negated,
            items: items.clone(),
            ignore_case: *ignore_case,
        }),
        Node::StartText => prog.push(Inst::Assert(Assert::StartText)),
        Node::EndText => prog.push(Inst::Assert(Assert::EndText)),
        Node::StartLine(m) => prog.push(Inst::Assert(Assert::StartLine(*m))),
        Node::EndLine(m) => prog.push(Inst::Assert(Assert::EndLine(*m))),
        Node::WordBoundary(w) => prog.push(Inst::Assert(Assert::WordBoundary(*w))),
        Node::Group(None, inner) => compile(inner, prog),
        Node::Group(Some(_), inner) => {
            // Captures are handled by SaveStart/SaveEnd expansion in
            // compile_group; see below.
            compile_group(node, prog);
            let _ = inner;
        }
        Node::Alt(branches) => {
            // Split(b1, rest); b1; Jmp(end); rest...
            let mut jmp_fixups = Vec::new();
            for (i, branch) in branches.iter().enumerate() {
                if i + 1 == branches.len() {
                    compile(branch, prog);
                } else {
                    let split_pc = prog.len();
                    prog.push(Inst::Split(split_pc + 1, usize::MAX));
                    compile(branch, prog);
                    jmp_fixups.push(prog.len());
                    prog.push(Inst::Jmp(usize::MAX));
                    let next = prog.len();
                    if let Inst::Split(_, b) = &mut prog[split_pc] {
                        *b = next;
                    }
                }
            }
            let end = prog.len();
            for pc in jmp_fixups {
                if let Inst::Jmp(t) = &mut prog[pc] {
                    *t = end;
                }
            }
        }
        Node::Concat(items) => {
            for item in items {
                compile(item, prog);
            }
        }
        Node::Repeat {
            node: inner,
            min,
            max,
            greedy,
        } => {
            for _ in 0..*min {
                compile(inner, prog);
            }
            match max {
                None => {
                    // Mandatory copies already emitted; a star over
                    // one more copy gives {min,} (a+ = a a*).
                    let split_pc = prog.len();
                    prog.push(Inst::Split(usize::MAX, usize::MAX));
                    let body = prog.len();
                    compile(inner, prog);
                    prog.push(Inst::Jmp(split_pc));
                    let exit = prog.len();
                    prog[split_pc] = if *greedy {
                        Inst::Split(body, exit)
                    } else {
                        Inst::Split(exit, body)
                    };
                }
                Some(max) => {
                    // (max-min) optional copies.  Sequential greedy
                    // optionals backtrack to the longest total first,
                    // matching {m,n} for the gates' patterns.
                    let extra = max.saturating_sub(*min);
                    let mut splits = Vec::new();
                    for _ in 0..extra {
                        let split_pc = prog.len();
                        prog.push(Inst::Split(usize::MAX, usize::MAX));
                        splits.push((split_pc, prog.len()));
                        compile(inner, prog);
                    }
                    let exit = prog.len();
                    for (split_pc, body) in splits {
                        prog[split_pc] = if *greedy {
                            Inst::Split(body, exit)
                        } else {
                            Inst::Split(exit, body)
                        };
                    }
                }
            }
        }
        Node::LookAhead { negated, node } => {
            let mut sub = Vec::new();
            compile(node, &mut sub);
            sub.push(Inst::Match);
            prog.push(Inst::LookAhead {
                negated: *negated,
                prog: Rc::new(sub),
                groups: max_group(node),
            });
        }
        Node::LookBehind {
            negated,
            node,
            width,
        } => {
            let mut sub = Vec::new();
            compile(node, &mut sub);
            sub.push(Inst::Match);
            prog.push(Inst::LookBehind {
                negated: *negated,
                prog: Rc::new(sub),
                groups: max_group(node),
                width: *width,
            });
        }
    }
}

fn max_group(node: &Node) -> usize {
    match node {
        Node::Group(Some(i), inner) => (*i).max(max_group(inner)),
        Node::Group(None, inner) => max_group(inner),
        Node::Alt(bs) | Node::Concat(bs) => bs.iter().map(max_group).max().unwrap_or(0),
        Node::Repeat { node, .. } => max_group(node),
        Node::LookAhead { node, .. } | Node::LookBehind { node, .. } => max_group(node),
        _ => 0,
    }
}

// Capturing groups need start/end saves.  Inst::Save carries
// 2*group (start) or 2*group+1 (end); run() interprets them.
// (Kept as a separate fn so compile() stays readable.)
fn compile_group(node: &Node, prog: &mut Vec<Inst>) {
    if let Node::Group(Some(i), inner) = node {
        prog.push(Inst::Save(2 * i));
        compile(inner, prog);
        prog.push(Inst::Save(2 * i + 1));
    }
}

// -------------------------------------------------------------- parser
impl Parser {
    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).copied()
    }
    fn bump(&mut self) -> Option<char> {
        let c = self.peek();
        if c.is_some() {
            self.pos += 1;
        }
        c
    }
    fn eat(&mut self, c: char) -> bool {
        if self.peek() == Some(c) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn parse_alt(&mut self, flags: Flags) -> Node {
        let mut branches = vec![self.parse_concat(flags)];
        while self.eat('|') {
            branches.push(self.parse_concat(flags));
        }
        if branches.len() == 1 {
            branches.pop().unwrap()
        } else {
            Node::Alt(branches)
        }
    }

    fn parse_concat(&mut self, mut flags: Flags) -> Node {
        let mut items = Vec::new();
        while let Some(c) = self.peek() {
            if c == '|' || c == ')' {
                break;
            }
            // Inline flag directive (?i) applies to the rest.
            if c == '(' && self.chars.get(self.pos + 1) == Some(&'?') && self.inline_flags_ahead() {
                flags = self.parse_inline_flags(flags);
                continue;
            }
            let atom = self.parse_atom(flags);
            items.push(self.parse_quantifier(atom));
        }
        match items.len() {
            0 => Node::Empty,
            1 => items.pop().unwrap(),
            _ => Node::Concat(items),
        }
    }

    fn inline_flags_ahead(&self) -> bool {
        // (?imsx-imsx) with a closing paren (not (?imsx:...)).
        let mut i = self.pos + 2;
        while i < self.chars.len()
            && matches!(self.chars[i], 'i' | 'm' | 's' | 'x' | 'a' | 'u' | '-')
        {
            i += 1;
        }
        i > self.pos + 2 && self.chars.get(i) == Some(&')')
    }

    fn parse_inline_flags(&mut self, mut flags: Flags) -> Flags {
        self.pos += 2; // (?
        let mut negate = false;
        while let Some(c) = self.bump() {
            match c {
                ')' => break,
                '-' => negate = true,
                'i' => flags.ignore_case = !negate,
                'm' => flags.multiline = !negate,
                's' => flags.dotall = !negate,
                _ => {}
            }
        }
        flags
    }

    fn parse_quantifier(&mut self, atom: Node) -> Node {
        let (min, max) = match self.peek() {
            Some('*') => {
                self.pos += 1;
                (0, None)
            }
            Some('+') => {
                self.pos += 1;
                (1, None)
            }
            Some('?') => {
                self.pos += 1;
                (0, Some(1))
            }
            Some('{') => {
                // {m} {m,} {m,n}; a malformed brace is a literal in
                // Python re, but no gate pattern relies on that.
                let save = self.pos;
                self.pos += 1;
                let mut min_s = String::new();
                while self.peek().is_some_and(|c| c.is_ascii_digit()) {
                    min_s.push(self.bump().unwrap());
                }
                if self.eat('}') && !min_s.is_empty() {
                    let n: u32 = min_s.parse().unwrap();
                    (n, Some(n))
                } else if self.eat(',') {
                    let mut max_s = String::new();
                    while self.peek().is_some_and(|c| c.is_ascii_digit()) {
                        max_s.push(self.bump().unwrap());
                    }
                    if self.eat('}') {
                        let min: u32 = if min_s.is_empty() {
                            0
                        } else {
                            min_s.parse().unwrap()
                        };
                        let max = if max_s.is_empty() {
                            None
                        } else {
                            Some(max_s.parse().unwrap())
                        };
                        (min, max)
                    } else {
                        self.pos = save;
                        return atom;
                    }
                } else {
                    self.pos = save;
                    return atom;
                }
            }
            _ => return atom,
        };
        let greedy = !self.eat('?');
        // Possessive marker: treated as greedy (declared limit).
        let _ = self.eat('+');
        Node::Repeat {
            node: Box::new(atom),
            min,
            max,
            greedy,
        }
    }

    fn parse_atom(&mut self, flags: Flags) -> Node {
        match self.bump() {
            Some('(') => self.parse_group(flags),
            Some('[') => self.parse_class(flags),
            Some('.') => Node::Any(flags.dotall),
            Some('^') => Node::StartLine(flags.multiline),
            Some('$') => Node::EndLine(flags.multiline),
            Some('\\') => self.parse_escape(flags, false),
            Some(c) => Node::Char(c, flags.ignore_case),
            None => Node::Empty,
        }
    }

    fn parse_group(&mut self, flags: Flags) -> Node {
        if self.eat('?') {
            match self.peek() {
                Some(':') => {
                    self.pos += 1;
                    let inner = self.parse_alt(flags);
                    self.expect_close();
                    Node::Group(None, Box::new(inner))
                }
                Some('=') => {
                    self.pos += 1;
                    let inner = self.parse_alt(flags);
                    self.expect_close();
                    Node::LookAhead {
                        negated: false,
                        node: Box::new(inner),
                    }
                }
                Some('!') => {
                    self.pos += 1;
                    let inner = self.parse_alt(flags);
                    self.expect_close();
                    Node::LookAhead {
                        negated: true,
                        node: Box::new(inner),
                    }
                }
                Some('<') => {
                    self.pos += 1;
                    let negated = if self.eat('=') {
                        false
                    } else if self.eat('!') {
                        true
                    } else {
                        panic!("unsupported (?< group in regex");
                    };
                    let inner = self.parse_alt(flags);
                    self.expect_close();
                    let width = fixed_width(&inner)
                        .expect("variable-width lookbehind is unsupported (Python rejects it too)");
                    Node::LookBehind {
                        negated,
                        node: Box::new(inner),
                        width,
                    }
                }
                Some('i' | 'm' | 's' | 'x' | 'a' | 'u' | '-') => {
                    // (?flags:...) scoped group.
                    let mut scoped = flags;
                    let mut negate = false;
                    while let Some(c) = self.bump() {
                        match c {
                            ':' => break,
                            '-' => negate = true,
                            'i' => scoped.ignore_case = !negate,
                            'm' => scoped.multiline = !negate,
                            's' => scoped.dotall = !negate,
                            _ => {}
                        }
                    }
                    let inner = self.parse_alt(scoped);
                    self.expect_close();
                    Node::Group(None, Box::new(inner))
                }
                other => panic!("unsupported group (?{other:?} in regex"),
            }
        } else {
            self.groups += 1;
            let index = self.groups;
            let inner = self.parse_alt(flags);
            self.expect_close();
            Node::Group(Some(index), Box::new(inner))
        }
    }

    fn expect_close(&mut self) {
        assert!(self.eat(')'), "missing ) in regex");
    }

    fn parse_class(&mut self, flags: Flags) -> Node {
        let negated = self.eat('^');
        let mut items: Vec<ClassItem> = Vec::new();
        let mut first = true;
        loop {
            let c = self.bump().expect("unterminated character class");
            if c == ']' && !first {
                break;
            }
            first = false;
            // One class atom: either a \d-style item or a char that
            // may start a range.
            let lo: Option<char> = if c == '\\' {
                match self.parse_escape(flags, true) {
                    Node::Class { items: sub, .. } => {
                        items.extend(sub);
                        None
                    }
                    Node::Char(ch, _) => Some(ch),
                    _ => panic!("unsupported escape in character class"),
                }
            } else {
                Some(c)
            };
            if let Some(lo) = lo {
                if self.peek() == Some('-')
                    && self.chars.get(self.pos + 1).is_some_and(|c| *c != ']')
                {
                    self.pos += 1; // '-'
                    let hi_c = self.bump().unwrap();
                    let hi = if hi_c == '\\' {
                        match self.parse_escape(flags, true) {
                            Node::Char(ch, _) => ch,
                            _ => panic!("bad range end in character class"),
                        }
                    } else {
                        hi_c
                    };
                    items.push(ClassItem::Range(lo, hi));
                } else {
                    items.push(ClassItem::Range(lo, lo));
                }
            }
        }
        Node::Class {
            negated,
            items,
            ignore_case: flags.ignore_case,
        }
    }

    fn parse_escape(&mut self, flags: Flags, in_class: bool) -> Node {
        let c = self.bump().expect("trailing backslash in regex");
        let class = |item: ClassItem| Node::Class {
            negated: false,
            items: vec![item],
            ignore_case: flags.ignore_case,
        };
        match c {
            'd' => class(ClassItem::Digit(true)),
            'D' => class(ClassItem::Digit(false)),
            's' => class(ClassItem::Space(true)),
            'S' => class(ClassItem::Space(false)),
            'w' => class(ClassItem::Word(true)),
            'W' => class(ClassItem::Word(false)),
            'b' if !in_class => Node::WordBoundary(true),
            'B' if !in_class => Node::WordBoundary(false),
            'b' => Node::Char('\u{8}', false), // [\b] is backspace
            'A' => Node::StartText,
            'Z' => Node::EndText,
            'n' => Node::Char('\n', false),
            'r' => Node::Char('\r', false),
            't' => Node::Char('\t', false),
            'f' => Node::Char('\u{c}', false),
            'v' => Node::Char('\u{b}', false),
            'a' => Node::Char('\u{7}', false),
            'x' => {
                let mut v = 0u32;
                for _ in 0..2 {
                    v = v * 16
                        + self
                            .bump()
                            .and_then(|c| c.to_digit(16))
                            .expect("bad \\x escape");
                }
                Node::Char(char::from_u32(v).unwrap(), flags.ignore_case)
            }
            'u' => {
                let mut v = 0u32;
                for _ in 0..4 {
                    v = v * 16
                        + self
                            .bump()
                            .and_then(|c| c.to_digit(16))
                            .expect("bad \\u escape");
                }
                Node::Char(char::from_u32(v).unwrap_or('\u{fffd}'), flags.ignore_case)
            }
            // Escaped punctuation (and anything else) is a literal,
            // as in Python for the escapes the gates use: \. \[ \]
            // \( \) \/ \- \# \' \" \\ \| \+ \* \? \{ \} \^ \$ \`
            other => Node::Char(other, flags.ignore_case),
        }
    }
}

fn fixed_width(node: &Node) -> Option<usize> {
    match node {
        Node::Empty => Some(0),
        Node::Char(..) | Node::Any(_) | Node::Class { .. } => Some(1),
        Node::StartText
        | Node::EndText
        | Node::StartLine(_)
        | Node::EndLine(_)
        | Node::WordBoundary(_)
        | Node::LookAhead { .. }
        | Node::LookBehind { .. } => Some(0),
        Node::Group(_, inner) => fixed_width(inner),
        Node::Concat(items) => items.iter().map(fixed_width).sum(),
        Node::Alt(branches) => {
            let widths: Option<Vec<usize>> = branches.iter().map(fixed_width).collect();
            let widths = widths?;
            if widths.iter().all(|w| *w == widths[0]) {
                Some(widths[0])
            } else {
                None
            }
        }
        Node::Repeat { node, min, max, .. } => {
            if Some(*min) == *max {
                fixed_width(node).map(|w| w * (*min as usize))
            } else {
                None
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Flags, Regex};

    /// Silent-green rung 6 regression: `run` used to recurse on
    /// every `Split`, so stack depth grew with the number of
    /// repetitions consumed.  `audit_claims --write-facts`
    /// overflowed on the product tree: the stat-claim patterns
    /// `(\d[\d,]*)\s+...` meet a 62,060-char digit run at
    /// crates/mizan-atlas-tools/tests/atlas_partition_binding.rs
    /// line 9311 (and single lines up to ~800k chars elsewhere).
    /// Plain backtracking over that run is also quadratic in
    /// its length (every search start re-consumes the run),
    /// which is why the unlimited-stack run timed out; the
    /// failed-state memoisation in `run` makes it linear.
    /// These inputs overflowed (abort, exit 134) before the
    /// iterative explicit-stack rewrite of `run`; they must
    /// now complete.
    #[test]
    fn long_repetition_does_not_overflow_stack() {
        // `.*` over a long line, matching and backtracking-fail.
        let ctx = Regex::with_flags(r"files\b.*\blines\b", Flags::I);
        let hit = format!("123 Rust files {} lines", "x".repeat(200_000));
        assert!(ctx.is_match(&hit));
        let miss = format!("123 Rust files {}", "x".repeat(200_000));
        assert!(!ctx.is_match(&miss));
        // `[\d,]*` over a long digit/comma run, capture intact.
        let stat = Regex::new(r"(\d[\d,]*)\s+Rust files?\b");
        let digits = format!("1{} Rust files", ",1".repeat(100_000));
        let m = stat.search(&digits).expect("stat claim matches");
        assert_eq!(m.group(1).map(|g| g.len()), Some(200_001));
        // Same run with no following claim: every search start
        // fails; without memoisation this is quadratic in the
        // run length and does not finish in bounded time.
        let no_claim = format!("1{} widgets", ",1".repeat(100_000));
        assert!(!stat.is_match(&no_claim));
        let zeros = "0".repeat(200_000);
        assert!(!stat.is_match(&zeros));
        // `\s*` / `\w+` over long runs (fn-declaration shape).
        let fn_re = Regex::with_flags(r"^\s*fn\s+\w+", Flags::M);
        let padded = format!("{}fn {}", " ".repeat(200_000), "a".repeat(50_000));
        assert!(fn_re.is_match(&padded));
    }

    /// The iterative rewrite must preserve leftmost-first
    /// backtracking, greediness, captures and the epsilon-loop
    /// guard exactly.
    #[test]
    fn backtracking_semantics_preserved() {
        let m = Regex::new(r"(ab|a)b").search("ab").expect("alt backtracks");
        assert_eq!(m.group(1).as_deref(), Some("a"));
        let m = Regex::new(r"(a+)(a*)").search("aaa").expect("greedy split");
        assert_eq!(m.group(1).as_deref(), Some("aaa"));
        assert_eq!(m.group(2).as_deref(), Some(""));
        let m = Regex::new(r"a.*?b").search("axbxb").expect("lazy");
        assert_eq!(m.as_str(), "axb");
        let m = Regex::new(r"a.*b").search("axbxb").expect("greedy");
        assert_eq!(m.as_str(), "axbxb");
        assert!(
            Regex::new(r"(?:)*a").is_match("a"),
            "epsilon loop terminates"
        );
        // Nullable repeat body: epsilon cycle, memoisation must
        // stay off and the guard must still terminate correctly.
        assert!(Regex::new(r"(?:a?)*b").is_match("aaab"));
        assert!(!Regex::new(r"(?:a?)*b").is_match("aaa"));
        assert!(Regex::new(r"(?:a*)*b").is_match("aaab"));
        assert!(Regex::new(r"a(?=b)b").is_match("ab"), "lookahead");
        assert!(!Regex::new(r"a(?!b)b").is_match("ab"), "negative lookahead");
        assert!(Regex::new(r"(?<=a)b").is_match("ab"), "lookbehind");
    }

    /// Silent-green rung 7 (H-R1): memoisation is now active
    /// at every text length, including short texts where it
    /// used to be off. These patterns are epsilon-acyclic
    /// with loop splits, so the failure cache really is on
    /// (asserted, not assumed); spans and captures must stay
    /// exactly the leftmost-first backtracking results,
    /// including cases where a failed loop state recorded
    /// from one search start is pruned from another and where
    /// captures recorded before the loop differ per start.
    #[test]
    fn memoised_short_text_semantics_preserved() {
        // (pattern, text, expected (start, end, groups))
        let cases: &[(&str, &str, Option<(usize, usize, &[Option<&str>])>)] = &[
            // Greedy first star keeps everything; second empty.
            (r"(a*)(a*)b", "aaab", Some((0, 4, &[Some("aaa"), Some("")]))),
            (r"(a*)(a*)b", "aaa", None),
            // Both pluses must share: backtrack first down.
            (r"(a+)(a+)b", "aaab", Some((0, 4, &[Some("aa"), Some("a")]))),
            (r"(a+)(a+)b", "aab", Some((0, 3, &[Some("a"), Some("a")]))),
            (r"(a+)(a+)b", "ab", None),
            // Stat shape: first start fails after consuming,
            // the match is the later digit run; the recorded
            // failures must not prune it.
            (
                r"(\d[\d,]*)\s+lines\b",
                "123 456 lines",
                Some((4, 13, &[Some("456")])),
            ),
            (r"(\d[\d,]*)\s+lines\b", "123 456 widgets", None),
            (
                r"(\d[\d,]{4,})\s+(?:Rust\s+)?lines\b",
                "12,345 Rust lines",
                Some((0, 17, &[Some("12,345")])),
            ),
            // Alternation inside a star: greedy takes "ab",
            // backtracks to "a" so the trailing b can match.
            (r"(?:ab|a)*b", "aab", Some((0, 3, &[]))),
            (r"(?:ab|a)*b", "aba", Some((0, 2, &[]))),
            (r"(?:ab|a)*b", "aa", None),
            // Lazy and greedy dot loops, hit and miss.
            (r"a.*?b", "axbxb", Some((0, 3, &[]))),
            (r"a.*b", "axbxb", Some((0, 5, &[]))),
            (r".*.*b", "aaab", Some((0, 4, &[]))),
            (r".*.*b", "aaa", None),
            // Bounded repeat then star over the same class.
            (r"a{2,}b", "aaab", Some((0, 4, &[]))),
            (r"a{2,}b", "ab", None),
            // Word/space loops with captures on both sides.
            (
                r"(\w+)\s+(\w+)",
                "  foo bar",
                Some((2, 9, &[Some("foo"), Some("bar")])),
            ),
            // Lookahead whose subprogram has a loop split.
            (r"(?=\d+$)\d+", "123", Some((0, 3, &[]))),
            (r"(?=\d+$)\d+", "12a", None),
        ];
        for (pattern, text, expected) in cases {
            let re = Regex::new(pattern);
            assert!(
                re.failure_cacheable,
                "{pattern}: test must exercise the memoised path"
            );
            let got = re.search(text);
            match (got, expected) {
                (None, None) => {}
                (Some(m), Some((start, end, groups))) => {
                    assert_eq!((m.start, m.end), (*start, *end), "{pattern} on {text:?}");
                    for (i, group) in groups.iter().enumerate() {
                        assert_eq!(
                            m.group(i + 1).as_deref(),
                            *group,
                            "{pattern} on {text:?} group {}",
                            i + 1
                        );
                    }
                }
                (got, expected) => panic!(
                    "{pattern} on {text:?}: got {:?}, expected {:?}",
                    got.map(|m| (m.start, m.end)),
                    expected.map(|(s, e, _)| (s, e))
                ),
            }
        }
    }

    /// H-R1 cliff regression: the exact rung-6 shapes at
    /// n=4096 (previously ~8.4 s release for the digit miss,
    /// >15 s timeout for `.*.*.*b`) must now complete in
    /// bounded time, with no cliff against n=4097. The bound
    /// is deliberately generous (loaded 1.5-CPU box, debug
    /// build) while still far below the pre-fix times.
    #[test]
    fn memo_threshold_cliff_removed_at_4096() {
        use std::time::{Duration, Instant};
        let stat = Regex::new(r"(\d[\d,]{4,})\s+(?:Rust\s+)?(?:physical\s+|indexed\s+)?lines\b");
        assert!(stat.failure_cacheable);
        for n in [4096usize, 4097] {
            let text = "1".repeat(n);
            let t = Instant::now();
            assert!(!stat.is_match(&text), "digit miss n={n}");
            assert!(
                t.elapsed() < Duration::from_secs(5),
                "digit miss n={n} took {:?} (cliff is back?)",
                t.elapsed()
            );
        }
        // Hit at the same length still captures the whole run.
        let hit = format!("{} lines", "1".repeat(4096));
        let m = stat.search(&hit).expect("digit hit n=4096");
        assert_eq!(m.group(1).map(|g| g.len()), Some(4096));
        let triple = Regex::new(r".*.*.*b");
        assert!(triple.failure_cacheable);
        let text = "a".repeat(4096);
        let t = Instant::now();
        assert!(!triple.is_match(&text), "triple-dot miss n=4096");
        assert!(
            t.elapsed() < Duration::from_secs(5),
            "triple-dot miss n=4096 took {:?} (cliff is back?)",
            t.elapsed()
        );
    }
}
