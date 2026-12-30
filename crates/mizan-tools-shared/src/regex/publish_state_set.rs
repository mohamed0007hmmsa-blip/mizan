//! Publish-tools state-set regex engine (preserved semantics; see
//! REPORT.md D-RE1..D-RE4). Small backtracking-free regex engine covering exactly the pattern
//! features the publish/audit tools use: literals, `.`, character
//! classes (ranges, negation, \d\w\s inside), escapes \d\w\s\b \. etc.,
//! anchors ^$ (optional multiline), groups (capturing and (?:...)),
//! alternation, greedy quantifiers * + ? {m} {m,} {m,n}, and
//! case-insensitive matching. Evaluation returns the set of reachable
//! (pos, captures) states, so there is no exponential backtracking.
//! Python `re` is greedy-leftmost; for search/existence and for the
//! single-number-group statistic claims these tools extract, the
//! leftmost-longest-ish state set gives the same answers on the
//! patterns used (documented in REPORT.md).

use std::collections::HashSet;

#[derive(Clone, Debug)]
enum Node {
    Empty,
    Char(char),
    AnyChar, // not \n
    Class {
        neg: bool,
        items: Vec<ClassItem>,
    },
    Start, // ^ (multiline-aware)
    End,   // $ (multiline-aware; also before final \n like Python)
    WordBoundary,
    Concat(Vec<Node>),
    Alt(Vec<Node>),
    Group(Option<usize>, Box<Node>),
    Repeat {
        node: Box<Node>,
        min: usize,
        max: Option<usize>,
    },
}

#[derive(Clone, Copy, Debug)]
enum ClassItem {
    Ch(char),
    Range(char, char),
    Digit,
    Word,
    Space,
    NotDigit,
    NotWord,
    NotSpace,
}

pub struct Regex {
    root: Node,
    pub ngroups: usize,
    case_i: bool,
    multiline: bool,
}

type Caps = Vec<Option<(usize, usize)>>;
type State = (usize, Caps);

pub struct Match {
    pub start: usize,
    pub end: usize,
    pub groups: Vec<Option<String>>,
}

struct Compiler {
    chars: Vec<char>,
    pos: usize,
    ngroups: usize,
}

impl Compiler {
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
    fn parse_alt(&mut self) -> Node {
        let mut branches = vec![self.parse_concat()];
        while self.peek() == Some('|') {
            self.pos += 1;
            branches.push(self.parse_concat());
        }
        if branches.len() == 1 {
            branches.pop().unwrap()
        } else {
            Node::Alt(branches)
        }
    }
    fn parse_concat(&mut self) -> Node {
        let mut nodes = Vec::new();
        while let Some(c) = self.peek() {
            if c == '|' || c == ')' {
                break;
            }
            let atom = self.parse_atom();
            nodes.push(self.parse_quantifier(atom));
        }
        match nodes.len() {
            0 => Node::Empty,
            1 => nodes.pop().unwrap(),
            _ => Node::Concat(nodes),
        }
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
                // Try {m}, {m,}, {m,n}; otherwise literal.
                let save = self.pos;
                self.pos += 1;
                let mut a = String::new();
                while matches!(self.peek(), Some(c) if c.is_ascii_digit()) {
                    a.push(self.bump().unwrap());
                }
                if a.is_empty() {
                    self.pos = save;
                    return atom;
                }
                let min: usize = a.parse().unwrap();
                let max = if self.peek() == Some(',') {
                    self.pos += 1;
                    let mut b = String::new();
                    while matches!(self.peek(), Some(c) if c.is_ascii_digit()) {
                        b.push(self.bump().unwrap());
                    }
                    if b.is_empty() {
                        None
                    } else {
                        Some(b.parse().unwrap())
                    }
                } else {
                    Some(min)
                };
                if self.peek() != Some('}') {
                    self.pos = save;
                    return atom;
                }
                self.pos += 1;
                (min, max)
            }
            _ => return atom,
        };
        // Lazy marker: existence/capture answers here do not depend on it.
        if self.peek() == Some('?') {
            self.pos += 1;
        }
        Node::Repeat {
            node: Box::new(atom),
            min,
            max,
        }
    }
    fn parse_atom(&mut self) -> Node {
        match self.bump() {
            Some('(') => {
                let capturing = if self.peek() == Some('?') {
                    self.pos += 1;
                    // (?:...) only feature used; (?P<name>...) unsupported.
                    if self.peek() == Some(':') {
                        self.pos += 1;
                    }
                    false
                } else {
                    true
                };
                let idx = if capturing {
                    self.ngroups += 1;
                    Some(self.ngroups)
                } else {
                    None
                };
                let inner = self.parse_alt();
                if self.peek() == Some(')') {
                    self.pos += 1;
                }
                Node::Group(idx, Box::new(inner))
            }
            Some('[') => self.parse_class(),
            Some('.') => Node::AnyChar,
            Some('^') => Node::Start,
            Some('$') => Node::End,
            Some('\\') => match self.bump() {
                Some('d') => Node::Class {
                    neg: false,
                    items: vec![ClassItem::Digit],
                },
                Some('D') => Node::Class {
                    neg: false,
                    items: vec![ClassItem::NotDigit],
                },
                Some('w') => Node::Class {
                    neg: false,
                    items: vec![ClassItem::Word],
                },
                Some('W') => Node::Class {
                    neg: false,
                    items: vec![ClassItem::NotWord],
                },
                Some('s') => Node::Class {
                    neg: false,
                    items: vec![ClassItem::Space],
                },
                Some('S') => Node::Class {
                    neg: false,
                    items: vec![ClassItem::NotSpace],
                },
                Some('b') => Node::WordBoundary,
                Some('n') => Node::Char('\n'),
                Some('t') => Node::Char('\t'),
                Some('r') => Node::Char('\r'),
                Some(c) => Node::Char(c),
                None => Node::Char('\\'),
            },
            Some(c) => Node::Char(c),
            None => Node::Empty,
        }
    }
    fn class_char(&mut self) -> ClassItem {
        match self.bump() {
            Some('\\') => match self.bump() {
                Some('d') => ClassItem::Digit,
                Some('D') => ClassItem::NotDigit,
                Some('w') => ClassItem::Word,
                Some('W') => ClassItem::NotWord,
                Some('s') => ClassItem::Space,
                Some('S') => ClassItem::NotSpace,
                Some('n') => ClassItem::Ch('\n'),
                Some('t') => ClassItem::Ch('\t'),
                Some('r') => ClassItem::Ch('\r'),
                Some(c) => ClassItem::Ch(c),
                None => ClassItem::Ch('\\'),
            },
            Some(c) => ClassItem::Ch(c),
            None => ClassItem::Ch('\0'),
        }
    }
    fn parse_class(&mut self) -> Node {
        let mut neg = false;
        if self.peek() == Some('^') {
            neg = true;
            self.pos += 1;
        }
        let mut items = Vec::new();
        let mut first = true;
        loop {
            match self.peek() {
                None => break,
                Some(']') if !first => {
                    self.pos += 1;
                    break;
                }
                _ => {}
            }
            first = false;
            let lo = self.class_char();
            if self.peek() == Some('-')
                && self
                    .chars
                    .get(self.pos + 1)
                    .map(|c| *c != ']')
                    .unwrap_or(false)
            {
                self.pos += 1;
                let hi = self.class_char();
                if let (ClassItem::Ch(a), ClassItem::Ch(b)) = (lo, hi) {
                    items.push(ClassItem::Range(a, b));
                    continue;
                }
                items.push(lo);
                items.push(ClassItem::Ch('-'));
                items.push(hi);
            } else {
                items.push(lo);
            }
        }
        Node::Class { neg, items }
    }
}

fn is_word(c: char) -> bool {
    c == '_' || c.is_alphanumeric()
}

impl Regex {
    pub fn new(pattern: &str, case_i: bool, multiline: bool) -> Regex {
        let mut comp = Compiler {
            chars: pattern.chars().collect(),
            pos: 0,
            ngroups: 0,
        };
        let root = comp.parse_alt();
        Regex {
            root,
            ngroups: comp.ngroups,
            case_i,
            multiline,
        }
    }

    fn char_eq(&self, a: char, b: char) -> bool {
        if self.case_i {
            a.to_lowercase().eq(b.to_lowercase())
        } else {
            a == b
        }
    }

    fn class_matches(&self, neg: bool, items: &[ClassItem], c: char) -> bool {
        let mut hit = false;
        for item in items {
            let m = match item {
                ClassItem::Ch(x) => self.char_eq(*x, c),
                ClassItem::Range(a, b) => {
                    (*a <= c && c <= *b)
                        || (self.case_i
                            && (c.to_lowercase().any(|lc| *a <= lc && lc <= *b)
                                || c.to_uppercase().any(|uc| *a <= uc && uc <= *b)))
                }
                ClassItem::Digit => c.is_numeric(),
                ClassItem::NotDigit => !c.is_numeric(),
                ClassItem::Word => is_word(c),
                ClassItem::NotWord => !is_word(c),
                ClassItem::Space => c.is_whitespace(),
                ClassItem::NotSpace => !c.is_whitespace(),
            };
            if m {
                hit = true;
                break;
            }
        }
        hit != neg
    }

    fn eval(&self, node: &Node, text: &[char], states: Vec<State>) -> Vec<State> {
        let mut seen: HashSet<(usize, String)> = HashSet::new();
        let mut out: Vec<State> = Vec::new();
        let mut push = |st: State, out: &mut Vec<State>| {
            let key = (st.0, format!("{:?}", st.1));
            if seen.insert(key) {
                out.push(st);
            }
        };
        match node {
            Node::Empty => states,
            Node::Char(want) => {
                for (pos, caps) in states {
                    if pos < text.len() && self.char_eq(*want, text[pos]) {
                        push((pos + 1, caps), &mut out);
                    }
                }
                out
            }
            Node::AnyChar => {
                for (pos, caps) in states {
                    if pos < text.len() && text[pos] != '\n' {
                        push((pos + 1, caps), &mut out);
                    }
                }
                out
            }
            Node::Class { neg, items } => {
                for (pos, caps) in states {
                    if pos < text.len() && self.class_matches(*neg, items, text[pos]) {
                        push((pos + 1, caps), &mut out);
                    }
                }
                out
            }
            Node::Start => {
                for (pos, caps) in states {
                    if pos == 0 || (self.multiline && text[pos - 1] == '\n') {
                        push((pos, caps), &mut out);
                    }
                }
                out
            }
            Node::End => {
                for (pos, caps) in states {
                    let ok = pos == text.len()
                        || (pos == text.len() - 1 && text[pos] == '\n')
                        || (self.multiline && pos < text.len() && text[pos] == '\n');
                    if ok {
                        push((pos, caps), &mut out);
                    }
                }
                out
            }
            Node::WordBoundary => {
                for (pos, caps) in states {
                    let before = pos > 0 && is_word(text[pos - 1]);
                    let after = pos < text.len() && is_word(text[pos]);
                    if before != after {
                        push((pos, caps), &mut out);
                    }
                }
                out
            }
            Node::Concat(nodes) => {
                let mut cur = states;
                for n in nodes {
                    cur = self.eval(n, text, cur);
                    if cur.is_empty() {
                        break;
                    }
                }
                cur
            }
            Node::Alt(branches) => {
                for b in branches {
                    for st in self.eval(b, text, states.clone()) {
                        push(st, &mut out);
                    }
                }
                out
            }
            Node::Group(idx, inner) => {
                let starts: Vec<usize> = states.iter().map(|s| s.0).collect();
                // Evaluate per start state so captures bind to the right start.
                for (i, st) in states.into_iter().enumerate() {
                    let start = starts[i];
                    for (pos, mut caps) in self.eval(inner, text, vec![st]) {
                        if let Some(g) = idx {
                            if caps.len() <= *g {
                                caps.resize(g + 1, None);
                            }
                            caps[*g] = Some((start, pos));
                        }
                        push((pos, caps), &mut out);
                    }
                }
                out
            }
            Node::Repeat { node, min, max } => {
                let mut results: Vec<State> = Vec::new();
                let mut cur = states;
                let mut count = 0usize;
                loop {
                    if count >= *min {
                        for st in &cur {
                            push(st.clone(), &mut results);
                        }
                    }
                    if max.map(|m| count >= m).unwrap_or(false) {
                        break;
                    }
                    let next = self.eval(node, text, cur.clone());
                    // Stop when no progress (empty-width repeat).
                    let progressed: Vec<State> =
                        next.into_iter().filter(|st| !cur.contains(st)).collect();
                    if progressed.is_empty() {
                        // One more count may satisfy min via empty match.
                        if count < *min {
                            count += 1;
                            if count >= *min {
                                for st in &cur {
                                    push(st.clone(), &mut results);
                                }
                            }
                        }
                        break;
                    }
                    cur = progressed;
                    count += 1;
                    if count > text.len() + min + 2 {
                        break;
                    }
                }
                results
            }
        }
    }

    /// Leftmost match; among matches at that start, the longest end
    /// (Python greedy gives the same end for the patterns used here).
    pub fn search_from(&self, text: &str, from_char: usize) -> Option<Match> {
        let chars: Vec<char> = text.chars().collect();
        for start in from_char..=chars.len() {
            let init: State = (start, vec![None; self.ngroups + 1]);
            let ends = self.eval(&self.root, &chars, vec![init]);
            if !ends.is_empty() {
                let (end, caps) = ends.into_iter().max_by_key(|(p, _)| *p).unwrap();
                let groups = (0..=self.ngroups)
                    .map(|g| {
                        if g == 0 {
                            Some(chars[start..end].iter().collect())
                        } else {
                            caps.get(g)
                                .copied()
                                .flatten()
                                .map(|(a, b)| chars[a..b].iter().collect())
                        }
                    })
                    .collect();
                return Some(Match { start, end, groups });
            }
        }
        None
    }

    pub fn search(&self, text: &str) -> Option<Match> {
        self.search_from(text, 0)
    }
    pub fn is_match(&self, text: &str) -> bool {
        self.search(text).is_some()
    }
    pub fn finditer(&self, text: &str) -> Vec<Match> {
        let mut out = Vec::new();
        let mut from = 0usize;
        let total = text.chars().count();
        while from <= total {
            match self.search_from(text, from) {
                Some(m) => {
                    from = if m.end > m.start { m.end } else { m.end + 1 };
                    out.push(m);
                }
                None => break,
            }
        }
        out
    }
    pub fn count_matches(&self, text: &str) -> usize {
        self.finditer(text).len()
    }
}
