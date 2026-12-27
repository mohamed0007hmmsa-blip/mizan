//! Comment/string stripping + item extraction for the Atlas
//! graph builder (next31). The strip/item matchers are the
//! next30 hand-rolled ports from `src/bin/code_atlas.rs`
//! (differential-tested there for --search/--definitions),
//! moved here so the graph builder and the bin share one copy;
//! `items_match`, `decl_like`, and `anchored_raw` are new ports
//! of `_items_match`, `_decl_like`, and the bare ITEM/THEOREM
//! anchored match used by `_declared_item_names`.
//! Integration: bin should import these instead of its copies.

// ---------- comment/string stripping (verbatim ports) ----------

pub(crate) fn strip_rust(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let n = chars.len();
    let mut out: Vec<char> = Vec::with_capacity(n);
    // Allocation-free pattern check (next31: the next30 copy
    // collected the pattern into a Vec on every call, which is
    // per-character on whole-file strips in the graph builder).
    let starts = |i: usize, pat: &str| -> bool {
        let mut j = i;
        for c in pat.chars() {
            if j >= n || chars[j] != c {
                return false;
            }
            j += 1;
        }
        true
    };
    let blank = |out: &mut Vec<char>, chars: &[char], a: usize, b: usize| {
        for c in &chars[a..b] {
            out.push(if *c == '\n' { '\n' } else { ' ' });
        }
    };
    let mut i = 0;
    while i < n {
        if starts(i, "//") {
            let mut end = i;
            while end < n && chars[end] != '\n' {
                end += 1;
            }
            out.extend(std::iter::repeat_n(' ', end - i));
            i = end;
        } else if starts(i, "/*") {
            let (mut depth, mut j) = (1usize, i + 2);
            while j < n && depth > 0 {
                if starts(j, "/*") {
                    depth += 1;
                    j += 2;
                } else if starts(j, "*/") {
                    depth -= 1;
                    j += 2;
                } else {
                    j += 1;
                }
            }
            blank(&mut out, &chars, i, j);
            i = j;
        } else if chars[i] == '"'
            || (chars[i] == 'r' && i + 1 < n && (chars[i + 1] == '"' || chars[i + 1] == '#'))
        {
            let mut j = i;
            let mut hashes = 0usize;
            if chars[j] == 'r' {
                j += 1;
                while j < n && chars[j] == '#' {
                    hashes += 1;
                    j += 1;
                }
            }
            if j < n && chars[j] == '"' {
                j += 1;
                if hashes > 0 {
                    let endmark: Vec<char> = std::iter::once('"')
                        .chain(std::iter::repeat_n('#', hashes))
                        .collect();
                    let mut end = None;
                    let mut k = j;
                    while k + endmark.len() <= n {
                        if chars[k..k + endmark.len()] == endmark[..] {
                            end = Some(k);
                            break;
                        }
                        k += 1;
                    }
                    j = match end {
                        Some(e) => e + endmark.len(),
                        None => n,
                    };
                } else {
                    while j < n {
                        if chars[j] == '\\' {
                            j += 2;
                        } else if chars[j] == '"' {
                            j += 1;
                            break;
                        } else {
                            j += 1;
                        }
                    }
                    if j > n {
                        j = n;
                    }
                }
                blank(&mut out, &chars, i, j);
                i = j;
            } else {
                out.push(chars[i]);
                i += 1;
            }
        } else if chars[i] == '\''
            && i + 3 < n
            && chars[i + 1] == '\\'
            && chars[i + 3] == '\''
            && chars[i + 2] != '\n'
        {
            out.extend([' ', ' ', ' ', ' ']);
            i += 4;
        } else if chars[i] == '\'' && i + 2 < n && chars[i + 2] == '\'' && chars[i + 1] != '\n' {
            out.extend([' ', ' ', ' ']);
            i += 3;
        } else {
            out.push(chars[i]);
            i += 1;
        }
    }
    out.into_iter().collect()
}

pub(crate) fn strip_lean(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let n = chars.len();
    let mut out: Vec<char> = Vec::with_capacity(n);
    // Allocation-free pattern check (next31: the next30 copy
    // collected the pattern into a Vec on every call, which is
    // per-character on whole-file strips in the graph builder).
    let starts = |i: usize, pat: &str| -> bool {
        let mut j = i;
        for c in pat.chars() {
            if j >= n || chars[j] != c {
                return false;
            }
            j += 1;
        }
        true
    };
    let mut i = 0;
    while i < n {
        if starts(i, "--") {
            let mut end = i;
            while end < n && chars[end] != '\n' {
                end += 1;
            }
            out.extend(std::iter::repeat_n(' ', end - i));
            i = end;
        } else if starts(i, "/-") {
            let (mut depth, mut j) = (1usize, i + 2);
            while j < n && depth > 0 {
                if starts(j, "/-") {
                    depth += 1;
                    j += 2;
                } else if starts(j, "-/") {
                    depth -= 1;
                    j += 2;
                } else {
                    j += 1;
                }
            }
            for c in &chars[i..j] {
                out.push(if *c == '\n' { '\n' } else { ' ' });
            }
            i = j;
        } else if chars[i] == '"' {
            let mut j = i + 1;
            while j < n {
                if chars[j] == '\\' {
                    j += 2;
                } else if chars[j] == '"' {
                    j += 1;
                    break;
                } else if chars[j] == '\n' {
                    break;
                } else {
                    j += 1;
                }
            }
            if j > n {
                j = n;
            }
            for c in &chars[i..j] {
                out.push(if *c == '\n' { '\n' } else { ' ' });
            }
            i = j;
        } else {
            out.push(chars[i]);
            i += 1;
        }
    }
    out.into_iter().collect()
}

// ---------- item extraction regexes (hand-rolled matchers) ----------

pub(crate) fn is_word(c: char) -> bool {
    // Python \w: alphabetic + decimal digits (Nd) + '_'.
    // is_alphanumeric would also accept Nl/No like '²'.
    c == '_'
        || c.is_alphabetic()
        || c.is_ascii_digit()
        || matches!(c, '\u{660}'..='\u{669}' | '\u{6f0}'..='\u{6f9}'
            | '\u{966}'..='\u{96f}' | '\u{ff10}'..='\u{ff19}')
}
pub(crate) fn is_name_start(c: char) -> bool {
    // [^\W\d]: word char that is not a decimal digit.
    c == '_' || c.is_alphabetic()
}
pub(crate) fn is_space(c: char) -> bool {
    c.is_whitespace()
}

pub(crate) const RUST_KEYWORDS: &[&str] = &[
    "fn",
    "struct",
    "enum",
    "trait",
    "impl",
    "mod",
    "const",
    "static",
    "type",
    "union",
    "macro_rules",
    "mut",
    "pub",
    "async",
    "unsafe",
    "extern",
    "crate",
    "use",
    "where",
    "for",
    "in",
    "loop",
    "while",
    "match",
    "if",
    "else",
    "return",
    "break",
    "continue",
    "move",
    "ref",
    "self",
    "Self",
    "super",
    "dyn",
    "box",
];
pub(crate) const LEAN_KEYWORDS: &[&str] = &[
    "theorem",
    "lemma",
    "def",
    "structure",
    "inductive",
    "abbrev",
    "class",
    "instance",
    "private",
    "protected",
    "noncomputable",
    "partial",
    "unsafe",
    "scoped",
    "local",
    "namespace",
    "section",
    "end",
    "variable",
    "open",
    "mutual",
    "where",
    "deriving",
];

pub(crate) fn valid_item(lang: &str, item: (String, String)) -> Option<(String, String)> {
    let kws = if lang == "rust" {
        RUST_KEYWORDS
    } else {
        LEAN_KEYWORDS
    };
    if kws.contains(&item.1.as_str()) {
        None
    } else {
        Some(item)
    }
}

pub(crate) fn skip_ws(chars: &[char], mut i: usize) -> usize {
    while i < chars.len() && is_space(chars[i]) {
        i += 1;
    }
    i
}
pub(crate) fn eat_word(chars: &[char], i: usize, word: &str) -> Option<usize> {
    let w: Vec<char> = word.chars().collect();
    if i + w.len() <= chars.len() && chars[i..i + w.len()] == w[..] {
        Some(i + w.len())
    } else {
        None
    }
}
pub(crate) fn eat_ws1(chars: &[char], i: usize) -> Option<usize> {
    if i < chars.len() && is_space(chars[i]) {
        Some(skip_ws(chars, i))
    } else {
        None
    }
}

/// _RUST_QUALIFIERS at position i; returns all end positions in
/// regex-greedy preference order (for backtracking).
pub(crate) fn rust_qualifier_ends(chars: &[char], i: usize) -> Vec<usize> {
    // (pub(\([^)]*\))?\s+)? ((const|async|unsafe)\s+)* (extern\s+"[^"]*"\s+)?
    let mut starts = vec![i];
    // pub variants first (greedy optional present before absent)
    let mut pub_ends = Vec::new();
    if let Some(after_pub) = eat_word(chars, i, "pub") {
        // pub(...) first
        if chars.get(after_pub) == Some(&'(') {
            let mut j = after_pub + 1;
            while j < chars.len() && chars[j] != ')' {
                j += 1;
            }
            if j < chars.len() {
                if let Some(e) = eat_ws1(chars, j + 1) {
                    pub_ends.push(e);
                }
            }
        }
        if let Some(e) = eat_ws1(chars, after_pub) {
            pub_ends.push(e);
        }
    }
    starts = pub_ends.into_iter().chain(starts).collect();
    let mut results = Vec::new();
    for s in starts {
        // (const|async|unsafe)\s+ repeated, greedy: collect all counts
        let mut positions = vec![s];
        let mut cur = s;
        loop {
            let mut next = None;
            for kw in ["const", "async", "unsafe"] {
                if let Some(after) = eat_word(chars, cur, kw) {
                    if let Some(e) = eat_ws1(chars, after) {
                        next = Some(e);
                        break;
                    }
                }
            }
            match next {
                Some(e) => {
                    positions.push(e);
                    cur = e;
                }
                None => break,
            }
        }
        // greedy: most repetitions first
        for pos in positions.iter().rev() {
            // extern "..." optional, present first
            if let Some(after) = eat_word(chars, *pos, "extern") {
                if let Some(e1) = eat_ws1(chars, after) {
                    if chars.get(e1) == Some(&'"') {
                        let mut j = e1 + 1;
                        while j < chars.len() && chars[j] != '"' {
                            j += 1;
                        }
                        if j < chars.len() {
                            if let Some(e2) = eat_ws1(chars, j + 1) {
                                results.push(e2);
                            }
                        }
                    }
                }
            }
            results.push(*pos);
        }
    }
    results
}

pub(crate) fn rust_item_at(
    chars: &[char],
    i: usize,
    kinds: &[&str],
) -> Option<(String, String, usize)> {
    for qend in rust_qualifier_ends(chars, i) {
        for kind in kinds {
            if let Some(after_kind) = eat_word(chars, qend, kind) {
                if let Some(mut p) = eat_ws1(chars, after_kind) {
                    // (?:mut\s+)?
                    let mut name_positions = vec![p];
                    if let Some(after_mut) = eat_word(chars, p, "mut") {
                        if let Some(e) = eat_ws1(chars, after_mut) {
                            name_positions.insert(0, e);
                        }
                    }
                    for np in name_positions {
                        p = np;
                        if p < chars.len() && is_name_start(chars[p]) {
                            let mut j = p + 1;
                            while j < chars.len() && is_word(chars[j]) {
                                j += 1;
                            }
                            let name: String = chars[p..j].iter().collect();
                            return Some((kind.to_string(), name, j));
                        }
                    }
                }
            }
        }
    }
    None
}

pub(crate) fn attr_end(chars: &[char], i: usize, hash: bool) -> Option<usize> {
    // #\[[^\]]*\] or @\[[^\]]*\]
    let first = if hash { '#' } else { '@' };
    if chars.get(i) == Some(&first) && chars.get(i + 1) == Some(&'[') {
        let mut j = i + 2;
        while j < chars.len() && chars[j] != ']' {
            j += 1;
        }
        if j < chars.len() {
            return Some(j + 1);
        }
    }
    None
}

pub(crate) const RUST_KINDS: &[&str] = &[
    "fn", "struct", "enum", "trait", "impl", "mod", "const", "static", "type", "union",
];
pub(crate) const RUST_KINDS_INLINE: &[&str] = &[
    "fn", "struct", "enum", "trait", "mod", "const", "static", "type", "union",
];
pub(crate) const LEAN_KINDS: &[&str] = &[
    "theorem",
    "lemma",
    "def",
    "structure",
    "inductive",
    "abbrev",
    "class",
    "instance",
];
pub(crate) const LEAN_MODIFIERS: &[&str] = &[
    "private",
    "protected",
    "noncomputable",
    "partial",
    "unsafe",
    "scoped",
    "local",
];

pub(crate) fn rust_anchored(line: &str) -> Option<(String, String)> {
    let chars: Vec<char> = line.chars().collect();
    let mut i = 0;
    if chars.first() == Some(&'\u{feff}') {
        i = 1;
    }
    i = skip_ws(&chars, i);
    let mut starts = vec![i];
    if let Some(e) = attr_end(&chars, i, true) {
        starts.insert(0, skip_ws(&chars, e));
    }
    for s in starts {
        if let Some((kind, name, _)) = rust_item_at(&chars, s, RUST_KINDS) {
            return Some((kind, name));
        }
    }
    None
}

pub(crate) fn rust_macro_anchored(line: &str) -> Option<(String, String)> {
    let chars: Vec<char> = line.chars().collect();
    let mut i = 0;
    if chars.first() == Some(&'\u{feff}') {
        i = 1;
    }
    i = skip_ws(&chars, i);
    let mut starts = vec![i];
    if let Some(e) = attr_end(&chars, i, true) {
        starts.insert(0, skip_ws(&chars, e));
    }
    for s in starts {
        if let Some(after) = eat_word(&chars, s, "macro_rules") {
            if chars.get(after) == Some(&'!') {
                let p = skip_ws(&chars, after + 1);
                if p < chars.len() && is_name_start(chars[p]) {
                    let mut j = p + 1;
                    while j < chars.len() && is_word(chars[j]) {
                        j += 1;
                    }
                    return Some(("macro_rules".into(), chars[p..j].iter().collect()));
                }
            }
        }
    }
    None
}

pub(crate) fn lean_item_at(chars: &[char], i: usize) -> Option<(String, String, usize)> {
    // modifiers* kind \s+ name([^\s:(\[{=}\]),;]+)
    let mut positions = vec![i];
    let mut cur = i;
    loop {
        let mut next = None;
        for m in LEAN_MODIFIERS {
            if let Some(after) = eat_word(chars, cur, m) {
                if let Some(e) = eat_ws1(chars, after) {
                    next = Some(e);
                    break;
                }
            }
        }
        match next {
            Some(e) => {
                positions.push(e);
                cur = e;
            }
            None => break,
        }
    }
    for pos in positions.iter().rev() {
        for kind in LEAN_KINDS {
            if let Some(after) = eat_word(chars, *pos, kind) {
                if let Some(p) = eat_ws1(chars, after) {
                    let mut j = p;
                    while j < chars.len()
                        && !is_space(chars[j])
                        && !matches!(
                            chars[j],
                            ':' | '(' | '[' | '{' | '=' | '}' | ']' | ')' | ',' | ';'
                        )
                    {
                        j += 1;
                    }
                    if j > p {
                        return Some((kind.to_string(), chars[p..j].iter().collect(), j));
                    }
                }
            }
        }
    }
    None
}

pub(crate) fn lean_anchored(line: &str) -> Option<(String, String)> {
    let chars: Vec<char> = line.chars().collect();
    let mut i = 0;
    if chars.first() == Some(&'\u{feff}') {
        i = 1;
    }
    i = skip_ws(&chars, i);
    let mut starts = vec![i];
    if let Some(e) = attr_end(&chars, i, false) {
        starts.insert(0, skip_ws(&chars, e));
    }
    for s in starts {
        if let Some((kind, name, _)) = lean_item_at(&chars, s) {
            return Some((kind, name));
        }
    }
    None
}

pub(crate) fn decl_keyword_search(lang: &str, line: &str) -> bool {
    let kinds: &[&str] = if lang == "rust" {
        &[
            "fn",
            "struct",
            "enum",
            "trait",
            "impl",
            "mod",
            "const",
            "static",
            "type",
            "union",
            "macro_rules",
        ]
    } else {
        LEAN_KINDS
    };
    let chars: Vec<char> = line.chars().collect();
    for i in 0..chars.len() {
        if i > 0 && is_word(chars[i - 1]) {
            continue;
        }
        for kind in kinds {
            if let Some(after) = eat_word(&chars, i, kind) {
                if after >= chars.len() || !is_word(chars[after]) {
                    return true;
                }
            }
        }
    }
    false
}

/// _inline_items: [(position, (kind, name))] on stripped line.
pub(crate) fn inline_items(lang: &str, line: &str) -> Vec<(usize, (String, String))> {
    let clean = if lang == "rust" {
        strip_rust(line)
    } else {
        strip_lean(line)
    };
    let chars: Vec<char> = clean.chars().collect();
    let mut out: Vec<(usize, (String, String))> = Vec::new();
    // pattern 1: [{;]\s*(attr)?qualifiers kind... (rust) / theorem (lean)
    let mut i = 0;
    while i < chars.len() {
        if matches!(chars[i], '{' | ';') {
            let after_brace = skip_ws(&chars, i + 1);
            let mut starts = vec![after_brace];
            let hash = lang == "rust";
            if let Some(e) = attr_end(&chars, after_brace, hash) {
                starts.insert(0, skip_ws(&chars, e));
            }
            let mut found = None;
            for s in starts {
                let cand = if lang == "rust" {
                    rust_item_at(&chars, s, RUST_KINDS_INLINE)
                } else {
                    lean_item_at(&chars, s)
                };
                if let Some((kind, name, end)) = cand {
                    found = Some((kind, name, end));
                    break;
                }
            }
            if let Some((kind, name, end)) = found {
                if let Some(valid) = valid_item(lang, (kind, name)) {
                    out.push((i, valid));
                }
                i = end.max(i + 1);
                continue;
            }
        }
        i += 1;
    }
    if lang == "rust" {
        // pattern 2: MACRO_RULES_INLINE, separate finditer pass
        let mut i = 0;
        while i < chars.len() {
            if matches!(chars[i], '{' | ';') {
                let after_brace = skip_ws(&chars, i + 1);
                let mut starts = vec![after_brace];
                if let Some(e) = attr_end(&chars, after_brace, true) {
                    starts.insert(0, skip_ws(&chars, e));
                }
                let mut found = None;
                for s in starts {
                    if let Some(after) = eat_word(&chars, s, "macro_rules") {
                        if chars.get(after) == Some(&'!') {
                            let p = skip_ws(&chars, after + 1);
                            if p < chars.len() && is_name_start(chars[p]) {
                                let mut j = p + 1;
                                while j < chars.len() && is_word(chars[j]) {
                                    j += 1;
                                }
                                found = Some((
                                    "macro_rules".to_string(),
                                    chars[p..j].iter().collect::<String>(),
                                    j,
                                ));
                                break;
                            }
                        }
                    }
                }
                if let Some((kind, name, end)) = found {
                    if let Some(valid) = valid_item(lang, (kind, name)) {
                        out.push((i, valid));
                    }
                    i = end.max(i + 1);
                    continue;
                }
            }
            i += 1;
        }
    }
    out.sort_by_key(|(pos, _)| *pos); // stable: pattern order on ties
    out
}

pub(crate) fn item_match(lang: &str, line: &str) -> Option<(String, String)> {
    let anchored = if lang == "rust" {
        rust_anchored(line)
    } else {
        lean_anchored(line)
    };
    if let Some(item) = anchored {
        if let Some(valid) = valid_item(lang, item) {
            return Some(valid);
        }
    }
    if lang == "rust" {
        if let Some(item) = rust_macro_anchored(line) {
            if let Some(valid) = valid_item(lang, item) {
                return Some(valid);
            }
        }
    }
    if !decl_keyword_search(lang, line) {
        return None;
    }
    inline_items(lang, line).into_iter().next().map(|(_, v)| v)
}

/// _items_match: all (kind, name) declarations on one line,
/// deduplicated, first (anchored) first then inline by position.
pub(crate) fn items_match(lang: &str, line: &str) -> Vec<(String, String)> {
    let mut found: Vec<(String, String)> = Vec::new();
    if let Some(first) = item_match(lang, line) {
        found.push(first);
    }
    if decl_keyword_search(lang, line) {
        for (_pos, groups) in inline_items(lang, line) {
            if !found.contains(&groups) {
                found.push(groups);
            }
        }
    }
    found
}

/// Bare anchored ITEM/THEOREM match without keyword-name
/// rejection (Python `_declared_item_names` uses the regex
/// directly, unlike `_item_match`).
pub(crate) fn anchored_raw(lang: &str, line: &str) -> Option<(String, String)> {
    if lang == "rust" {
        rust_anchored(line)
    } else {
        lean_anchored(line)
    }
}

/// _decl_like on comment/string-stripped text:
/// rust  \b(kind)(\s+[^\W\d]|\s*!|\s*$)
/// lean  \b(kind)(\s+\S|\s*$)
pub(crate) fn decl_like(lang: &str, line: &str) -> bool {
    let clean = if lang == "rust" {
        strip_rust(line)
    } else {
        strip_lean(line)
    };
    let kinds: &[&str] = if lang == "rust" {
        &[
            "fn",
            "struct",
            "enum",
            "trait",
            "impl",
            "mod",
            "const",
            "static",
            "type",
            "union",
            "macro_rules",
        ]
    } else {
        LEAN_KINDS
    };
    let chars: Vec<char> = clean.chars().collect();
    for i in 0..chars.len() {
        if i > 0 && is_word(chars[i - 1]) {
            continue;
        }
        for kind in kinds {
            let Some(after) = eat_word(&chars, i, kind) else {
                continue;
            };
            if after < chars.len() && is_word(chars[after]) {
                continue; // \b fails
            }
            let rest = &chars[after..];
            let ws_len = rest.iter().take_while(|c| is_space(**c)).count();
            if ws_len == rest.len() {
                return true; // \s*$
            }
            if lang == "rust" && rest[ws_len] == '!' {
                return true; // \s*!
            }
            if ws_len >= 1 {
                let c = rest[ws_len];
                if lang == "rust" {
                    if is_name_start(c) {
                        return true;
                    }
                } else if !is_space(c) {
                    return true; // \s+\S (c is non-space here)
                }
            }
        }
    }
    false
}
