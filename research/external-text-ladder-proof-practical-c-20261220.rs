//! Track C guessed next step (2026-12-20, isolated, not core):
//! Rust mirror of external-text-ladder-proof-practical-c-20261220.lean
//! Same definitions, same claims, checked exhaustively on small inputs.
//! Compile: rustc --edition 2021 --test thisfile.rs -o /tmp/practical-c-test
//!
//! Claims: (1) separator encoding is identity on tokens of length <= 1
//! (the single-character-token escape: plain answer scores exact);
//! (2) with a nonempty separator and token length >= 2, encoding is
//! never identity and positional decoding recovers the token;
//! (3) insertion distortion at any position removes back to plain
//! (valid-alternative equivalence class), but positions can collide;
//! (4) a one-char head mutant is never the original.

pub fn encode(sep: &[char], xs: &[char]) -> Vec<char> {
    match xs {
        [] => Vec::new(),
        [c] => vec![*c],
        [a, rest @ ..] => {
            let mut out = vec![*a];
            out.extend_from_slice(sep);
            out.extend(encode(sep, rest));
            out
        }
    }
}

/// Positional decode: take a content char, skip the separator, repeat.
/// Only valid when content is disjoint from separator glyphs (the
/// engine's loud collision rejection); returns None otherwise.
pub fn decode(sep: &[char], ys: &[char]) -> Option<Vec<char>> {
    if sep.is_empty() {
        return Some(ys.to_vec());
    }
    let mut out = Vec::new();
    let mut i = 0;
    while i < ys.len() {
        out.push(ys[i]);
        i += 1;
        if i < ys.len() {
            if ys.len() - i < sep.len() || &ys[i..i + sep.len()] != sep {
                return None;
            }
            i += sep.len();
        }
    }
    Some(out)
}

pub fn insert_at(n: usize, c: char, xs: &[char]) -> Vec<char> {
    let n = n.min(xs.len());
    let mut out = xs[..n].to_vec();
    out.push(c);
    out.extend_from_slice(&xs[n..]);
    out
}

pub fn remove_at(n: usize, xs: &[char]) -> Vec<char> {
    xs.iter()
        .enumerate()
        .filter(|(i, _)| *i != n)
        .map(|(_, c)| *c)
        .collect()
}

/// Proposed engine guard (next step): a noise/mixed answer with no
/// token of length >= 2 has no gap to encode and must be rejected
/// or reseeded loudly, like noise-symbol collisions already are.
pub fn answer_has_encodable_gap(answer: &str) -> bool {
    answer.split_whitespace().any(|t| t.chars().count() >= 2)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn all_strings(alphabet: &[char], max_len: usize) -> Vec<Vec<char>> {
        let mut out = vec![Vec::new()];
        let mut cur = vec![Vec::new()];
        for _ in 0..max_len {
            let mut next = Vec::new();
            for s in &cur {
                for c in alphabet {
                    let mut t = s.clone();
                    t.push(*c);
                    next.push(t);
                }
            }
            out.extend(next.iter().cloned());
            cur = next;
        }
        out
    }

    #[test]
    fn escape_iff_length_le_one_exhaustive() {
        let sep = ['#', '#'];
        let mut checked = 0;
        for xs in all_strings(&['a', 'b', 'x'], 5) {
            let enc = encode(&sep, &xs);
            assert_eq!(enc == xs, xs.len() <= 1, "xs={xs:?}");
            assert_eq!(decode(&sep, &enc).as_deref(), Some(xs.as_slice()));
            checked += 1;
        }
        assert_eq!(checked, 364); // 1+3+9+27+81+243
    }

    #[test]
    fn insertion_any_position_removes_to_plain_exhaustive() {
        let mut checked = 0;
        for xs in all_strings(&['a', 'b'], 5) {
            for donor in ['a', 'b', 'Z'] {
                for pos in 0..=xs.len() {
                    let distorted = insert_at(pos, donor, &xs);
                    assert_eq!(remove_at(pos, &distorted), xs);
                    checked += 1;
                }
            }
        }
        assert!(checked > 500);
    }

    #[test]
    fn insertion_collision_refutation() {
        assert_eq!(insert_at(0, 'a', &['a']), insert_at(1, 'a', &['a']));
    }

    #[test]
    fn head_mutant_never_original_and_guard() {
        for xs in all_strings(&['a', 'b'], 4) {
            if let Some((head, tail)) = xs.split_first() {
                let mutant: Vec<char> = std::iter::once(if *head == 'Z' { 'Y' } else { 'Z' })
                    .chain(tail.iter().copied())
                    .collect();
                assert_ne!(mutant, xs);
            }
        }
        assert!(!answer_has_encodable_gap("x = y"));
        assert!(!answer_has_encodable_gap("a b c"));
        assert!(!answer_has_encodable_gap("1 2 3"));
        assert!(answer_has_encodable_gap("in want of a wife"));
        assert!(answer_has_encodable_gap("العقل والوجدان"));
    }
}
