//! CPython 3.12 set-table emulation (`PySet`) for int /
//! int-tuple keys, plus the shared [`Cell`] / [`CellSet`] types.
//!
//! Moved here from the old single-crate `drawing` module during
//! the workspace restructure: generation, text and audit all
//! need `CellSet`, and keeping it in generation would force a
//! dependency cycle (generation -> text -> generation). It is
//! core vocabulary, like `blocks`, so it lives in `engine-core`;
//! `engine_generation::drawing` re-exports it for compatibility.

// ---------------------------------------------------------------------------
// PySet: CPython 3.12 set-table emulation for int / int-tuple keys.
//
// Python candidate lists in the generators are built by iterating
// sets (e.g. `[c for c in filled - holes if ...]`) and then
// `rng.choice` / `rng.shuffle` over them, so iteration order is
// part of the ruler. CPython set order is deterministic for
// int/tuple keys (no hash randomization): open addressing with
// LINEAR_PROBES=9 linear scan from the home slot, then perturb
// jumps `i = (i*5 + perturb + 1) & mask` with `perturb >>= 5`
// before each jump; post-insert resize when `fill*5 >= mask*3`
// to the smallest power of two > used*4 (used*2 above 50000);
// copy/merge/difference presizing as in setobject.c. This was
// validated against CPython 3.12.3 on random add/discard/copy/
// merge/union/difference/intersection sequences (exact iteration
// order, 200-300 trials per operation).
// ---------------------------------------------------------------------------

/// Python hash key trait.
pub trait PyHashKey: Clone + PartialEq {
    /// CPython-compatible hash.
    fn py_hash(&self) -> i64;
}

/// CPython `hash(int)` for the ranges the engine uses.
/// `i128` internally: `-n` overflowed for `n == i64::MIN`
/// (CPython `hash(-2**63) == -4`).
pub fn py_int_hash(n: i64) -> i64 {
    const MOD: u128 = (1u128 << 61) - 1;
    if n == -1 {
        return -2;
    }
    // hash(-n) == -hash(n) for n > 0 (except the -1 fixup).
    let pos = ((n as i128).unsigned_abs() % MOD) as i64;
    if n < 0 {
        if pos == 1 {
            -2
        } else {
            -pos
        }
    } else {
        pos
    }
}

impl PyHashKey for i64 {
    fn py_hash(&self) -> i64 {
        py_int_hash(*self)
    }
}

impl PyHashKey for (i64, i64) {
    fn py_hash(&self) -> i64 {
        // CPython tuplehash (xxHash-based lanes).
        const P1: u64 = 11400714785074694791;
        const P2: u64 = 14029467366897019727;
        const P5: u64 = 2870177450012600261;
        let mut acc: u64 = P5;
        for lane in [self.0, self.1] {
            acc = acc.wrapping_add((py_int_hash(lane) as u64).wrapping_mul(P2));
            acc = acc.rotate_left(31);
            acc = acc.wrapping_mul(P1);
        }
        acc = acc.wrapping_add(2u64 ^ (P5 ^ 3527539));
        if acc == u64::MAX {
            1546275796
        } else {
            acc as i64
        }
    }
}

const LINEAR_PROBES: usize = 9;

#[derive(Clone, Debug)]
/// Python set record (see the module documentation).
pub struct PySet<T: PyHashKey> {
    mask: usize,
    /// None = empty, Some(None) = dummy, Some(Some(k)) = key.
    table: Vec<Option<Option<T>>>,
    used: usize,
    fill: usize,
}

impl<T: PyHashKey> Default for PySet<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T: PyHashKey> PySet<T> {
    /// Construct a new value.
    pub fn new() -> Self {
        PySet {
            mask: 7,
            table: vec![None; 8],
            used: 0,
            fill: 0,
        }
    }

    /// Number of elements.
    pub fn len(&self) -> usize {
        self.used
    }
    /// Whether this is empty.
    pub fn is_empty(&self) -> bool {
        self.used == 0
    }

    /// Probe bound: a corrupt `PyHashKey` (hash/equality that do
    /// not agree) or a broken table invariant must fail with a
    /// message, never loop forever. Valid tables keep fill below
    /// 3/5 of the mask and terminate in a handful of jumps; this
    /// bound is orders of magnitude above any valid probe.
    fn probe_bound(&self) -> usize {
        self.table.len().saturating_mul(16).saturating_add(16)
    }

    fn lookkey(&self, key: &T) -> Option<usize> {
        let h = key.py_hash();
        let mask = self.mask;
        let mut i = (h as u64 as usize) & mask;
        let mut perturb = h as u64;
        let mut probes = 0usize;
        loop {
            probes += 1;
            assert!(probes <= self.probe_bound(), "set probe did not terminate");
            match &self.table[i] {
                None => return None,
                Some(Some(k)) if k == key => return Some(i),
                _ => {}
            }
            if i + LINEAR_PROBES <= mask {
                for j in 1..=LINEAR_PROBES {
                    match &self.table[i + j] {
                        None => return None,
                        Some(Some(k)) if k == key => return Some(i + j),
                        _ => {}
                    }
                }
            }
            perturb >>= 5;
            i = (i
                .wrapping_mul(5)
                .wrapping_add(perturb as usize)
                .wrapping_add(1))
                & mask;
        }
    }

    /// Whether this contains the value.
    pub fn contains(&self, key: &T) -> bool {
        self.lookkey(key).is_some()
    }

    fn insert_clean(&mut self, key: T) {
        let h = key.py_hash();
        let mask = self.mask;
        let mut i = (h as u64 as usize) & mask;
        let mut perturb = h as u64;
        let mut probes = 0usize;
        loop {
            probes += 1;
            assert!(probes <= self.probe_bound(), "set probe did not terminate");
            if self.table[i].is_none() {
                self.table[i] = Some(Some(key));
                self.fill += 1;
                return;
            }
            if i + LINEAR_PROBES <= mask {
                for j in 1..=LINEAR_PROBES {
                    if self.table[i + j].is_none() {
                        self.table[i + j] = Some(Some(key));
                        self.fill += 1;
                        return;
                    }
                }
            }
            perturb >>= 5;
            i = (i
                .wrapping_mul(5)
                .wrapping_add(perturb as usize)
                .wrapping_add(1))
                & mask;
        }
    }

    fn resize_to(&mut self, size: usize) {
        let old = std::mem::replace(&mut self.table, vec![None; size]);
        self.mask = size - 1;
        self.fill = 0;
        for entry in old {
            if let Some(Some(k)) = entry {
                self.insert_clean(k);
            }
        }
    }

    /// Post-insert growth: smallest power of two > minsize.
    fn resize_for_used(&mut self) {
        let minsize = if self.used > 50000 {
            self.used.saturating_mul(2)
        } else {
            self.used.saturating_mul(4)
        };
        let size = Self::presize_size(minsize);
        self.resize_to(size);
    }

    /// Add a value.
    pub fn add(&mut self, key: T) {
        let h = key.py_hash();
        let mask = self.mask;
        let mut i = (h as u64 as usize) & mask;
        let mut perturb = h as u64;
        let mut freeslot: Option<usize> = None;
        let mut probes = 0usize;
        loop {
            probes += 1;
            assert!(probes <= self.probe_bound(), "set probe did not terminate");
            match &self.table[i] {
                None => {
                    self.insert_at(i, freeslot, key);
                    return;
                }
                Some(None) => {
                    if freeslot.is_none() {
                        freeslot = Some(i);
                    }
                }
                Some(Some(k)) if *k == key => return,
                _ => {}
            }
            if i + LINEAR_PROBES <= mask {
                for j in 1..=LINEAR_PROBES {
                    match &self.table[i + j] {
                        None => {
                            self.insert_at(i + j, freeslot, key);
                            return;
                        }
                        Some(None) => {
                            // CPython overwrites freeslot with each
                            // dummy in the linear window.
                            freeslot = Some(i + j);
                        }
                        Some(Some(k)) if *k == key => return,
                        _ => {}
                    }
                }
            }
            perturb >>= 5;
            i = (i
                .wrapping_mul(5)
                .wrapping_add(perturb as usize)
                .wrapping_add(1))
                & mask;
        }
    }

    fn insert_at(&mut self, empty_slot: usize, freeslot: Option<usize>, key: T) {
        match freeslot {
            Some(slot) => {
                self.table[slot] = Some(Some(key));
                self.used += 1;
            }
            None => {
                self.fill += 1;
                self.table[empty_slot] = Some(Some(key));
                self.used += 1;
                if self.fill.saturating_mul(5) >= self.mask.saturating_mul(3) {
                    self.resize_for_used();
                }
            }
        }
    }

    /// Discard a value if present.
    pub fn discard(&mut self, key: &T) {
        if let Some(i) = self.lookkey(key) {
            self.table[i] = Some(None);
            self.used -= 1;
        }
    }

    /// Iteration in CPython table order.
    pub fn iter(&self) -> impl Iterator<Item = &T> {
        self.table.iter().filter_map(|e| match e {
            Some(Some(k)) => Some(k),
            _ => None,
        })
    }

    /// Elements as a vector.
    pub fn to_vec(&self) -> Vec<T> {
        self.iter().cloned().collect()
    }

    fn presize_size(minsize: usize) -> usize {
        // Checked doubling: `size *= 2` wrapped (release) /
        // panicked (debug) for a minsize near usize::MAX. This
        // panic is a proven-invariant alarm, not input-reachable:
        // every caller derives `minsize` from `self.used`
        // (private field, `used <= table.len()`, and the table
        // is an allocated `Vec`, so `used` is bounded by memory
        // actually held -- doubling past `usize::MAX` would need
        // a table of >2^62 slots). No public constructor takes a
        // size. Kept loud so a broken invariant can never wrap
        // into a small table that corrupts the set.
        let mut size = 8usize;
        while size <= minsize {
            size = size
                .checked_mul(2)
                .unwrap_or_else(|| panic!("set table size overflow for {minsize} elements"));
        }
        size
    }

    /// Python `set.copy()`.
    pub fn copy(&self) -> PySet<T> {
        let size = Self::presize_size(self.used.saturating_mul(2));
        let mut r = PySet {
            mask: size - 1,
            table: vec![None; size],
            used: 0,
            fill: 0,
        };
        if size == self.mask + 1 && self.fill == self.used {
            r.table = self.table.clone();
            r.fill = self.fill;
            r.used = self.used;
            return r;
        }
        for k in self.iter() {
            r.insert_clean(k.clone());
            r.used += 1;
        }
        r
    }

    /// Python `self |= other` / `self.update(other)` for sets.
    pub fn merge(&mut self, other: &PySet<T>) {
        if self.used == 0 && other.used > 0 {
            *self = other.copy();
            return;
        }
        if (self.fill.saturating_add(other.used)).saturating_mul(5) >= self.mask.saturating_mul(3) {
            let size = Self::presize_size(self.used.saturating_add(other.used).saturating_mul(2));
            if size > self.mask + 1 {
                self.resize_to(size);
            }
        }
        for k in other.iter() {
            self.add(k.clone());
        }
    }

    /// Python `self | other`.
    pub fn union(&self, other: &PySet<T>) -> PySet<T> {
        let mut r = self.copy();
        r.merge(other);
        r
    }

    /// Python `self - other`.
    pub fn difference(&self, other: &PySet<T>) -> PySet<T> {
        if other.used.saturating_add(1).saturating_mul(4) <= self.used {
            let mut r = self.copy();
            for k in other.iter() {
                r.discard(k);
            }
            r
        } else {
            let mut r = PySet::new();
            for k in self.iter() {
                if !other.contains(k) {
                    r.add(k.clone());
                }
            }
            r
        }
    }

    /// Python `self & other` (iterates the smaller set).
    pub fn intersection(&self, other: &PySet<T>) -> PySet<T> {
        let mut r = PySet::new();
        if self.used <= other.used {
            for k in self.iter() {
                if other.contains(k) {
                    r.add(k.clone());
                }
            }
        } else {
            for k in other.iter() {
                if self.contains(k) {
                    r.add(k.clone());
                }
            }
        }
        r
    }
}

impl<T: PyHashKey> FromIterator<T> for PySet<T> {
    fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> Self {
        let mut s = PySet::new();
        for k in iter {
            s.add(k);
        }
        s
    }
}

/// Cell type.
pub type Cell = (i64, i64);
/// Cell set type.
pub type CellSet = PySet<Cell>;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pyrng::PyRandom;

    #[test]
    fn int_hash_extremes_match_cpython() {
        // CPython vectors (2026-12-20); i64::MIN overflowed
        // `-n` before the i128 rewrite.
        assert_eq!(py_int_hash(i64::MIN), -4);
        assert_eq!(py_int_hash(-1), -2);
        assert_eq!(py_int_hash(0), 0);
        assert_eq!(py_int_hash((1i64 << 61) - 1), 0);
        assert_eq!(py_int_hash(1i64 << 61), 1);
        assert_eq!(py_int_hash(-(1i64 << 61)), -2);
        assert_eq!((i64::MIN, i64::MIN).py_hash(), 9047816064206238837);
        // A set keyed at the extremes works end to end.
        let mut s: CellSet = CellSet::new();
        s.add((i64::MIN, i64::MAX));
        s.add((i64::MAX, i64::MIN));
        assert!(s.contains(&(i64::MIN, i64::MAX)));
        assert_eq!(s.len(), 2);
        s.discard(&(i64::MIN, i64::MAX));
        assert!(!s.contains(&(i64::MIN, i64::MAX)));
    }

    #[test]
    fn churn_and_set_ops() {
        // Add/discard churn against a std reference: no lost
        // keys, no infinite probe, exact lengths.
        let mut s: PySet<i64> = PySet::new();
        let mut reference = std::collections::HashSet::new();
        let mut rng = PyRandom::new(99);
        for _ in 0..20_000 {
            let k = rng.randrange(500) - 250;
            if rng.randrange(2) == 0 {
                s.add(k);
                reference.insert(k);
            } else {
                s.discard(&k);
                reference.remove(&k);
            }
        }
        assert_eq!(s.len(), reference.len());
        assert!(s.iter().all(|k| reference.contains(k)));
        // Empty-set operations are empty, not panics.
        let empty: PySet<i64> = PySet::new();
        assert!(empty.copy().is_empty());
        assert!(empty.union(&empty).is_empty());
        assert!(empty.difference(&s).is_empty());
        assert!(s.difference(&empty).len() == s.len());
        assert!(s.intersection(&empty).is_empty());
        let mut merged = PySet::new();
        merged.merge(&s);
        assert_eq!(merged.len(), s.len());
    }

    #[test]
    #[should_panic(expected = "set probe did not terminate")]
    fn corrupt_full_table_probe_panics() {
        // A hand-broken invariant (full table, no empty slot)
        // must fail with a message, never loop forever.
        let s: PySet<i64> = PySet {
            mask: 7,
            table: (0..8).map(|i| Some(Some(i))).collect(),
            used: 8,
            fill: 8,
        };
        let _ = s.contains(&99);
    }
}
