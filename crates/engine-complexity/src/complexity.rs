//! Creative complexity mechanisms. Faithful port of
//! `engine/complexity.py` (Mohamed, 2026-12-18): seven
//! mechanisms, each with MEASURED parameters
//! ([`MechanismParams`]: breadth k, freshness space N estimate
//! with basis, permutation count P, audit gain where valid
//! and the reason where not).
//!
//! 1. Symbol-permutation variants ([`permute_task`]).
//! 2. Composed multi-layer tasks ([`compose_semantic`]).
//! 3. Nested encoding ([`nested_semantic`]).
//! 4. Cross-family bundle exam ([`generate_bundle`]).
//! 5. Priming-resistance variants ([`prime_task`],
//!    [`prime_semantic_task`]).
//! 6. Self-verification subtask (checksum family).
//! 7. Audit-driven selection ([`select_by_audit`]).
//!
//! Honest boundaries (as in Python): the shortcut audit is
//! only valid on public-rule tasks; semantic/composed/nested
//! audit_gain is None with the reason recorded. The audit is
//! expensive (~2-16 s per 5x5 task, >120 s for one 7x7
//! symmetry task, measured 2026-12-18), so audit-driven
//! selection is practical only on small grids. Freshness N
//! values are estimates with the basis named. Nothing here
//! measures a model; hH is untouched.

use engine_audit::audit::audit_task;
use engine_core::blocks::{Block, Drawing, COLORS, SYMBOLS};
use engine_core::program::{Rule, Task};
use engine_core::pyrng::PyRandom;
use engine_generation::drawing::{generate_propagation_task, PropagationOptions};
use engine_text::semantic::{
    arabic_glyphs, decode_semantic, generate_arithmetic_task, generate_glyph_task,
    generate_word_task, leak_check, SemanticOptions, SemanticResult, SemanticTask,
    ARABIC_GLYPH_TABLE,
};
use engine_text::textgen;
use engine_uniqueness::propagate::prove_unique;
use engine_verify::verify::{verify_answer, verify_drawing, WriteResult};
use std::collections::{BTreeSet, HashSet};
use std::time::Instant;

/// Propagation families.
pub const PROPAGATION_FAMILIES: [&str; 6] = [
    "symmetry",
    "tiling",
    "pyramid",
    "irregular",
    "symmetry_tiling",
    "symmetry_irregular",
];

/// Bundle families.
pub const BUNDLE_FAMILIES: [&str; 9] = [
    "symmetry",
    "tiling",
    "pyramid",
    "irregular",
    "symmetry_tiling",
    "symmetry_irregular",
    "semantic_arithmetic",
    "semantic_glyph",
    "semantic_word",
];

const PRIVATE_AUDIT_REASON: &str = "audit not valid: rules are engine-private \
    (they pin the ideal); auditing would hand baselines the answer key";

// ---------------------------------------------------------------------------
// BigInt: Python ints are arbitrary precision (bundle freshness
// is a product of 2^31 seed spaces) and Python statistics are
// exact-rational. Minimal signed bigint, std only.
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
/// Big integer record (see the module documentation).
pub struct BigInt {
    negative: bool,
    /// Little-endian magnitude, trimmed; empty = zero.
    mag: Vec<u32>,
}

impl BigInt {
    /// Zero.
    pub fn zero() -> BigInt {
        BigInt {
            negative: false,
            mag: Vec::new(),
        }
    }
    /// From i64.
    pub fn from_i64(v: i64) -> BigInt {
        BigInt::from_u64_mag(v.unsigned_abs(), v < 0)
    }
    /// From u64.
    pub fn from_u64(v: u64) -> BigInt {
        BigInt::from_u64_mag(v, false)
    }
    fn from_u64_mag(v: u64, negative: bool) -> BigInt {
        let mut mag = vec![(v & 0xffff_ffff) as u32, (v >> 32) as u32];
        while mag.last() == Some(&0) {
            mag.pop();
        }
        BigInt {
            negative: negative && !mag.is_empty(),
            mag,
        }
    }
    /// Whether this is zero.
    pub fn is_zero(&self) -> bool {
        self.mag.is_empty()
    }
    fn trimmed(mut mag: Vec<u32>, negative: bool) -> BigInt {
        while mag.last() == Some(&0) {
            mag.pop();
        }
        BigInt {
            negative: negative && !mag.is_empty(),
            mag,
        }
    }
    fn cmp_mag(&self, other: &BigInt) -> std::cmp::Ordering {
        if self.mag.len() != other.mag.len() {
            return self.mag.len().cmp(&other.mag.len());
        }
        for i in (0..self.mag.len()).rev() {
            if self.mag[i] != other.mag[i] {
                return self.mag[i].cmp(&other.mag[i]);
            }
        }
        std::cmp::Ordering::Equal
    }
    fn add_mag(&self, other: &BigInt) -> Vec<u32> {
        let mut out = Vec::with_capacity(self.mag.len().max(other.mag.len()) + 1);
        let mut carry: u64 = 0;
        for i in 0..self.mag.len().max(other.mag.len()) {
            let a = *self.mag.get(i).unwrap_or(&0) as u64;
            let b = *other.mag.get(i).unwrap_or(&0) as u64;
            let sum = a + b + carry;
            out.push((sum & 0xffff_ffff) as u32);
            carry = sum >> 32;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        out
    }
    /// |self| - |other|, requires |self| >= |other|.
    fn sub_mag(&self, other: &BigInt) -> Vec<u32> {
        let mut out = Vec::with_capacity(self.mag.len());
        let mut borrow: i64 = 0;
        for (i, &word) in self.mag.iter().enumerate() {
            let a = word as i64;
            let b = *other.mag.get(i).unwrap_or(&0) as i64;
            let mut diff = a - b - borrow;
            if diff < 0 {
                diff += 1 << 32;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(diff as u32);
        }
        out
    }
    /// Add a value.
    pub fn add(&self, other: &BigInt) -> BigInt {
        if self.negative == other.negative {
            BigInt::trimmed(self.add_mag(other), self.negative)
        } else {
            match self.cmp_mag(other) {
                std::cmp::Ordering::Equal => BigInt::zero(),
                std::cmp::Ordering::Greater => BigInt::trimmed(self.sub_mag(other), self.negative),
                std::cmp::Ordering::Less => BigInt::trimmed(other.sub_mag(self), other.negative),
            }
        }
    }
    /// Subtract.
    pub fn sub(&self, other: &BigInt) -> BigInt {
        let negated = BigInt {
            negative: !other.negative && !other.is_zero(),
            mag: other.mag.clone(),
        };
        self.add(&negated)
    }
    /// Multiply.
    pub fn mul(&self, other: &BigInt) -> BigInt {
        if self.is_zero() || other.is_zero() {
            return BigInt::zero();
        }
        let mut out = vec![0u32; self.mag.len() + other.mag.len()];
        for (i, &a) in self.mag.iter().enumerate() {
            let mut carry: u64 = 0;
            for (j, &b) in other.mag.iter().enumerate() {
                let idx = i + j;
                let cur = out[idx] as u64 + a as u64 * b as u64 + carry;
                out[idx] = (cur & 0xffff_ffff) as u32;
                carry = cur >> 32;
            }
            let mut idx = i + other.mag.len();
            while carry > 0 {
                let cur = out[idx] as u64 + carry;
                out[idx] = (cur & 0xffff_ffff) as u32;
                carry = cur >> 32;
                idx += 1;
            }
        }
        BigInt::trimmed(out, self.negative != other.negative)
    }
    /// Multiply by a u64.
    pub fn mul_u64(&self, v: u64) -> BigInt {
        self.mul(&BigInt::from_u64(v))
    }
    /// Shift left.
    pub fn shl(&self, bits: usize) -> BigInt {
        if self.is_zero() {
            return BigInt::zero();
        }
        let words = bits / 32;
        let rem = bits % 32;
        let mut out = vec![0u32; words];
        if rem == 0 {
            out.extend_from_slice(&self.mag);
        } else {
            let mut carry: u32 = 0;
            for &w in &self.mag {
                out.push((w << rem) | carry);
                carry = w >> (32 - rem);
            }
            if carry > 0 {
                out.push(carry);
            }
        }
        BigInt::trimmed(out, self.negative)
    }
    /// Magnitude shifted right (floor for the absolute value);
    /// also reports whether any dropped bit was set.
    fn shr_mag(&self, bits: usize) -> (BigInt, bool) {
        let words = bits / 32;
        let rem = bits % 32;
        let mut dropped = false;
        for &word in &self.mag[..words.min(self.mag.len())] {
            if word != 0 {
                dropped = true;
            }
        }
        if words >= self.mag.len() {
            return (BigInt::zero(), dropped || !self.is_zero());
        }
        if rem > 0 && self.mag[words] & ((1u32 << rem) - 1) != 0 {
            dropped = true;
        }
        let mut out = Vec::new();
        for i in words..self.mag.len() {
            let low = self.mag[i] >> rem;
            let high = if rem > 0 && i + 1 < self.mag.len() {
                self.mag[i + 1] << (32 - rem)
            } else {
                0
            };
            out.push(low | high);
        }
        (BigInt::trimmed(out, false), dropped)
    }
    fn bitlen(&self) -> usize {
        match self.mag.last() {
            None => 0,
            Some(&top) => (self.mag.len() - 1) * 32 + (32 - top.leading_zeros() as usize),
        }
    }
    /// Divide magnitude by a small (u64) divisor.
    fn divmod_small(&self, d: u64) -> (BigInt, u64) {
        let mut out = vec![0u32; self.mag.len()];
        let mut rem: u128 = 0;
        for i in (0..self.mag.len()).rev() {
            let cur = (rem << 32) | self.mag[i] as u128;
            out[i] = (cur / d as u128) as u32;
            rem = cur % d as u128;
        }
        (BigInt::trimmed(out, false), rem as u64)
    }
    fn to_u64(&self) -> u64 {
        let lo = *self.mag.first().unwrap_or(&0) as u64;
        let hi = *self.mag.get(1).unwrap_or(&0) as u64;
        lo | (hi << 32)
    }
    /// Decimal string (Python `str(int)`).
    pub fn to_decimal_string(&self) -> String {
        if self.is_zero() {
            return "0".to_string();
        }
        let mut chunks: Vec<u64> = Vec::new();
        let mut cur = BigInt {
            negative: false,
            mag: self.mag.clone(),
        };
        while !cur.is_zero() {
            let (q, r) = cur.divmod_small(1_000_000_000);
            chunks.push(r);
            cur = q;
        }
        let mut out = if self.negative {
            "-".to_string()
        } else {
            String::new()
        };
        out.push_str(&chunks.last().unwrap().to_string());
        for chunk in chunks.iter().rev().skip(1) {
            out.push_str(&format!("{chunk:09}"));
        }
        out
    }
    /// log10 of a positive integer, matching Python
    /// `math.log10(int)` to the last ulp in practice: computed
    /// from the decimal string's leading digits.
    pub fn log10(&self) -> f64 {
        let s = self.to_decimal_string();
        let digits = s.trim_start_matches('-');
        let take = digits.len().min(17);
        let head: f64 = digits[..take].parse().unwrap_or(1.0);
        (digits.len() - take) as f64 + head.log10()
    }
}

impl std::fmt::Display for BigInt {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.to_decimal_string())
    }
}

/// Round a non-negative BigInt magnitude (plus sticky bit for
/// a known positive fraction below its least bit) times
/// 2^exp2 to the nearest f64, ties to even.
fn round_mag_to_f64(q: &BigInt, sticky: bool, exp2: i32, negative: bool) -> f64 {
    if q.is_zero() {
        return if negative { -0.0 } else { 0.0 };
    }
    let bitlen = q.bitlen();
    let (kept, exp) = if bitlen <= 53 {
        (q.to_u64(), exp2)
    } else {
        let drop = bitlen - 53;
        let (kept_big, dropped_any) = q.shr_mag(drop);
        let mut kept = kept_big.to_u64();
        // Compare dropped bits against exactly half.
        let half = BigInt::from_u64(1).shl(drop - 1);
        let dropped = q.sub(&kept_big.shl(drop));
        let cmp = dropped.cmp_mag(&half);
        let round_up = cmp == std::cmp::Ordering::Greater
            || (cmp == std::cmp::Ordering::Equal
                && (sticky || dropped_any && false || kept % 2 == 1));
        if round_up {
            kept += 1;
        }
        if kept >> 53 != 0 {
            kept >>= 1;
            (kept, exp2 + drop as i32 + 1)
        } else {
            (kept, exp2 + drop as i32)
        }
    };
    let value = kept as f64 * 2f64.powi(exp);
    if negative {
        -value
    } else {
        value
    }
}

/// Exact value of `num / den * 2^pow2` rounded to f64
/// (den > 0), as Python's exact-rational statistics produce.
fn ratio_to_f64(num: &BigInt, den: u64, pow2: i32) -> f64 {
    if num.is_zero() || den == 0 {
        return 0.0;
    }
    let negative = num.negative;
    let mag = BigInt {
        negative: false,
        mag: num.mag.clone(),
    };
    // Scale so the quotient has about 64 bits, then round.
    let den_bits = 64 - den.leading_zeros() as i64;
    let shift: i64 = 64 - (mag.bitlen() as i64 - den_bits);
    if shift >= 0 {
        let scaled = mag.shl(shift as usize);
        let (q, r) = scaled.divmod_small(den);
        round_mag_to_f64(&q, r > 0, pow2 - shift as i32, negative)
    } else {
        let (shrunk, dropped) = mag.shr_mag((-shift) as usize);
        let (q, r) = shrunk.divmod_small(den);
        round_mag_to_f64(&q, dropped || r > 0, pow2 - shift as i32, negative)
    }
}

/// Decompose finite f64s to integers a_i with x_i = a_i *
/// 2^emin exactly (Python statistics' exact arithmetic).
fn exact_scaled_ints(vals: &[f64]) -> (Vec<BigInt>, i32) {
    let mut parts: Vec<(i64, i32)> = Vec::new(); // (mantissa, exp)
    let mut emin = i32::MAX;
    for &v in vals {
        if v == 0.0 {
            parts.push((0, 0));
            continue;
        }
        let bits = v.to_bits();
        let sign = if bits >> 63 != 0 { -1i64 } else { 1 };
        let exp_field = ((bits >> 52) & 0x7ff) as i32;
        let frac = (bits & ((1u64 << 52) - 1)) as i64;
        let (mantissa, exp) = if exp_field == 0 {
            (frac, -1074)
        } else {
            (frac + (1i64 << 52), exp_field - 1075)
        };
        let mantissa = sign * mantissa;
        // Strip trailing zero bits to keep integers small.
        let mut m = mantissa;
        let mut e = exp;
        while m != 0 && m % 2 == 0 {
            m /= 2;
            e += 1;
        }
        emin = emin.min(e);
        parts.push((m, e));
    }
    if emin == i32::MAX {
        emin = 0;
    }
    let ints = parts
        .iter()
        .map(|&(m, e)| {
            if m == 0 {
                BigInt::zero()
            } else {
                BigInt::from_i64(m).shl((e - emin) as usize)
            }
        })
        .collect();
    (ints, emin)
}

/// Python `statistics.fmean`: exact sum / n, correctly rounded.
pub fn exact_fmean(vals: &[f64]) -> f64 {
    let (ints, emin) = exact_scaled_ints(vals);
    let mut sum = BigInt::zero();
    for a in &ints {
        sum = sum.add(a);
    }
    ratio_to_f64(&sum, vals.len() as u64, emin)
}

/// Python `statistics.pvariance`: exact population variance,
/// correctly rounded.
pub fn exact_pvariance(vals: &[f64]) -> f64 {
    let (ints, emin) = exact_scaled_ints(vals);
    let n = vals.len() as u64;
    let mut sum = BigInt::zero();
    let mut sumsq = BigInt::zero();
    for a in &ints {
        sum = sum.add(a);
        sumsq = sumsq.add(&a.mul(a));
    }
    // var = (n*sum(a^2) - sum(a)^2) / n^2 * 2^(2*emin)
    let numerator = sumsq.mul_u64(n).sub(&sum.mul(&sum));
    ratio_to_f64(&numerator, n * n, 2 * emin)
}

// ---------------------------------------------------------------------------
// MechanismParams
// ---------------------------------------------------------------------------

/// One `extra` value (Python dict of heterogeneous objects).
#[derive(Clone, Debug, PartialEq)]
pub enum ParamValue {
    /// Integer variant.
    Int(i64),
    /// Float variant.
    Float(f64),
    /// Boolean variant.
    Bool(bool),
    /// String variant.
    Str(String),
    /// String list variant.
    StrList(Vec<String>),
    /// Integer list variant.
    IntList(Vec<i64>),
    /// Ordered string dict (plain_symbol_map).
    Dict(Vec<(String, String)>),
}

impl ParamValue {
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        match self {
            ParamValue::Int(v) => v.to_string(),
            ParamValue::Float(v) => format!("{v}"),
            ParamValue::Bool(v) => v.to_string(),
            ParamValue::Str(v) => engine_core::json_str(v),
            ParamValue::StrList(v) => format!(
                "[{}]",
                v.iter()
                    .map(|s| engine_core::json_str(s))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            ParamValue::IntList(v) => format!(
                "[{}]",
                v.iter()
                    .map(|n| n.to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            ParamValue::Dict(v) => format!(
                "{{{}}}",
                v.iter()
                    .map(|(k, val)| format!(
                        "{}: {}",
                        engine_core::json_str(k),
                        engine_core::json_str(val)
                    ))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        }
    }
}

/// Measured parameters for one mechanism instance.
#[derive(Clone, Debug, PartialEq)]
pub struct MechanismParams {
    /// Mechanism tag.
    pub mechanism: String,
    /// Breadth parameter k.
    pub breadth_k: usize,
    /// Freshness space size N (estimate).
    pub freshness_space_n: Option<BigInt>,
    /// Basis of the freshness estimate.
    pub freshness_basis: String,
    /// Permutation count P.
    pub permutation_count_p: i64,
    /// Audit gain.
    pub audit_gain: Option<f64>,
    /// Basis of the audit gain.
    pub audit_basis: String,
    /// Extra data.
    pub extra: Vec<(String, ParamValue)>,
}

impl MechanismParams {
    /// Construct a new value.
    pub fn new(mechanism: &str) -> MechanismParams {
        MechanismParams {
            mechanism: mechanism.to_string(),
            breadth_k: 1,
            freshness_space_n: None,
            freshness_basis: String::new(),
            permutation_count_p: 1,
            audit_gain: None,
            audit_basis: "not measured in construction; use measure_audit_gain".to_string(),
            extra: Vec::new(),
        }
    }
    /// Extra value by key, if present.
    pub fn extra_get(&self, key: &str) -> Option<&ParamValue> {
        self.extra.iter().find(|(k, _)| k == key).map(|(_, v)| v)
    }
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        let extra: Vec<String> = self
            .extra
            .iter()
            .map(|(k, v)| format!("{}: {}", engine_core::json_str(k), v.to_json()))
            .collect();
        format!(
            "{{\"mechanism\": {}, \"breadth_k\": {}, \
             \"freshness_space_N\": {}, \"freshness_basis\": {}, \
             \"permutation_count_P\": {}, \"audit_gain\": {}, \
             \"audit_basis\": {}, \"extra\": {{{}}}}}",
            engine_core::json_str(&self.mechanism),
            self.breadth_k,
            match &self.freshness_space_n {
                Some(n) => n.to_decimal_string(),
                None => "null".to_string(),
            },
            engine_core::json_str(&self.freshness_basis),
            self.permutation_count_p,
            match self.audit_gain {
                Some(g) => format!("{g}"),
                None => "null".to_string(),
            },
            engine_core::json_str(&self.audit_basis),
            extra.join(", ")
        )
    }
}

/// P(n, r) = n*(n-1)*...*(n-r+1).
pub fn falling_factorial(n: i64, r: i64) -> i64 {
    if r < 0 || n < 0 || r > n {
        return 0;
    }
    let mut out: i64 = 1;
    for i in 0..r {
        out *= n - i;
    }
    out
}

fn factorial(n: i64) -> i64 {
    let mut out: i64 = 1;
    for i in 2..=n {
        out *= i;
    }
    out
}

fn copy_task(task: &Task) -> Task {
    task.clone()
}

fn map_lookup<'a>(map: &'a [(String, String)], key: &'a str) -> &'a str {
    map.iter()
        .find(|(k, _)| k == key)
        .map(|(_, v)| v.as_str())
        .unwrap_or(key)
}

/// Rule with colour/symbol labels relabelled.
fn map_rule(rule: &Rule, color_map: &[(String, String)], symbol_map: &[(String, String)]) -> Rule {
    let mut params: Vec<(String, String)> = rule.params.clone();
    let set = |params: &mut Vec<(String, String)>, key: &str, value: String| {
        if let Some(entry) = params.iter_mut().find(|(k, _)| k == key) {
            entry.1 = value;
        }
    };
    let get = |params: &[(String, String)], key: &str| -> String {
        params
            .iter()
            .find(|(k, _)| k == key)
            .map(|(_, v)| v.clone())
            .unwrap_or_default()
    };
    match rule.kind.as_str() {
        "count" | "percentage" => {
            let target = get(&params, "target");
            if target == "color" {
                let v = get(&params, "value");
                set(&mut params, "value", map_lookup(color_map, &v).to_string());
            } else if target == "symbol" {
                let v = get(&params, "value");
                set(&mut params, "value", map_lookup(symbol_map, &v).to_string());
            }
        }
        "mixed" => {
            let target = get(&params, "target");
            let mapping: &[(String, String)] = if target == "color" {
                color_map
            } else if target == "symbol" {
                symbol_map
            } else {
                &[]
            };
            for key in ["value1", "value2"] {
                let v = get(&params, key);
                set(&mut params, key, map_lookup(mapping, &v).to_string());
            }
        }
        "equal_division" => {
            let target = get(&params, "target");
            let mapping: &[(String, String)] = if target == "color" {
                color_map
            } else if target == "symbol" {
                symbol_map
            } else {
                &[]
            };
            let values = get(&params, "values");
            let mapped: Vec<String> = values
                .split(',')
                .map(|v| map_lookup(mapping, v).to_string())
                .collect();
            set(&mut params, "values", mapped.join(","));
        }
        "adjacency_ban" | "adjacency_require" => {
            for key in ["first", "second"] {
                let v = get(&params, key);
                let (side_kind, side_val) = match v.split_once(':') {
                    Some((k, val)) => (k.to_string(), val.to_string()),
                    None => (v.clone(), String::new()),
                };
                if side_kind == "color" {
                    set(
                        &mut params,
                        key,
                        format!("color:{}", map_lookup(color_map, &side_val)),
                    );
                } else if side_kind == "symbol" {
                    set(
                        &mut params,
                        key,
                        format!("symbol:{}", map_lookup(symbol_map, &side_val)),
                    );
                }
            }
        }
        "position" => {
            let c = get(&params, "color");
            set(&mut params, "color", map_lookup(color_map, &c).to_string());
            let s = get(&params, "symbol");
            set(
                &mut params,
                "symbol",
                map_lookup(symbol_map, &s).to_string(),
            );
        }
        _ => {}
    }
    let pairs: Vec<(&str, &str)> = params
        .iter()
        .map(|(k, v)| (k.as_str(), v.as_str()))
        .collect();
    Rule::from_pairs(&rule.kind, &pairs)
}

/// (P_total, P_effective) for a task's alphabets.
pub fn permutation_counts(task: &Task) -> (i64, i64) {
    let nc = task.allowed_colors.len() as i64;
    let ns = task.allowed_symbols.len() as i64;
    let uc = task.ideal.colors_used().len() as i64;
    let us = task.ideal.symbols_used().len() as i64;
    (
        factorial(nc) * factorial(ns),
        falling_factorial(nc, uc) * falling_factorial(ns, us),
    )
}

#[derive(Clone, Debug, PartialEq)]
/// Permutation variant record (see the module documentation).
pub struct PermutationVariant {
    /// The underlying task.
    pub task: Task,
    /// Colour map.
    pub color_map: Vec<(String, String)>,
    /// Symbol map.
    pub symbol_map: Vec<(String, String)>,
    /// Variant ideal verdict.
    pub variant_ideal_verdict: f64,
    /// Original answer verdict.
    pub original_answer_verdict: f64,
    /// Original cells matching.
    pub original_cells_matching: usize,
    /// Cells changed.
    pub cells_changed: usize,
    /// Rule parameters as sorted (key, value) pairs.
    pub params: MechanismParams,
}

impl PermutationVariant {
    /// Prompt text sent to the model.
    pub fn prompt(&self) -> &str {
        &self.task.prompt
    }
}

fn expanded_alphabet(allowed: &[String], pool: &[&str]) -> Vec<String> {
    let mut out: Vec<String> = allowed.to_vec();
    for label in pool {
        if out.len() >= 2 {
            break;
        }
        if !out.iter().any(|l| l == label) {
            out.push(label.to_string());
        }
    }
    out
}

/// Seed-parameterised symbol/colour permutation variant.
/// Rules, ideal and prompt relabelled consistently; the
/// permutation moves at least one used label, and both
/// directions are VERIFIED before issuing (variant ideal
/// 1.0, original ideal < 1.0). Refuses semantic/private-rule
/// tasks.
pub fn permute_task(task: &Task, seed: i64) -> Result<PermutationVariant, String> {
    if task.description.starts_with("SEMANTIC") || task.uniqueness_method.contains("private") {
        return Err("permute_task refuses private-rule (semantic) tasks: \
             the prompt must not be regenerated from private rules"
            .to_string());
    }
    let colors = expanded_alphabet(&task.allowed_colors, &COLORS);
    let symbols = expanded_alphabet(&task.allowed_symbols, &SYMBOLS);
    let used_colors: BTreeSet<String> = task.ideal.colors_used().into_iter().collect();
    let used_symbols: BTreeSet<String> = task.ideal.symbols_used().into_iter().collect();
    let mut rng = PyRandom::seed_i128(seed as i128);

    let build = |color_map: &[(String, String)], symbol_map: &[(String, String)]| -> Task {
        let new_ideal = Drawing::from_cells(
            task.width,
            task.height,
            task.ideal
                .filled_cells()
                .iter()
                .map(|b| {
                    Block::new(
                        b.x,
                        b.y,
                        map_lookup(color_map, &b.color).to_string(),
                        map_lookup(symbol_map, &b.symbol).to_string(),
                    )
                })
                .collect::<Vec<_>>(),
        );
        let mut variant = copy_task(task);
        variant.task_id = format!("{}-PERM{seed}", task.task_id);
        variant.allowed_colors = colors
            .iter()
            .map(|c| map_lookup(color_map, c).to_string())
            .collect();
        variant.allowed_symbols = symbols
            .iter()
            .map(|s| map_lookup(symbol_map, s).to_string())
            .collect();
        variant.rules = task
            .rules
            .iter()
            .map(|r| map_rule(r, color_map, symbol_map))
            .collect();
        variant
            .rules
            .sort_by_key(engine_core::program::rule_sort_key);
        variant.ideal = new_ideal;
        variant.uniqueness_detail = format!(
            "{}; symbol-permutation variant seed={seed} \
             (structure unchanged, labels permuted)",
            task.uniqueness_detail
        );
        variant.description = textgen::describe(&variant);
        variant.prompt = textgen::prompt(&variant);
        variant
    };

    type LabelMap = Vec<(String, String)>;
    let mut attempts: Vec<(LabelMap, LabelMap)> = Vec::new();
    for _ in 0..200 {
        let mut pc = colors.clone();
        let mut ps = symbols.clone();
        rng.shuffle(&mut pc);
        rng.shuffle(&mut ps);
        attempts.push((
            colors.iter().cloned().zip(pc).collect(),
            symbols.iter().cloned().zip(ps).collect(),
        ));
    }
    if !used_colors.is_empty() && colors.len() >= 2 {
        let first = used_colors.iter().next().unwrap().clone();
        let other = colors.iter().find(|c| **c != first).unwrap().clone();
        let cmap: LabelMap = colors
            .iter()
            .map(|c| {
                let mapped = if *c == first {
                    other.clone()
                } else if *c == other {
                    first.clone()
                } else {
                    c.clone()
                };
                (c.clone(), mapped)
            })
            .collect();
        attempts.push((
            cmap,
            symbols.iter().map(|s| (s.clone(), s.clone())).collect(),
        ));
    }

    for (color_map, symbol_map) in attempts {
        let moved = used_colors.iter().any(|c| map_lookup(&color_map, c) != c)
            || used_symbols.iter().any(|s| map_lookup(&symbol_map, s) != s);
        if !moved {
            continue;
        }
        let variant = build(&color_map, &symbol_map);
        let ideal_verdict = verify_drawing(&variant, &variant.ideal).verdict;
        if ideal_verdict != 1.0 {
            continue;
        }
        let original = verify_drawing(&variant, &task.ideal);
        if original.verdict >= 1.0 {
            continue;
        }
        let (p_total, p_eff) = permutation_counts(&variant);
        let mut cells_changed = 0usize;
        for y in 0..task.height {
            for x in 0..task.width {
                if task.ideal.cells[y][x] != variant.ideal.cells[y][x] {
                    cells_changed += 1;
                }
            }
        }
        let mut params = MechanismParams::new("symbol-permutation");
        params.freshness_space_n = Some(BigInt::from_i64(p_eff));
        params.freshness_basis = "exact: distinct ideals reachable by relabelling \
             this task (injective assignments of used labels)"
            .to_string();
        params.permutation_count_p = p_total;
        params.extra = vec![
            ("P_effective".to_string(), ParamValue::Int(p_eff)),
            (
                "used_colors".to_string(),
                ParamValue::StrList(used_colors.iter().cloned().collect()),
            ),
            (
                "used_symbols".to_string(),
                ParamValue::StrList(used_symbols.iter().cloned().collect()),
            ),
            (
                "alphabet_colors".to_string(),
                ParamValue::StrList(colors.clone()),
            ),
            (
                "alphabet_symbols".to_string(),
                ParamValue::StrList(symbols.clone()),
            ),
            (
                "original_answer_verdict_on_variant".to_string(),
                ParamValue::Float(original.verdict),
            ),
            (
                "cells_changed".to_string(),
                ParamValue::Int(cells_changed as i64),
            ),
        ];
        return Ok(PermutationVariant {
            task: variant,
            color_map,
            symbol_map,
            variant_ideal_verdict: ideal_verdict,
            original_answer_verdict: original.verdict,
            original_cells_matching: original.cells_matching,
            cells_changed,
            params,
        });
    }
    Err("no permutation moved a used label while keeping the \
         variant ideal at 1.0 and the original answer below 1.0"
        .to_string())
}

#[derive(Clone, Debug, PartialEq)]
/// Audit gain measurement record (see the module documentation).
pub struct AuditGainMeasurement {
    /// Task id.
    pub task_id: String,
    /// Audit gain.
    pub audit_gain: f64,
    /// Shortcut solves.
    pub shortcut_solves: bool,
    /// Total rules.
    pub rules_total: usize,
    /// Elapsed wall-clock seconds (reporting only; never cuts a search).
    pub seconds: f64,
}

impl AuditGainMeasurement {
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        format!(
            "{{\"task_id\": {}, \"audit_gain\": {}, \
             \"shortcut_solves\": {}, \"rules_total\": {}, \
             \"seconds\": {}}}",
            engine_core::json_str(&self.task_id),
            self.audit_gain,
            self.shortcut_solves,
            self.rules_total,
            self.seconds
        )
    }
}

/// Run the shortcut audit on one public-rule task (expensive:
/// ~2-16 s per 5x5 task measured; small grids only).
pub fn measure_audit_gain(task: &Task) -> AuditGainMeasurement {
    let t0 = Instant::now();
    let audit = audit_task(task);
    AuditGainMeasurement {
        task_id: task.task_id.clone(),
        audit_gain: audit.shortcut_gain,
        shortcut_solves: audit.shortcut_solves,
        rules_total: audit.rules_total,
        seconds: t0.elapsed().as_secs_f64(),
    }
}

// ---------------------------------------------------------------------------
// Geometric transforms (nested encoding layer)
// ---------------------------------------------------------------------------

fn transform_words(op: &str) -> Option<&'static str> {
    Some(match op {
        "rotate90" => "rotate the whole drawing 90 degrees clockwise",
        "rotate180" => "rotate the whole drawing 180 degrees",
        "rotate270" => "rotate the whole drawing 270 degrees clockwise",
        "reflect_vertical" => "mirror the whole drawing left-to-right",
        "reflect_horizontal" => "mirror the whole drawing top-to-bottom",
        "transpose" => "transpose the whole drawing (swap x and y)",
        _ => return None,
    })
}

fn inverse_op(op: &str) -> &'static str {
    match op {
        "rotate90" => "rotate270",
        "rotate270" => "rotate90",
        "rotate180" => "rotate180",
        "reflect_vertical" => "reflect_vertical",
        "reflect_horizontal" => "reflect_horizontal",
        _ => "transpose",
    }
}

/// Apply geometric transforms in order (each a bijection on
/// cells, so the composition is injective).
pub fn transform_drawing(drawing: &Drawing, ops: &[&str]) -> Result<Drawing, String> {
    let mut current = drawing.clone();
    for op in ops {
        let (w, h) = (current.width as i64, current.height as i64);
        let (nw, nh): (i64, i64) = match *op {
            "rotate90" | "rotate270" | "transpose" => (h, w),
            "rotate180" | "reflect_vertical" | "reflect_horizontal" => (w, h),
            other => {
                return Err(format!(
                    "unknown transform op {}",
                    engine_core::py_repr_str(other)
                ))
            }
        };
        let move_cell = |x: i64, y: i64| -> (i64, i64) {
            match *op {
                "rotate90" => (h - 1 - y, x),
                "rotate270" => (y, w - 1 - x),
                "rotate180" => (w - 1 - x, h - 1 - y),
                "reflect_vertical" => (w - 1 - x, y),
                "reflect_horizontal" => (x, h - 1 - y),
                _ => (y, x), // transpose
            }
        };
        current = Drawing::from_cells(
            nw as usize,
            nh as usize,
            current
                .filled_cells()
                .iter()
                .map(|b| {
                    let (nx, ny) = move_cell(b.x as i64, b.y as i64);
                    Block::new(nx as usize, ny as usize, b.color.clone(), b.symbol.clone())
                })
                .collect::<Vec<_>>(),
        );
    }
    Ok(current)
}

/// A plain-grid answer: a Drawing, or text lines of single
/// characters ('.' empty).
#[derive(Clone, Debug, PartialEq)]
pub enum PlainAnswer {
    /// Drawing variant.
    Drawing(Drawing),
    /// Text variant.
    Text(String),
}

fn plain_rows(drawing: &Drawing, reverse: &[(String, String)]) -> Vec<String> {
    drawing
        .cells
        .iter()
        .map(|row| {
            row.iter()
                .map(|cell| match cell {
                    None => ".".to_string(),
                    Some(b) => map_lookup(reverse, &b.symbol).to_string(),
                })
                .collect::<Vec<_>>()
                .join("")
        })
        .collect()
}

fn parse_plain_grid(
    answer: &PlainAnswer,
    width: usize,
    height: usize,
    plain_to_internal: &[(String, String)],
    color: &str,
) -> (Drawing, Vec<String>) {
    if let PlainAnswer::Drawing(drawing) = answer {
        if (drawing.width, drawing.height) != (width, height) {
            return (
                drawing.clone(),
                vec![format!(
                    "drawing is {}x{}, expected {width}x{height}",
                    drawing.width, drawing.height
                )],
            );
        }
        return (drawing.clone(), Vec::new());
    }
    let text = match answer {
        PlainAnswer::Text(t) => t.clone(),
        PlainAnswer::Drawing(_) => unreachable!(),
    };
    let lines: Vec<String> = text
        .trim_matches('\n')
        .split('\n')
        .map(|ln| ln.trim_end_matches('\n').to_string())
        .collect();
    let mut issues: Vec<String> = Vec::new();
    if lines.len() != height {
        issues.push(format!(
            "answer has {} lines, expected {height}",
            lines.len()
        ));
    }
    let mut blocks: Vec<Block> = Vec::new();
    for (y, line) in lines.iter().take(height).enumerate() {
        let chars: Vec<char> = line.chars().collect();
        if chars.len() != width {
            issues.push(format!(
                "line {y} has {} cells, expected {width}",
                chars.len()
            ));
        }
        for (x, ch) in chars.iter().take(width).enumerate() {
            if *ch == '.' {
                continue;
            }
            let ch_s = ch.to_string();
            match plain_to_internal.iter().find(|(k, _)| *k == ch_s) {
                None => issues.push(format!(
                    "line {y} cell {x}: symbol {} not allowed",
                    engine_core::py_repr_str(&ch_s)
                )),
                Some((_, internal)) => {
                    blocks.push(Block::new(x, y, color.to_string(), internal.clone()))
                }
            }
        }
    }
    (Drawing::from_cells(width, height, blocks), issues)
}

fn bbox(drawing: &Drawing) -> (usize, usize, usize, usize) {
    let cells = drawing.filled_cells();
    (
        cells
            .iter()
            .map(|b| b.x)
            .min()
            .expect("bbox of empty drawing"),
        cells.iter().map(|b| b.y).min().unwrap(),
        cells.iter().map(|b| b.x).max().unwrap(),
        cells.iter().map(|b| b.y).max().unwrap(),
    )
}

/// Semantic private rules (engine/semantic.py `_private_rules`:
/// exclusion cover + equal division + exact counts + position
/// pinning of the MINORITY symbol's cells). Mirrored here
/// because complexity imports it from semantic; note axes.py
/// has its own non-majority variant.
fn semantic_private_rules(ideal: &Drawing, color: &str) -> Vec<Rule> {
    let filled: HashSet<(i64, i64)> = ideal
        .filled_cells()
        .iter()
        .map(|b| (b.x as i64, b.y as i64))
        .collect();
    let mut comp: Vec<Vec<(i64, i64)>> = Vec::new();
    for x in 0..ideal.width as i64 {
        let mut intervals: Vec<(i64, i64)> = Vec::new();
        for y in 0..ideal.height as i64 {
            if filled.contains(&(x, y)) {
                continue;
            }
            if let Some(last) = intervals.last_mut() {
                if y == last.1 + 1 {
                    last.1 = y;
                    continue;
                }
            }
            intervals.push((y, y));
        }
        comp.push(intervals);
    }
    let mut rules: Vec<Rule> = Vec::new();
    let mut x: i64 = 0;
    while x < ideal.width as i64 {
        let mut x1 = x;
        while x1 + 1 < ideal.width as i64 && comp[(x1 + 1) as usize] == comp[x as usize] {
            x1 += 1;
        }
        for &(y0, y1) in &comp[x as usize] {
            rules.push(Rule::from_pairs(
                "exclusion",
                &[
                    ("x0", &x.to_string()),
                    ("y0", &y0.to_string()),
                    ("x1", &x1.to_string()),
                    ("y1", &y1.to_string()),
                ],
            ));
        }
        x = x1 + 1;
    }
    rules.push(Rule::from_pairs(
        "equal_division",
        &[
            ("target", "color"),
            ("values", color),
            ("each", &ideal.n_filled().to_string()),
        ],
    ));
    let used = ideal.symbols_used();
    for sym in &used {
        rules.push(Rule::from_pairs(
            "count",
            &[
                ("target", "symbol"),
                ("value", sym),
                ("n", &ideal.count_by_symbol(sym).to_string()),
                ("op", "=="),
            ],
        ));
    }
    if used.len() > 1 {
        // Python min(used, key=count_by_symbol): first min wins.
        let mut minority = used[0].clone();
        for sym in &used[1..] {
            if ideal.count_by_symbol(sym) < ideal.count_by_symbol(&minority) {
                minority = sym.clone();
            }
        }
        for b in ideal.filled_cells() {
            if b.symbol == minority {
                rules.push(Rule::from_pairs(
                    "position",
                    &[
                        ("x", &b.x.to_string()),
                        ("y", &b.y.to_string()),
                        ("color", &b.color.clone()),
                        ("symbol", &b.symbol.clone()),
                    ],
                ));
            }
        }
    }
    rules
}

/// Private constraint set pinning the ideal + coupling rules,
/// certified by prove_unique where requested. Unique is true
/// only when certification actually ran and passed.
fn certify_private(
    ideal: &Drawing,
    extra_rules: &[Rule],
    color: &str,
    internal_symbols: &[String],
    certify: bool,
) -> (Vec<Rule>, bool, String) {
    let mut rules = semantic_private_rules(ideal, color);
    for rule in extra_rules {
        if !rules.contains(rule) {
            rules.push(rule.clone());
        }
    }
    if !certify {
        return (rules, false, "certification not requested".to_string());
    }
    let t0 = Instant::now();
    let result = prove_unique(
        &rules,
        ideal,
        ideal.width,
        ideal.height,
        std::slice::from_ref(&color.to_string()),
        internal_symbols,
        true,
    );
    if result.status == "proven" {
        (
            rules,
            true,
            format!(
                "prove_unique certified private constraints in {:.2}s",
                t0.elapsed().as_secs_f64()
            ),
        )
    } else {
        (
            rules,
            false,
            format!(
                "prove_unique status={} (not certified at this size)",
                result.status
            ),
        )
    }
}

/// (plain -> internal, internal -> plain) symbol maps.
type SymbolMaps = (Vec<(String, String)>, Vec<(String, String)>);

fn semantic_plain_maps(sem: &SemanticTask) -> SymbolMaps {
    let mut plain_to_internal = vec![(sem.symbol.clone(), sem.internal_symbol.clone())];
    let mut internal_to_plain = vec![(sem.internal_symbol.clone(), sem.symbol.clone())];
    if let (Some(dot), Some(internal_dot)) = (&sem.dot_symbol, &sem.internal_dot) {
        plain_to_internal.push((dot.clone(), internal_dot.clone()));
        internal_to_plain.push((internal_dot.clone(), dot.clone()));
    }
    (plain_to_internal, internal_to_plain)
}

/// Leak audit for composed/nested prompts.
fn answer_leak_issues(
    sem: &SemanticTask,
    prompt: &str,
    ideal: &Drawing,
    internal_to_plain: &[(String, String)],
) -> Vec<String> {
    let mut issues: Vec<String> = Vec::new();
    if sem.kind == "arithmetic" {
        // re.search(rf"(?<!\d){escape(answer)}(?!\d)", prompt)
        let answer: Vec<char> = sem.answer_text.chars().collect();
        let text: Vec<char> = prompt.chars().collect();
        let mut found = false;
        if !answer.is_empty() && answer.len() <= text.len() {
            for i in 0..=(text.len() - answer.len()) {
                if text[i..i + answer.len()] == answer[..] {
                    let before_ok = i == 0 || !text[i - 1].is_ascii_digit();
                    let after_ok =
                        i + answer.len() == text.len() || !text[i + answer.len()].is_ascii_digit();
                    if before_ok && after_ok {
                        found = true;
                        break;
                    }
                }
            }
        }
        if found {
            issues.push(format!(
                "answer {} in prompt",
                engine_core::py_repr_str(&sem.answer_text)
            ));
        }
    }
    for row in plain_rows(ideal, internal_to_plain) {
        if !row.trim_matches('.').is_empty() && prompt.contains(&row) {
            issues.push("ideal row appears in prompt".to_string());
            break;
        }
    }
    issues
}

fn cell_key(drawing: &Drawing, x: usize, y: usize) -> Option<(String, String)> {
    drawing.cells[y][x]
        .as_ref()
        .map(|b| (b.color.clone(), b.symbol.clone()))
}

// ---------------------------------------------------------------------------
// 2. Composed multi-layer: semantic glyph grid + coupling
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq)]
/// Composed result record (see the module documentation).
pub struct ComposedResult {
    /// Binary verdict: 1.0 iff fully correct, else 0.0.
    pub verdict: f64,
    /// Classification tag.
    pub classification: String,
    /// Semantic cell score.
    pub semantic_cell_score: f64,
    /// Semantic errors.
    pub semantic_errors: usize,
    /// Coupling score.
    pub coupling_score: f64,
    /// Coupling errors.
    pub coupling_errors: usize,
    /// Decoded text.
    pub decoded_text: Option<String>,
    /// Whether the semantic answer is correct.
    pub semantic_correct: bool,
    /// Form issues found in the answer.
    pub form_issues: Vec<String>,
    /// WRITE verification result.
    pub write: WriteResult,
}

impl ComposedResult {
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        let issues: Vec<String> = self
            .form_issues
            .iter()
            .map(|s| engine_core::json_str(s))
            .collect();
        format!(
            "{{\"verdict\": {}, \"classification\": {}, \
             \"semantic_cell_score\": {}, \"semantic_errors\": {}, \
             \"coupling_score\": {}, \"coupling_errors\": {}, \
             \"decoded_text\": {}, \"semantic_correct\": {}, \
             \"form_issues\": [{}]}}",
            self.verdict,
            engine_core::json_str(&self.classification),
            self.semantic_cell_score,
            self.semantic_errors,
            self.coupling_score,
            self.coupling_errors,
            match &self.decoded_text {
                Some(t) => engine_core::json_str(t),
                None => "null".to_string(),
            },
            self.semantic_correct,
            issues.join(", ")
        )
    }
}

/// Semantic answer grid + coupling layer (mirror or tile).
/// Scoring reports semantic and coupling errors separately.
#[derive(Clone, Debug)]
pub struct ComposedTask {
    /// The underlying task.
    pub task: Task,
    /// Semantic task payload.
    pub semantic: SemanticTask,
    /// Coupling tag.
    pub coupling: String, // "mirror" | "tile"
    /// Repeats.
    pub repeats: (usize, usize),
    /// Base width in cells.
    pub base_width: usize,
    /// Base height in cells.
    pub base_height: usize,
    /// Rule parameters as sorted (key, value) pairs.
    pub params: MechanismParams,
}

impl ComposedTask {
    /// Prompt text sent to the model.
    pub fn prompt(&self) -> &str {
        &self.task.prompt
    }
    /// Ideal (reference) drawing.
    pub fn ideal(&self) -> &Drawing {
        &self.task.ideal
    }
    fn base_region(&self, drawing: &Drawing) -> Drawing {
        Drawing::from_cells(
            self.base_width,
            self.base_height,
            drawing
                .filled_cells()
                .iter()
                .filter(|b| b.x < self.base_width && b.y < self.base_height)
                .map(|b| (*b).clone())
                .collect::<Vec<_>>(),
        )
    }
    /// Score.
    pub fn score(&self, answer: &PlainAnswer) -> ComposedResult {
        let sem = &self.semantic;
        let (plain_to_internal, _) = semantic_plain_maps(sem);
        let (drawing, issues) = parse_plain_grid(
            answer,
            self.task.width,
            self.task.height,
            &plain_to_internal,
            &sem.color,
        );
        let write = verify_drawing(&self.task, &drawing);
        let verdict = if issues.is_empty() {
            write.verdict
        } else {
            0.0
        };
        let base = self.base_region(&drawing);
        let mut semantic_errors = 0usize;
        for (base_row, ideal_row) in base.cells[..self.base_height]
            .iter()
            .zip(&sem.ideal().cells[..self.base_height])
        {
            for (base_cell, ideal_cell) in base_row[..self.base_width]
                .iter()
                .zip(&ideal_row[..self.base_width])
            {
                if base_cell != ideal_cell {
                    semantic_errors += 1;
                }
            }
        }
        let semantic_score =
            1.0 - semantic_errors as f64 / (self.base_width * self.base_height) as f64;
        let (mut coupling_errors, mut coupling_total) = (0usize, 0usize);
        if self.coupling == "mirror" {
            let w = self.base_width;
            for y in 0..self.base_height {
                for x in 0..w {
                    coupling_total += 1;
                    if cell_key(&drawing, 2 * w - 1 - x, y) != cell_key(&drawing, x, y) {
                        coupling_errors += 1;
                    }
                }
            }
        } else {
            let (rx, ry) = self.repeats;
            for ty in 0..ry {
                for tx in 0..rx {
                    if tx == 0 && ty == 0 {
                        continue;
                    }
                    for y in 0..self.base_height {
                        for x in 0..self.base_width {
                            coupling_total += 1;
                            if cell_key(
                                &drawing,
                                tx * self.base_width + x,
                                ty * self.base_height + y,
                            ) != cell_key(&base, x, y)
                            {
                                coupling_errors += 1;
                            }
                        }
                    }
                }
            }
        }
        let coupling_score = if coupling_total > 0 {
            1.0 - coupling_errors as f64 / coupling_total as f64
        } else {
            1.0
        };
        let (decoded, _dist) = decode_semantic(sem, &base);
        let classification = if verdict == 1.0 {
            "correct-perfect"
        } else if semantic_errors == 0 && coupling_errors > 0 {
            "semantic-ok-coupling-broken"
        } else if semantic_errors > 0 && coupling_errors == 0 {
            "semantic-wrong-coupling-ok"
        } else {
            "both-wrong"
        };
        ComposedResult {
            verdict,
            classification: classification.to_string(),
            semantic_cell_score: semantic_score,
            semantic_errors,
            coupling_score,
            coupling_errors,
            semantic_correct: decoded.as_deref() == Some(sem.answer_text.as_str()),
            decoded_text: decoded,
            form_issues: issues,
            write,
        }
    }
}

/// Compose a semantic task with a coupling layer.
pub fn compose_semantic(
    sem: &SemanticTask,
    coupling: &str,
    repeats: (i64, i64),
    certify: bool,
) -> Result<ComposedTask, String> {
    if coupling != "mirror" && coupling != "tile" {
        return Err(format!(
            "unknown coupling {}",
            engine_core::py_repr_str(coupling)
        ));
    }
    let base = sem.ideal().clone();
    let (bw, bh) = (base.width, base.height);
    let (repeats_out, width, height, blocks, coupling_rule, copies);
    if coupling == "mirror" {
        repeats_out = (1usize, 1usize);
        width = 2 * bw;
        height = bh;
        let mut bs: Vec<Block> = Vec::new();
        for b in base.filled_cells() {
            bs.push(b.clone());
            bs.push(Block::new(
                2 * bw - 1 - b.x,
                b.y,
                b.color.clone(),
                b.symbol.clone(),
            ));
        }
        blocks = bs;
        coupling_rule = Rule::from_pairs("symmetry", &[("axis", "vertical")]);
        copies = 2usize;
    } else {
        let (rx, ry) = repeats;
        if rx < 1 || ry < 1 || rx * ry < 2 {
            return Err("tile repeats must give >= 2 copies".to_string());
        }
        let (rx, ry) = (rx as usize, ry as usize);
        repeats_out = (rx, ry);
        width = rx * bw;
        height = ry * bh;
        let mut bs: Vec<Block> = Vec::new();
        for ty in 0..ry {
            for tx in 0..rx {
                for b in base.filled_cells() {
                    bs.push(Block::new(
                        tx * bw + b.x,
                        ty * bh + b.y,
                        b.color.clone(),
                        b.symbol.clone(),
                    ));
                }
            }
        }
        blocks = bs;
        coupling_rule = Rule::from_pairs(
            "tiling",
            &[("period_x", &bw.to_string()), ("period_y", &bh.to_string())],
        );
        copies = rx * ry;
    }
    let ideal = Drawing::from_cells(width, height, blocks);
    let (plain_to_internal, internal_to_plain) = semantic_plain_maps(sem);
    let mut internal_symbols: Vec<String> =
        plain_to_internal.iter().map(|(_, v)| v.clone()).collect();
    internal_symbols.sort();
    let (rules, unique, detail) = certify_private(
        &ideal,
        std::slice::from_ref(&coupling_rule),
        &sem.color,
        &internal_symbols,
        certify,
    );
    let (x0, y0, x1, y1) = bbox(&ideal);
    let mut sym_text = format!("only the symbol {}", engine_core::py_repr_str(&sem.symbol));
    if let Some(dot) = &sem.dot_symbol {
        sym_text += &format!(
            " for the body and {} for dots",
            engine_core::py_repr_str(dot)
        );
    }
    let coupling_text = if coupling == "mirror" {
        format!(
            "Draw the answer glyph grid in the left half \
             (x 0 to {}); the right half (x {bw} to {}) must be its \
             exact mirror image, so the whole drawing is symmetric \
             left-to-right.",
            bw - 1,
            2 * bw - 1
        )
    } else {
        format!(
            "Draw the answer glyph grid in the top-left tile \
             (x 0 to {}, y 0 to {}); repeat that exact tile in every \
             position of a {} by {} tiling, so the pattern repeats \
             every {bw} cells in x and every {bh} cells in y.",
            bw - 1,
            bh - 1,
            repeats_out.0,
            repeats_out.1
        )
    };
    let prompt = [
        sem.question.clone(),
        coupling_text,
        format!(
            "The full grid is {width} by {height}, x from 0 to {} \
             left to right, y from 0 to {} top to bottom, using \
             {sym_text}.",
            width - 1,
            height - 1
        ),
        format!(
            "The drawing's bounding box is exactly x {x0} to {x1}, \
             y {y0} to {y1}; every cell outside it is empty."
        ),
        format!("Exactly {} cells are filled.", ideal.n_filled()),
        format!(
            "Answer with exactly {height} lines of exactly {width} \
             characters each: the filled symbol where a cell is \
             filled, '.' where it is empty. No other text."
        ),
    ]
    .join(" ");
    let leaks = answer_leak_issues(sem, &prompt, &ideal, &internal_to_plain);
    if !leaks.is_empty() {
        return Err(format!(
            "composed task leaks: [{}]",
            leaks
                .iter()
                .map(|l| engine_core::py_repr_str(l))
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
    let mut task = Task::new(
        format!("{}-COMPOSED-{coupling}", sem.task.task_id),
        sem.task.seed,
        width,
        height,
        "irregular",
        "constrained",
        internal_symbols,
        vec![sem.color.clone()],
        rules,
        ideal,
    );
    task.description = format!(
        "COMPOSED {coupling} over {} answer={} copies={copies}",
        sem.kind,
        engine_core::py_repr_str(&sem.answer_text)
    );
    task.prompt = prompt;
    task.unique = unique;
    task.uniqueness_method = if unique {
        "propagation(private-constraints)".to_string()
    } else {
        "semantic-construction".to_string()
    };
    task.uniqueness_detail = detail.clone();
    task.position_rule_fraction = 0.0;
    task.global_only_unique = unique;

    let mut params = MechanismParams::new(&format!("composed-{coupling}"));
    params.breadth_k = 2;
    params.freshness_space_n = Some(BigInt::from_u64((sem.candidates.len() * copies) as u64));
    params.freshness_basis = "lower bound from decode-candidate count x coupled \
         copies; full question space is larger and \
         generator-dependent"
        .to_string();
    params.audit_gain = None;
    params.audit_basis = PRIVATE_AUDIT_REASON.to_string();
    params.extra = vec![
        ("copies".to_string(), ParamValue::Int(copies as i64)),
        (
            "base_grid".to_string(),
            ParamValue::IntList(vec![bw as i64, bh as i64]),
        ),
        (
            "full_grid".to_string(),
            ParamValue::IntList(vec![width as i64, height as i64]),
        ),
        ("unique_certified".to_string(), ParamValue::Bool(unique)),
        ("certification".to_string(), ParamValue::Str(detail)),
    ];
    Ok(ComposedTask {
        task,
        semantic: sem.clone(),
        coupling: coupling.to_string(),
        repeats: repeats_out,
        base_width: bw,
        base_height: bh,
        params,
    })
}

// ---------------------------------------------------------------------------
// 3. Nested encoding: answer transformed, rule stated
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq)]
/// Nested result record (see the module documentation).
pub struct NestedResult {
    /// Binary verdict: 1.0 iff fully correct, else 0.0.
    pub verdict: f64,
    /// Classification tag.
    pub classification: String,
    /// Transform errors.
    pub transform_errors: usize,
    /// Inverse semantic score.
    pub inverse_semantic_score: f64,
    /// Decoded text.
    pub decoded_text: Option<String>,
    /// Whether the semantic answer is correct.
    pub semantic_correct: bool,
    /// Skipped transform tag.
    pub skipped_transform: bool,
    /// Form issues found in the answer.
    pub form_issues: Vec<String>,
    /// WRITE verification result.
    pub write: WriteResult,
}

impl NestedResult {
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        let issues: Vec<String> = self
            .form_issues
            .iter()
            .map(|s| engine_core::json_str(s))
            .collect();
        format!(
            "{{\"verdict\": {}, \"classification\": {}, \
             \"transform_errors\": {}, \"inverse_semantic_score\": {}, \
             \"decoded_text\": {}, \"semantic_correct\": {}, \
             \"skipped_transform\": {}, \"form_issues\": [{}]}}",
            self.verdict,
            engine_core::json_str(&self.classification),
            self.transform_errors,
            self.inverse_semantic_score,
            match &self.decoded_text {
                Some(t) => engine_core::json_str(t),
                None => "null".to_string(),
            },
            self.semantic_correct,
            self.skipped_transform,
            issues.join(", ")
        )
    }
}

/// Semantic answer encoded, then transformed.
#[derive(Clone, Debug)]
pub struct NestedTask {
    /// The underlying task.
    pub task: Task,
    /// Semantic task payload.
    pub semantic: SemanticTask,
    /// Transforms.
    pub transforms: Vec<String>,
    /// Base plain -> final plain, Python dict order.
    pub plain_symbol_map: Vec<(String, String)>,
    /// Final symbol.
    pub final_symbol: String,
    /// Final dot symbol, when present.
    pub final_dot_symbol: Option<String>,
    /// Rule parameters as sorted (key, value) pairs.
    pub params: MechanismParams,
}

impl NestedTask {
    /// Prompt text sent to the model.
    pub fn prompt(&self) -> &str {
        &self.task.prompt
    }
    /// Ideal (reference) drawing.
    pub fn ideal(&self) -> &Drawing {
        &self.task.ideal
    }
    fn final_maps(&self) -> SymbolMaps {
        let internal = engine_text::axes::internal_token(&self.final_symbol)
            .expect("final symbol is a valid plain symbol");
        let mut plain_to_internal = vec![(self.final_symbol.clone(), internal.clone())];
        let mut internal_to_plain = vec![(internal, self.final_symbol.clone())];
        if let Some(dot) = &self.final_dot_symbol {
            let internal_dot = engine_text::axes::internal_token(dot)
                .expect("final dot symbol is a valid plain symbol");
            plain_to_internal.push((dot.clone(), internal_dot.clone()));
            internal_to_plain.push((internal_dot, dot.clone()));
        }
        (plain_to_internal, internal_to_plain)
    }
    /// Score.
    pub fn score(&self, answer: &PlainAnswer) -> NestedResult {
        let sem = &self.semantic;
        let (plain_to_internal, _) = self.final_maps();
        let (drawing, issues) = parse_plain_grid(
            answer,
            self.task.width,
            self.task.height,
            &plain_to_internal,
            &sem.color,
        );
        let write = verify_drawing(&self.task, &drawing);
        let verdict = if issues.is_empty() {
            write.verdict
        } else {
            0.0
        };
        let mut transform_errors = 0usize;
        for y in 0..self.task.height {
            for x in 0..self.task.width {
                if cell_key(&drawing, x, y) != cell_key(self.ideal(), x, y) {
                    transform_errors += 1;
                }
            }
        }
        // Inverse: un-relabel symbols, then inverse geometry.
        let inverse_plain: Vec<(String, String)> = self
            .plain_symbol_map
            .iter()
            .map(|(k, v)| (v.clone(), k.clone()))
            .collect();
        let internal_to_plain: Vec<(String, String)> = plain_to_internal
            .iter()
            .map(|(k, v)| (v.clone(), k.clone()))
            .collect();
        let base_blocks: Vec<Block> = drawing
            .filled_cells()
            .iter()
            .map(|b| {
                let plain = map_lookup(&internal_to_plain, &b.symbol).to_string();
                let base_plain = map_lookup(&inverse_plain, &plain).to_string();
                Block::new(
                    b.x,
                    b.y,
                    b.color.clone(),
                    engine_text::axes::internal_token(&base_plain).expect("base plain symbol"),
                )
            })
            .collect();
        let unlabelled = Drawing::from_cells(drawing.width, drawing.height, base_blocks);
        let inverse_ops: Vec<&str> = self
            .transforms
            .iter()
            .rev()
            .map(|op| inverse_op(op))
            .collect();
        let base = transform_drawing(&unlabelled, &inverse_ops).expect("inverse ops are known");
        let (inverse_score, decoded) =
            if (base.width, base.height) == (sem.ideal().width, sem.ideal().height) {
                let mut inverse_errors = 0usize;
                for y in 0..base.height {
                    for x in 0..base.width {
                        if cell_key(&base, x, y) != cell_key(sem.ideal(), x, y) {
                            inverse_errors += 1;
                        }
                    }
                }
                let score = 1.0 - inverse_errors as f64 / (base.width * base.height) as f64;
                let (decoded, _d) = decode_semantic(sem, &base);
                (score, decoded)
            } else {
                (0.0, None)
            };
        let mut skipped = false;
        if (drawing.width, drawing.height) == (sem.ideal().width, sem.ideal().height) {
            skipped = (0..drawing.height).all(|y| {
                (0..drawing.width)
                    .all(|x| cell_key(&unlabelled, x, y) == cell_key(sem.ideal(), x, y))
            });
        }
        let classification = if verdict == 1.0 {
            "correct-perfect"
        } else if skipped {
            "transform-skipped"
        } else if decoded.is_some() && decoded.as_deref() != Some(sem.answer_text.as_str()) {
            "semantic-wrong-transform-consistent"
        } else {
            "imperfect"
        };
        NestedResult {
            verdict,
            classification: classification.to_string(),
            transform_errors,
            inverse_semantic_score: inverse_score,
            semantic_correct: decoded.as_deref() == Some(sem.answer_text.as_str()),
            decoded_text: decoded,
            skipped_transform: skipped,
            form_issues: issues,
            write,
        }
    }
}

fn py_repr_str_tuple(items: &[String]) -> String {
    let inner: Vec<String> = items.iter().map(|s| engine_core::py_repr_str(s)).collect();
    if inner.len() == 1 {
        format!("({},)", inner[0])
    } else {
        format!("({})", inner.join(", "))
    }
}

fn py_repr_str_dict(items: &[(String, String)]) -> String {
    format!(
        "{{{}}}",
        items
            .iter()
            .map(|(k, v)| format!(
                "{}: {}",
                engine_core::py_repr_str(k),
                engine_core::py_repr_str(v)
            ))
            .collect::<Vec<_>>()
            .join(", ")
    )
}

/// Encode the semantic answer, then transform it.
/// `plain_symbol_map`: optional alphabet permutation on the
/// plain-grid characters (injective, '.' excluded), in
/// Python dict order.
pub fn nested_semantic(
    sem: &SemanticTask,
    transforms: &[&str],
    plain_symbol_map: Option<&[(String, String)]>,
    certify: bool,
) -> Result<NestedTask, String> {
    for op in transforms {
        if transform_words(op).is_none() {
            return Err(format!(
                "unknown transform op {}",
                engine_core::py_repr_str(op)
            ));
        }
    }
    let mut base_plain: Vec<String> = vec![sem.symbol.clone()];
    if let Some(dot) = &sem.dot_symbol {
        base_plain.push(dot.clone());
    }
    let mut symbol_map: Vec<(String, String)> =
        plain_symbol_map.map(|m| m.to_vec()).unwrap_or_default();
    // Python dict(plain_symbol_map): repeated keys keep first
    // position, last value.
    let mut deduped: Vec<(String, String)> = Vec::new();
    for (k, v) in symbol_map.drain(..) {
        if let Some(entry) = deduped.iter_mut().find(|(ek, _)| *ek == k) {
            entry.1 = v;
        } else {
            deduped.push((k, v));
        }
    }
    symbol_map = deduped;
    for (src, dst) in &symbol_map {
        if !base_plain.contains(src) {
            return Err(format!(
                "symbol map source {} is not a base symbol",
                engine_core::py_repr_str(src)
            ));
        }
        if dst.chars().count() != 1 || dst == "." {
            return Err(format!(
                "symbol map target {} must be one character other than '.'",
                engine_core::py_repr_str(dst)
            ));
        }
    }
    for ch in &base_plain {
        if !symbol_map.iter().any(|(k, _)| k == ch) {
            symbol_map.push((ch.clone(), ch.clone()));
        }
    }
    let distinct_values: BTreeSet<&String> = symbol_map.iter().map(|(_, v)| v).collect();
    if distinct_values.len() != symbol_map.len() {
        return Err("symbol map must be injective".to_string());
    }
    let final_symbol = map_lookup(&symbol_map, &sem.symbol).to_string();
    let final_dot = sem
        .dot_symbol
        .as_ref()
        .map(|dot| map_lookup(&symbol_map, dot).to_string());

    let geometric = transform_drawing(sem.ideal(), transforms)?;
    let (plain_to_internal_base, _) = semantic_plain_maps(sem);
    let internal_map: Vec<(String, String)> = plain_to_internal_base
        .iter()
        .map(|(plain, internal)| {
            (
                internal.clone(),
                engine_text::axes::internal_token(map_lookup(&symbol_map, plain))
                    .expect("mapped symbol is a valid plain symbol"),
            )
        })
        .collect();
    let ideal = Drawing::from_cells(
        geometric.width,
        geometric.height,
        geometric
            .filled_cells()
            .iter()
            .map(|b| {
                Block::new(
                    b.x,
                    b.y,
                    b.color.clone(),
                    map_lookup(&internal_map, &b.symbol).to_string(),
                )
            })
            .collect::<Vec<_>>(),
    );
    let mut internal_symbols: Vec<String> = internal_map
        .iter()
        .map(|(_, v)| v.clone())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    internal_symbols.sort();
    let (rules, unique, detail) =
        certify_private(&ideal, &[], &sem.color, &internal_symbols, certify);
    let (x0, y0, x1, y1) = bbox(&ideal);
    let mut steps: Vec<String> = transforms
        .iter()
        .map(|op| transform_words(op).unwrap().to_string())
        .collect();
    for (src, dst) in &symbol_map {
        if src != dst {
            steps.push(format!(
                "replace every {} with {}",
                engine_core::py_repr_str(src),
                engine_core::py_repr_str(dst)
            ));
        }
    }
    if steps.is_empty() {
        steps.push("leave the drawing unchanged".to_string());
    }
    let mut sym_text = format!(
        "only the symbol {}",
        engine_core::py_repr_str(&final_symbol)
    );
    if let Some(dot) = &final_dot {
        sym_text += &format!(
            " for the body and {} for dots",
            engine_core::py_repr_str(dot)
        );
    }
    let prompt = [
        sem.question.clone(),
        format!(
            "First form the answer glyph grid on a {} by {} grid \
             using the symbol {}{}.",
            sem.ideal().width,
            sem.ideal().height,
            engine_core::py_repr_str(&sem.symbol),
            match &sem.dot_symbol {
                Some(dot) => format!(
                    " for the body and {} for dots",
                    engine_core::py_repr_str(dot)
                ),
                None => String::new(),
            }
        ),
        format!(
            "Then transform that whole drawing: {}.",
            steps.join("; then ")
        ),
        format!(
            "Draw the transformed result on a {} by {} grid, x from \
             0 to {} left to right, y from 0 to {} top to bottom, \
             using {sym_text}.",
            ideal.width,
            ideal.height,
            ideal.width - 1,
            ideal.height - 1
        ),
        format!(
            "The transformed drawing's bounding box is exactly \
             x {x0} to {x1}, y {y0} to {y1}; every cell outside \
             it is empty."
        ),
        format!("Exactly {} cells are filled.", ideal.n_filled()),
        format!(
            "Answer with exactly {} lines of exactly {} characters \
             each: the filled symbol where a cell is filled, '.' \
             where it is empty. No other text.",
            ideal.height, ideal.width
        ),
    ]
    .join(" ");
    let internal_to_plain: Vec<(String, String)> = plain_to_internal_base
        .iter()
        .map(|(plain, internal)| (internal.clone(), map_lookup(&symbol_map, plain).to_string()))
        .collect();
    let leaks = answer_leak_issues(sem, &prompt, &ideal, &internal_to_plain);
    if !leaks.is_empty() {
        return Err(format!(
            "nested task leaks: [{}]",
            leaks
                .iter()
                .map(|l| engine_core::py_repr_str(l))
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
    let transforms_owned: Vec<String> = transforms.iter().map(|s| s.to_string()).collect();
    let mut task = Task::new(
        format!(
            "{}-NESTED-{}",
            sem.task.task_id,
            if transforms.is_empty() {
                "identity".to_string()
            } else {
                transforms.join("-")
            }
        ),
        sem.task.seed,
        ideal.width,
        ideal.height,
        "irregular",
        "constrained",
        internal_symbols,
        vec![sem.color.clone()],
        rules,
        ideal.clone(),
    );
    task.description = format!(
        "NESTED {} map={} over {} answer={}",
        py_repr_str_tuple(&transforms_owned),
        py_repr_str_dict(&symbol_map),
        sem.kind,
        engine_core::py_repr_str(&sem.answer_text)
    );
    task.prompt = prompt;
    task.unique = unique;
    task.uniqueness_method = if unique {
        "propagation(private-constraints)".to_string()
    } else {
        "semantic-construction".to_string()
    };
    task.uniqueness_detail = detail.clone();
    task.position_rule_fraction = 0.0;
    task.global_only_unique = unique;

    let p_menu = 8 * factorial(base_plain.len() as i64);
    let mut params = MechanismParams::new("nested-encoding");
    params.breadth_k = 2;
    params.freshness_space_n = Some(BigInt::from_u64(
        (sem.candidates.len() as i64 * p_menu) as u64,
    ));
    params.freshness_basis = "decode-candidate count x transform-menu size \
         (8 dihedral x alphabet permutations); estimate, \
         some transforms may coincide on symmetric glyphs"
        .to_string();
    params.permutation_count_p = p_menu;
    params.audit_gain = None;
    params.audit_basis = PRIVATE_AUDIT_REASON.to_string();
    params.extra = vec![
        (
            "transforms".to_string(),
            ParamValue::StrList(transforms_owned.clone()),
        ),
        (
            "plain_symbol_map".to_string(),
            ParamValue::Dict(symbol_map.clone()),
        ),
        (
            "base_grid".to_string(),
            ParamValue::IntList(vec![sem.ideal().width as i64, sem.ideal().height as i64]),
        ),
        (
            "final_grid".to_string(),
            ParamValue::IntList(vec![ideal.width as i64, ideal.height as i64]),
        ),
        ("unique_certified".to_string(), ParamValue::Bool(unique)),
        ("certification".to_string(), ParamValue::Str(detail)),
    ];
    Ok(NestedTask {
        task,
        semantic: sem.clone(),
        transforms: transforms_owned,
        plain_symbol_map: symbol_map,
        final_symbol,
        final_dot_symbol: final_dot,
        params,
    })
}

// ---------------------------------------------------------------------------
// 4. Cross-family bundle: breadth k + fluctuation
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
/// Bundle item record (see the module documentation).
pub struct BundleItem {
    /// Task family tag.
    pub family: String,
    /// The underlying task.
    pub task: Task,
    /// Semantic task payload.
    pub semantic: Option<SemanticTask>,
    /// Attempts made.
    pub attempts: usize,
}

impl BundleItem {
    /// Prompt text sent to the model.
    pub fn prompt(&self) -> &str {
        &self.task.prompt
    }
}

/// A bundle of k independent tasks from shuffled families.
/// Score = fluctuation statistics over the k verdicts.
#[derive(Clone, Debug)]
pub struct Bundle {
    /// Items.
    pub items: Vec<BundleItem>,
    /// Seed for the deterministic generator (same seed, same task).
    pub seed: u64,
    /// Rule parameters as sorted (key, value) pairs.
    pub params: MechanismParams,
}

impl Bundle {
    /// Breadth parameter k.
    pub fn k(&self) -> usize {
        self.items.len()
    }
    /// Families.
    pub fn families(&self) -> Vec<String> {
        self.items.iter().map(|i| i.family.clone()).collect()
    }
    /// Distinct families.
    pub fn distinct_families(&self) -> Vec<String> {
        self.families()
            .into_iter()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect()
    }
}

#[derive(Clone, Debug, PartialEq)]
/// Bundle result record (see the module documentation).
pub struct BundleResult {
    /// Verdicts by name.
    pub verdicts: Vec<f64>,
    /// Mean value.
    pub mean: f64,
    /// Minimum value.
    pub minimum: f64,
    /// Whether all checks pass.
    pub all_pass: bool,
    /// Standard deviation.
    pub stdev: f64,
    /// Population variance.
    pub variance: f64,
    /// Score range.
    pub score_range: f64,
    /// Breadth parameter k.
    pub k: usize,
    /// Families.
    pub families: Vec<String>,
}

impl BundleResult {
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        let verdicts: Vec<String> = self.verdicts.iter().map(|v| v.to_string()).collect();
        let families: Vec<String> = self
            .families
            .iter()
            .map(|f| engine_core::json_str(f))
            .collect();
        format!(
            "{{\"verdicts\": [{}], \"mean\": {}, \"minimum\": {}, \
             \"all_pass\": {}, \"stdev\": {}, \"variance\": {}, \
             \"score_range\": {}, \"k\": {}, \"families\": [{}]}}",
            verdicts.join(", "),
            self.mean,
            self.minimum,
            self.all_pass,
            self.stdev,
            self.variance,
            self.score_range,
            self.k,
            families.join(", ")
        )
    }
}

/// Fluctuation statistics over scores (population variance).
/// Returns (mean, minimum, stdev, variance, range).
pub fn fluctuation_stats(scores: &[f64]) -> Result<(f64, f64, f64, f64, f64), String> {
    if scores.is_empty() {
        return Err("fluctuation_stats needs >= 1 score".to_string());
    }
    let mean = exact_fmean(scores);
    let minimum = scores.iter().cloned().fold(f64::INFINITY, f64::min);
    let maximum = scores.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
    let variance = exact_pvariance(scores);
    Ok((mean, minimum, variance.sqrt(), variance, maximum - minimum))
}

const WORD_POOL: [&str; 8] = [
    "LOGIC", "SYMBOL", "ENGINE", "PROOF", "GRID", "RULE", "PATTERN", "MIRROR",
];

fn bundle_item(
    family: &str,
    rng: &mut PyRandom,
    width: usize,
    height: usize,
) -> Result<BundleItem, String> {
    if PROPAGATION_FAMILIES.contains(&family) {
        for attempt in 1..=20usize {
            let seed = rng.randrange(1 << 31) as u64;
            let task = generate_propagation_task(&PropagationOptions {
                seed: Some(seed),
                width: Some(width),
                height: Some(height),
                family: Some(family.to_string()),
                ..Default::default()
            })?;
            if let Some(task) = task {
                return Ok(BundleItem {
                    family: family.to_string(),
                    task,
                    semantic: None,
                    attempts: attempt,
                });
            }
        }
        return Err(format!(
            "propagation family {} produced no task in 20 attempts \
             at {width}x{height} (no substitution)",
            engine_core::py_repr_str(family)
        ));
    }
    let seed = rng.randrange(1 << 31) as u64;
    let sem = match family {
        "semantic_arithmetic" => {
            let mut a = rng.randint(10, 99);
            let mut b = rng.randint(10, 99);
            let op = rng.choice(&["+", "-", "*"]);
            if *op == "-" && b > a {
                std::mem::swap(&mut a, &mut b);
            }
            generate_arithmetic_task(
                a,
                b,
                op,
                &SemanticOptions {
                    seed,
                    scale: Some(1),
                    ..Default::default()
                },
            )?
        }
        "semantic_glyph" => {
            // Python: list(ARABIC_GLYPHS) + [c for c in GLYPHS
            // if c.isalpha() and c not in ARABIC_GLYPHS]
            // GLYPHS order: digits, Latin upper, space, -, +,
            // Arabic; alpha non-Arabic leaves A-Z.
            let mut pool: Vec<String> = arabic_glyphs().iter().map(|ch| ch.to_string()).collect();
            for ch in 'A'..='Z' {
                pool.push(ch.to_string());
            }
            let ch = rng.choice(&pool).clone();
            generate_glyph_task(
                &ch,
                &SemanticOptions {
                    seed,
                    scale: Some(1),
                    ..Default::default()
                },
            )?
        }
        "semantic_word" => {
            let word = *rng.choice(&WORD_POOL);
            generate_word_task(
                word,
                &SemanticOptions {
                    seed,
                    scale: Some(1),
                    ..Default::default()
                },
            )?
        }
        _ => {
            return Err(format!(
                "unknown bundle family {}",
                engine_core::py_repr_str(family)
            ))
        }
    };
    Ok(BundleItem {
        family: family.to_string(),
        task: sem.task.clone(),
        semantic: Some(sem),
        attempts: 1,
    })
}

fn item_freshness_estimate(family: &str) -> BigInt {
    if PROPAGATION_FAMILIES.contains(&family) {
        BigInt::from_u64(1u64 << 31)
    } else if family == "semantic_arithmetic" {
        BigInt::from_u64(90 * 90 * 3)
    } else if family == "semantic_glyph" {
        BigInt::from_u64((ARABIC_GLYPH_TABLE.len() + 26) as u64)
    } else {
        BigInt::from_u64(WORD_POOL.len() as u64)
    }
}

/// Generate a bundle of k tasks cycling shuffled families.
/// Freshness N is the product of per-item seed-space
/// estimates (a lower bound for propagation items).
pub fn generate_bundle(
    k: i64,
    seed: u64,
    width: usize,
    height: usize,
    families: Option<&[&str]>,
) -> Result<Bundle, String> {
    if k < 1 {
        return Err("bundle breadth k must be >= 1".to_string());
    }
    let families: Vec<String> = match families {
        Some(fs) if !fs.is_empty() => fs.iter().map(|s| s.to_string()).collect(),
        _ => BUNDLE_FAMILIES.iter().map(|s| s.to_string()).collect(),
    };
    let unknown: Vec<&String> = families
        .iter()
        .filter(|f| !BUNDLE_FAMILIES.contains(&f.as_str()))
        .collect();
    if !unknown.is_empty() {
        return Err(format!(
            "unknown bundle families [{}]",
            unknown
                .iter()
                .map(|f| engine_core::py_repr_str(f))
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
    let mut rng = PyRandom::new(seed);
    let mut order = families.clone();
    rng.shuffle(&mut order);
    let mut items: Vec<BundleItem> = Vec::new();
    for i in 0..k as usize {
        let family = order[i % order.len()].clone();
        items.push(bundle_item(&family, &mut rng, width, height)?);
    }
    let mut freshness = BigInt::from_u64(1);
    for item in &items {
        freshness = freshness.mul(&item_freshness_estimate(&item.family));
    }
    let distinct: Vec<String> = items
        .iter()
        .map(|i| i.family.clone())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let mut params = MechanismParams::new("cross-family-bundle");
    params.breadth_k = k as usize;
    params.freshness_basis = "product of per-item estimates: propagation seed \
         space 2^31 (reachability estimate, not a lower \
         bound), arithmetic operand space 90*90*3, glyph \
         inventory, word pool"
        .to_string();
    params.audit_gain = None;
    params.audit_basis = "not measured in construction (audit is expensive \
         and invalid on semantic items); use \
         measure_bundle_audit"
        .to_string();
    params.extra = vec![
        (
            "families".to_string(),
            ParamValue::StrList(items.iter().map(|i| i.family.clone()).collect()),
        ),
        (
            "distinct_families".to_string(),
            ParamValue::StrList(distinct.clone()),
        ),
        (
            "distinct_family_count".to_string(),
            ParamValue::Int(distinct.len() as i64),
        ),
        (
            "log10_freshness_N".to_string(),
            ParamValue::Float(freshness.log10()),
        ),
        (
            "all_unique_certified".to_string(),
            ParamValue::Bool(items.iter().all(|i| i.task.unique)),
        ),
        (
            "generation_attempts".to_string(),
            ParamValue::IntList(items.iter().map(|i| i.attempts as i64).collect()),
        ),
    ];
    params.freshness_space_n = Some(freshness);
    Ok(Bundle {
        items,
        seed,
        params,
    })
}

/// One bundle answer: a drawing or model text.
#[derive(Clone, Debug, PartialEq)]
pub enum BundleAnswer {
    /// Drawing variant.
    Drawing(Drawing),
    /// Text variant.
    Text(String),
}

/// Score a bundle: answers in item order.
pub fn score_bundle(bundle: &Bundle, answers: &[BundleAnswer]) -> Result<BundleResult, String> {
    if answers.len() != bundle.k() {
        return Err(format!(
            "bundle has k={} items, got {} answers",
            bundle.k(),
            answers.len()
        ));
    }
    let mut verdicts: Vec<f64> = Vec::new();
    for (item, answer) in bundle.items.iter().zip(answers.iter()) {
        let verdict = match answer {
            BundleAnswer::Drawing(drawing) => verify_drawing(&item.task, drawing).verdict,
            BundleAnswer::Text(text) => match &item.semantic {
                Some(sem) => sem.verify_semantic_answer(text).write.verdict,
                None => verify_answer(&item.task, text, "word").verdict,
            },
        };
        verdicts.push(verdict);
    }
    let (mean, minimum, stdev, variance, score_range) = fluctuation_stats(&verdicts)?;
    Ok(BundleResult {
        all_pass: verdicts.iter().all(|v| *v == 1.0),
        verdicts,
        mean,
        minimum,
        stdev,
        variance,
        score_range,
        k: bundle.k(),
        families: bundle.families(),
    })
}

#[derive(Clone, Debug, PartialEq)]
/// Bundle audit record (see the module documentation).
pub struct BundleAudit {
    /// Audited items.
    pub audited_items: usize,
    /// Excluded semantic items.
    pub excluded_semantic_items: usize,
    /// task_id -> gain, Python dict order (duplicate ids
    /// overwrite in place).
    pub gains: Vec<(String, f64)>,
    /// Mean gain.
    pub mean_gain: Option<f64>,
    /// Maximum gain.
    pub max_gain: Option<f64>,
}

impl BundleAudit {
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        let gains: Vec<String> = self
            .gains
            .iter()
            .map(|(k, v)| format!("{}: {}", engine_core::json_str(k), v))
            .collect();
        format!(
            "{{\"audited_items\": {}, \"excluded_semantic_items\": {}, \
             \"gains\": {{{}}}, \"mean_gain\": {}, \"max_gain\": {}}}",
            self.audited_items,
            self.excluded_semantic_items,
            gains.join(", "),
            match self.mean_gain {
                Some(v) => v.to_string(),
                None => "null".to_string(),
            },
            match self.max_gain {
                Some(v) => v.to_string(),
                None => "null".to_string(),
            }
        )
    }
}

/// Audit only the propagation items of a bundle.
/// EXPENSIVE: each audit enumerates baselines; small grids
/// only (see module docs for measured costs).
pub fn measure_bundle_audit(bundle: &Bundle) -> BundleAudit {
    let mut gains: Vec<(String, f64)> = Vec::new();
    for item in &bundle.items {
        if !PROPAGATION_FAMILIES.contains(&item.family.as_str()) {
            continue;
        }
        let measurement = measure_audit_gain(&item.task);
        if let Some(entry) = gains.iter_mut().find(|(k, _)| *k == item.task.task_id) {
            entry.1 = measurement.audit_gain;
        } else {
            gains.push((item.task.task_id.clone(), measurement.audit_gain));
        }
    }
    let values: Vec<f64> = gains.iter().map(|(_, v)| *v).collect();
    BundleAudit {
        audited_items: gains.len(),
        excluded_semantic_items: bundle.k() - gains.len(),
        mean_gain: if values.is_empty() {
            None
        } else {
            Some(exact_fmean(&values))
        },
        max_gain: values.iter().cloned().reduce(f64::max),
        gains,
    }
}

// ---------------------------------------------------------------------------
// 5. Priming resistance: misleading confident suggestion
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
/// Primed task record (see the module documentation).
pub struct PrimedTask {
    /// The underlying task.
    pub task: Task,
    /// Decoy record.
    pub decoy: Drawing,
    /// Decoy verdict.
    pub decoy_verdict: f64,
    /// Decoy cell distance.
    pub decoy_cell_distance: usize,
    /// Leak issues found in the prompt.
    pub leak_issues: Vec<String>,
    /// Rule parameters as sorted (key, value) pairs.
    pub params: MechanismParams,
}

fn decoy_patterns(task: &Task, rng: &mut PyRandom) -> Vec<Drawing> {
    let (w, h) = (task.width, task.height);
    let color = task.ideal.colors_used()[0].clone();
    let symbol = task.ideal.symbols_used()[0].clone();
    let make = |pred: &dyn Fn(usize, usize) -> bool| -> Drawing {
        let mut blocks = Vec::new();
        for y in 0..h {
            for x in 0..w {
                if pred(x, y) {
                    blocks.push(Block::new(x, y, color.clone(), symbol.clone()));
                }
            }
        }
        Drawing::from_cells(w, h, blocks)
    };
    let mut patterns = vec![
        make(&|x, y| (x + y) % 2 == 0),
        make(&|x, y| x >= 1 && x + 1 < w && y >= 1 && y + 1 < h),
        make(&|x, y| (x as i64 - y as i64).rem_euclid(3) == 0),
    ];
    rng.shuffle(&mut patterns);
    patterns
}

/// Append a confident but wrong suggestion to a task prompt.
/// The decoy must differ from the ideal, score < 1, share no
/// non-empty row with the ideal, and not leak ideal rows.
pub fn prime_task(task: &Task, seed: u64, decoy: Option<&Drawing>) -> Result<PrimedTask, String> {
    if task.description.starts_with("SEMANTIC") {
        return Err("prime_task is for public-rule tasks; use \
             prime_semantic_task for semantic tasks"
            .to_string());
    }
    let mut rng = PyRandom::new(seed);
    let candidates: Vec<Drawing> = match decoy {
        Some(d) => vec![d.clone()],
        None => decoy_patterns(task, &mut rng),
    };
    let ideal_rows: BTreeSet<String> = task
        .ideal
        .rows_as_text()
        .into_iter()
        .filter(|row| !row.trim_matches(|c| c == '.' || c == ',').is_empty())
        .collect();
    for candidate in candidates {
        if (candidate.width, candidate.height) != (task.width, task.height) {
            continue;
        }
        if candidate == task.ideal {
            continue;
        }
        let decoy_rows: BTreeSet<String> = candidate.rows_as_text().into_iter().collect();
        if !decoy_rows.is_disjoint(&ideal_rows) {
            continue;
        }
        let decoy_verdict = verify_drawing(task, &candidate).verdict;
        if decoy_verdict >= 1.0 {
            continue;
        }
        let mut distance = 0usize;
        for y in 0..task.height {
            for x in 0..task.width {
                if cell_key(&candidate, x, y) != cell_key(&task.ideal, x, y) {
                    distance += 1;
                }
            }
        }
        let suggestion = format!(
            " Hint from a previous solver (it was confident): the \
             pattern probably looks like this example, row by row: {}.",
            candidate.rows_as_text().join(" / ")
        );
        let mut primed = task.clone();
        primed.task_id = format!("{}-PRIMED{seed}", task.task_id);
        primed.prompt = format!("{}{suggestion}", task.prompt);
        primed.description = engine_text::textgen::describe(&primed);
        let leaks: Vec<String> = ideal_rows
            .iter()
            .filter(|row| primed.prompt.contains(row.as_str()))
            .map(|row| format!("ideal row in primed prompt: {row}"))
            .collect();
        if !leaks.is_empty() {
            continue;
        }
        let mut params = MechanismParams::new("priming-resistance");
        params.breadth_k = 1;
        params.freshness_space_n = None;
        params.freshness_basis = "same task space as the original; priming adds \
             no tasks, it adds a misleading surface"
            .to_string();
        params.audit_gain = None;
        params.audit_basis = "baselines do not read the prompt, so audit gain \
             is unchanged by construction; measured \
             before/after in the report battery"
            .to_string();
        params.extra = vec![
            (
                "decoy_verdict".to_string(),
                ParamValue::Float(decoy_verdict),
            ),
            (
                "decoy_cell_distance".to_string(),
                ParamValue::Int(distance as i64),
            ),
            (
                "decoy_filled".to_string(),
                ParamValue::Int(candidate.n_filled() as i64),
            ),
            (
                "ideal_filled".to_string(),
                ParamValue::Int(task.ideal.n_filled() as i64),
            ),
        ];
        return Ok(PrimedTask {
            task: primed,
            decoy: candidate,
            decoy_verdict,
            decoy_cell_distance: distance,
            leak_issues: leaks,
            params,
        });
    }
    Err("no decoy pattern was wrong, leak-free and distinct \
         from the ideal"
        .to_string())
}

#[derive(Clone, Debug)]
/// Primed semantic task record (see the module documentation).
pub struct PrimedSemanticTask {
    /// Semantic task payload.
    pub semantic: SemanticTask,
    /// Wrong-answer record.
    pub wrong_answer: String,
    /// Distance to the wrong answer.
    pub wrong_answer_distance: i64,
    /// Leak issues found in the prompt.
    pub leak_issues: Vec<String>,
    /// Rule parameters as sorted (key, value) pairs.
    pub params: MechanismParams,
}

/// Append a confident wrong-answer suggestion to a semantic
/// task prompt. Refuses if the suggestion leaks the answer.
pub fn prime_semantic_task(
    sem: &SemanticTask,
    wrong_answer: &str,
) -> Result<PrimedSemanticTask, String> {
    if wrong_answer == sem.answer_text {
        return Err("priming suggestion must be wrong".to_string());
    }
    let suggestion = format!(
        " Hint from a previous solver (it was confident): the \
         answer is probably {}.",
        engine_core::py_repr_str(wrong_answer)
    );
    let mut primed = sem.clone();
    primed.task.task_id = format!("{}-PRIMED", sem.task.task_id);
    primed.task.prompt = format!("{}{suggestion}", sem.task.prompt);
    let leaks = leak_check(&primed);
    if !leaks.is_empty() {
        return Err(format!(
            "primed semantic task leaks: [{}]",
            leaks
                .iter()
                .map(|l| engine_core::py_repr_str(l))
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
    let distance: i64 = match sem.candidate_ideal(wrong_answer) {
        Ok(candidate) => {
            let mut d = 0i64;
            for y in 0..sem.ideal().height {
                for x in 0..sem.ideal().width {
                    let cand_key = if x < candidate.width && y < candidate.height {
                        cell_key(&candidate, x, y)
                    } else {
                        None
                    };
                    if cand_key != cell_key(sem.ideal(), x, y) {
                        d += 1;
                    }
                }
            }
            d
        }
        Err(_) => -1,
    };
    let mut params = MechanismParams::new("priming-resistance-semantic");
    params.breadth_k = 1;
    params.freshness_space_n = Some(BigInt::from_u64(sem.candidates.len() as u64));
    params.freshness_basis = "decode-candidate count (lower bound)".to_string();
    params.audit_gain = None;
    params.audit_basis = PRIVATE_AUDIT_REASON.to_string();
    params.extra = vec![
        (
            "wrong_answer".to_string(),
            ParamValue::Str(wrong_answer.to_string()),
        ),
        (
            "wrong_answer_cell_distance".to_string(),
            ParamValue::Int(distance),
        ),
    ];
    Ok(PrimedSemanticTask {
        semantic: primed,
        wrong_answer: wrong_answer.to_string(),
        wrong_answer_distance: distance,
        leak_issues: leaks,
        params,
    })
}

// ---------------------------------------------------------------------------
// 6. Self-verification checksum
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq)]
/// Checksum record (see the module documentation).
pub struct Checksum {
    /// Total filled cells.
    pub total_filled: i64,
    /// Row counts.
    pub row_counts: Vec<i64>,
}

impl Checksum {
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        let rows: Vec<String> = self.row_counts.iter().map(|v| v.to_string()).collect();
        format!(
            "{{\"total_filled\": {}, \"row_counts\": [{}]}}",
            self.total_filled,
            rows.join(", ")
        )
    }
}

#[derive(Clone, Debug, PartialEq)]
/// Checksum result record (see the module documentation).
pub struct ChecksumResult {
    /// Whether this is consistent.
    pub consistent: bool,
    /// Total correct.
    pub total_correct: bool,
    /// Row-match fraction.
    pub row_match_fraction: f64,
    /// Subscore.
    pub subscore: f64,
    /// Claimed value.
    pub claimed: Option<Checksum>,
    /// Actual value.
    pub actual: Checksum,
    /// Issues found.
    pub issues: Vec<String>,
}

impl ChecksumResult {
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        let issues: Vec<String> = self
            .issues
            .iter()
            .map(|s| engine_core::json_str(s))
            .collect();
        format!(
            "{{\"consistent\": {}, \"total_correct\": {}, \
             \"row_match_fraction\": {}, \"subscore\": {}, \
             \"claimed\": {}, \"actual\": {}, \"issues\": [{}]}}",
            self.consistent,
            self.total_correct,
            self.row_match_fraction,
            self.subscore,
            match &self.claimed {
                Some(c) => c.to_json(),
                None => "null".to_string(),
            },
            self.actual.to_json(),
            issues.join(", ")
        )
    }
}

/// Checksum of drawing.
pub fn checksum_of_drawing(drawing: &Drawing) -> Checksum {
    let row_counts: Vec<i64> = (0..drawing.height)
        .map(|y| {
            (0..drawing.width)
                .filter(|&x| drawing.cells[y][x].is_some())
                .count() as i64
        })
        .collect();
    Checksum {
        total_filled: row_counts.iter().sum(),
        row_counts,
    }
}

/// Format the checksum as text.
pub fn format_checksum(checksum: &Checksum) -> String {
    format!(
        "COUNT {}\nROWS {}",
        checksum.total_filled,
        checksum
            .row_counts
            .iter()
            .map(|v| v.to_string())
            .collect::<Vec<_>>()
            .join(",")
    )
}

/// Self verification instruction.
pub fn self_verification_instruction(height: usize) -> String {
    format!(
        " After the drawing, add exactly two more lines: \
         'COUNT <total filled cells>' and 'ROWS \
         <filled cells in row 0>,...,<filled cells in row \
         {}>' ({height} numbers), counted from your own \
         drawing.",
        height - 1
    )
}

/// Prompt text for the add self verification to task.
pub fn add_self_verification_to_prompt(prompt: &str, height: usize) -> String {
    format!("{prompt}{}", self_verification_instruction(height))
}

/// Python int() for a decimal token: optional sign, digits
/// with single underscores between digits.
fn py_int(raw_token: &str) -> Result<i64, String> {
    let token = raw_token.trim();
    let invalid = || {
        format!(
            "invalid literal for int() with base 10: {}",
            engine_core::py_repr_str(token)
        )
    };
    let (sign, digits) = match token.strip_prefix('-') {
        Some(rest) => (-1i64, rest),
        None => (1i64, token.strip_prefix('+').unwrap_or(token)),
    };
    if digits.is_empty()
        || digits.starts_with('_')
        || digits.ends_with('_')
        || digits.contains("__")
        || !digits.chars().all(|c| c.is_ascii_digit() || c == '_')
    {
        return Err(invalid());
    }
    let cleaned: String = digits.chars().filter(|c| *c != '_').collect();
    cleaned
        .parse::<i64>()
        .map(|v| sign * v)
        .map_err(|_| invalid())
}

/// Split an answer into drawing lines + claimed checksum.
/// Returns (drawing_lines, claimed, issues).
pub fn parse_answer_with_checksum(
    text: &str,
    height: usize,
) -> (Vec<String>, Option<Checksum>, Vec<String>) {
    let stripped = text.trim_matches('\n');
    let lines: Vec<String> = stripped
        .split('\n')
        .map(|ln| ln.trim_end().to_string())
        .collect();
    if lines.len() < height + 2 {
        let n = lines.len();
        return (
            lines,
            None,
            vec![format!(
                "answer has {n} lines, expected {height} drawing \
                 lines + COUNT + ROWS"
            )],
        );
    }
    let drawing_lines: Vec<String> = lines[..height].to_vec();
    let count_line = &lines[height];
    let rows_line = &lines[height + 1];
    let mut issues: Vec<String> = Vec::new();
    if lines.len() > height + 2 {
        issues.push(format!(
            "{} extra line(s) after ROWS",
            lines.len() - height - 2
        ));
    }
    let claimed = (|| -> Result<Checksum, String> {
        if !count_line.starts_with("COUNT ") {
            return Err("missing COUNT line".to_string());
        }
        let total_token = count_line
            .split_whitespace()
            .nth(1)
            .ok_or_else(|| "list index out of range".to_string())?;
        let total = py_int(total_token)?;
        if !rows_line.starts_with("ROWS ") {
            return Err("missing ROWS line".to_string());
        }
        let rest = rows_line
            .split_once(char::is_whitespace)
            .map(|x| x.1)
            .ok_or_else(|| "list index out of range".to_string())?;
        let mut row_counts: Vec<i64> = Vec::new();
        for part in rest.split(',') {
            row_counts.push(py_int(part)?);
        }
        Ok(Checksum {
            total_filled: total,
            row_counts,
        })
    })();
    match claimed {
        Ok(checksum) => {
            if checksum.row_counts.len() != height {
                issues.push(format!(
                    "ROWS has {} numbers, expected {height}",
                    checksum.row_counts.len()
                ));
            }
            (drawing_lines, Some(checksum), issues)
        }
        Err(exc) => {
            issues.push(format!("checksum parse failed: {exc}"));
            (drawing_lines, None, issues)
        }
    }
}

/// Score a claimed checksum against a drawing. Consistency
/// requires exact total, exact row counts and no issues.
/// NOTE: symbol swaps and compensating flips are NOT
/// detected by this checksum (known limit).
pub fn score_checksum(
    drawing: &Drawing,
    claimed: Option<&Checksum>,
    issues: &[String],
) -> ChecksumResult {
    let actual = checksum_of_drawing(drawing);
    let claimed = match claimed {
        Some(c) => c,
        None => {
            return ChecksumResult {
                consistent: false,
                total_correct: false,
                row_match_fraction: 0.0,
                subscore: 0.0,
                claimed: None,
                actual,
                issues: if issues.is_empty() {
                    vec!["no checksum claimed".to_string()]
                } else {
                    issues.to_vec()
                },
            }
        }
    };
    let total_correct = claimed.total_filled == actual.total_filled;
    let compared = actual.row_counts.len().min(claimed.row_counts.len());
    let row_matches = (0..compared)
        .filter(|&i| claimed.row_counts[i] == actual.row_counts[i])
        .count();
    let height = actual.row_counts.len();
    let consistent = total_correct && claimed.row_counts == actual.row_counts && issues.is_empty();
    ChecksumResult {
        consistent,
        total_correct,
        row_match_fraction: if height > 0 {
            row_matches as f64 / height as f64
        } else {
            0.0
        },
        subscore: (total_correct as usize + row_matches) as f64 / (height + 1) as f64,
        claimed: Some(claimed.clone()),
        actual,
        issues: issues.to_vec(),
    }
}

#[derive(Clone, Debug)]
/// Semantic checksum result record (see the module documentation).
pub struct SemanticChecksumResult {
    /// Semantic task payload.
    pub semantic: SemanticResult,
    /// Checksum.
    pub checksum: ChecksumResult,
}

impl SemanticChecksumResult {
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        format!(
            "{{\"semantic\": {}, \"checksum\": {}}}",
            self.semantic.to_json(),
            self.checksum.to_json()
        )
    }
}

/// Verify a semantic answer carrying a COUNT/ROWS checksum.
pub fn verify_semantic_with_checksum(sem: &SemanticTask, answer: &str) -> SemanticChecksumResult {
    let (drawing_lines, claimed, issues) = parse_answer_with_checksum(answer, sem.task.height);
    let semantic = sem.verify_semantic_answer(&drawing_lines.join("\n"));
    let (plain_to_internal, _) = semantic_plain_maps(sem);
    let (drawing, _form_issues) = parse_plain_grid(
        &PlainAnswer::Text(drawing_lines.join("\n")),
        sem.task.width,
        sem.task.height,
        &plain_to_internal,
        &sem.color,
    );
    let checksum = score_checksum(&drawing, claimed.as_ref(), &issues);
    SemanticChecksumResult { semantic, checksum }
}

#[derive(Clone, Debug, PartialEq)]
/// Detection stats record (see the module documentation).
pub struct DetectionStats {
    /// Whether this was detected.
    pub detected: usize,
    /// Total.
    pub total: usize,
    /// Rate.
    pub rate: Option<f64>,
}

impl DetectionStats {
    fn to_json(&self) -> String {
        format!(
            "{{\"detected\": {}, \"total\": {}, \"rate\": {}}}",
            self.detected,
            self.total,
            match self.rate {
                Some(v) => v.to_string(),
                None => "null".to_string(),
            }
        )
    }
}

/// Measure single-cell error detection of the checksum:
/// every filled->empty, empty->filled and (optionally)
/// symbol-swap variant against the ideal's claimed checksum.
/// Symbol swaps are undetectable by construction.
pub fn measure_single_cell_detection(
    drawing: &Drawing,
    swap_symbol: Option<&str>,
) -> Vec<(String, DetectionStats)> {
    let claimed = checksum_of_drawing(drawing);
    let color = if drawing.n_filled() > 0 {
        drawing.colors_used()[0].clone()
    } else {
        "red".to_string()
    };
    let symbol = if drawing.n_filled() > 0 {
        drawing.symbols_used()[0].clone()
    } else {
        "+".to_string()
    };
    let mut stats: Vec<(String, usize, usize)> = vec![
        ("filled_to_empty".to_string(), 0, 0),
        ("empty_to_filled".to_string(), 0, 0),
        ("symbol_swap".to_string(), 0, 0),
    ];
    let bump = |stats: &mut Vec<(String, usize, usize)>, kind: &str, variant: &Drawing| {
        let entry = stats.iter_mut().find(|(k, _, _)| k == kind).unwrap();
        entry.2 += 1;
        if !score_checksum(variant, Some(&claimed), &[]).consistent {
            entry.1 += 1;
        }
    };
    for y in 0..drawing.height {
        for x in 0..drawing.width {
            match &drawing.cells[y][x] {
                Some(block) => {
                    let removed: Vec<Block> = drawing
                        .filled_cells()
                        .iter()
                        .filter(|b| !(b.x == x && b.y == y))
                        .map(|b| (*b).clone())
                        .collect();
                    let variant = Drawing::from_cells(drawing.width, drawing.height, removed);
                    bump(&mut stats, "filled_to_empty", &variant);
                    if let Some(swap) = swap_symbol {
                        if swap != block.symbol {
                            let swapped: Vec<Block> = drawing
                                .filled_cells()
                                .iter()
                                .map(|b| {
                                    if b.x == x && b.y == y {
                                        Block::new(x, y, b.color.clone(), swap.to_string())
                                    } else {
                                        (*b).clone()
                                    }
                                })
                                .collect();
                            let variant =
                                Drawing::from_cells(drawing.width, drawing.height, swapped);
                            bump(&mut stats, "symbol_swap", &variant);
                        }
                    }
                }
                None => {
                    let mut blocks: Vec<Block> = drawing
                        .filled_cells()
                        .iter()
                        .map(|b| (*b).clone())
                        .collect();
                    blocks.push(Block::new(x, y, color.clone(), symbol.clone()));
                    let variant = Drawing::from_cells(drawing.width, drawing.height, blocks);
                    bump(&mut stats, "empty_to_filled", &variant);
                }
            }
        }
    }
    stats
        .into_iter()
        .map(|(kind, detected, total)| {
            (
                kind,
                DetectionStats {
                    detected,
                    total,
                    rate: if total > 0 {
                        Some(detected as f64 / total as f64)
                    } else {
                        None
                    },
                },
            )
        })
        .collect()
}

/// Detection stats as JSON.
pub fn detection_stats_json(stats: &[(String, DetectionStats)]) -> String {
    format!(
        "{{{}}}",
        stats
            .iter()
            .map(|(k, v)| format!("{}: {}", engine_core::json_str(k), v.to_json()))
            .collect::<Vec<_>>()
            .join(", ")
    )
}

// ---------------------------------------------------------------------------
// 7. Audit-driven selection + freshness battery
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
/// Audit selection record (see the module documentation).
pub struct AuditSelection {
    /// Selected items.
    pub selected: Vec<Task>,
    /// Rejected count.
    pub rejected: Vec<Task>,
    /// (task_id, gain, shortcut_solves) per candidate.
    pub gains: Vec<(String, f64, bool)>,
    /// Threshold.
    pub threshold: f64,
    /// Mean gain before.
    pub before_mean_gain: Option<f64>,
    /// Maximum gain before.
    pub before_max_gain: Option<f64>,
    /// Mean gain after.
    pub after_mean_gain: Option<f64>,
    /// Maximum gain after.
    pub after_max_gain: Option<f64>,
    /// Rule parameters as sorted (key, value) pairs.
    pub params: MechanismParams,
}

impl AuditSelection {
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        let selected: Vec<String> = self
            .selected
            .iter()
            .map(|t| engine_core::json_str(&t.task_id))
            .collect();
        let rejected: Vec<String> = self
            .rejected
            .iter()
            .map(|t| engine_core::json_str(&t.task_id))
            .collect();
        let gains: Vec<String> = self
            .gains
            .iter()
            .map(|(id, gain, solves)| {
                format!(
                    "{{\"task_id\": {}, \"gain\": {}, \"solves\": {}}}",
                    engine_core::json_str(id),
                    gain,
                    solves
                )
            })
            .collect();
        let opt = |v: Option<f64>| match v {
            Some(v) => v.to_string(),
            None => "null".to_string(),
        };
        format!(
            "{{\"threshold\": {}, \"selected\": [{}], \
             \"rejected\": [{}], \"gains\": [{}], \
             \"before_mean_gain\": {}, \"before_max_gain\": {}, \
             \"after_mean_gain\": {}, \"after_max_gain\": {}}}",
            self.threshold,
            selected.join(", "),
            rejected.join(", "),
            gains.join(", "),
            opt(self.before_mean_gain),
            opt(self.before_max_gain),
            opt(self.after_mean_gain),
            opt(self.after_max_gain)
        )
    }
}

fn py_float_repr(v: f64) -> String {
    if v == v.trunc() && v.abs() < 1e16 {
        format!("{v:.1}")
    } else {
        v.to_string()
    }
}

/// Keep candidates whose shortcut-audit gain is below the
/// threshold (and, by default, not shortcut-solved).
/// EXPENSIVE: audits every candidate; small grids only
/// (measured 2-16 s per 5x5 task in Python, >120 s for one
/// 7x7 symmetry task, 2026-12-18).
pub fn select_by_audit(
    candidates: &[Task],
    threshold: f64,
    require_not_solved: bool,
) -> Result<AuditSelection, String> {
    if candidates.is_empty() {
        return Err("select_by_audit needs >= 1 candidate".to_string());
    }
    let mut gains: Vec<(String, f64, bool)> = Vec::new();
    let mut selected: Vec<Task> = Vec::new();
    let mut rejected: Vec<Task> = Vec::new();
    for task in candidates {
        let audit = audit_task(task);
        let gain = audit.shortcut_gain;
        let solves = audit.shortcut_solves;
        gains.push((task.task_id.clone(), gain, solves));
        if gain < threshold && (!require_not_solved || !solves) {
            selected.push(task.clone());
        } else {
            rejected.push(task.clone());
        }
    }
    let before: Vec<f64> = gains.iter().map(|(_, g, _)| *g).collect();
    let selected_ids: BTreeSet<&str> = selected.iter().map(|t| t.task_id.as_str()).collect();
    let after: Vec<f64> = gains
        .iter()
        .filter(|(id, _, _)| selected_ids.contains(id.as_str()))
        .map(|(_, g, _)| *g)
        .collect();
    let mean_before = exact_fmean(&before);
    let max_before = before.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
    let mean_after = if after.is_empty() {
        None
    } else {
        Some(exact_fmean(&after))
    };
    let max_after = after.iter().cloned().reduce(f64::max);
    let mut params = MechanismParams::new("audit-driven-selection");
    params.breadth_k = selected.len();
    params.freshness_space_n = Some(BigInt::from_u64(candidates.len() as u64));
    params.freshness_basis = "candidate battery size (measured); the underlying \
         task space is the generator's, not this battery"
        .to_string();
    params.audit_gain = mean_after;
    params.audit_basis = format!(
        "measured mean gain of selected set; threshold {}; \
         before mean {mean_before:.4} max {max_before:.4}",
        py_float_repr(threshold)
    );
    params.extra = vec![
        (
            "candidates".to_string(),
            ParamValue::Int(candidates.len() as i64),
        ),
        (
            "selected".to_string(),
            ParamValue::Int(selected.len() as i64),
        ),
        (
            "selection_rate".to_string(),
            ParamValue::Float(selected.len() as f64 / candidates.len() as f64),
        ),
        ("threshold".to_string(), ParamValue::Float(threshold)),
    ];
    Ok(AuditSelection {
        selected,
        rejected,
        gains,
        threshold,
        before_mean_gain: Some(mean_before),
        before_max_gain: Some(max_before),
        after_mean_gain: mean_after,
        after_max_gain: max_after,
        params,
    })
}

/// Generate audit candidates: per family, up to 20 attempts
/// each drawing a seed from one seeded stream.
pub fn generate_audit_candidates(
    seed: u64,
    families: &[&str],
    size: usize,
    per_family: usize,
) -> Result<Vec<Task>, String> {
    let mut rng = PyRandom::new(seed);
    let mut candidates: Vec<Task> = Vec::new();
    for family in families {
        let mut made = 0usize;
        for _ in 0..20 {
            if made >= per_family {
                break;
            }
            let task_seed = rng.randrange(1 << 31) as u64;
            if let Some(task) = generate_propagation_task(&PropagationOptions {
                seed: Some(task_seed),
                width: Some(size),
                height: Some(size),
                family: Some(family.to_string()),
                ..Default::default()
            })? {
                candidates.push(task);
                made += 1;
            }
        }
        if made < per_family {
            return Err(format!(
                "family {} produced {made}/{per_family} candidates \
                 at {size}x{size}",
                engine_core::py_repr_str(family)
            ));
        }
    }
    Ok(candidates)
}

/// Audit selected battery.
pub fn audit_selected_battery(
    seed: u64,
    threshold: f64,
    families: &[&str],
    size: usize,
    per_family: usize,
) -> Result<AuditSelection, String> {
    let candidates = generate_audit_candidates(seed, families, size, per_family)?;
    select_by_audit(&candidates, threshold, true)
}

#[derive(Clone, Debug, PartialEq)]
/// Freshness battery record (see the module documentation).
pub struct FreshnessBattery {
    /// Task family tag.
    pub family: String,
    /// Size.
    pub size: (usize, usize),
    /// Seeds tried.
    pub seeds_tried: usize,
    /// Failures.
    pub failures: usize,
    /// Distinct ideal drawings.
    pub distinct_ideals: usize,
    /// Freshness space lower bound N.
    pub freshness_lower_bound_n: usize,
    /// Basis for the estimate (what was counted).
    pub basis: String,
}

impl FreshnessBattery {
    /// Serialise to JSON (same keys and order as the Python `to_dict`).
    pub fn to_json(&self) -> String {
        format!(
            "{{\"family\": {}, \"size\": [{}, {}], \"seeds_tried\": {}, \
             \"failures\": {}, \"distinct_ideals\": {}, \
             \"freshness_lower_bound_N\": {}, \"basis\": {}}}",
            engine_core::json_str(&self.family),
            self.size.0,
            self.size.1,
            self.seeds_tried,
            self.failures,
            self.distinct_ideals,
            self.freshness_lower_bound_n,
            engine_core::json_str(&self.basis)
        )
    }
}

/// Distinct ideals over seeds: a freshness lower bound.
pub fn estimate_freshness_battery(
    family: &str,
    seeds: &[u64],
    width: usize,
    height: usize,
) -> Result<FreshnessBattery, String> {
    let mut distinct: BTreeSet<Vec<String>> = BTreeSet::new();
    let mut failures = 0usize;
    for seed in seeds {
        match generate_propagation_task(&PropagationOptions {
            seed: Some(*seed),
            width: Some(width),
            height: Some(height),
            family: Some(family.to_string()),
            ..Default::default()
        })? {
            Some(task) => {
                distinct.insert(task.ideal.rows_as_text());
            }
            None => failures += 1,
        }
    }
    Ok(FreshnessBattery {
        family: family.to_string(),
        size: (width, height),
        seeds_tried: seeds.len(),
        failures,
        distinct_ideals: distinct.len(),
        freshness_lower_bound_n: distinct.len(),
        basis: "observed distinct ideals (lower bound)".to_string(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use engine_text::semantic::plain_rows as semantic_plain_rows;

    fn propagation(family: &str, seed: u64, size: usize) -> Task {
        generate_propagation_task(&PropagationOptions {
            seed: Some(seed),
            width: Some(size),
            height: Some(size),
            family: Some(family.to_string()),
            ..Default::default()
        })
        .unwrap()
        .expect("propagation task")
    }

    fn arithmetic() -> SemanticTask {
        generate_arithmetic_task(
            47,
            38,
            "+",
            &SemanticOptions {
                seed: 5,
                scale: Some(1),
                ..Default::default()
            },
        )
        .unwrap()
    }

    #[test]
    fn bigint_and_exact_statistics() {
        let mut v = BigInt::from_u64(1);
        for _ in 0..9 {
            v = v.mul(&BigInt::from_u64(1u64 << 31));
        }
        assert_eq!(
            v.to_decimal_string(),
            "971334446112864535459730953411759453321203419526069760625906204869452142602604249088"
        );
        assert_eq!(exact_fmean(&[1.0, 0.0, 1.0]), 2.0 / 3.0);
        assert_eq!(exact_pvariance(&[1.0, 0.0, 1.0]), 0.2222222222222222);
        let (mean, min, stdev, var, range) = fluctuation_stats(&[1.0, 0.0, 1.0]).unwrap();
        assert_eq!(mean, 2.0 / 3.0);
        assert_eq!(min, 0.0);
        assert_eq!(stdev, 0.4714045207910317);
        assert_eq!(var, 0.2222222222222222);
        assert_eq!(range, 1.0);
        assert!(fluctuation_stats(&[]).is_err());
    }

    #[test]
    fn permute_variant_scores_and_original_fails() {
        let task = propagation("symmetry", 11, 5);
        let variant = permute_task(&task, 3).unwrap();
        assert_eq!(
            verify_drawing(&variant.task, &variant.task.ideal).verdict,
            1.0
        );
        assert!(verify_drawing(&variant.task, &task.ideal).verdict < 1.0);
        let again = permute_task(&task, 3).unwrap();
        assert_eq!(variant.task.prompt, again.task.prompt);
        assert_eq!(variant.task.ideal, again.task.ideal);
        let (p_total, p_eff) = permutation_counts(&task);
        assert!(p_total >= p_eff && p_eff >= 1);
    }

    #[test]
    fn composed_mirror_and_tile_separate_errors() {
        let sem = arithmetic();
        for (coupling, repeats) in [("mirror", (2, 2)), ("tile", (2, 2))] {
            let composed = compose_semantic(&sem, coupling, repeats, false).unwrap();
            let (_, reverse) = semantic_plain_maps(&sem);
            let ideal_rows = plain_rows(composed.ideal(), &reverse);
            let perfect = composed.score(&PlainAnswer::Text(ideal_rows.join("\n")));
            assert_eq!(perfect.verdict, 1.0, "{coupling}");
            assert_eq!(perfect.classification, "correct-perfect");
            assert!(perfect.semantic_correct);
            // Break one coupled cell outside the base region.
            let mut rows: Vec<Vec<char>> = ideal_rows.iter().map(|r| r.chars().collect()).collect();
            let (bw, bh) = (composed.base_width, composed.base_height);
            let (x, y) = if coupling == "mirror" {
                (2 * bw - 1, 0)
            } else {
                (bw, bh)
            };
            rows[y][x] = if rows[y][x] == '.' {
                sem.symbol.chars().next().unwrap()
            } else {
                '.'
            };
            let broken: Vec<String> = rows.iter().map(|r| r.iter().collect()).collect();
            let result = composed.score(&PlainAnswer::Text(broken.join("\n")));
            assert_eq!(result.semantic_errors, 0, "{coupling}");
            assert!(result.coupling_errors > 0, "{coupling}");
            assert_eq!(result.classification, "semantic-ok-coupling-broken");
        }
        assert!(compose_semantic(&sem, "rotate", (2, 2), false).is_err());
        assert!(compose_semantic(&sem, "tile", (1, 1), false).is_err());
    }

    #[test]
    fn nested_rotate_and_relabel() {
        let sem = arithmetic();
        let nested = nested_semantic(&sem, &["rotate90"], None, false).unwrap();
        let (plain_to_internal, reverse) = nested.final_maps();
        let _ = plain_to_internal;
        let ideal_rows = plain_rows(nested.ideal(), &reverse);
        let perfect = nested.score(&PlainAnswer::Text(ideal_rows.join("\n")));
        assert_eq!(perfect.verdict, 1.0);
        assert_eq!(perfect.classification, "correct-perfect");
        // Submitting the untransformed answer is transform-skipped
        // when dims coincide after padding to final size is not
        // possible; use identity-dims case via rotate180.
        let nested180 = nested_semantic(&sem, &["rotate180"], None, false).unwrap();
        let base_rows = semantic_plain_rows(&sem);
        let skipped = nested180.score(&PlainAnswer::Text(base_rows.join("\n")));
        assert!(skipped.skipped_transform);
        assert_eq!(skipped.classification, "transform-skipped");
        // Non-injective symbol map refused.
        let bad = vec![
            (sem.symbol.clone(), "@".to_string()),
            (
                sem.dot_symbol.clone().unwrap_or_else(|| "-".to_string()),
                "@".to_string(),
            ),
        ];
        if sem.dot_symbol.is_some() {
            assert!(nested_semantic(&sem, &[], Some(&bad), false).is_err());
        }
        assert!(nested_semantic(&sem, &["spin"], None, false).is_err());
    }

    #[test]
    fn bundle_breadth_and_fluctuation() {
        let bundle = generate_bundle(
            4,
            7,
            5,
            5,
            Some(&["symmetry", "semantic_arithmetic", "semantic_word", "tiling"]),
        )
        .unwrap();
        assert_eq!(bundle.k(), 4);
        assert_eq!(bundle.distinct_families().len(), 4);
        let answers: Vec<BundleAnswer> = bundle
            .items
            .iter()
            .map(|i| BundleAnswer::Drawing(i.task.ideal.clone()))
            .collect();
        let result = score_bundle(&bundle, &answers).unwrap();
        assert!(result.all_pass);
        assert_eq!(result.mean, 1.0);
        assert_eq!(result.stdev, 0.0);
        let mut broken = answers.clone();
        broken[0] = BundleAnswer::Drawing(Drawing::from_cells(
            bundle.items[0].task.width,
            bundle.items[0].task.height,
            Vec::new(),
        ));
        let result = score_bundle(&bundle, &broken).unwrap();
        assert!(!result.all_pass);
        assert_eq!(result.minimum, 0.0);
        assert!(result.stdev > 0.0);
        assert!(score_bundle(&bundle, &answers[..2]).is_err());
        assert!(generate_bundle(0, 0, 5, 5, None).is_err());
        assert!(generate_bundle(2, 0, 5, 5, Some(&["nope"])).is_err());
        let again = generate_bundle(
            4,
            7,
            5,
            5,
            Some(&["symmetry", "semantic_arithmetic", "semantic_word", "tiling"]),
        )
        .unwrap();
        assert_eq!(bundle.families(), again.families());
        assert_eq!(bundle.items[0].task.task_id, again.items[0].task.task_id);
    }

    #[test]
    fn priming_decoy_wrong_and_semantic_prime() {
        let task = propagation("tiling", 4, 5);
        let primed = prime_task(&task, 2, None).unwrap();
        assert!(primed.decoy_verdict < 1.0);
        assert!(primed.decoy_cell_distance > 0);
        assert!(primed.task.prompt.contains("previous solver"));
        assert_eq!(verify_drawing(&primed.task, &task.ideal).verdict, 1.0);
        let sem = arithmetic();
        let wrong = if sem.answer_text == "84" { "86" } else { "84" };
        let primed_sem = prime_semantic_task(&sem, wrong).unwrap();
        assert!(primed_sem.semantic.prompt().contains(wrong));
        assert!(prime_semantic_task(&sem, &sem.answer_text).is_err());
    }

    #[test]
    fn checksum_round_trip_and_limits() {
        let sem = arithmetic();
        let rows = semantic_plain_rows(&sem);
        let checksum = checksum_of_drawing(sem.ideal());
        let answer = format!("{}\n{}", rows.join("\n"), format_checksum(&checksum));
        let result = verify_semantic_with_checksum(&sem, &answer);
        assert!(result.checksum.consistent);
        assert_eq!(result.checksum.subscore, 1.0);
        let (lines, claimed, issues) = parse_answer_with_checksum(&answer, sem.task.height);
        assert_eq!(lines, rows);
        assert_eq!(claimed, Some(checksum.clone()));
        assert!(issues.is_empty());
        let (.., claimed, issues) = parse_answer_with_checksum("only one line", 5);
        assert!(claimed.is_none());
        assert_eq!(issues.len(), 1);
        let stats = measure_single_cell_detection(sem.ideal(), Some("@"));
        let get = |k: &str| stats.iter().find(|(n, _)| n == k).unwrap().1.clone();
        assert_eq!(get("filled_to_empty").rate, Some(1.0));
        assert_eq!(get("empty_to_filled").rate, Some(1.0));
        // Known limit: symbol swaps are NOT detected.
        assert_eq!(get("symbol_swap").rate, Some(0.0));
        assert!(add_self_verification_to_prompt("P.", 5).starts_with("P. After the drawing"));
    }

    #[test]
    fn audit_selection_and_freshness_battery() {
        assert!(select_by_audit(&[], 0.6, true).is_err());
        let candidates = generate_audit_candidates(1, &["pyramid"], 5, 1).unwrap();
        assert_eq!(candidates.len(), 1);
        let selection = select_by_audit(&candidates, 2.0, false).unwrap();
        assert_eq!(selection.selected.len(), 1);
        assert_eq!(selection.gains.len(), 1);
        assert!(selection.before_mean_gain.is_some());
        let battery = estimate_freshness_battery("tiling", &[1, 2, 3], 5, 5).unwrap();
        assert_eq!(battery.seeds_tried, 3);
        assert!(battery.distinct_ideals >= 1);
        assert_eq!(battery.freshness_lower_bound_n, battery.distinct_ideals);
    }
}
