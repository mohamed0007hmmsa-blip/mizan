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
use engine_core::blocks::{is_valid_token, Block, Drawing, COLORS, SYMBOLS};
use engine_core::program::{Rule, Task};
use engine_core::pyrng::PyRandom;
use engine_generation::drawing::{generate_propagation_task, PropagationOptions};
use engine_text::semantic::{
    arabic_glyphs, decode_semantic, generate_arithmetic_task, generate_glyph_task,
    generate_word_task, glyph_rows, leak_check, SemanticOptions, SemanticResult, SemanticTask,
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

/// JSON number rendering: finite values keep their exact
/// `Display` form; non-finite (empty/corrupt evidence) renders
/// `null`, never bare `NaN`/`inf` (invalid JSON).
fn json_f64(x: f64) -> String {
    if x.is_finite() {
        format!("{x}")
    } else {
        "null".to_string()
    }
}
fn json_opt_f64(v: Option<f64>) -> String {
    match v {
        Some(x) => json_f64(x),
        None => "null".to_string(),
    }
}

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
            ParamValue::Float(v) => json_f64(*v),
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
            json_opt_f64(self.audit_gain),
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
    // Corrupt allowed/ideal tokens would panic in
    // `Block::new` while building the variant ideal.
    for token in task
        .allowed_colors
        .iter()
        .chain(task.allowed_symbols.iter())
        .chain(
            task.ideal
                .filled_cells()
                .iter()
                .flat_map(|b| [&b.color, &b.symbol]),
        )
    {
        if !is_valid_token(token) {
            return Err(format!("invalid token {}", engine_core::py_repr_str(token)));
        }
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
            json_f64(self.audit_gain),
            self.shortcut_solves,
            self.rules_total,
            json_f64(self.seconds)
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
                    // Direct construction: a hand-mutated
                    // corrupt token propagates for the scorer
                    // to charge, instead of panicking here.
                    Block {
                        x: nx as usize,
                        y: ny as usize,
                        color: b.color.clone(),
                        symbol: b.symbol.clone(),
                    }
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

/// Internal token generation would have stored for a plain
/// symbol, mirroring `engine-text` semantic's private
/// `internal_token` (2026-12-20 panic residuals): exactly one
/// character, not the empty-cell marker, aliases included
/// (`,` -> `comma`). `None` when the plain symbol cannot be
/// represented at all (whitespace, multi-character, `.`).
fn rebuilt_internal_token(plain: &str) -> Option<String> {
    if plain == "." || plain.chars().count() != 1 {
        return None;
    }
    engine_text::axes::internal_token(plain).ok()
}

/// Valid sentinel token distinct from every reserved token.
fn sentinel_token<'a>(base: &str, reserved: impl Iterator<Item = &'a str>) -> String {
    let reserved: Vec<&str> = reserved.collect();
    let mut sentinel = base.to_string();
    while reserved.contains(&sentinel.as_str()) {
        sentinel.push('x');
    }
    sentinel
}

/// Effective internal body token: the configured token when
/// valid, otherwise the token generation would have stored
/// for the plain body symbol, otherwise a sentinel distinct
/// from every ideal symbol and the configured dot token.
/// Hand-edited corrupt tokens (`""`, `" "`, `"a b"`) fed
/// verbatim to `Block::new` panicked; this never does, and
/// the scorers add an explicit form issue per affected cell
/// so the verdict can never pass through a corrupt token.
fn effective_internal_body(sem: &SemanticTask) -> String {
    if is_valid_token(&sem.internal_symbol) {
        return sem.internal_symbol.clone();
    }
    rebuilt_internal_token(&sem.symbol).unwrap_or_else(|| {
        sentinel_token(
            "corrupt-body-symbol",
            sem.ideal()
                .filled_cells()
                .iter()
                .map(|b| b.symbol.as_str())
                .chain(sem.internal_dot.iter().map(|s| s.as_str())),
        )
    })
}

/// Effective colour token: the configured colour when valid,
/// otherwise the ideal's own colour (so content accounting
/// still compares cell for cell), otherwise a sentinel
/// distinct from every ideal colour.
fn effective_color(color: &str, ideal: &Drawing) -> String {
    if is_valid_token(color) {
        return color.to_string();
    }
    match ideal
        .filled_cells()
        .iter()
        .find(|b| is_valid_token(&b.color))
    {
        Some(b) => b.color.clone(),
        None => sentinel_token(
            "corrupt-colour",
            ideal.filled_cells().iter().map(|b| b.color.as_str()),
        ),
    }
}

/// Clone with corrupt internal body/colour tokens repaired
/// for delegation to `engine-text` scorers, which would
/// otherwise panic in `Block::new` on the corrupt token.
/// The dot token is left exactly as configured: semantic's
/// own `effective_internal_dot` already rebuilds a missing
/// or corrupt dot token and charges a form issue per dot
/// cell. Returns `(clone, body_corrupt, colour_corrupt)`;
/// callers charge the body/colour form issues themselves.
fn sanitized_semantic(sem: &SemanticTask) -> (SemanticTask, bool, bool) {
    let body_corrupt = !is_valid_token(&sem.internal_symbol);
    let colour_corrupt = !is_valid_token(&sem.color);
    let mut clone = sem.clone();
    if body_corrupt {
        clone.internal_symbol = effective_internal_body(sem);
    }
    if colour_corrupt {
        clone.color = effective_color(&sem.color, sem.ideal());
    }
    (clone, body_corrupt, colour_corrupt)
}

/// Clone safe for `decode_semantic`/`candidate_ideal`:
/// body, colour and dot tokens all repaired (dot rebuilt
/// from its plain symbol, or dropped to merged ink when
/// reconstruction is impossible or collides with the body).
fn sanitized_semantic_for_decode(sem: &SemanticTask) -> SemanticTask {
    let (mut clone, _, _) = sanitized_semantic(sem);
    if let Some(token) = &clone.internal_dot {
        if !is_valid_token(token) {
            clone.internal_dot = clone
                .dot_symbol
                .as_deref()
                .and_then(rebuilt_internal_token)
                .filter(|t| t != &clone.internal_symbol);
        }
    }
    clone
}

/// Construction entry points return `Err` on corrupt
/// internal tokens instead of panicking downstream.
fn validate_semantic_tokens(sem: &SemanticTask) -> Result<(), String> {
    if !is_valid_token(&sem.internal_symbol) {
        return Err(format!(
            "invalid internal symbol token {}",
            engine_core::py_repr_str(&sem.internal_symbol)
        ));
    }
    if !is_valid_token(&sem.color) {
        return Err(format!(
            "invalid colour token {}",
            engine_core::py_repr_str(&sem.color)
        ));
    }
    if let Some(token) = &sem.internal_dot {
        if !is_valid_token(token) {
            return Err(format!(
                "invalid internal dot token {}",
                engine_core::py_repr_str(token)
            ));
        }
    }
    for b in sem.ideal().filled_cells() {
        if !is_valid_token(&b.color) || !is_valid_token(&b.symbol) {
            return Err(format!(
                "invalid ideal block token ({}, {})",
                engine_core::py_repr_str(&b.color),
                engine_core::py_repr_str(&b.symbol)
            ));
        }
    }
    Ok(())
}

/// Configured dot-symbol acceptance for a plain-grid scorer,
/// mirroring the semantic/custom/compositional fixes
/// (2026-12-20): the prompt promises a distinct dot symbol
/// only when the answer really has dot ink, but the configured
/// `dot_symbol` may still be set on a no-dot task. Acceptance
/// must match prompt + ideal exactly: a dot symbol is allowed
/// only when it is distinct from the body symbol, its internal
/// token is distinct from the body's, the answer has dot ink,
/// AND the ideal actually contains dot-token cells. Otherwise
/// each dot-symbol cell is an explicit form issue, exactly
/// like any other unpromised symbol -- but the cell is still
/// kept in the drawing, so the content error against the
/// ideal is counted cell for cell (substituted for body ink
/// or added on background, it mismatches either way) and the
/// binary verdict can never pass through an unpromised dot.
/// When dot ink is merged into the body symbol (no dot symbol
/// configured, or dot symbol == body symbol) there is no
/// distinct dot symbol to police and this returns `None`.
struct DotAcceptance {
    plain: String,
    internal: String,
    promised: bool,
    /// Flag `PlainAnswer::Drawing` cells carrying the dot
    /// token too (only meaningful when the token is distinct
    /// from the body token; a merged token is body ink).
    flag_drawing_cells: bool,
}

fn dot_acceptance(
    body_plain: &str,
    dot_plain: Option<&str>,
    internal_body: &str,
    internal_dot: Option<&str>,
    has_dot_ink: bool,
    ideal: &Drawing,
) -> Option<DotAcceptance> {
    let dot = dot_plain?;
    if dot == body_plain {
        return None;
    }
    // A configured dot symbol with a missing or explicitly
    // corrupt internal token (`None`, `Some("")`, `Some(" ")`,
    // `Some("a b")`; only reachable by hand-editing stored
    // fields, generation always stores both) is never
    // promised, but its cells must still be kept so extra
    // ink counts as a content error: use the token generation
    // would have stored (aliases included, mirroring
    // semantic's `effective_internal_dot`), or a sentinel
    // distinct from the effective body token and every ideal
    // symbol when the plain symbol cannot be represented or
    // reconstruction would collide with the body. Using a
    // corrupt token verbatim panicked in `Block::new` inside
    // `parse_plain_grid`, reachable through
    // `verify_semantic_with_checksum` (2026-12-20 residual).
    // A corrupt internal body token is charged on the body
    // cells themselves in `parse_plain_grid`; the dot promise
    // is judged against the effective (rebuilt) body token,
    // matching the checksum path's repaired delegation.
    let body_valid = is_valid_token(internal_body);
    let effective_body = if body_valid {
        internal_body.to_string()
    } else {
        rebuilt_internal_token(body_plain).unwrap_or_else(|| {
            sentinel_token(
                "corrupt-body-symbol",
                ideal
                    .filled_cells()
                    .iter()
                    .map(|b| b.symbol.as_str())
                    .chain(internal_dot),
            )
        })
    };
    let internal = match internal_dot {
        Some(token) if is_valid_token(token) => token.to_string(),
        _ => rebuilt_internal_token(dot)
            .filter(|token| token != &effective_body)
            .unwrap_or_else(|| {
                sentinel_token(
                    "unpromiseddot",
                    std::iter::once(effective_body.as_str())
                        .chain(ideal.filled_cells().iter().map(|b| b.symbol.as_str())),
                )
            }),
    };
    let promised = matches!(internal_dot, Some(token) if is_valid_token(token))
        && internal != effective_body
        && has_dot_ink
        && ideal.filled_cells().iter().any(|b| b.symbol == internal);
    Some(DotAcceptance {
        plain: dot.to_string(),
        flag_drawing_cells: !promised && internal != effective_body,
        internal,
        promised,
    })
}

/// Sentinel internal token for wholly unknown-symbol cells,
/// mirroring the semantic/custom/compositional fix
/// (2026-12-20): a valid token distinct from every reserved
/// symbol (configured body/dot tokens and every ideal symbol
/// the caller passes), so no ideal cell can ever match it.
/// Distinct unknown characters collapse to it; that loses
/// nothing, since content is scored cell-by-cell against the
/// ideal and every such cell mismatches regardless of which
/// unknown character it was (the character itself is
/// preserved in the form issue).
fn unknown_sentinel<'a>(reserved: impl Iterator<Item = &'a str>) -> String {
    let reserved: Vec<&str> = reserved.collect();
    let mut sentinel = "unknown-symbol".to_string();
    while reserved.contains(&sentinel.as_str()) {
        sentinel.push('x');
    }
    sentinel
}

fn parse_plain_grid(
    answer: &PlainAnswer,
    plain_to_internal: &[(String, String)],
    color: &str,
    dot: Option<&DotAcceptance>,
    ideal: &Drawing,
    extra_reserved: &[String],
) -> (Drawing, Vec<String>) {
    let (width, height) = (ideal.width, ideal.height);
    // Corrupt internal tokens (hand-edited stored fields:
    // `""`, `" "`, `"a b"` for body, dot or colour) must
    // never reach `Block::new`, which panics on them
    // (2026-12-20 residual). Each corrupt map entry is
    // rebuilt from its plain symbol exactly as generation
    // would have stored it (aliases included); when that is
    // impossible or would collide with the dot token or
    // another entry, a sentinel distinct from every ideal
    // symbol stands in, so the cell is exactly one content
    // mismatch. A corrupt colour falls back to the ideal's
    // colour, or a sentinel distinct from every ideal
    // colour. Every affected cell takes an explicit form
    // issue, so the verdict is 0 while content stays counted
    // cell for cell -- the semantic rebuild pattern. Valid
    // configurations take the identical path as before.
    let colour_corrupt = !is_valid_token(color);
    let eff_color = effective_color(color, ideal);
    // (plain, effective internal, configured internal corrupt)
    let mut entries: Vec<(String, String, bool)> = Vec::new();
    for (plain, internal) in plain_to_internal {
        if is_valid_token(internal) {
            entries.push((plain.clone(), internal.clone(), false));
        } else {
            let rebuilt = rebuilt_internal_token(plain).filter(|token| {
                dot.map(|d| d.internal.as_str()) != Some(token.as_str())
                    && !plain_to_internal
                        .iter()
                        .any(|(_, v)| is_valid_token(v) && v == token)
                    && !entries.iter().any(|(_, v, _)| v == token)
            });
            let effective = rebuilt.unwrap_or_else(|| {
                sentinel_token(
                    "corrupt-internal-symbol",
                    ideal
                        .filled_cells()
                        .iter()
                        .map(|b| b.symbol.as_str())
                        .chain(extra_reserved.iter().map(|s| s.as_str()))
                        .chain(dot.iter().map(|d| d.internal.as_str()))
                        .chain(entries.iter().map(|(_, v, _)| v.as_str())),
                )
            });
            entries.push((plain.clone(), effective, true));
        }
    }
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
        // Programmatic drawings carry internal tokens, not
        // plain symbols; an unpromised dot token is the same
        // form violation as the plain dot symbol in text, and
        // a token that is neither configured nor an ideal
        // symbol is a wholly unknown symbol, likewise one
        // form issue per cell (the cell is already kept, so
        // its content mismatch was always counted). Ideal
        // symbols are allowed so the exact ideal drawing --
        // including merged-dot ideals whose dot token is not
        // in the plain map -- stays clean. Cells carrying a
        // rebuilt corrupt-config token, the effective colour
        // under a corrupt configured colour, or an invalid
        // token of their own take the same explicit issue.
        let mut issues: Vec<String> = Vec::new();
        for b in drawing.filled_cells() {
            let dot_flagged = dot.is_some_and(|d| d.flag_drawing_cells && b.symbol == d.internal);
            if dot_flagged {
                issues.push(format!(
                    "line {} cell {}: symbol {} not allowed",
                    b.y,
                    b.x,
                    engine_core::py_repr_str(&dot.unwrap().plain)
                ));
            } else if let Some((plain, _, _)) = entries
                .iter()
                .find(|(_, v, corrupt)| *corrupt && *v == b.symbol)
            {
                issues.push(format!(
                    "line {} cell {}: symbol {} not allowed \
                     (invalid internal symbol token)",
                    b.y,
                    b.x,
                    engine_core::py_repr_str(plain)
                ));
            } else if !is_valid_token(&b.symbol)
                || !entries.iter().any(|(_, v, _)| *v == b.symbol)
                    && !ideal.filled_cells().iter().any(|c| c.symbol == b.symbol)
                    && !dot.is_some_and(|d| d.promised && d.internal == b.symbol)
            {
                issues.push(format!(
                    "line {} cell {}: symbol {} not allowed",
                    b.y,
                    b.x,
                    engine_core::py_repr_str(&b.symbol)
                ));
            }
            if colour_corrupt && b.color == eff_color {
                issues.push(format!(
                    "line {} cell {}: invalid colour token {}",
                    b.y,
                    b.x,
                    engine_core::py_repr_str(color)
                ));
            } else if !is_valid_token(&b.color) {
                issues.push(format!(
                    "line {} cell {}: invalid colour token {}",
                    b.y,
                    b.x,
                    engine_core::py_repr_str(&b.color)
                ));
            }
        }
        return (drawing.clone(), issues);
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
    // A wholly unknown symbol -- neither body nor configured
    // dot -- is kept under a sentinel distinct from every
    // configured token and every ideal symbol (2026-12-20
    // residual, mirroring semantic/custom/compositional):
    // the prompt allows only the stated symbol(s) and '.',
    // so such a cell differs from the ideal whatever the
    // ideal holds there, and dropping it hid the content
    // error of extra ink on background (the verdict was
    // already 0 via the form issue). The actual character
    // may not be a valid engine token at all (space, tab,
    // delimiters), hence the sentinel, in the task colour:
    // exactly one form issue and one content mismatch per
    // unknown cell, the same accounting as an unpromised
    // dot symbol. `extra_reserved` carries the base semantic
    // ideal's symbols for composed/nested, whose semantic /
    // inverse comparisons run against that ideal, not only
    // the composed/transformed one.
    let sentinel = unknown_sentinel(
        entries
            .iter()
            .map(|(_, v, _)| v.as_str())
            .chain(dot.iter().map(|d| d.internal.as_str()))
            .chain(ideal.filled_cells().iter().map(|b| b.symbol.as_str()))
            .chain(extra_reserved.iter().map(|s| s.as_str())),
    );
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
            if colour_corrupt {
                issues.push(format!(
                    "line {y} cell {x}: invalid colour token {}",
                    engine_core::py_repr_str(color)
                ));
            }
            if let Some(dot) = dot.filter(|d| d.plain == ch_s) {
                if !dot.promised {
                    issues.push(format!(
                        "line {y} cell {x}: symbol {} not allowed",
                        engine_core::py_repr_str(&ch_s)
                    ));
                }
                blocks.push(Block::new(x, y, eff_color.clone(), dot.internal.clone()));
                continue;
            }
            match entries.iter().find(|(k, _, _)| *k == ch_s) {
                None => {
                    issues.push(format!(
                        "line {y} cell {x}: symbol {} not allowed",
                        engine_core::py_repr_str(&ch_s)
                    ));
                    // Kept, not dropped: extra ink on
                    // background must count as a content
                    // mismatch exactly as allowed-symbol
                    // extra ink does; substitution for ideal
                    // ink was already one mismatch and stays
                    // exactly one.
                    blocks.push(Block::new(x, y, eff_color.clone(), sentinel.clone()));
                }
                Some((_, internal, corrupt)) => {
                    if *corrupt {
                        issues.push(format!(
                            "line {y} cell {x}: symbol {} not allowed \
                             (invalid internal symbol token)",
                            engine_core::py_repr_str(&ch_s)
                        ));
                    }
                    blocks.push(Block::new(x, y, eff_color.clone(), internal.clone()))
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

/// Whether the composed answer actually contains dot ink
/// ('o' cells in the canonical glyphs). Mirrors the private
/// check in `engine-text` semantic prompts (2026-12-20 fix).
fn answer_has_dot_ink(answer_text: &str) -> bool {
    answer_text.chars().any(|ch| {
        glyph_rows(&ch.to_string())
            .map(|rows| rows.iter().any(|row| row.contains('o')))
            .unwrap_or(false)
    })
}

/// Dot-symbol wording for a composed/nested prompt, given the
/// body/dot plain symbols of the drawing being described.
/// Returns `(sym_text, dot_sentence)`: a distinct dot symbol is
/// promised only when the ideal really contains dot-token ink
/// under a distinct configured dot symbol (the configured
/// `dot_symbol` may be set on a no-dot task, and promising it
/// was false in 714 of 1058 sampled composed prompts and 2856
/// of 4232 nested prompts, 2026-12-20 audit). Merged dot ink
/// and absent dot ink are stated instead of left implicit.
/// Prompt text only: ideals, stored symbols and selection are
/// untouched.
fn dot_wording(
    sem: &SemanticTask,
    body_symbol: &str,
    dot_symbol: Option<&str>,
) -> (String, Option<String>) {
    let distinct_dot: Option<&str> = match dot_symbol {
        Some(d) if d != body_symbol => {
            let has_dot_token_ink = match &sem.internal_dot {
                Some(token) => sem
                    .ideal()
                    .filled_cells()
                    .iter()
                    .any(|b| &b.symbol == token),
                None => false,
            };
            if has_dot_token_ink {
                Some(d)
            } else {
                None
            }
        }
        _ => None,
    };
    let sym_text = match distinct_dot {
        Some(d) => format!(
            "only the symbol {} for the body and {} for dots",
            engine_core::py_repr_str(body_symbol),
            engine_core::py_repr_str(d)
        ),
        None => format!("only the symbol {}", engine_core::py_repr_str(body_symbol)),
    };
    let dot_sentence = if distinct_dot.is_some() {
        None
    } else if answer_has_dot_ink(&sem.answer_text) {
        Some(
            "The glyphs' dot cells are drawn with the same symbol \
             as the body and are not distinguished from body cells."
                .to_string(),
        )
    } else {
        Some("There are no dot cells in this drawing.".to_string())
    };
    (sym_text, dot_sentence)
}

/// Spell a small non-negative integer in English words, so a
/// stated scale cannot collide with a standalone arithmetic
/// answer digit in the leak audit (same reason as the spelled
/// conventions in `engine-text` semantic prompts).
fn spell_number(n: usize) -> String {
    const ONES: [&str; 20] = [
        "zero",
        "one",
        "two",
        "three",
        "four",
        "five",
        "six",
        "seven",
        "eight",
        "nine",
        "ten",
        "eleven",
        "twelve",
        "thirteen",
        "fourteen",
        "fifteen",
        "sixteen",
        "seventeen",
        "eighteen",
        "nineteen",
    ];
    const TENS: [&str; 10] = [
        "", "", "twenty", "thirty", "forty", "fifty", "sixty", "seventy", "eighty", "ninety",
    ];
    fn under_thousand(n: usize, ones: &[&str; 20], tens: &[&str; 10]) -> String {
        let mut parts: Vec<String> = Vec::new();
        if n >= 100 {
            parts.push(format!("{} hundred", ones[n / 100]));
        }
        let rest = n % 100;
        if rest >= 20 {
            if rest.is_multiple_of(10) {
                parts.push(tens[rest / 10].to_string());
            } else {
                parts.push(format!("{}-{}", tens[rest / 10], ones[rest % 10]));
            }
        } else if rest > 0 {
            parts.push(ones[rest].to_string());
        }
        parts.join(" ")
    }
    if n < 20 {
        return ONES[n].to_string();
    }
    if n < 1000 {
        return under_thousand(n, &ONES, &TENS);
    }
    let thousands = under_thousand(n / 1000, &ONES, &TENS);
    let rest = n % 1000;
    if rest == 0 {
        format!("{thousands} thousand")
    } else {
        format!(
            "{thousands} thousand {}",
            under_thousand(rest, &ONES, &TENS)
        )
    }
}

/// Glyph composition conventions for the base answer glyph
/// grid, mirroring the wording `engine-text` semantic prompts
/// gained in the 2026-12-20 prompt fix: cell size, scale,
/// spacing, bottom alignment, direction and isolated forms,
/// plus where the composition block sits inside the base grid.
/// Composed/nested prompts previously stated none of these, so
/// the base glyph grid was not determined by the prompt (the
/// exact pixel shapes remain a fixed-font convention, stated
/// as such, exactly as in the semantic prompt).
fn glyph_conventions(sem: &SemanticTask) -> String {
    let has_arabic = sem
        .answer_text
        .chars()
        .any(|ch| ARABIC_GLYPH_TABLE.iter().any(|(c, _)| c.starts_with(ch)));
    let has_non_arabic = sem
        .answer_text
        .chars()
        .any(|ch| !ARABIC_GLYPH_TABLE.iter().any(|(c, _)| c.starts_with(ch)));
    let cell_sizes = match (has_arabic, has_non_arabic) {
        (true, true) => "Arabic glyph cells are seven base pixels wide by nine tall and other glyph cells are five base pixels wide by seven tall",
        (true, false) => "each glyph cell is seven base pixels wide by nine tall",
        _ => "each glyph cell is five base pixels wide by seven tall",
    };
    let direction = if has_arabic {
        "Arabic letters are drawn in their isolated forms, characters are laid out right to left (the first character is rightmost), and glyphs are not mirrored"
    } else {
        "characters are laid out left to right (the first character is leftmost)"
    };
    let scale_word = spell_number(sem.scale);
    let (x0, y0, x1, y1) = sem.bbox;
    let mut text = format!(
        "Glyph conventions for the answer glyph grid: each \
         character is drawn in the conventional block-letter form \
         of a fixed pixel font; {cell_sizes}; the scale factor \
         is {scale_word}, so each base pixel becomes a \
         {scale_word} by {scale_word} block of cells; adjacent \
         glyph cells, when there is more than one character, are \
         separated by exactly one blank base-pixel column (scaled \
         with the glyphs), and glyph cells are bottom-aligned \
         within the composition block; {direction}. In the answer \
         glyph grid, the composition block (the rectangle \
         occupied by the glyph cells, including any empty rows \
         or columns at the edges of glyph cells) is exactly \
         x {x0} to {x1}, y {y0} to {y1}; ink need not touch all \
         four sides of this block, and every cell of that grid \
         outside it is empty."
    );
    if sem.answer_text.contains('ي') {
        if sem.scale == 1 {
            text += " The letter ي has two dots below its body, \
                     side by side on a single row.";
        } else {
            text += &format!(
                " The letter ي has two dots below its body, side \
                 by side; at this scale each dot is a {scale_word} \
                 by {scale_word} block, so the dot ink spans \
                 {scale_word} rows."
            );
        }
    }
    text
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
            json_f64(self.verdict),
            engine_core::json_str(&self.classification),
            json_f64(self.semantic_cell_score),
            self.semantic_errors,
            json_f64(self.coupling_score),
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
        let dot = dot_acceptance(
            &sem.symbol,
            sem.dot_symbol.as_deref(),
            &sem.internal_symbol,
            sem.internal_dot.as_deref(),
            answer_has_dot_ink(&sem.answer_text),
            &self.task.ideal,
        );
        let (drawing, issues) = parse_plain_grid(
            answer,
            &plain_to_internal,
            &sem.color,
            dot.as_ref(),
            &self.task.ideal,
            &sem.ideal().symbols_used(),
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
        let (decoded, _dist) = decode_semantic(&sanitized_semantic_for_decode(sem), &base);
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
    validate_semantic_tokens(sem)?;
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
    // Prompt-only fairness fix (2026-12-20 audit): promise a
    // dot symbol only when dot ink exists, and state the glyph
    // conventions; ideal/seeds/selection untouched.
    let (sym_text, dot_sentence) = dot_wording(sem, &sem.symbol, sem.dot_symbol.as_deref());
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
    let mut sentences = vec![
        sem.question.clone(),
        coupling_text,
        format!(
            "The full grid is {width} by {height}, x from 0 to {} \
             left to right, y from 0 to {} top to bottom, using \
             {sym_text}.",
            width - 1,
            height - 1
        ),
    ];
    if let Some(s) = dot_sentence {
        sentences.push(s);
    }
    sentences.push(glyph_conventions(sem));
    // `bbox` here is the true ink bounding box of the ideal
    // (unlike the composition block in engine-text prompts), so
    // the exact claim was and stays literally true; "ink" only
    // names which box is meant.
    sentences.push(format!(
        "The drawing's ink bounding box is exactly x {x0} to \
         {x1}, y {y0} to {y1}; every cell outside it is empty."
    ));
    sentences.push(format!("Exactly {} cells are filled.", ideal.n_filled()));
    sentences.push(format!(
        "Answer with exactly {height} lines of exactly {width} \
         characters each: the filled symbol where a cell is \
         filled, '.' where it is empty. No other text."
    ));
    let prompt = sentences.join(" ");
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
            json_f64(self.verdict),
            engine_core::json_str(&self.classification),
            self.transform_errors,
            json_f64(self.inverse_semantic_score),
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
        // Hand-edited corrupt final plain symbols must not
        // panic the scorer: fall back to a sentinel distinct
        // from every ideal symbol, so text cells take the
        // unknown-symbol form issue and content mismatch.
        let internal = rebuilt_internal_token(&self.final_symbol).unwrap_or_else(|| {
            sentinel_token(
                "corrupt-final-symbol",
                self.task
                    .ideal
                    .filled_cells()
                    .iter()
                    .map(|b| b.symbol.as_str()),
            )
        });
        let mut plain_to_internal = vec![(self.final_symbol.clone(), internal.clone())];
        let mut internal_to_plain = vec![(internal.clone(), self.final_symbol.clone())];
        if let Some(dot) = &self.final_dot_symbol {
            let internal_dot = rebuilt_internal_token(dot).unwrap_or_else(|| {
                sentinel_token(
                    "corrupt-final-dot",
                    std::iter::once(internal.as_str()).chain(
                        self.task
                            .ideal
                            .filled_cells()
                            .iter()
                            .map(|b| b.symbol.as_str()),
                    ),
                )
            });
            plain_to_internal.push((dot.clone(), internal_dot.clone()));
            internal_to_plain.push((internal_dot, dot.clone()));
        }
        (plain_to_internal, internal_to_plain)
    }
    /// Score.
    pub fn score(&self, answer: &PlainAnswer) -> NestedResult {
        let sem = &self.semantic;
        let (plain_to_internal, _) = self.final_maps();
        // Dot acceptance in final (post-relabel) symbols: the
        // glyph dot ink is the base answer's, the dot cells
        // are the transformed ideal's.
        let dot = dot_acceptance(
            &self.final_symbol,
            self.final_dot_symbol.as_deref(),
            &plain_to_internal[0].1,
            plain_to_internal.get(1).map(|(_, v)| v.as_str()),
            answer_has_dot_ink(&sem.answer_text),
            &self.task.ideal,
        );
        let (drawing, mut issues) = parse_plain_grid(
            answer,
            &plain_to_internal,
            &sem.color,
            dot.as_ref(),
            &self.task.ideal,
            &sem.ideal().symbols_used(),
        );
        // The final-symbol map is derived from plain symbols,
        // so a corrupt base internal body token would
        // otherwise go uncharged here (it only reaches the
        // sanitized decode below): charge one explicit form
        // issue per final body cell, verdict 0, content
        // unchanged. A corrupt colour is already charged
        // per ink cell by `parse_plain_grid`.
        if !is_valid_token(&sem.internal_symbol) {
            for b in drawing.filled_cells() {
                if b.symbol == plain_to_internal[0].1 {
                    issues.push(format!(
                        "line {} cell {}: symbol {} not allowed \
                         (invalid internal symbol token)",
                        b.y,
                        b.x,
                        engine_core::py_repr_str(&self.final_symbol)
                    ));
                }
            }
        }
        // Same for a missing/corrupt base internal dot token
        // with a configured dot symbol: one form issue per
        // final dot cell.
        let dot_token_broken = sem.dot_symbol.is_some()
            && !matches!(&sem.internal_dot, Some(token) if is_valid_token(token));
        if dot_token_broken {
            if let Some((plain, token)) = plain_to_internal.get(1) {
                for b in drawing.filled_cells() {
                    if b.symbol == *token {
                        issues.push(format!(
                            "line {} cell {}: symbol {} not allowed \
                             (invalid internal dot token)",
                            b.y,
                            b.x,
                            engine_core::py_repr_str(plain)
                        ));
                    }
                }
            }
        }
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
        // Unknown-symbol cells (the sentinel from
        // parse_plain_grid, or an unknown/invalid token in a
        // programmatic drawing) must survive the inverse
        // mapping as a mismatch against the base ideal, not
        // collapse onto a base symbol through the lookup
        // fallbacks and not panic on a token that is not a
        // valid engine token. A symbol that is in the ideal
        // but not in the final map (hand-edited final dot
        // symbol removed) is preserved as itself, so the
        // exact ideal's inverse is unchanged.
        let sem_symbols = sem.ideal().symbols_used();
        let base_unknown = unknown_sentinel(
            plain_to_internal
                .iter()
                .map(|(_, v)| v.as_str())
                .chain(dot.iter().map(|d| d.internal.as_str()))
                .chain(
                    self.task
                        .ideal
                        .filled_cells()
                        .iter()
                        .map(|b| b.symbol.as_str()),
                )
                .chain(sem_symbols.iter().map(|s| s.as_str()))
                .chain([sem.internal_symbol.as_str()])
                .chain(sem.internal_dot.iter().map(|s| s.as_str())),
        );
        let base_blocks: Vec<Block> = drawing
            .filled_cells()
            .iter()
            .map(|b| {
                let symbol = if internal_to_plain.iter().any(|(k, _)| *k == b.symbol) {
                    let plain = map_lookup(&internal_to_plain, &b.symbol).to_string();
                    let base_plain = map_lookup(&inverse_plain, &plain).to_string();
                    engine_text::axes::internal_token(&base_plain)
                        .unwrap_or_else(|_| base_unknown.clone())
                } else if self
                    .task
                    .ideal
                    .filled_cells()
                    .iter()
                    .any(|c| c.symbol == b.symbol)
                    && engine_text::axes::internal_token(&b.symbol).is_ok()
                {
                    b.symbol.clone()
                } else {
                    base_unknown.clone()
                };
                // A corrupt block colour (hand-mutated
                // programmatic drawing) must not panic here;
                // parse_plain_grid already charged its form
                // issue, and a sentinel colour keeps the cell
                // a content mismatch against the base ideal.
                let color = if is_valid_token(&b.color) {
                    b.color.clone()
                } else {
                    sentinel_token(
                        "corrupt-colour",
                        sem.ideal().filled_cells().iter().map(|c| c.color.as_str()),
                    )
                };
                Block::new(b.x, b.y, color, symbol)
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
                let (decoded, _d) = decode_semantic(&sanitized_semantic_for_decode(sem), &base);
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
    validate_semantic_tokens(sem)?;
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
        if rebuilt_internal_token(dst).is_none() {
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
    // Symbol relabelling is one simultaneous map, not a
    // sequence of replacements: stated sequentially, a
    // body<->dot swap would undo itself (2026-12-20 audit:
    // all 339 sampled swap prompts read sequentially).
    let relabels: Vec<String> = symbol_map
        .iter()
        .filter(|(src, dst)| src != dst)
        .map(|(src, dst)| {
            format!(
                "every {} becomes {}",
                engine_core::py_repr_str(src),
                engine_core::py_repr_str(dst)
            )
        })
        .collect();
    if !relabels.is_empty() {
        steps.push(format!(
            "replace symbols simultaneously ({}), so a symbol \
             produced by the replacement is not replaced again",
            relabels.join(", ")
        ));
    }
    if steps.is_empty() {
        steps.push("leave the drawing unchanged".to_string());
    }
    // Prompt-only fairness fix (2026-12-20 audit), as in
    // compose_semantic: dot promise only with real dot ink,
    // glyph conventions stated, ideal/seeds/selection untouched.
    let (base_sym_text, _) = dot_wording(sem, &sem.symbol, sem.dot_symbol.as_deref());
    let (sym_text, dot_sentence) = dot_wording(sem, &final_symbol, final_dot.as_deref());
    let mut sentences = vec![
        sem.question.clone(),
        format!(
            "First form the answer glyph grid on a {} by {} grid, \
             x from 0 to {} left to right, y from 0 to {} top to \
             bottom, using {base_sym_text}.",
            sem.ideal().width,
            sem.ideal().height,
            sem.ideal().width - 1,
            sem.ideal().height - 1
        ),
    ];
    if let Some(s) = dot_sentence {
        sentences.push(s);
    }
    sentences.push(glyph_conventions(sem));
    sentences.push(format!(
        "Then transform that whole drawing: {}.",
        steps.join("; then ")
    ));
    sentences.push(format!(
        "Draw the transformed result on a {} by {} grid, x from \
         0 to {} left to right, y from 0 to {} top to bottom, \
         using {sym_text}.",
        ideal.width,
        ideal.height,
        ideal.width - 1,
        ideal.height - 1
    ));
    sentences.push(format!(
        "The transformed drawing's ink bounding box is exactly \
         x {x0} to {x1}, y {y0} to {y1}; every cell outside \
         it is empty."
    ));
    sentences.push(format!("Exactly {} cells are filled.", ideal.n_filled()));
    sentences.push(format!(
        "Answer with exactly {} lines of exactly {} characters \
         each: the filled symbol where a cell is filled, '.' \
         where it is empty. No other text.",
        ideal.height, ideal.width
    ));
    let prompt = sentences.join(" ");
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
        let verdicts: Vec<String> = self.verdicts.iter().map(|v| json_f64(*v)).collect();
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
            json_f64(self.mean),
            json_f64(self.minimum),
            self.all_pass,
            json_f64(self.stdev),
            json_f64(self.variance),
            json_f64(self.score_range),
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
                // Corrupt internal body/colour tokens would
                // panic inside the semantic scorer; the
                // verdict is 0 and no delegation happens. A
                // corrupt/missing dot token is already handled
                // there with per-cell form issues.
                Some(sem)
                    if !is_valid_token(&sem.internal_symbol) || !is_valid_token(&sem.color) =>
                {
                    0.0
                }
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
            .map(|(k, v)| format!("{}: {}", engine_core::json_str(k), json_f64(*v)))
            .collect();
        format!(
            "{{\"audited_items\": {}, \"excluded_semantic_items\": {}, \
             \"gains\": {{{}}}, \"mean_gain\": {}, \"max_gain\": {}}}",
            self.audited_items,
            self.excluded_semantic_items,
            gains.join(", "),
            json_opt_f64(self.mean_gain),
            json_opt_f64(self.max_gain)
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
    for b in task.ideal.filled_cells() {
        if !is_valid_token(&b.color) || !is_valid_token(&b.symbol) {
            return Err(format!(
                "invalid ideal block token ({}, {})",
                engine_core::py_repr_str(&b.color),
                engine_core::py_repr_str(&b.symbol)
            ));
        }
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
    validate_semantic_tokens(sem)?;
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
            json_f64(self.row_match_fraction),
            json_f64(self.subscore),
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
    // Corrupt internal body/colour tokens would panic inside
    // the semantic scorer (`Block::new` on the verbatim
    // token); delegate on a clone with those two tokens
    // rebuilt (see `sanitized_semantic`) and charge an
    // explicit form issue per affected cell below, forcing
    // verdict 0 while content stays counted cell for cell.
    // A missing/corrupt dot token needs no clone repair:
    // semantic's `effective_internal_dot` already rebuilds
    // it and charges a form issue per dot cell, and
    // `dot_acceptance`/`parse_plain_grid` below now rebuild
    // it too instead of panicking on `Some("")`
    // (2026-12-20 residual).
    let (delegate, body_corrupt, colour_corrupt) = sanitized_semantic(sem);
    let mut semantic = delegate.verify_semantic_answer(&drawing_lines.join("\n"));
    if body_corrupt || colour_corrupt {
        let mut extra: Vec<String> = Vec::new();
        for (y, line) in drawing_lines.iter().take(sem.task.height).enumerate() {
            for (x, ch) in line.chars().take(sem.task.width).enumerate() {
                if ch == '.' {
                    continue;
                }
                if colour_corrupt {
                    extra.push(format!(
                        "line {y} cell {x}: invalid colour token {}",
                        engine_core::py_repr_str(&sem.color)
                    ));
                }
                if body_corrupt && ch.to_string() == sem.symbol {
                    extra.push(format!(
                        "line {y} cell {x}: symbol {} not allowed \
                         (invalid internal symbol token)",
                        engine_core::py_repr_str(&sem.symbol)
                    ));
                }
            }
        }
        if !extra.is_empty() {
            semantic.write.verdict = 0.0;
            semantic.write.result = 0.0;
            let mut form_issues = extra.clone();
            form_issues.extend(semantic.form_issues.iter().cloned());
            semantic.form_issues = form_issues;
            let mut write_issues = extra;
            write_issues.extend(semantic.write.form_issues.iter().cloned());
            semantic.write.form_issues = write_issues;
            semantic.write.form_issue_count = semantic.write.form_issues.len();
            semantic.write.form_score =
                0.0f64.max(1.0 - semantic.form_issues.len() as f64 / 1.max(sem.task.height) as f64);
            if semantic.classification == "correct-perfect" {
                semantic.classification = "correct-imperfect".to_string();
            }
        }
    }
    let (plain_to_internal, _) = semantic_plain_maps(sem);
    // Same dot acceptance as the semantic verifier above
    // (which owns the form issues and verdict); here it only
    // keeps unpromised dot cells -- and, since the
    // unknown-symbol residual fix, wholly unknown-symbol
    // cells -- in the counted drawing, so extra ink breaks
    // the claimed row counts instead of vanishing.
    let dot = dot_acceptance(
        &sem.symbol,
        sem.dot_symbol.as_deref(),
        &sem.internal_symbol,
        sem.internal_dot.as_deref(),
        answer_has_dot_ink(&sem.answer_text),
        sem.ideal(),
    );
    let (drawing, _form_issues) = parse_plain_grid(
        &PlainAnswer::Text(drawing_lines.join("\n")),
        &plain_to_internal,
        &sem.color,
        dot.as_ref(),
        sem.ideal(),
        &[],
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
            json_opt_f64(self.rate)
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
    // Corrupt tokens (hand-mutated drawing or swap symbol)
    // must not panic in `Block::new`: fall back to sentinels
    // distinct from the drawing's own tokens. Detection is
    // by cell counts, so the accounting is unchanged.
    let raw_color = if drawing.n_filled() > 0 {
        drawing.colors_used()[0].clone()
    } else {
        "red".to_string()
    };
    let color = if is_valid_token(&raw_color) {
        raw_color
    } else {
        sentinel_token(
            "corrupt-colour",
            drawing.filled_cells().iter().map(|b| b.color.as_str()),
        )
    };
    let raw_symbol = if drawing.n_filled() > 0 {
        drawing.symbols_used()[0].clone()
    } else {
        "+".to_string()
    };
    let symbol = if is_valid_token(&raw_symbol) {
        raw_symbol
    } else {
        sentinel_token(
            "corrupt-symbol",
            drawing.filled_cells().iter().map(|b| b.symbol.as_str()),
        )
    };
    let swap_symbol: Option<String> = swap_symbol.map(|swap| {
        if is_valid_token(swap) {
            swap.to_string()
        } else {
            sentinel_token(
                "corrupt-swap-symbol",
                drawing.filled_cells().iter().map(|b| b.symbol.as_str()),
            )
        }
    });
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
                    if let Some(swap) = &swap_symbol {
                        if *swap != block.symbol {
                            let swapped: Vec<Block> = drawing
                                .filled_cells()
                                .iter()
                                .map(|b| {
                                    if b.x == x && b.y == y {
                                        Block {
                                            x,
                                            y,
                                            color: b.color.clone(),
                                            symbol: swap.clone(),
                                        }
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
                    json_f64(*gain),
                    solves
                )
            })
            .collect();
        let opt = json_opt_f64;
        format!(
            "{{\"threshold\": {}, \"selected\": [{}], \
             \"rejected\": [{}], \"gains\": [{}], \
             \"before_mean_gain\": {}, \"before_max_gain\": {}, \
             \"after_mean_gain\": {}, \"after_max_gain\": {}}}",
            json_f64(self.threshold),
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
    if !v.is_finite() {
        "no_data".to_string()
    } else if v == v.trunc() && v.abs() < 1e16 {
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

    #[test]
    fn prompt_wording_dot_promise_and_conventions() {
        // 2026-12-20 prompt audit: a dot symbol is promised
        // only when dot ink exists; merged/absent dots and the
        // glyph conventions are stated. Prompt text only.
        let opts = SemanticOptions {
            seed: 7,
            scale: Some(1),
            certify: false,
            ..Default::default()
        };
        // Undotted glyph with a configured dot symbol: no promise.
        let sem = generate_glyph_task("ا", &opts).unwrap();
        assert!(sem.dot_symbol.is_some());
        let composed = compose_semantic(&sem, "mirror", (2, 2), false).unwrap();
        assert!(
            !composed.prompt().contains("for dots"),
            "{}",
            composed.prompt()
        );
        assert!(composed.prompt().contains("no dot cells"));
        assert!(composed.prompt().contains("scale factor is one"));
        assert!(composed.prompt().contains("bottom-aligned"));
        assert!(composed.prompt().contains("composition block"));
        assert!(composed.prompt().contains("ink bounding box is exactly"));
        let nested = nested_semantic(&sem, &["rotate90"], None, false).unwrap();
        assert!(!nested.prompt().contains("for dots"), "{}", nested.prompt());
        assert!(nested.prompt().contains("no dot cells"));
        // Dotted glyph: distinct dot symbol promised.
        let sem = generate_glyph_task("ي", &opts).unwrap();
        let composed = compose_semantic(&sem, "tile", (2, 2), false).unwrap();
        assert!(
            composed.prompt().contains("for dots"),
            "{}",
            composed.prompt()
        );
        assert!(composed.prompt().contains("two dots below"));
        // Word task with merged dots: merging stated, no promise.
        let sem = generate_word_task("يي", &opts).unwrap();
        assert!(sem.dot_symbol.is_none());
        let nested = nested_semantic(&sem, &[], None, false).unwrap();
        assert!(!nested.prompt().contains("for dots"), "{}", nested.prompt());
        assert!(nested.prompt().contains("not distinguished"));
        // Body<->dot swap is one simultaneous replacement.
        let sem = generate_glyph_task("ي", &opts).unwrap();
        let dot = sem.dot_symbol.clone().unwrap();
        let map = vec![(sem.symbol.clone(), dot.clone()), (dot, sem.symbol.clone())];
        let nested = nested_semantic(&sem, &[], Some(&map), false).unwrap();
        assert!(
            nested.prompt().contains("simultaneously"),
            "{}",
            nested.prompt()
        );
        assert!(!nested.prompt().contains("then replace every"));
        // Spelled scale cannot leak an arithmetic answer digit.
        assert_eq!(spell_number(1), "one");
        assert_eq!(spell_number(12), "twelve");
        assert_eq!(spell_number(105), "one hundred five");
    }

    #[test]
    fn no_dot_composed_nested_dot_symbol_is_form_and_content_error() {
        // 2026-12-20 residual: the prompt no longer promises a
        // configured dot symbol on a no-dot task, but the
        // composed/nested scorers still accepted it form-clean.
        // Now each such cell is a form issue and a content
        // error; the exact ideal still passes.
        let opts = SemanticOptions {
            seed: 7,
            scale: Some(1),
            certify: false,
            ..Default::default()
        };
        let sem = generate_glyph_task("ا", &opts).unwrap();
        let body = sem.symbol.chars().next().unwrap();
        let dot = sem.dot_symbol.clone().unwrap().chars().next().unwrap();
        assert_ne!(body, dot);
        assert!(!composed_dot_promised(&sem));
        let composed = compose_semantic(&sem, "mirror", (2, 2), false).unwrap();
        let (_, reverse) = semantic_plain_maps(&sem);
        let ideal_rows = plain_rows(composed.ideal(), &reverse);
        let perfect = composed.score(&PlainAnswer::Text(ideal_rows.join("\n")));
        assert_eq!(perfect.verdict, 1.0);
        assert!(perfect.form_issues.is_empty());
        let perfect_drawing = composed.score(&PlainAnswer::Drawing(composed.ideal().clone()));
        assert_eq!(perfect_drawing.verdict, 1.0);
        assert!(perfect_drawing.form_issues.is_empty());
        // One body cell in the base region replaced by the dot
        // symbol, and one extra dot cell on background there:
        // verdict 0, one form issue, one semantic (content)
        // error each.
        let mut rows: Vec<Vec<char>> = ideal_rows.iter().map(|r| r.chars().collect()).collect();
        let (bx, by) = (0..composed.base_height)
            .flat_map(|y| (0..composed.base_width).map(move |x| (x, y)))
            .find(|&(x, y)| rows[y][x] == body)
            .unwrap();
        rows[by][bx] = dot;
        let sub: Vec<String> = rows.iter().map(|r| r.iter().collect()).collect();
        let result = composed.score(&PlainAnswer::Text(sub.join("\n")));
        assert_eq!(result.verdict, 0.0);
        assert_eq!(result.form_issues.len(), 1, "{:?}", result.form_issues);
        assert!(result.form_issues[0].contains("not allowed"));
        assert_eq!(result.semantic_errors, 1);
        assert_eq!(
            result.write.cells_total - result.write.cells_matching,
            1,
            "content error cell-counted over the whole grid"
        );
        let mut rows: Vec<Vec<char>> = ideal_rows.iter().map(|r| r.chars().collect()).collect();
        let (ex, ey) = (0..composed.base_height)
            .flat_map(|y| (0..composed.base_width).map(move |x| (x, y)))
            .find(|&(x, y)| rows[y][x] == '.')
            .unwrap();
        rows[ey][ex] = dot;
        let extra: Vec<String> = rows.iter().map(|r| r.iter().collect()).collect();
        let result = composed.score(&PlainAnswer::Text(extra.join("\n")));
        assert_eq!(result.verdict, 0.0);
        assert_eq!(result.form_issues.len(), 1, "{:?}", result.form_issues);
        assert_eq!(result.semantic_errors, 1);
        // Every body cell drawn with the dot symbol: one form
        // issue per filled cell, every base cell a content
        // error, verdict 0.
        let all_dot: Vec<String> = ideal_rows
            .iter()
            .map(|r| r.chars().map(|c| if c == body { dot } else { c }).collect())
            .collect();
        let result = composed.score(&PlainAnswer::Text(all_dot.join("\n")));
        assert_eq!(result.verdict, 0.0);
        assert_eq!(result.form_issues.len(), composed.ideal().n_filled());
        assert_eq!(result.semantic_errors, sem.ideal().n_filled());
        // Programmatic drawing carrying the internal dot token
        // is the same violation.
        let mut blocks: Vec<Block> = composed
            .ideal()
            .filled_cells()
            .iter()
            .map(|b| (*b).clone())
            .collect();
        blocks[0].symbol = sem.internal_dot.clone().unwrap();
        let drawing = Drawing::from_cells(composed.task.width, composed.task.height, blocks);
        let result = composed.score(&PlainAnswer::Drawing(drawing));
        assert_eq!(result.verdict, 0.0);
        assert_eq!(result.form_issues.len(), 1, "{:?}", result.form_issues);
        // Missing internal dot token (hand-edited): the dot
        // cell is kept, not dropped, so extra ink still
        // counts as a content error and nothing panics.
        let mut edited = composed.clone();
        edited.semantic.internal_dot = None;
        let result = edited.score(&PlainAnswer::Text(extra.join("\n")));
        assert_eq!(result.verdict, 0.0);
        assert_eq!(result.form_issues.len(), 1, "{:?}", result.form_issues);
        assert_eq!(result.semantic_errors, 1);
        // Nested, same task: exact ideal passes; one dot cell
        // substituted for body ink is form + content error.
        let nested = nested_semantic(&sem, &["rotate90"], None, false).unwrap();
        let (_, reverse) = nested.final_maps();
        let ideal_rows = plain_rows(nested.ideal(), &reverse);
        let perfect = nested.score(&PlainAnswer::Text(ideal_rows.join("\n")));
        assert_eq!(perfect.verdict, 1.0);
        assert!(perfect.form_issues.is_empty());
        let mut rows: Vec<Vec<char>> = ideal_rows.iter().map(|r| r.chars().collect()).collect();
        let (bx, by) = (0..nested.task.height)
            .flat_map(|y| (0..nested.task.width).map(move |x| (x, y)))
            .find(|&(x, y)| rows[y][x] == body)
            .unwrap();
        rows[by][bx] = dot;
        let sub: Vec<String> = rows.iter().map(|r| r.iter().collect()).collect();
        let result = nested.score(&PlainAnswer::Text(sub.join("\n")));
        assert_eq!(result.verdict, 0.0);
        assert_eq!(result.form_issues.len(), 1, "{:?}", result.form_issues);
        assert!(result.form_issues[0].contains("not allowed"));
        assert_eq!(result.transform_errors, 1);
        // Extra dot ink on background counts too.
        let mut rows: Vec<Vec<char>> = ideal_rows.iter().map(|r| r.chars().collect()).collect();
        let (ex, ey) = (0..nested.task.height)
            .flat_map(|y| (0..nested.task.width).map(move |x| (x, y)))
            .find(|&(x, y)| rows[y][x] == '.')
            .unwrap();
        rows[ey][ex] = dot;
        let extra: Vec<String> = rows.iter().map(|r| r.iter().collect()).collect();
        let result = nested.score(&PlainAnswer::Text(extra.join("\n")));
        assert_eq!(result.verdict, 0.0);
        assert_eq!(result.form_issues.len(), 1, "{:?}", result.form_issues);
        assert_eq!(result.transform_errors, 1);
    }

    fn composed_dot_promised(sem: &SemanticTask) -> bool {
        dot_acceptance(
            &sem.symbol,
            sem.dot_symbol.as_deref(),
            &sem.internal_symbol,
            sem.internal_dot.as_deref(),
            answer_has_dot_ink(&sem.answer_text),
            sem.ideal(),
        )
        .map(|d| d.promised)
        .unwrap_or(false)
    }

    #[test]
    fn dotted_composed_nested_pass_and_dot_equals_body_never_passes() {
        let opts = SemanticOptions {
            seed: 7,
            scale: Some(1),
            certify: false,
            ..Default::default()
        };
        // Exact ideals still pass under the stricter acceptance,
        // dotted and undotted alike.
        for glyph in ["ا", "ب", "س", "ي"] {
            let sem = generate_glyph_task(glyph, &opts).unwrap();
            let composed = compose_semantic(&sem, "mirror", (2, 2), false).unwrap();
            let (_, reverse) = semantic_plain_maps(&sem);
            let rows = plain_rows(composed.ideal(), &reverse);
            let result = composed.score(&PlainAnswer::Text(rows.join("\n")));
            assert_eq!(result.verdict, 1.0, "{glyph}");
            assert!(result.form_issues.is_empty(), "{glyph}");
            let nested = nested_semantic(&sem, &["rotate180"], None, false).unwrap();
            let (_, reverse) = nested.final_maps();
            let rows = plain_rows(nested.ideal(), &reverse);
            let result = nested.score(&PlainAnswer::Text(rows.join("\n")));
            assert_eq!(result.verdict, 1.0, "{glyph}");
            assert!(result.form_issues.is_empty(), "{glyph}");
        }
        // Dotted glyph: body/dot swapped everywhere is pure
        // content error, no form issue (the dot is promised).
        let sem = generate_glyph_task("ي", &opts).unwrap();
        assert!(composed_dot_promised(&sem));
        let body = sem.symbol.chars().next().unwrap();
        let dot = sem.dot_symbol.clone().unwrap().chars().next().unwrap();
        let composed = compose_semantic(&sem, "tile", (2, 2), false).unwrap();
        let (_, reverse) = semantic_plain_maps(&sem);
        let ideal_rows = plain_rows(composed.ideal(), &reverse);
        let swapped: Vec<String> = ideal_rows
            .iter()
            .map(|r| {
                r.chars()
                    .map(|c| {
                        if c == body {
                            dot
                        } else if c == dot {
                            body
                        } else {
                            c
                        }
                    })
                    .collect()
            })
            .collect();
        let result = composed.score(&PlainAnswer::Text(swapped.join("\n")));
        assert_eq!(result.verdict, 0.0);
        assert!(result.form_issues.is_empty(), "{:?}", result.form_issues);
        assert_eq!(result.semantic_errors, sem.ideal().n_filled());
        // Dot symbol == body symbol (generation rejects this
        // upstream; constructible here by hand-editing the
        // stored field): merged ink. On the dotted task an
        // all-body answer never passes -- every dot cell is a
        // content error. On a no-dot task the exact ideal,
        // drawn with that same symbol, still passes.
        let mut merged = sem.clone();
        merged.dot_symbol = Some(merged.symbol.clone());
        let composed = compose_semantic(&merged, "mirror", (2, 2), false).unwrap();
        let all_body: Vec<String> = plain_rows(composed.ideal(), &reverse)
            .iter()
            .map(|r| r.chars().map(|c| if c == dot { body } else { c }).collect())
            .collect();
        let result = composed.score(&PlainAnswer::Text(all_body.join("\n")));
        assert_eq!(result.verdict, 0.0);
        let base_dot_cells = sem
            .ideal()
            .filled_cells()
            .iter()
            .filter(|b| Some(&b.symbol) == sem.internal_dot.as_ref())
            .count();
        assert!(base_dot_cells > 0);
        assert_eq!(result.semantic_errors, base_dot_cells);
        // Nested generation from a merged semantic task merges
        // the ideal's dot ink into the body token itself, so
        // the scorer-side case is a final dot symbol hand-edited
        // onto the final body symbol of a dotted nested task:
        // the ideal keeps its dot-token cells and an all-body
        // answer still never passes.
        let mut nested = nested_semantic(&sem, &[], None, false).unwrap();
        nested.final_dot_symbol = Some(nested.final_symbol.clone());
        let base_rows = semantic_plain_rows(&sem);
        let all_body: Vec<String> = base_rows
            .iter()
            .map(|r| r.chars().map(|c| if c == dot { body } else { c }).collect())
            .collect();
        let result = nested.score(&PlainAnswer::Text(all_body.join("\n")));
        assert_eq!(result.verdict, 0.0);
        assert_eq!(result.transform_errors, base_dot_cells);
        let mut merged = generate_glyph_task("ا", &opts).unwrap();
        merged.dot_symbol = Some(merged.symbol.clone());
        let composed = compose_semantic(&merged, "mirror", (2, 2), false).unwrap();
        let (_, reverse) = semantic_plain_maps(&merged);
        let rows = plain_rows(composed.ideal(), &reverse);
        let result = composed.score(&PlainAnswer::Text(rows.join("\n")));
        assert_eq!(result.verdict, 1.0);
        assert!(result.form_issues.is_empty());
        // Internal dot token hand-edited onto the body token,
        // plain dot symbol still distinct: the dot symbol is
        // unpromised, so the exact-ideal text (with dot cells)
        // takes a form issue per dot cell and never passes.
        let composed = compose_semantic(&sem, "mirror", (2, 2), false).unwrap();
        let (_, reverse) = semantic_plain_maps(&sem);
        let ideal_rows = plain_rows(composed.ideal(), &reverse);
        let mut edited = composed.clone();
        edited.semantic.internal_dot = Some(edited.semantic.internal_symbol.clone());
        let result = edited.score(&PlainAnswer::Text(ideal_rows.join("\n")));
        assert_eq!(result.verdict, 0.0);
        assert_eq!(
            result.form_issues.len(),
            ideal_rows
                .iter()
                .map(|r| r.chars().filter(|&c| c == dot).count())
                .sum::<usize>()
        );
        assert_eq!(result.semantic_errors, base_dot_cells);
    }

    #[test]
    fn unknown_symbol_counts_as_content_mismatch() {
        // 2026-12-20 residual (mirror of the semantic/custom/
        // compositional unknown-symbol fix): a wholly unknown
        // symbol -- neither body nor configured dot -- was
        // dropped from the measured drawing with one form
        // issue per cell, so extra unknown ink on background
        // read as zero content error (verdict was already 0).
        // Now the cell is kept under a sentinel distinct from
        // every configured and ideal symbol: exactly one form
        // issue and one content mismatch per unknown cell,
        // substituted for ink or added on background alike,
        // and the exact ideal stays clean.
        let opts = SemanticOptions {
            seed: 7,
            scale: Some(1),
            certify: false,
            ..Default::default()
        };
        let unknown = '§';
        let sem = generate_glyph_task("ا", &opts).unwrap();
        let body = sem.symbol.chars().next().unwrap();
        let dot = sem.dot_symbol.clone().unwrap().chars().next().unwrap();
        for ch in [unknown, ' ', '\t', ',', ':', ';', '|', 'e', 'q'] {
            assert_ne!(ch, body);
            assert_ne!(ch, dot);
        }
        // --- Composed (mirror), undotted glyph. ---
        let composed = compose_semantic(&sem, "mirror", (2, 2), false).unwrap();
        let (_, reverse) = semantic_plain_maps(&sem);
        let ideal_rows = plain_rows(composed.ideal(), &reverse);
        let base_filled = sem.ideal().n_filled();
        let base_bg = composed.base_width * composed.base_height - base_filled;
        let whole_filled = composed.ideal().n_filled();
        let whole_bg = composed.task.width * composed.task.height - whole_filled;
        assert!(base_bg > 0 && whole_bg == 2 * base_bg);
        let perfect = composed.score(&PlainAnswer::Text(ideal_rows.join("\n")));
        assert_eq!(perfect.verdict, 1.0);
        assert!(perfect.form_issues.is_empty());
        assert_eq!(perfect.semantic_errors, 0);
        assert_eq!(perfect.coupling_errors, 0);
        let perfect_drawing = composed.score(&PlainAnswer::Drawing(composed.ideal().clone()));
        assert_eq!(perfect_drawing.verdict, 1.0);
        assert!(perfect_drawing.form_issues.is_empty());
        let grid = |rows: &[String]| -> Vec<Vec<char>> {
            rows.iter().map(|r| r.chars().collect()).collect()
        };
        let ungrid = |rows: &[Vec<char>]| -> String {
            rows.iter()
                .map(|r| r.iter().collect::<String>())
                .collect::<Vec<_>>()
                .join("\n")
        };
        let find_cell = |rows: &[Vec<char>], want: char, x_max: usize| -> (usize, usize) {
            (0..rows.len())
                .flat_map(|y| (0..x_max).map(move |x| (x, y)))
                .find(|&(x, y)| rows[y][x] == want)
                .unwrap()
        };
        // One extra unknown cell on base background (and, in
        // the loop, every unknown character class): verdict
        // 0, one form issue, one semantic/content error, one
        // coupling error (its mirror cell is background).
        let rows = grid(&ideal_rows);
        let (ex, ey) = find_cell(&rows, '.', composed.base_width);
        for ch in [unknown, ' ', '\t', ',', ':', ';', '|', 'e', 'q'] {
            let mut rows = rows.clone();
            rows[ey][ex] = ch;
            let result = composed.score(&PlainAnswer::Text(ungrid(&rows)));
            assert_eq!(result.verdict, 0.0, "{ch:?}");
            assert_eq!(
                result.form_issues.len(),
                1,
                "{ch:?} {:?}",
                result.form_issues
            );
            assert!(result.form_issues[0].contains("not allowed"), "{ch:?}");
            assert_eq!(result.semantic_errors, 1, "{ch:?}");
            assert_eq!(result.coupling_errors, 1, "{ch:?}");
            assert_eq!(
                result.write.cells_total - result.write.cells_matching,
                1,
                "{ch:?}"
            );
        }
        // Extra unknown ink in the mirrored half only: no
        // semantic error, but content and coupling count it.
        let mut rows = grid(&ideal_rows);
        let (mx, my) = (0..composed.task.height)
            .flat_map(|y| (composed.base_width..composed.task.width).map(move |x| (x, y)))
            .find(|&(x, y)| rows[y][x] == '.')
            .unwrap();
        rows[my][mx] = unknown;
        let result = composed.score(&PlainAnswer::Text(ungrid(&rows)));
        assert_eq!(result.verdict, 0.0);
        assert_eq!(result.form_issues.len(), 1);
        assert_eq!(result.semantic_errors, 0);
        assert_eq!(result.coupling_errors, 1);
        assert_eq!(result.write.cells_total - result.write.cells_matching, 1);
        // Every background cell unknown: form and content
        // errors per background cell; coupling stays 0
        // because mirror pairs agree with each other.
        let all_bg: Vec<String> = ideal_rows
            .iter()
            .map(|r| {
                r.chars()
                    .map(|c| if c == '.' { unknown } else { c })
                    .collect()
            })
            .collect();
        let result = composed.score(&PlainAnswer::Text(all_bg.join("\n")));
        assert_eq!(result.verdict, 0.0);
        assert_eq!(result.form_issues.len(), whole_bg);
        assert_eq!(result.semantic_errors, base_bg);
        assert_eq!(result.coupling_errors, 0);
        assert_eq!(
            result.write.cells_total - result.write.cells_matching,
            whole_bg
        );
        // Unknown over body ink: one substituted cell, then
        // every ink cell unknown.
        let mut rows = grid(&ideal_rows);
        let (bx, by) = find_cell(&rows, body, composed.base_width);
        rows[by][bx] = unknown;
        let result = composed.score(&PlainAnswer::Text(ungrid(&rows)));
        assert_eq!(result.verdict, 0.0);
        assert_eq!(result.form_issues.len(), 1);
        assert_eq!(result.semantic_errors, 1);
        assert_eq!(result.coupling_errors, 1);
        assert_eq!(result.write.cells_total - result.write.cells_matching, 1);
        let all_ink: Vec<String> = ideal_rows
            .iter()
            .map(|r| {
                r.chars()
                    .map(|c| if c == body { unknown } else { c })
                    .collect()
            })
            .collect();
        let result = composed.score(&PlainAnswer::Text(all_ink.join("\n")));
        assert_eq!(result.verdict, 0.0);
        assert_eq!(result.form_issues.len(), whole_filled);
        assert_eq!(result.semantic_errors, base_filled);
        assert_eq!(result.coupling_errors, 0);
        assert_eq!(
            result.write.cells_total - result.write.cells_matching,
            whole_filled
        );
        // Programmatic drawing with an unknown token (even a
        // token that is not a valid engine token, reachable
        // only by mutating the pub field past the checked
        // constructor) on background: same form + content
        // accounting.
        for token in ["unknown-symbol", "a b"] {
            let mut blocks: Vec<Block> = composed
                .ideal()
                .filled_cells()
                .iter()
                .map(|b| (*b).clone())
                .collect();
            let mut extra_block = Block::new(ex, ey, sem.color.clone(), "unknown-symbol");
            extra_block.symbol = token.to_string();
            blocks.push(extra_block);
            let drawing = Drawing::from_cells(composed.task.width, composed.task.height, blocks);
            let result = composed.score(&PlainAnswer::Drawing(drawing));
            assert_eq!(result.verdict, 0.0, "{token}");
            assert_eq!(
                result.form_issues.len(),
                1,
                "{token} {:?}",
                result.form_issues
            );
            assert_eq!(result.semantic_errors, 1, "{token}");
            assert_eq!(result.coupling_errors, 1, "{token}");
        }
        // Sentinel distinctness against a hand-edited ideal
        // whose symbol IS the sentinel's base name: unknown
        // over ink still mismatches every filled cell.
        let mut edited = composed.clone();
        edited.task.ideal = Drawing::from_cells(
            composed.task.width,
            composed.task.height,
            composed
                .ideal()
                .filled_cells()
                .iter()
                .map(|b| Block::new(b.x, b.y, b.color.clone(), "unknown-symbol".to_string()))
                .collect::<Vec<_>>(),
        );
        let mut rows = grid(&ideal_rows);
        rows[by][bx] = unknown;
        let result = edited.score(&PlainAnswer::Text(ungrid(&rows)));
        assert_eq!(result.verdict, 0.0);
        assert_eq!(result.form_issues.len(), 1);
        assert_eq!(result.semantic_errors, 1);
        assert_eq!(
            result.write.cells_total - result.write.cells_matching,
            whole_filled
        );
        // Tile coupling: extra unknown ink in a non-base tile
        // is content + coupling error with no semantic error;
        // all-background unknown agrees across tiles.
        let tiled = compose_semantic(&sem, "tile", (2, 2), false).unwrap();
        let (_, reverse) = semantic_plain_maps(&sem);
        let ideal_rows = plain_rows(tiled.ideal(), &reverse);
        let perfect = tiled.score(&PlainAnswer::Text(ideal_rows.join("\n")));
        assert_eq!(perfect.verdict, 1.0);
        assert!(perfect.form_issues.is_empty());
        let mut rows = grid(&ideal_rows);
        let (tx, ty) = (0..tiled.task.height)
            .flat_map(|y| (tiled.base_width..tiled.task.width).map(move |x| (x, y)))
            .find(|&(x, y)| rows[y][x] == '.')
            .unwrap();
        rows[ty][tx] = unknown;
        let result = tiled.score(&PlainAnswer::Text(ungrid(&rows)));
        assert_eq!(result.verdict, 0.0);
        assert_eq!(result.form_issues.len(), 1);
        assert_eq!(result.semantic_errors, 0);
        assert_eq!(result.coupling_errors, 1);
        assert_eq!(result.write.cells_total - result.write.cells_matching, 1);
        // Merged-dot word task: the exact ideal as a
        // programmatic drawing stays clean even though no
        // distinct dot symbol is configured.
        let merged = generate_word_task("يي", &opts).unwrap();
        assert!(merged.dot_symbol.is_none());
        let composed = compose_semantic(&merged, "mirror", (2, 2), false).unwrap();
        let perfect = composed.score(&PlainAnswer::Drawing(composed.ideal().clone()));
        assert_eq!(perfect.verdict, 1.0);
        assert!(perfect.form_issues.is_empty(), "{:?}", perfect.form_issues);
        let nested = nested_semantic(&merged, &["rotate90"], None, false).unwrap();
        let perfect = nested.score(&PlainAnswer::Drawing(nested.ideal().clone()));
        assert_eq!(perfect.verdict, 1.0);
        assert!(perfect.form_issues.is_empty(), "{:?}", perfect.form_issues);
        // --- Nested (rotate90), same undotted glyph. ---
        let nested = nested_semantic(&sem, &["rotate90"], None, false).unwrap();
        let (_, reverse) = nested.final_maps();
        let ideal_rows = plain_rows(nested.ideal(), &reverse);
        let filled = nested.ideal().n_filled();
        let bg = nested.task.width * nested.task.height - filled;
        assert_eq!(filled, base_filled);
        assert_eq!(bg, base_bg);
        let perfect = nested.score(&PlainAnswer::Text(ideal_rows.join("\n")));
        assert_eq!(perfect.verdict, 1.0);
        assert!(perfect.form_issues.is_empty());
        assert_eq!(perfect.transform_errors, 0);
        let perfect_drawing = nested.score(&PlainAnswer::Drawing(nested.ideal().clone()));
        assert_eq!(perfect_drawing.verdict, 1.0);
        assert!(perfect_drawing.form_issues.is_empty());
        let rows = grid(&ideal_rows);
        let (ex, ey) = find_cell(&rows, '.', nested.task.width);
        let (bx, by) = find_cell(&rows, body, nested.task.width);
        let base_cells = (sem.ideal().width * sem.ideal().height) as f64;
        // Extra unknown on background.
        let mut rows = rows.clone();
        rows[ey][ex] = unknown;
        let result = nested.score(&PlainAnswer::Text(ungrid(&rows)));
        assert_eq!(result.verdict, 0.0);
        assert_eq!(result.form_issues.len(), 1, "{:?}", result.form_issues);
        assert_eq!(result.transform_errors, 1);
        assert_eq!(result.inverse_semantic_score, 1.0 - 1.0 / base_cells);
        assert_eq!(result.write.cells_total - result.write.cells_matching, 1);
        // Every background cell unknown.
        let all_bg: Vec<String> = ideal_rows
            .iter()
            .map(|r| {
                r.chars()
                    .map(|c| if c == '.' { unknown } else { c })
                    .collect()
            })
            .collect();
        let result = nested.score(&PlainAnswer::Text(all_bg.join("\n")));
        assert_eq!(result.verdict, 0.0);
        assert_eq!(result.form_issues.len(), bg);
        assert_eq!(result.transform_errors, bg);
        assert_eq!(result.inverse_semantic_score, 1.0 - bg as f64 / base_cells);
        // Unknown over ink: one cell, then every ink cell.
        let mut rows = grid(&ideal_rows);
        rows[by][bx] = unknown;
        let result = nested.score(&PlainAnswer::Text(ungrid(&rows)));
        assert_eq!(result.verdict, 0.0);
        assert_eq!(result.form_issues.len(), 1);
        assert_eq!(result.transform_errors, 1);
        assert_eq!(result.inverse_semantic_score, 1.0 - 1.0 / base_cells);
        let all_ink: Vec<String> = ideal_rows
            .iter()
            .map(|r| {
                r.chars()
                    .map(|c| if c == body { unknown } else { c })
                    .collect()
            })
            .collect();
        let result = nested.score(&PlainAnswer::Text(all_ink.join("\n")));
        assert_eq!(result.verdict, 0.0);
        assert_eq!(result.form_issues.len(), filled);
        assert_eq!(result.transform_errors, filled);
        // Programmatic unknown token on background, including
        // an invalid engine token (field mutation only): no
        // panic in the inverse mapping, same accounting.
        for token in ["unknown-symbol", "a b"] {
            let mut blocks: Vec<Block> = nested
                .ideal()
                .filled_cells()
                .iter()
                .map(|b| (*b).clone())
                .collect();
            let mut extra_block = Block::new(ex, ey, sem.color.clone(), "unknown-symbol");
            extra_block.symbol = token.to_string();
            blocks.push(extra_block);
            let drawing = Drawing::from_cells(nested.task.width, nested.task.height, blocks);
            let result = nested.score(&PlainAnswer::Drawing(drawing));
            assert_eq!(result.verdict, 0.0, "{token}");
            assert_eq!(
                result.form_issues.len(),
                1,
                "{token} {:?}",
                result.form_issues
            );
            assert_eq!(result.transform_errors, 1, "{token}");
            assert_eq!(
                result.inverse_semantic_score,
                1.0 - 1.0 / base_cells,
                "{token}"
            );
        }
        // Sentinel distinct from a hand-edited nested ideal
        // carrying the sentinel's base name as its symbol.
        let mut edited = nested.clone();
        edited.task.ideal = Drawing::from_cells(
            nested.task.width,
            nested.task.height,
            nested
                .ideal()
                .filled_cells()
                .iter()
                .map(|b| Block::new(b.x, b.y, b.color.clone(), "unknown-symbol".to_string()))
                .collect::<Vec<_>>(),
        );
        let mut rows = grid(&ideal_rows);
        rows[by][bx] = unknown;
        let result = edited.score(&PlainAnswer::Text(ungrid(&rows)));
        assert_eq!(result.verdict, 0.0);
        assert_eq!(result.form_issues.len(), 1);
        assert_eq!(result.transform_errors, filled);
        // Nested with a plain-symbol relabel: the unknown
        // symbol is unknown in final symbols too, and the
        // exact relabelled ideal stays clean.
        let map = vec![(sem.symbol.clone(), "Q".to_string())];
        let relabelled = nested_semantic(&sem, &["rotate90"], Some(&map), false).unwrap();
        assert_eq!(relabelled.final_symbol, "Q");
        let (_, reverse) = relabelled.final_maps();
        let ideal_rows = plain_rows(relabelled.ideal(), &reverse);
        let perfect = relabelled.score(&PlainAnswer::Text(ideal_rows.join("\n")));
        assert_eq!(perfect.verdict, 1.0);
        assert!(perfect.form_issues.is_empty());
        let mut rows = grid(&ideal_rows);
        let (ex, ey) = find_cell(&rows, '.', relabelled.task.width);
        rows[ey][ex] = unknown;
        let result = relabelled.score(&PlainAnswer::Text(ungrid(&rows)));
        assert_eq!(result.verdict, 0.0);
        assert_eq!(result.form_issues.len(), 1);
        assert_eq!(result.transform_errors, 1);
        assert_eq!(result.inverse_semantic_score, 1.0 - 1.0 / base_cells);
        // --- Dotted glyph: unknown over dot ink counts too,
        // in composed and nested, exact ideals clean. ---
        let sem = generate_glyph_task("ي", &opts).unwrap();
        let body = sem.symbol.chars().next().unwrap();
        let dot = sem.dot_symbol.clone().unwrap().chars().next().unwrap();
        assert_ne!(unknown, body);
        assert_ne!(unknown, dot);
        let composed = compose_semantic(&sem, "mirror", (2, 2), false).unwrap();
        let (_, reverse) = semantic_plain_maps(&sem);
        let ideal_rows = plain_rows(composed.ideal(), &reverse);
        let perfect = composed.score(&PlainAnswer::Text(ideal_rows.join("\n")));
        assert_eq!(perfect.verdict, 1.0);
        assert!(perfect.form_issues.is_empty());
        let mut rows = grid(&ideal_rows);
        let (dx, dy) = find_cell(&rows, dot, composed.base_width);
        rows[dy][dx] = unknown;
        let result = composed.score(&PlainAnswer::Text(ungrid(&rows)));
        assert_eq!(result.verdict, 0.0);
        assert_eq!(result.form_issues.len(), 1);
        assert_eq!(result.semantic_errors, 1);
        assert_eq!(result.coupling_errors, 1);
        let nested = nested_semantic(&sem, &["rotate180"], None, false).unwrap();
        let (_, reverse) = nested.final_maps();
        let ideal_rows = plain_rows(nested.ideal(), &reverse);
        let perfect = nested.score(&PlainAnswer::Text(ideal_rows.join("\n")));
        assert_eq!(perfect.verdict, 1.0);
        assert!(perfect.form_issues.is_empty());
        let mut rows = grid(&ideal_rows);
        let (dx, dy) = find_cell(&rows, dot, nested.task.width);
        rows[dy][dx] = unknown;
        let result = nested.score(&PlainAnswer::Text(ungrid(&rows)));
        assert_eq!(result.verdict, 0.0);
        assert_eq!(result.form_issues.len(), 1);
        assert_eq!(result.transform_errors, 1);
        // --- Checksum counting (shared parser): extra
        // unknown ink breaks the ideal's claimed counts
        // instead of vanishing from the counted drawing. ---
        let sem = generate_glyph_task("ا", &opts).unwrap();
        let rows = semantic_plain_rows(&sem);
        let checksum = checksum_of_drawing(sem.ideal());
        let exact = format!("{}\n{}", rows.join("\n"), format_checksum(&checksum));
        let result = verify_semantic_with_checksum(&sem, &exact);
        assert_eq!(result.semantic.write.verdict, 1.0);
        assert!(result.checksum.consistent);
        let mut rows = grid(&rows);
        let (ex, ey) = find_cell(&rows, '.', sem.task.width);
        rows[ey][ex] = unknown;
        let answer = format!("{}\n{}", ungrid(&rows), format_checksum(&checksum));
        let result = verify_semantic_with_checksum(&sem, &answer);
        assert_eq!(result.semantic.write.verdict, 0.0);
        assert!(!result.checksum.consistent);
        assert!(!result.checksum.total_correct);
        assert_eq!(
            result.checksum.actual.total_filled,
            sem.ideal().n_filled() as i64 + 1
        );
    }
    #[test]
    fn corrupt_internal_dot_never_panics_checksum_composed_nested() {
        // 2026-12-20 residual: `internal_dot = Some("")` (and
        // every other corrupt token) panicked in
        // `parse_plain_grid` via `verify_semantic_with_checksum`,
        // after semantic's own rebuild had already charged the
        // dot cells. Now the token is rebuilt from the plain
        // dot symbol (aliases included) or sentineled: verdict
        // 0, one explicit form issue per dot cell, content
        // counted cell for cell, checksum counts intact.
        let opts = SemanticOptions {
            seed: 7,
            scale: Some(1),
            certify: false,
            ..Default::default()
        };
        let sem = generate_glyph_task("ي", &opts).unwrap();
        let body = sem.symbol.chars().next().unwrap();
        let dot = sem.dot_symbol.clone().unwrap().chars().next().unwrap();
        let rows = semantic_plain_rows(&sem);
        let dot_cells = rows.iter().map(|r| r.matches(dot).count()).sum::<usize>();
        assert_eq!(dot_cells, 2);
        let checksum = checksum_of_drawing(sem.ideal());
        let exact = format!("{}\n{}", rows.join("\n"), format_checksum(&checksum));
        // One extra dot cell on background.
        let mut extra_rows: Vec<Vec<char>> = rows.iter().map(|r| r.chars().collect()).collect();
        let (ex, ey) = (0..sem.task.height)
            .flat_map(|y| (0..sem.task.width).map(move |x| (x, y)))
            .find(|&(x, y)| extra_rows[y][x] == '.')
            .unwrap();
        extra_rows[ey][ex] = dot;
        let extra: Vec<String> = extra_rows.iter().map(|r| r.iter().collect()).collect();
        let extra_answer = format!("{}\n{}", extra.join("\n"), format_checksum(&checksum));
        let composed = compose_semantic(&sem, "mirror", (2, 2), false).unwrap();
        let (_, reverse) = semantic_plain_maps(&sem);
        let composed_rows = plain_rows(composed.ideal(), &reverse);
        let composed_dot_cells = composed_rows
            .iter()
            .map(|r| r.matches(dot).count())
            .sum::<usize>();
        assert_eq!(composed_dot_cells, 2 * dot_cells);
        let nested = nested_semantic(&sem, &["rotate180"], None, false).unwrap();
        let (_, reverse) = nested.final_maps();
        let nested_rows = plain_rows(nested.ideal(), &reverse);
        for corrupt in ["", " ", "a b", ",", "x,y", "\t"] {
            let mut edited = sem.clone();
            edited.internal_dot = Some(corrupt.to_string());
            let result = verify_semantic_with_checksum(&edited, &exact);
            assert_eq!(result.semantic.write.verdict, 0.0, "{corrupt:?}");
            assert_eq!(
                result.semantic.form_issues.len(),
                dot_cells,
                "{corrupt:?} {:?}",
                result.semantic.form_issues
            );
            assert_eq!(
                result.semantic.write.cells_total - result.semantic.write.cells_matching,
                0,
                "{corrupt:?}: rebuilt dot token matches the ideal"
            );
            assert_eq!(result.semantic.classification, "correct-imperfect");
            assert!(result.checksum.consistent, "{corrupt:?}");
            let result = verify_semantic_with_checksum(&edited, &extra_answer);
            assert_eq!(result.semantic.write.verdict, 0.0, "{corrupt:?}");
            assert_eq!(
                result.semantic.form_issues.len(),
                dot_cells + 1,
                "{corrupt:?}"
            );
            assert_eq!(
                result.semantic.write.cells_total - result.semantic.write.cells_matching,
                1,
                "{corrupt:?}: extra dot ink is one content error"
            );
            assert!(!result.checksum.consistent, "{corrupt:?}");
            assert_eq!(
                result.checksum.actual.total_filled,
                sem.ideal().n_filled() as i64 + 1,
                "{corrupt:?}"
            );
            let mut edited_composed = composed.clone();
            edited_composed.semantic.internal_dot = Some(corrupt.to_string());
            let result = edited_composed.score(&PlainAnswer::Text(composed_rows.join("\n")));
            assert_eq!(result.verdict, 0.0, "{corrupt:?}");
            assert_eq!(result.form_issues.len(), composed_dot_cells, "{corrupt:?}");
            assert_eq!(result.semantic_errors, 0, "{corrupt:?}");
            assert_eq!(result.coupling_errors, 0, "{corrupt:?}");
            let result = edited_composed.score(&PlainAnswer::Drawing(composed.ideal().clone()));
            assert_eq!(result.verdict, 0.0, "{corrupt:?}");
            assert_eq!(result.form_issues.len(), composed_dot_cells, "{corrupt:?}");
            let mut edited_nested = nested.clone();
            edited_nested.semantic.internal_dot = Some(corrupt.to_string());
            let result = edited_nested.score(&PlainAnswer::Text(nested_rows.join("\n")));
            assert_eq!(result.verdict, 0.0, "{corrupt:?}");
            assert_eq!(result.form_issues.len(), dot_cells, "{corrupt:?}");
            assert_eq!(result.transform_errors, 0, "{corrupt:?}");
        }
        // Missing dot token in nested is charged the same way.
        let mut edited_nested = nested.clone();
        edited_nested.semantic.internal_dot = None;
        let result = edited_nested.score(&PlainAnswer::Text(nested_rows.join("\n")));
        assert_eq!(result.verdict, 0.0);
        assert_eq!(result.form_issues.len(), dot_cells);
        assert_eq!(result.transform_errors, 0);
        // A valid multi-character internal token is not
        // corrupt and is not rebuilt: it simply does not match
        // the ideal dot token, so each dot cell is a form
        // issue and a content error.
        let mut edited = sem.clone();
        edited.internal_dot = Some("ab".to_string());
        let result = verify_semantic_with_checksum(&edited, &exact);
        assert_eq!(result.semantic.write.verdict, 0.0);
        assert_eq!(result.semantic.form_issues.len(), dot_cells);
        assert_eq!(
            result.semantic.write.cells_total - result.semantic.write.cells_matching,
            dot_cells
        );
        // Alias plain dot symbol: reconstruction must produce
        // `comma`, matching the ideal, not the raw `,`.
        let alias_opts = SemanticOptions {
            dot_symbol: Some(Some(",".to_string())),
            ..opts.clone()
        };
        let alias = generate_glyph_task("ي", &alias_opts).unwrap();
        assert_eq!(alias.internal_dot.as_deref(), Some("comma"));
        let alias_rows = semantic_plain_rows(&alias);
        assert_eq!(
            alias_rows
                .iter()
                .map(|r| r.matches(',').count())
                .sum::<usize>(),
            dot_cells
        );
        let alias_checksum = checksum_of_drawing(alias.ideal());
        let alias_exact = format!(
            "{}\n{}",
            alias_rows.join("\n"),
            format_checksum(&alias_checksum)
        );
        let mut edited = alias.clone();
        edited.internal_dot = Some(String::new());
        let result = verify_semantic_with_checksum(&edited, &alias_exact);
        assert_eq!(result.semantic.write.verdict, 0.0);
        assert_eq!(result.semantic.form_issues.len(), dot_cells);
        assert_eq!(
            result.semantic.write.cells_total - result.semantic.write.cells_matching,
            0
        );
        assert!(result.checksum.consistent);
        // Valid task unchanged: exact ideal still passes.
        let result = verify_semantic_with_checksum(&sem, &exact);
        assert_eq!(result.semantic.write.verdict, 1.0);
        assert!(result.semantic.form_issues.is_empty());
        assert!(result.checksum.consistent);
        let _ = body;
    }

    #[test]
    fn corrupt_internal_body_and_colour_never_panic() {
        // Same residual audit, body and colour: corrupt
        // `internal_symbol`/`color` panicked in the semantic
        // delegation and in `parse_plain_grid`. Now rebuilt
        // (body from its plain symbol, colour from the ideal)
        // with one explicit form issue per affected cell,
        // verdict 0, content counted cell for cell.
        let opts = SemanticOptions {
            seed: 7,
            scale: Some(1),
            certify: false,
            ..Default::default()
        };
        let sem = generate_glyph_task("ي", &opts).unwrap();
        let body = sem.symbol.chars().next().unwrap();
        let rows = semantic_plain_rows(&sem);
        let body_cells = rows.iter().map(|r| r.matches(body).count()).sum::<usize>();
        let filled = sem.ideal().n_filled();
        assert!(body_cells > 0 && filled > body_cells);
        let checksum = checksum_of_drawing(sem.ideal());
        let exact = format!("{}\n{}", rows.join("\n"), format_checksum(&checksum));
        let composed = compose_semantic(&sem, "mirror", (2, 2), false).unwrap();
        let (_, reverse) = semantic_plain_maps(&sem);
        let composed_rows = plain_rows(composed.ideal(), &reverse);
        let composed_body_cells = composed_rows
            .iter()
            .map(|r| r.matches(body).count())
            .sum::<usize>();
        let composed_filled = composed.ideal().n_filled();
        let nested = nested_semantic(&sem, &["rotate180"], None, false).unwrap();
        let (_, reverse) = nested.final_maps();
        let nested_rows = plain_rows(nested.ideal(), &reverse);
        for corrupt in ["", " ", "a b", "x,y"] {
            // --- Body ---
            let mut edited = sem.clone();
            edited.internal_symbol = corrupt.to_string();
            let result = verify_semantic_with_checksum(&edited, &exact);
            assert_eq!(result.semantic.write.verdict, 0.0, "body {corrupt:?}");
            assert_eq!(
                result.semantic.form_issues.len(),
                body_cells,
                "body {corrupt:?} {:?}",
                result.semantic.form_issues
            );
            assert!(result
                .semantic
                .form_issues
                .iter()
                .all(|i| i.contains("invalid internal symbol token")));
            assert_eq!(
                result.semantic.write.cells_total - result.semantic.write.cells_matching,
                0,
                "body {corrupt:?}: rebuilt body token matches the ideal"
            );
            assert_eq!(result.semantic.classification, "correct-imperfect");
            assert!(result.checksum.consistent, "body {corrupt:?}");
            let mut edited_composed = composed.clone();
            edited_composed.semantic.internal_symbol = corrupt.to_string();
            let result = edited_composed.score(&PlainAnswer::Text(composed_rows.join("\n")));
            assert_eq!(result.verdict, 0.0, "body {corrupt:?}");
            assert_eq!(
                result.form_issues.len(),
                composed_body_cells,
                "body {corrupt:?}"
            );
            assert_eq!(result.semantic_errors, 0, "body {corrupt:?}");
            let result = edited_composed.score(&PlainAnswer::Drawing(composed.ideal().clone()));
            assert_eq!(result.verdict, 0.0, "body {corrupt:?}");
            assert_eq!(
                result.form_issues.len(),
                composed_body_cells,
                "body {corrupt:?}"
            );
            let mut edited_nested = nested.clone();
            edited_nested.semantic.internal_symbol = corrupt.to_string();
            let result = edited_nested.score(&PlainAnswer::Text(nested_rows.join("\n")));
            assert_eq!(result.verdict, 0.0, "body {corrupt:?}");
            assert_eq!(result.form_issues.len(), body_cells, "body {corrupt:?}");
            assert_eq!(result.transform_errors, 0, "body {corrupt:?}");
            // Construction refuses corrupt tokens cleanly.
            assert!(compose_semantic(&edited, "mirror", (2, 2), false).is_err());
            assert!(nested_semantic(&edited, &[], None, false).is_err());
            assert!(prime_semantic_task(&edited, "ا").is_err());
            // Bundle scoring: verdict 0, no delegation panic.
            let bundle = Bundle {
                items: vec![BundleItem {
                    family: "semantic_glyph".to_string(),
                    task: edited.task.clone(),
                    semantic: Some(edited.clone()),
                    attempts: 1,
                }],
                seed: 7,
                params: MechanismParams::new("test"),
            };
            let scored = score_bundle(&bundle, &[BundleAnswer::Text(rows.join("\n"))]).unwrap();
            assert_eq!(scored.verdicts, vec![0.0], "body {corrupt:?}");
            // --- Colour ---
            let mut edited = sem.clone();
            edited.color = corrupt.to_string();
            let result = verify_semantic_with_checksum(&edited, &exact);
            assert_eq!(result.semantic.write.verdict, 0.0, "colour {corrupt:?}");
            assert_eq!(
                result.semantic.form_issues.len(),
                filled,
                "colour {corrupt:?} {:?}",
                result.semantic.form_issues
            );
            assert!(result
                .semantic
                .form_issues
                .iter()
                .all(|i| i.contains("invalid colour token")));
            assert_eq!(
                result.semantic.write.cells_total - result.semantic.write.cells_matching,
                0,
                "colour {corrupt:?}: ideal colour stands in"
            );
            assert!(result.checksum.consistent, "colour {corrupt:?}");
            let mut edited_composed = composed.clone();
            edited_composed.semantic.color = corrupt.to_string();
            let result = edited_composed.score(&PlainAnswer::Text(composed_rows.join("\n")));
            assert_eq!(result.verdict, 0.0, "colour {corrupt:?}");
            assert_eq!(
                result.form_issues.len(),
                composed_filled,
                "colour {corrupt:?}"
            );
            assert_eq!(result.semantic_errors, 0, "colour {corrupt:?}");
            let result = edited_composed.score(&PlainAnswer::Drawing(composed.ideal().clone()));
            assert_eq!(result.verdict, 0.0, "colour {corrupt:?}");
            assert_eq!(
                result.form_issues.len(),
                composed_filled,
                "colour {corrupt:?}"
            );
            let mut edited_nested = nested.clone();
            edited_nested.semantic.color = corrupt.to_string();
            let result = edited_nested.score(&PlainAnswer::Text(nested_rows.join("\n")));
            assert_eq!(result.verdict, 0.0, "colour {corrupt:?}");
            assert_eq!(result.form_issues.len(), filled, "colour {corrupt:?}");
            assert_eq!(result.transform_errors, 0, "colour {corrupt:?}");
            assert!(compose_semantic(&edited, "mirror", (2, 2), false).is_err());
        }
        // Both corrupt at once: per-field accounting adds up.
        let mut edited = sem.clone();
        edited.internal_symbol = String::new();
        edited.color = "a b".to_string();
        edited.internal_dot = Some(String::new());
        let result = verify_semantic_with_checksum(&edited, &exact);
        assert_eq!(result.semantic.write.verdict, 0.0);
        assert_eq!(
            result.semantic.form_issues.len(),
            filled + body_cells + 2,
            "{:?}",
            result.semantic.form_issues
        );
        assert_eq!(
            result.semantic.write.cells_total - result.semantic.write.cells_matching,
            0
        );
        // Alias plain body symbol rebuilds to `comma`.
        let alias_opts = SemanticOptions {
            symbol: Some(",".to_string()),
            ..opts.clone()
        };
        let alias = generate_glyph_task("ي", &alias_opts).unwrap();
        assert_eq!(alias.internal_symbol, "comma");
        let alias_rows = semantic_plain_rows(&alias);
        let alias_body_cells = alias_rows
            .iter()
            .map(|r| r.matches(',').count())
            .sum::<usize>();
        let alias_checksum = checksum_of_drawing(alias.ideal());
        let alias_exact = format!(
            "{}\n{}",
            alias_rows.join("\n"),
            format_checksum(&alias_checksum)
        );
        let mut edited = alias.clone();
        edited.internal_symbol = " ".to_string();
        let result = verify_semantic_with_checksum(&edited, &alias_exact);
        assert_eq!(result.semantic.write.verdict, 0.0);
        assert_eq!(result.semantic.form_issues.len(), alias_body_cells);
        assert_eq!(
            result.semantic.write.cells_total - result.semantic.write.cells_matching,
            0
        );
        // Unrepresentable plain body symbol plus corrupt
        // internal token: sentinel path, every body cell a
        // form issue and a content error, still no panic.
        let mut edited = sem.clone();
        edited.symbol = " ".to_string();
        edited.internal_symbol = String::new();
        let result = verify_semantic_with_checksum(&edited, &exact);
        assert_eq!(result.semantic.write.verdict, 0.0);
        assert_eq!(result.semantic.form_issues.len(), body_cells);
        assert_eq!(
            result.semantic.write.cells_total - result.semantic.write.cells_matching,
            body_cells
        );
        // Corrupt swap symbol / drawing tokens in detection
        // measurement: counts unchanged, no panic.
        let stats = measure_single_cell_detection(sem.ideal(), Some(""));
        assert_eq!(stats.len(), 3);
        assert!(stats.iter().all(|(_, s)| s.total > 0));
        // Valid task unchanged.
        let result = verify_semantic_with_checksum(&sem, &exact);
        assert_eq!(result.semantic.write.verdict, 1.0);
        assert!(result.semantic.form_issues.is_empty());
    }

    fn fnv_20261220(s: &str) -> u64 {
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        for b in s.bytes() {
            h ^= b as u64;
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        }
        h
    }
    fn bare_nonfinite_20261220(s: &str) -> bool {
        s.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '-'))
            .any(|t| t == "NaN" || t == "inf" || t == "-inf")
    }

    fn valid_outputs_20261220() -> String {
        let task = propagation("tiling", 3, 5);
        let write = verify_drawing(&task, &task.ideal);
        let mut params = MechanismParams::new("mech");
        params.audit_gain = Some(0.5);
        params.extra = vec![
            ("rate".into(), ParamValue::Float(0.25)),
            ("n".into(), ParamValue::Int(3)),
        ];
        let composed = ComposedResult {
            verdict: 1.0,
            classification: "correct-perfect".into(),
            semantic_cell_score: 1.0,
            semantic_errors: 0,
            coupling_score: 0.5,
            coupling_errors: 2,
            decoded_text: Some("4".into()),
            semantic_correct: true,
            form_issues: vec![],
            write: write.clone(),
        };
        let nested = NestedResult {
            verdict: 0.0,
            classification: "imperfect".into(),
            transform_errors: 1,
            inverse_semantic_score: 0.75,
            decoded_text: None,
            semantic_correct: false,
            skipped_transform: false,
            form_issues: vec!["x".into()],
            write: write.clone(),
        };
        let checksum = ChecksumResult {
            consistent: true,
            total_correct: true,
            row_match_fraction: 0.8,
            subscore: 0.8333333333333334,
            claimed: Some(Checksum {
                total_filled: 3,
                row_counts: vec![1, 2],
            }),
            actual: Checksum {
                total_filled: 3,
                row_counts: vec![1, 2],
            },
            issues: vec![],
        };
        let semantic_checksum = SemanticChecksumResult {
            semantic: SemanticResult {
                write,
                classification: "correct-perfect".into(),
                decoded_text: Some("4".into()),
                decode_distance: Some(0),
                semantic_correct: true,
                form_issues: vec![],
            },
            checksum: checksum.clone(),
        };
        [
            ParamValue::Float(0.25).to_json(),
            params.to_json(),
            AuditGainMeasurement {
                task_id: "t".into(),
                audit_gain: 0.6,
                shortcut_solves: false,
                rules_total: 10,
                seconds: 1.25,
            }
            .to_json(),
            composed.to_json(),
            nested.to_json(),
            BundleResult {
                verdicts: vec![1.0, 0.0, 1.0],
                mean: 0.6666666666666666,
                minimum: 0.0,
                all_pass: false,
                stdev: 0.4714045207910317,
                variance: 0.2222222222222222,
                score_range: 1.0,
                k: 3,
                families: vec!["tiling".into()],
            }
            .to_json(),
            BundleAudit {
                audited_items: 2,
                excluded_semantic_items: 1,
                gains: vec![("a".into(), 0.5), ("b".into(), 0.25)],
                mean_gain: Some(0.375),
                max_gain: Some(0.5),
            }
            .to_json(),
            Checksum {
                total_filled: 3,
                row_counts: vec![1, 2],
            }
            .to_json(),
            checksum.to_json(),
            semantic_checksum.to_json(),
            detection_stats_json(&[(
                "empty_to_filled".into(),
                DetectionStats {
                    detected: 3,
                    total: 4,
                    rate: Some(0.75),
                },
            )]),
            AuditSelection {
                selected: vec![],
                rejected: vec![],
                gains: vec![("a".into(), 0.5, false)],
                threshold: 0.75,
                before_mean_gain: Some(0.5),
                before_max_gain: Some(0.5),
                after_mean_gain: Some(0.5),
                after_max_gain: Some(0.5),
                params: MechanismParams::new("sel"),
            }
            .to_json(),
            FreshnessBattery {
                family: "tiling".into(),
                size: (5, 5),
                seeds_tried: 10,
                failures: 1,
                distinct_ideals: 9,
                freshness_lower_bound_n: 9,
                basis: "observed".into(),
            }
            .to_json(),
        ]
        .join("\n")
    }
    #[test]
    fn valid_output_fingerprint_20261220() {
        let s = valid_outputs_20261220();
        assert_eq!(
            (s.len(), fnv_20261220(&s)),
            (4448, 4784308779113019092),
            "{s}"
        );
    }
    #[test]
    fn nonfinite_json_renders_null_20261220() {
        let task = propagation("tiling", 3, 5);
        let write = verify_drawing(&task, &task.ideal);
        let mut params = MechanismParams::new("mech");
        params.audit_gain = Some(f64::NAN);
        params.extra = vec![("rate".into(), ParamValue::Float(f64::INFINITY))];
        let outputs = [
            ParamValue::Float(f64::NAN).to_json(),
            params.to_json(),
            AuditGainMeasurement {
                task_id: "t".into(),
                audit_gain: f64::NAN,
                shortcut_solves: false,
                rules_total: 10,
                seconds: f64::INFINITY,
            }
            .to_json(),
            ComposedResult {
                verdict: f64::NAN,
                classification: "x".into(),
                semantic_cell_score: f64::INFINITY,
                semantic_errors: 0,
                coupling_score: f64::NEG_INFINITY,
                coupling_errors: 0,
                decoded_text: None,
                semantic_correct: false,
                form_issues: vec![],
                write: write.clone(),
            }
            .to_json(),
            NestedResult {
                verdict: f64::INFINITY,
                classification: "x".into(),
                transform_errors: 0,
                inverse_semantic_score: f64::NAN,
                decoded_text: None,
                semantic_correct: false,
                skipped_transform: false,
                form_issues: vec![],
                write: write.clone(),
            }
            .to_json(),
            BundleResult {
                verdicts: vec![f64::NAN, 1.0],
                mean: f64::NAN,
                minimum: f64::NEG_INFINITY,
                all_pass: false,
                stdev: f64::INFINITY,
                variance: f64::NAN,
                score_range: f64::INFINITY,
                k: 2,
                families: vec![],
            }
            .to_json(),
            BundleAudit {
                audited_items: 1,
                excluded_semantic_items: 0,
                gains: vec![("a".into(), f64::NAN)],
                mean_gain: Some(f64::INFINITY),
                max_gain: Some(f64::NEG_INFINITY),
            }
            .to_json(),
            ChecksumResult {
                consistent: false,
                total_correct: false,
                row_match_fraction: f64::NAN,
                subscore: f64::INFINITY,
                claimed: None,
                actual: Checksum {
                    total_filled: 0,
                    row_counts: vec![],
                },
                issues: vec![],
            }
            .to_json(),
            SemanticChecksumResult {
                semantic: SemanticResult {
                    write,
                    classification: "x".into(),
                    decoded_text: None,
                    decode_distance: None,
                    semantic_correct: false,
                    form_issues: vec![],
                },
                checksum: ChecksumResult {
                    consistent: false,
                    total_correct: false,
                    row_match_fraction: f64::NAN,
                    subscore: 0.0,
                    claimed: None,
                    actual: Checksum {
                        total_filled: 0,
                        row_counts: vec![],
                    },
                    issues: vec![],
                },
            }
            .to_json(),
            detection_stats_json(&[(
                "k".into(),
                DetectionStats {
                    detected: 0,
                    total: 0,
                    rate: Some(f64::NAN),
                },
            )]),
            AuditSelection {
                selected: vec![],
                rejected: vec![],
                gains: vec![("a".into(), f64::INFINITY, false)],
                threshold: f64::NAN,
                before_mean_gain: Some(f64::NAN),
                before_max_gain: Some(f64::INFINITY),
                after_mean_gain: None,
                after_max_gain: Some(f64::NEG_INFINITY),
                params: MechanismParams::new("sel"),
            }
            .to_json(),
        ];
        for s in &outputs {
            assert!(!bare_nonfinite_20261220(s), "{s}");
            assert!(s.contains("null"), "{s}");
        }
    }
}
