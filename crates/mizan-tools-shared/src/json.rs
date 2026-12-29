//! One JSON core for the five tool crates, with every genuine
//! behavioural divergence kept behind an explicit [`Flavor`]
//! (REPORT.md D-J1..D-J10). Canonical new code should use
//! `Flavor::GatesB` semantics (arbitrary-precision ints, Python
//! dict duplicate-key handling, CPython error messages); the other
//! flavors exist so migration changes no observable behaviour.
//!
//! Canonical [`Value`]: `Int(String)` arbitrary precision,
//! `Arr`/`Obj` insertion-ordered. `RawNum(raw, is_int_syntax)` is
//! produced only by the Publish/GatesA flavors, which preserve the
//! source token. GatesB/Atlas/SmallTools/Seal preserve integer
//! syntax exactly at any magnitude (no float degradation), compare
//! int/float exactly, and GatesB/Atlas/SmallTools refuse parse
//! nesting beyond 128 total containers typed (Seal 2000, GatesA
//! 400, Publish uncapped — declared residuals; dumps/repr/eq/drop
//! recursion on hand-constructed deep values is not capped).

use crate::pytext::{py_repr_str_flavor, ReprFlavor};
use std::cmp::Ordering;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Flavor {
    GatesB,
    Atlas,
    Publish,
    Seal,
    GatesA,
    /// mizan-small-tools (next32): bare error messages, lax numbers
    /// (`01`, `1.`, `-.5`), container py_str = dumps, float repr
    /// panics on infinity (preserved legacy bug).
    SmallTools,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Value {
    Null,
    Bool(bool),
    /// Normalised decimal integer text (`-0` -> `0`).
    Int(String),
    Float(f64),
    /// Raw source token + is-int-syntax (Publish/GatesA flavors).
    RawNum(String, bool),
    Str(String),
    Arr(Vec<Value>),
    Obj(Vec<(String, Value)>),
}

#[derive(Debug)]
pub struct ParseError(pub String);

pub fn normalize_int(raw: &str) -> String {
    let neg = raw.starts_with('-');
    let digits = raw.trim_start_matches(['-', '+']).trim_start_matches('0');
    if digits.is_empty() {
        "0".into()
    } else if neg {
        format!("-{digits}")
    } else {
        digits.into()
    }
}

impl Value {
    pub fn int(n: i64) -> Value {
        Value::Int(n.to_string())
    }
    pub fn usize(n: usize) -> Value {
        Value::Int(n.to_string())
    }
    pub fn str(s: impl Into<String>) -> Value {
        Value::Str(s.into())
    }
    pub fn s(text: &str) -> Value {
        Value::Str(text.to_string())
    }
    pub fn obj(pairs: Vec<(&str, Value)>) -> Value {
        Value::Obj(pairs.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
    }
    /// First match (gates-b/seal/atlas objects are duplicate-free
    /// after parsing; publish/gates-a callers must use
    /// [`Value::get_last`] to preserve their semantics).
    pub fn get(&self, key: &str) -> Option<&Value> {
        match self {
            Value::Obj(pairs) => pairs.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    pub fn get_last(&self, key: &str) -> Option<&Value> {
        match self {
            Value::Obj(pairs) => pairs.iter().rev().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    pub fn get_mut(&mut self, key: &str) -> Option<&mut Value> {
        match self {
            Value::Obj(pairs) => pairs.iter_mut().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    pub fn get_or_null(&self, key: &str) -> Value {
        self.get(key).cloned().unwrap_or(Value::Null)
    }
    /// Python `d[key] = value`: existing key keeps position.
    pub fn set(&mut self, key: &str, value: Value) {
        if let Value::Obj(pairs) = self {
            if let Some(slot) = pairs.iter_mut().find(|(k, _)| k == key) {
                slot.1 = value;
            } else {
                pairs.push((key.to_string(), value));
            }
        }
    }
    pub fn insert(&mut self, key: &str, value: Value) {
        self.set(key, value)
    }
    pub fn remove(&mut self, key: &str) {
        if let Value::Obj(pairs) = self {
            pairs.retain(|(k, _)| k != key);
        }
    }
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Value::Str(s) => Some(s),
            _ => None,
        }
    }
    pub fn as_arr(&self) -> Option<&Vec<Value>> {
        match self {
            Value::Arr(a) => Some(a),
            _ => None,
        }
    }
    pub fn as_array(&self) -> Option<&Vec<Value>> {
        self.as_arr()
    }
    pub fn as_list(&self) -> Option<&[Value]> {
        self.as_arr().map(|a| a.as_slice())
    }
    pub fn as_obj(&self) -> Option<&Vec<(String, Value)>> {
        match self {
            Value::Obj(p) => Some(p),
            _ => None,
        }
    }
    pub fn is_null(&self) -> bool {
        matches!(self, Value::Null)
    }
    pub fn is_object(&self) -> bool {
        matches!(self, Value::Obj(_))
    }
    /// Python `isinstance(v, int)` (bool counts; publish/seal).
    pub fn is_py_int(&self) -> bool {
        matches!(self, Value::Bool(_) | Value::Int(_)) || matches!(self, Value::RawNum(_, true))
    }
    pub fn is_int(&self) -> bool {
        self.is_py_int()
    }
    /// Publish `py_int`: i128 with clamping on overflow.
    pub fn py_int(&self) -> Option<i128> {
        match self {
            Value::Bool(b) => Some(if *b { 1 } else { 0 }),
            Value::Int(t) => t.parse::<i128>().ok().or(Some(if t.starts_with('-') {
                i128::MIN
            } else {
                i128::MAX
            })),
            Value::RawNum(raw, true) => {
                raw.parse::<i128>().ok().or(Some(if raw.starts_with('-') {
                    i128::MIN
                } else {
                    i128::MAX
                }))
            }
            _ => None,
        }
    }
    /// Seal `as_i128`: no clamping, None on overflow.
    pub fn as_i128(&self) -> Option<i128> {
        match self {
            Value::Int(t) => t.parse().ok(),
            Value::Bool(b) => Some(if *b { 1 } else { 0 }),
            _ => None,
        }
    }
    /// Gates-a `as_i64` (on RawNum; Int handled the same way).
    pub fn as_i64(&self) -> Option<i64> {
        match self {
            Value::Int(t) => t.parse::<i64>().ok(),
            Value::RawNum(raw, true) => raw
                .parse::<i64>()
                .ok()
                .or_else(|| raw.parse::<f64>().ok().map(|v| v as i64)),
            _ => None,
        }
    }
    /// small-tools `has`: key presence.
    pub fn has(&self, key: &str) -> bool {
        self.get(key).is_some()
    }
    /// small-tools `is_number` (bool counts, as in Python).
    pub fn is_number(&self) -> bool {
        matches!(
            self,
            Value::Int(_) | Value::Float(_) | Value::Bool(_) | Value::RawNum(_, _)
        )
    }
    /// small-tools `as_f64`: Python float(x) for numbers/bools.
    pub fn as_f64(&self) -> Option<f64> {
        match self {
            Value::Int(t) => t.parse::<f64>().ok(),
            Value::Float(f) => Some(*f),
            Value::Bool(b) => Some(if *b { 1.0 } else { 0.0 }),
            Value::RawNum(raw, _) => raw.parse::<f64>().ok(),
            _ => None,
        }
    }
    /// Python float(x) per flavor. SmallTools also parses numeric
    /// strings (trimmed, Rust f64 grammar); other flavors do not.
    pub fn py_float_flavor(&self, flavor: Flavor) -> Option<f64> {
        if flavor == Flavor::SmallTools {
            if let Value::Str(s) = self {
                return s.trim().parse::<f64>().ok();
            }
        }
        self.py_float()
    }
    /// Method form of [`dumps_opts`] with explicit flavor
    /// (small-tools `Value::dumps(indent, sort_keys, ensure_ascii)`).
    pub fn dumps_flavor(
        &self,
        indent: Option<usize>,
        sort_keys: bool,
        ensure_ascii: bool,
        flavor: Flavor,
    ) -> String {
        dumps_opts(
            self,
            &DumpsOpts {
                indent,
                sort_keys,
                ensure_ascii,
                flavor,
                compact: false,
            },
        )
    }
    /// Method form of [`canonical_flavor`]
    /// (small-tools `Value::canonical_bytes()`).
    pub fn canonical_bytes_flavor(&self, flavor: Flavor) -> Vec<u8> {
        canonical_flavor(self, flavor)
    }
    pub fn py_float(&self) -> Option<f64> {
        match self {
            Value::Bool(b) => Some(if *b { 1.0 } else { 0.0 }),
            Value::Int(t) => t.parse::<f64>().ok(),
            Value::Float(f) => Some(*f),
            Value::RawNum(raw, _) => raw.parse::<f64>().ok(),
            _ => None,
        }
    }
    pub fn truthy(&self) -> bool {
        match self {
            Value::Null => false,
            Value::Bool(b) => *b,
            Value::Int(s) => s != "0",
            Value::Float(f) => *f != 0.0,
            Value::RawNum(raw, _) => raw.parse::<f64>().map(|x| x != 0.0).unwrap_or(true),
            Value::Str(s) => !s.is_empty(),
            Value::Arr(a) => !a.is_empty(),
            Value::Obj(o) => !o.is_empty(),
        }
    }
    /// Atlas `type_name`.
    pub fn type_name(&self) -> &'static str {
        match self {
            Value::Null => "NoneType",
            Value::Bool(_) => "bool",
            Value::Int(_) => "int",
            Value::Float(_) => "float",
            Value::RawNum(_, true) => "int",
            Value::RawNum(_, false) => "float",
            Value::Str(_) => "str",
            Value::Arr(_) => "list",
            Value::Obj(_) => "dict",
        }
    }
    fn int_text(&self) -> Option<String> {
        match self {
            Value::Int(t) => Some(t.clone()),
            Value::Bool(b) => Some(if *b { "1".into() } else { "0".into() }),
            Value::RawNum(raw, true) => Some(normalize_int(raw)),
            _ => None,
        }
    }
    /// Python `==`, flavor-exact (int/float comparison is exact
    /// decimal-text for GatesB/Atlas/SmallTools/Seal; Publish
    /// i128-clamped + f64 and GatesA f64 fallback are declared
    /// legacy residuals, unchanged).
    pub fn py_eq_flavor(&self, other: &Value, flavor: Flavor) -> bool {
        match (self, other) {
            (Value::Null, Value::Null) => true,
            (Value::Str(a), Value::Str(b)) => a == b,
            (Value::Arr(a), Value::Arr(b)) => {
                a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.py_eq_flavor(y, flavor))
            }
            (Value::Obj(a), Value::Obj(b)) => {
                if flavor == Flavor::Publish {
                    let da = dedup(a);
                    let db = dedup(b);
                    da.len() == db.len()
                        && da.iter().all(|(k, v)| {
                            db.iter()
                                .find(|(k2, _)| k2 == k)
                                .map(|(_, v2)| v.py_eq_flavor(v2, flavor))
                                .unwrap_or(false)
                        })
                } else {
                    a.len() == b.len()
                        && a.iter().all(|(k, v)| {
                            b.iter()
                                .find(|(k2, _)| k2 == k)
                                .is_some_and(|(_, v2)| v.py_eq_flavor(v2, flavor))
                        })
                }
            }
            _ => numeric_eq(self, other, flavor),
        }
    }
    /// Canonical equality = gates-b semantics.
    pub fn py_eq(&self, other: &Value) -> bool {
        self.py_eq_flavor(other, Flavor::GatesB)
    }
    pub fn eq_int(&self, n: i64) -> bool {
        self.py_eq(&Value::int(n))
    }
    /// Gates-a `contains_lower`.
    pub fn contains_lower(&self, needle: &str) -> bool {
        match self {
            Value::Str(s) => s.to_lowercase().contains(needle),
            Value::Arr(a) => a.iter().any(|v| v.contains_lower(needle)),
            Value::Obj(pairs) => pairs
                .iter()
                .any(|(k, v)| k.to_lowercase().contains(needle) || v.contains_lower(needle)),
            _ => false,
        }
    }
    pub fn py_repr_flavor(&self, flavor: Flavor) -> String {
        let rf = match flavor {
            Flavor::GatesB => ReprFlavor::GatesB,
            Flavor::Seal => ReprFlavor::Seal,
            _ => ReprFlavor::Lenient,
        };
        match self {
            Value::Null => "None".into(),
            Value::Bool(true) => "True".into(),
            Value::Bool(false) => "False".into(),
            Value::Int(s) => s.clone(),
            Value::Float(f) => float_repr_flavor(*f, flavor),
            Value::RawNum(raw, is_int) => {
                if *is_int {
                    normalize_int(raw)
                } else {
                    float_repr_flavor(raw.parse::<f64>().unwrap_or(0.0), flavor)
                }
            }
            Value::Str(s) => py_repr_str_flavor(s, rf),
            Value::Arr(a) => {
                let inner: Vec<String> = a.iter().map(|v| v.py_repr_flavor(flavor)).collect();
                format!("[{}]", inner.join(", "))
            }
            Value::Obj(o) => {
                let pairs;
                let o: &[(String, Value)] = if flavor == Flavor::Publish {
                    pairs = dedup(o);
                    &pairs
                } else {
                    o
                };
                let inner: Vec<String> = o
                    .iter()
                    .map(|(k, v)| {
                        format!(
                            "{}: {}",
                            py_repr_str_flavor(k, rf),
                            v.py_repr_flavor(flavor)
                        )
                    })
                    .collect();
                format!("{{{}}}", inner.join(", "))
            }
        }
    }
    pub fn py_repr(&self) -> String {
        self.py_repr_flavor(Flavor::GatesB)
    }
    /// Python `str(value)` per flavor. GatesA is the odd one:
    /// raw token for ints, its own float rule, Debug for containers.
    pub fn py_str_flavor(&self, flavor: Flavor) -> String {
        if flavor == Flavor::SmallTools {
            // small-tools py_str: containers render as dumps with
            // default separators, floats via its own repr (which
            // panics on infinity; preserved).
            return match self {
                Value::Null => "None".to_string(),
                Value::Bool(b) => if *b { "True" } else { "False" }.to_string(),
                Value::Int(t) => t.clone(),
                Value::Float(f) => float_repr_small(*f),
                Value::RawNum(raw, is_int) => {
                    if *is_int {
                        normalize_int(raw)
                    } else {
                        float_repr_small(raw.parse::<f64>().unwrap_or(0.0))
                    }
                }
                Value::Str(s) => s.clone(),
                Value::Arr(_) | Value::Obj(_) => self.dumps_flavor(None, false, false, flavor),
            };
        }
        if flavor == Flavor::GatesA {
            return match self {
                Value::Null => "None".to_string(),
                Value::Bool(b) => if *b { "True" } else { "False" }.to_string(),
                Value::RawNum(raw, is_int) => {
                    if *is_int {
                        raw.clone()
                    } else {
                        let v: f64 = raw.parse().unwrap_or(0.0);
                        if v.fract() == 0.0 && v.abs() < 1e16 {
                            format!("{v:.1}")
                        } else {
                            format!("{v}")
                        }
                    }
                }
                Value::Int(t) => t.clone(),
                Value::Float(f) => {
                    if f.fract() == 0.0 && f.abs() < 1e16 {
                        format!("{f:.1}")
                    } else {
                        format!("{f}")
                    }
                }
                Value::Str(s) => s.clone(),
                Value::Arr(_) | Value::Obj(_) => self.debug_gates_a(),
            };
        }
        match self {
            Value::Str(s) => s.clone(),
            other => other.py_repr_flavor(flavor),
        }
    }
    pub fn py_str(&self) -> String {
        self.py_str_flavor(Flavor::GatesB)
    }
    /// Render like gates-a's derived Debug (`Num("1", 1.0)`,
    /// `Arr([...])`, `Obj([...])`) for its py_str container case.
    fn debug_gates_a(&self) -> String {
        match self {
            Value::Null => "Null".into(),
            Value::Bool(b) => format!("Bool({b})"),
            Value::Int(t) => format!("Num({t:?}, {:?})", t.parse::<f64>().unwrap_or(0.0)),
            Value::Float(f) => format!("Num({:?}, {f:?})", float_repr_flavor(*f, Flavor::Publish)),
            Value::RawNum(raw, _) => {
                format!("Num({raw:?}, {:?})", raw.parse::<f64>().unwrap_or(0.0))
            }
            Value::Str(s) => format!("Str({s:?})"),
            Value::Arr(a) => format!(
                "Arr([{}])",
                a.iter()
                    .map(|v| v.debug_gates_a())
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Value::Obj(o) => format!(
                "Obj([{}])",
                o.iter()
                    .map(|(k, v)| format!("({k:?}, {})", v.debug_gates_a()))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        }
    }
}

fn numeric_eq(a: &Value, b: &Value, flavor: Flavor) -> bool {
    if flavor == Flavor::Publish {
        return match (a.py_float(), b.py_float()) {
            (Some(x), Some(y)) => {
                if a.is_py_int() && b.is_py_int() {
                    a.py_int() == b.py_int()
                } else {
                    x == y
                }
            }
            _ => false,
        };
    }
    match (a.int_text(), b.int_text()) {
        (Some(x), Some(y)) => x == y,
        (Some(x), None) => match b {
            Value::Float(f) => int_float_eq(&x, *f, flavor),
            Value::RawNum(raw, false) => int_float_eq(&x, raw.parse().unwrap_or(f64::NAN), flavor),
            _ => false,
        },
        (None, Some(y)) => match a {
            Value::Float(f) => int_float_eq(&y, *f, flavor),
            Value::RawNum(raw, false) => int_float_eq(&y, raw.parse().unwrap_or(f64::NAN), flavor),
            _ => false,
        },
        (None, None) => match (a.py_float(), b.py_float()) {
            (Some(x), Some(y)) => {
                matches!(a, Value::Float(_) | Value::RawNum(_, false))
                    && matches!(b, Value::Float(_) | Value::RawNum(_, false))
                    && x == y
            }
            _ => false,
        },
    }
}

/// Python `int == float`, decided exactly (grade6 Decision 2):
/// non-finite or non-integral float is never equal; an integral
/// finite float is compared by its exact decimal text against the
/// normalised integer text, with `-0.0` normalised to `0`. The
/// integer text is never converted to f64 on this path, so
/// `2^63+1 == 2^63.0` is false as in Python. GatesA keeps its
/// legacy f64 fallback (declared residual); Publish never reaches
/// here (its own arm in `numeric_eq`).
fn int_float_eq(int_text: &str, f: f64, flavor: Flavor) -> bool {
    if flavor == Flavor::GatesA {
        if f.is_finite() && f.fract() == 0.0 && f.abs() < 9.007_199_254_740_992e15 {
            return int_text == format!("{}", f as i64);
        }
        return int_text.parse::<f64>().is_ok_and(|x| x == f);
    }
    if !f.is_finite() || f.fract() != 0.0 {
        return false;
    }
    if !int_text.bytes().any(|b| b.is_ascii_digit()) {
        return false;
    }
    let int_norm = normalize_int(int_text);
    if f == 0.0 {
        // Covers -0.0: Python `0 == -0.0` is True.
        return int_norm == "0";
    }
    format!("{f:.0}") == int_norm
}

pub fn dedup(pairs: &[(String, Value)]) -> Vec<(String, Value)> {
    let mut out: Vec<(String, Value)> = Vec::new();
    for (k, v) in pairs {
        if let Some(slot) = out.iter_mut().find(|(k2, _)| k2 == k) {
            slot.1 = v.clone();
        } else {
            out.push((k.clone(), v.clone()));
        }
    }
    out
}

pub fn cmp_str(a: &str, b: &str) -> Ordering {
    a.cmp(b)
}
pub fn cmp_int(a: &Value, b: &Value) -> Option<Ordering> {
    let (x, y) = (a.int_text()?, b.int_text()?);
    Some(cmp_int_text(&x, &y))
}
pub fn cmp_int_text(x: &str, y: &str) -> Ordering {
    let (xn, xd) = x.strip_prefix('-').map_or((false, x), |d| (true, d));
    let (yn, yd) = y.strip_prefix('-').map_or((false, y), |d| (true, d));
    if xn != yn {
        return if xn {
            Ordering::Less
        } else {
            Ordering::Greater
        };
    }
    let ord = xd.len().cmp(&yd.len()).then_with(|| xd.cmp(yd));
    if xn {
        ord.reverse()
    } else {
        ord
    }
}

// ------------------------------------------------------- float repr
/// Each copy's float-repr algorithm, kept explicit. They agree on
/// finite values in the differential corpus; they differ on
/// NaN/Infinity spelling (gates-b/publish lowercase `nan`/`inf`,
/// atlas/seal `NaN`/`Infinity`) — and dumps() special-cases those
/// per flavor, so the spelling only leaks via repr/py_float APIs.
pub fn float_repr_flavor(f: f64, flavor: Flavor) -> String {
    match flavor {
        Flavor::GatesB => float_repr_gb(f),
        Flavor::Atlas => float_repr_atlas(f),
        Flavor::Publish => float_repr_publish(f),
        Flavor::Seal => float_repr_seal(f),
        Flavor::GatesA => float_repr_publish(f),
        Flavor::SmallTools => float_repr_small(f),
    }
}

/// small-tools py_float_repr, verbatim: shortest round-trip digits
/// via precision search. NaN renders "NaN"; infinity PANICS
/// (split_once('e') on "inf") — preserved legacy bug, flagged for
/// an explicit behaviour-change fix, not dedup.
fn float_repr_small(f: f64) -> String {
    if f == 0.0 {
        return if f.is_sign_negative() {
            "-0.0".into()
        } else {
            "0.0".into()
        };
    }
    let sign = if f < 0.0 { "-" } else { "" };
    let a = f.abs();
    let mut digits = String::new();
    let mut exp10: i32 = 0;
    for prec in 0..=17usize {
        let s = format!("{:.*e}", prec, a);
        if s.parse::<f64>().map(|v| v == a).unwrap_or(false) {
            let (mant, exp) = s.split_once('e').unwrap();
            exp10 = exp.parse().unwrap();
            digits = mant.chars().filter(|c| *c != '.').collect();
            while digits.len() > 1 && digits.ends_with('0') {
                digits.pop();
            }
            break;
        }
    }
    if digits.is_empty() {
        return format!("{}{:?}", sign, a);
    }
    if (-4..16).contains(&exp10) {
        let mut out = String::from(sign);
        if exp10 >= 0 {
            let int_len = (exp10 + 1) as usize;
            if digits.len() <= int_len {
                out.push_str(&digits);
                out.push_str(&"0".repeat(int_len - digits.len()));
                out.push_str(".0");
            } else {
                out.push_str(&digits[..int_len]);
                out.push('.');
                out.push_str(&digits[int_len..]);
            }
        } else {
            out.push_str("0.");
            out.push_str(&"0".repeat((-exp10 - 1) as usize));
            out.push_str(&digits);
        }
        out
    } else {
        let mut out = String::from(sign);
        out.push_str(&digits[..1]);
        if digits.len() > 1 {
            out.push('.');
            out.push_str(&digits[1..]);
        }
        out.push_str(&format!(
            "e{}{:02}",
            if exp10 < 0 { "-" } else { "+" },
            exp10.abs()
        ));
        out
    }
}
pub fn py_float_repr(f: f64) -> String {
    float_repr_gb(f)
}

fn float_repr_gb(f: f64) -> String {
    if f.is_nan() {
        return "nan".into();
    }
    if f.is_infinite() {
        return if f > 0.0 { "inf".into() } else { "-inf".into() };
    }
    if f == 0.0 {
        return if f.is_sign_negative() {
            "-0.0".into()
        } else {
            "0.0".into()
        };
    }
    let sci = format!("{:e}", f.abs());
    let (mantissa, exp) = sci.split_once('e').unwrap();
    let exp: i32 = exp.parse().unwrap();
    let digits: String = mantissa.chars().filter(|c| *c != '.').collect();
    let digits = digits.trim_end_matches('0');
    let digits = if digits.is_empty() { "0" } else { digits };
    let decpt = exp + 1;
    let sign = if f < 0.0 { "-" } else { "" };
    if decpt > -4 && decpt <= 16 {
        if decpt <= 0 {
            format!("{sign}0.{}{digits}", "0".repeat((-decpt) as usize))
        } else if (decpt as usize) >= digits.len() {
            format!(
                "{sign}{digits}{}.0",
                "0".repeat(decpt as usize - digits.len())
            )
        } else {
            format!(
                "{sign}{}.{}",
                &digits[..decpt as usize],
                &digits[decpt as usize..]
            )
        }
    } else {
        let mant = if digits.len() == 1 {
            digits.to_string()
        } else {
            format!("{}.{}", &digits[..1], &digits[1..])
        };
        format!("{sign}{mant}e{:+03}", decpt - 1)
    }
}

fn float_repr_atlas(f: f64) -> String {
    if f.is_nan() {
        return "NaN".into();
    }
    if f.is_infinite() {
        return if f > 0.0 {
            "Infinity".into()
        } else {
            "-Infinity".into()
        };
    }
    if f == 0.0 {
        return if f.is_sign_negative() {
            "-0.0".into()
        } else {
            "0.0".into()
        };
    }
    let a = f.abs();
    if a >= 1e16 || a < 1e-4 {
        let s = format!("{f:e}");
        if let Some((mant, exp)) = s.split_once('e') {
            let exp: i32 = exp.parse().unwrap_or(0);
            let mant = mant.strip_suffix(".0").unwrap_or(mant).to_string();
            return format!("{mant}e{}{:02}", if exp < 0 { "-" } else { "+" }, exp.abs());
        }
        return s;
    }
    let s = format!("{f}");
    if s.contains('.') {
        s
    } else {
        format!("{s}.0")
    }
}

fn float_repr_publish(x: f64) -> String {
    if x.is_nan() {
        return "nan".into();
    }
    if x.is_infinite() {
        return if x > 0.0 { "inf".into() } else { "-inf".into() };
    }
    if x == 0.0 {
        return if x.is_sign_negative() {
            "-0.0".into()
        } else {
            "0.0".into()
        };
    }
    let ax = x.abs();
    if (1e-4..1e16).contains(&ax) {
        let mut s = format!("{x}");
        if !s.contains('.') && !s.contains('e') {
            s.push_str(".0");
        }
        s
    } else {
        let s = format!("{x:e}");
        if let Some((mant, exp)) = s.split_once('e') {
            let e: i32 = exp.parse().unwrap_or(0);
            format!("{mant}e{}{:02}", if e < 0 { "-" } else { "+" }, e.abs())
        } else {
            s
        }
    }
}

fn float_repr_seal(f: f64) -> String {
    if f.is_nan() {
        return "NaN".into();
    }
    if f.is_infinite() {
        return if f > 0.0 {
            "Infinity".into()
        } else {
            "-Infinity".into()
        };
    }
    if f == 0.0 {
        return if f.is_sign_negative() {
            "-0.0".into()
        } else {
            "0.0".into()
        };
    }
    let raw = format!("{f:e}");
    let (mantissa, exponent) = raw.split_once('e').unwrap();
    let exponent: i32 = exponent.parse().unwrap();
    if !(-4..16).contains(&exponent) {
        return format!("{mantissa}e{exponent:+03}");
    }
    let raw = format!("{f}");
    if raw.contains('.') {
        raw
    } else {
        format!("{raw}.0")
    }
}

// ------------------------------------------------------------ parsing
struct Parser {
    chars: Vec<char>,
    pos: usize,
    flavor: Flavor,
}

pub fn parse_flavor(text: &str, flavor: Flavor) -> Result<Value, ParseError> {
    let mut p = Parser {
        chars: text.chars().collect(),
        pos: 0,
        flavor,
    };
    let value = p.value(0)?;
    p.skip_ws();
    if p.pos != p.chars.len() {
        if flavor == Flavor::GatesA {
            return Err(ParseError(format!("Extra data at char {}", p.pos)));
        }
        if flavor == Flavor::SmallTools {
            // small-tools parser was byte-based and always said
            // line 1: position is a byte offset.
            let byte_pos: usize = p.chars[..p.pos].iter().map(|c| c.len_utf8()).sum();
            return Err(ParseError(format!(
                "Extra data: line 1 column {} (char {})",
                byte_pos + 1,
                byte_pos
            )));
        }
        return Err(p.err_at("Extra data", p.pos));
    }
    Ok(value)
}
pub fn parse(text: &str) -> Result<Value, ParseError> {
    parse_flavor(text, Flavor::GatesB)
}

impl Parser {
    fn err_at(&self, msg: &str, pos: usize) -> ParseError {
        let mut line = 1usize;
        let mut line_start = 0usize;
        for (i, c) in self.chars.iter().enumerate().take(pos) {
            if *c == '\n' {
                line += 1;
                line_start = i + 1;
            }
        }
        ParseError(format!(
            "{msg}: line {line} column {} (char {pos})",
            pos - line_start + 1
        ))
    }
    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).copied()
    }
    fn skip_ws(&mut self) {
        while matches!(self.peek(), Some(' ' | '\t' | '\n' | '\r')) {
            self.pos += 1;
        }
    }
    fn rest_starts(&self, s: &str) -> bool {
        self.chars[self.pos..]
            .iter()
            .collect::<String>()
            .starts_with(s)
    }
    fn value(&mut self, depth: usize) -> Result<Value, ParseError> {
        match self.flavor {
            Flavor::Seal if depth > 2000 => {
                return Err(ParseError("maximum recursion depth exceeded".into()));
            }
            Flavor::GatesA if depth > 400 => {
                return Err(ParseError("nesting too deep".into()));
            }
            _ => {}
        }
        self.skip_ws();
        // Grade6 Decision 3: GatesB/Atlas/SmallTools cap total
        // container depth (array+object combined; `depth` is the
        // container-path length, siblings do not accumulate) at
        // 128. A container starting at depth 128 would be the
        // 129th, so refuse typed; scalars inside 128 containers
        // (depth 128, non-container peek) still parse. Refusal
        // happens before recursing deeper, so depth 10,000
        // returns this error instead of aborting. Parse only:
        // dumps/repr/eq/drop on hand-constructed deep values is
        // a declared residual.
        if matches!(
            self.flavor,
            Flavor::GatesB | Flavor::Atlas | Flavor::SmallTools
        ) && depth >= 128
            && matches!(self.peek(), Some('{') | Some('['))
        {
            return Err(ParseError("Maximum nesting depth exceeded (128)".into()));
        }
        match self.peek() {
            Some('{') => self.object(depth),
            Some('[') => self.array(depth),
            Some('"') => Ok(Value::Str(self.string()?)),
            Some('t') => self.literal("true", Value::Bool(true)),
            Some('f') => self.literal("false", Value::Bool(false)),
            Some('n') => self.literal("null", Value::Null),
            Some('N') if self.flavor != Flavor::GatesA => self.literal("NaN", self.nan_value()),
            Some('I') if self.flavor != Flavor::GatesA => {
                self.literal("Infinity", self.inf_value(false))
            }
            Some('-')
                if self.flavor == Flavor::Atlas && self.chars.get(self.pos + 1) == Some(&'I') =>
            {
                // Atlas consumes '-' then literals "Infinity", so a
                // truncated "-Infinitx" errors at char 1, not 0.
                self.pos += 1;
                self.literal("Infinity", Value::Float(f64::NEG_INFINITY))
            }
            Some('-') if self.flavor != Flavor::GatesA && self.rest_starts("-Infinity") => {
                self.pos += "-Infinity".len();
                Ok(self.inf_value(true))
            }
            Some('-')
                if matches!(self.flavor, Flavor::Publish | Flavor::Seal)
                    && self.chars.get(self.pos + 1) == Some(&'I') =>
            {
                // Publish/seal attempt the full "-Infinity" literal.
                self.literal("-Infinity", self.inf_value(true))
            }
            Some(c) if c == '-' || c.is_ascii_digit() => self.number(),
            _ => Err(self.expecting_value()),
        }
    }
    fn nan_value(&self) -> Value {
        if self.flavor == Flavor::Publish {
            Value::RawNum("NaN".into(), false)
        } else {
            Value::Float(f64::NAN)
        }
    }
    fn inf_value(&self, neg: bool) -> Value {
        if self.flavor == Flavor::Publish {
            Value::RawNum(if neg { "-Infinity" } else { "Infinity" }.into(), false)
        } else {
            Value::Float(if neg {
                f64::NEG_INFINITY
            } else {
                f64::INFINITY
            })
        }
    }
    fn expecting_value(&self) -> ParseError {
        if self.flavor == Flavor::GatesA {
            ParseError(format!("unexpected character at {}", self.pos))
        } else if self.flavor == Flavor::SmallTools {
            let byte_pos: usize = self.chars[..self.pos].iter().map(|c| c.len_utf8()).sum();
            ParseError(format!(
                "Expecting value: line 1 column {} (char {})",
                byte_pos + 1,
                byte_pos
            ))
        } else {
            self.err_at("Expecting value", self.pos)
        }
    }
    fn literal(&mut self, word: &str, v: Value) -> Result<Value, ParseError> {
        if self.rest_starts(word) {
            self.pos += word.len();
            Ok(v)
        } else if self.flavor == Flavor::GatesA {
            Err(ParseError(format!("expected {word}")))
        } else if self.flavor == Flavor::SmallTools {
            Err(ParseError("Expecting value".into()))
        } else {
            Err(self.err_at("Expecting value", self.pos))
        }
    }
    fn object(&mut self, depth: usize) -> Result<Value, ParseError> {
        self.pos += 1;
        let mut pairs: Vec<(String, Value)> = Vec::new();
        self.skip_ws();
        if self.peek() == Some('}') {
            self.pos += 1;
            return Ok(Value::Obj(pairs));
        }
        loop {
            self.skip_ws();
            let key = if matches!(self.flavor, Flavor::GatesA | Flavor::SmallTools) {
                match self.value(depth + 1)? {
                    Value::Str(s) => s,
                    _ => return Err(ParseError("object key must be a string".into())),
                }
            } else {
                if self.peek() != Some('"') {
                    return Err(self.err_at(
                        "Expecting property name enclosed in double quotes",
                        self.pos,
                    ));
                }
                self.string()?
            };
            self.skip_ws();
            if self.peek() != Some(':') {
                return Err(if self.flavor == Flavor::GatesA {
                    ParseError("expected ':'".into())
                } else if self.flavor == Flavor::SmallTools {
                    ParseError("Expecting ':' delimiter".into())
                } else {
                    self.err_at("Expecting ':' delimiter", self.pos)
                });
            }
            self.pos += 1;
            let val = self.value(depth + 1)?;
            match self.flavor {
                Flavor::Publish | Flavor::GatesA => pairs.push((key, val)),
                _ => {
                    if let Some(slot) = pairs.iter_mut().find(|(k, _)| *k == key) {
                        slot.1 = val;
                    } else {
                        pairs.push((key, val));
                    }
                }
            }
            self.skip_ws();
            match self.peek() {
                Some(',') => self.pos += 1,
                Some('}') => {
                    self.pos += 1;
                    return Ok(Value::Obj(pairs));
                }
                _ => {
                    return Err(if self.flavor == Flavor::GatesA {
                        ParseError("expected ',' or '}'".into())
                    } else if self.flavor == Flavor::SmallTools {
                        ParseError("Expecting ',' delimiter".into())
                    } else {
                        self.err_at("Expecting ',' delimiter", self.pos)
                    })
                }
            }
        }
    }
    fn array(&mut self, depth: usize) -> Result<Value, ParseError> {
        self.pos += 1;
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(']') {
            self.pos += 1;
            return Ok(Value::Arr(items));
        }
        loop {
            items.push(self.value(depth + 1)?);
            self.skip_ws();
            match self.peek() {
                Some(',') => self.pos += 1,
                Some(']') => {
                    self.pos += 1;
                    return Ok(Value::Arr(items));
                }
                _ => {
                    return Err(if self.flavor == Flavor::GatesA {
                        ParseError("expected ',' or ']'".into())
                    } else if self.flavor == Flavor::SmallTools {
                        ParseError("Expecting ',' delimiter".into())
                    } else {
                        self.err_at("Expecting ',' delimiter", self.pos)
                    })
                }
            }
        }
    }
    fn hex4_at(&self, at: usize) -> Option<u32> {
        let mut v = 0u32;
        for i in 0..4 {
            v = v * 16 + self.chars.get(at + i)?.to_digit(16)?;
        }
        Some(v)
    }
    fn hex_err(&self, esc_pos: usize) -> ParseError {
        match self.flavor {
            Flavor::GatesB => self.err_at("Invalid \\uXXXX escape", esc_pos + 2),
            Flavor::GatesA => ParseError("bad \\u escape".into()),
            Flavor::SmallTools => ParseError("Invalid \\uXXXX escape".into()),
            _ => self.err_at("Invalid \\uXXXX escape", esc_pos),
        }
    }
    fn string(&mut self) -> Result<String, ParseError> {
        let start = self.pos;
        self.pos += 1;
        let mut out = String::new();
        loop {
            let Some(c) = self.peek() else {
                return Err(if self.flavor == Flavor::GatesA {
                    ParseError("unterminated string".into())
                } else if self.flavor == Flavor::SmallTools {
                    ParseError("Unterminated string".into())
                } else {
                    self.err_at("Unterminated string starting at", start)
                });
            };
            match c {
                '"' => {
                    self.pos += 1;
                    return Ok(out);
                }
                '\\' => {
                    let esc_pos = self.pos;
                    self.pos += 1;
                    let Some(e) = self.peek() else {
                        // Publish: falls into invalid-escape arm.
                        return Err(if self.flavor == Flavor::Publish {
                            self.err_at("Invalid \\escape", esc_pos)
                        } else if self.flavor == Flavor::GatesA {
                            ParseError("bad escape".into())
                        } else if self.flavor == Flavor::SmallTools {
                            ParseError("Unterminated string".into())
                        } else {
                            self.err_at("Unterminated string starting at", start)
                        });
                    };
                    self.pos += 1;
                    match e {
                        '"' => out.push('"'),
                        '\\' => out.push('\\'),
                        '/' => out.push('/'),
                        'b' => out.push('\u{8}'),
                        'f' => out.push('\u{c}'),
                        'n' => out.push('\n'),
                        'r' => out.push('\r'),
                        't' => out.push('\t'),
                        'u' => self.unicode_escape(&mut out, esc_pos)?,
                        _ => {
                            return Err(if self.flavor == Flavor::GatesA {
                                ParseError("bad escape".into())
                            } else if self.flavor == Flavor::SmallTools {
                                ParseError("Invalid \\escape".into())
                            } else {
                                self.err_at("Invalid \\escape", esc_pos)
                            })
                        }
                    }
                }
                c if (c as u32) < 0x20
                    && !matches!(self.flavor, Flavor::GatesA | Flavor::SmallTools) =>
                {
                    return Err(self.err_at("Invalid control character at", self.pos));
                }
                c => {
                    out.push(c);
                    self.pos += 1;
                }
            }
        }
    }
    /// On entry pos is just after `\u`. Flavor-exact surrogate rules.
    fn unicode_escape(&mut self, out: &mut String, esc_pos: usize) -> Result<(), ParseError> {
        let cp = self
            .hex4_at(self.pos)
            .ok_or_else(|| self.hex_err(esc_pos))?;
        self.pos += 4;
        if !(0xd800..0xdc00).contains(&cp) {
            out.push(char::from_u32(cp).unwrap_or('\u{fffd}'));
            return Ok(());
        }
        // High surrogate: maybe a pair follows.
        let has_second = self.peek() == Some('\\') && self.chars.get(self.pos + 1) == Some(&'u');
        if !has_second {
            out.push('\u{fffd}');
            return Ok(());
        }
        let second_esc = self.pos;
        let lo = self.hex4_at(self.pos + 2);
        match self.flavor {
            Flavor::GatesB => match lo {
                Some(lo) if (0xdc00..0xe000).contains(&lo) => {
                    let c = 0x10000 + ((cp - 0xd800) << 10) + (lo - 0xdc00);
                    out.push(char::from_u32(c).unwrap_or('\u{fffd}'));
                    self.pos += 6;
                }
                Some(_) => {
                    // Valid hex, not a low surrogate: consumed.
                    out.push('\u{fffd}');
                    out.push('\u{fffd}');
                    self.pos += 6;
                }
                None => {
                    // Invalid hex: only the `\u` is consumed; the
                    // would-be hex digits are reparsed as literals.
                    out.push('\u{fffd}');
                    out.push('\u{fffd}');
                    self.pos += 2;
                }
            },
            Flavor::Seal => match lo {
                Some(lo) if (0xdc00..0xe000).contains(&lo) => {
                    let c = 0x10000 + ((cp - 0xd800) << 10) + (lo - 0xdc00);
                    out.push(char::from_u32(c).unwrap_or('\u{fffd}'));
                    self.pos += 6;
                }
                Some(_) => {
                    out.push('\u{fffd}');
                    out.push('\u{fffd}');
                    self.pos += 6;
                }
                None => return Err(self.hex_err(second_esc)),
            },
            Flavor::Atlas => match lo {
                Some(lo) if (0xdc00..0xe000).contains(&lo) => {
                    let c = 0x10000 + ((cp - 0xd800) << 10) + (lo - 0xdc00);
                    out.push(char::from_u32(c).unwrap_or('\u{fffd}'));
                    self.pos += 6;
                }
                _ => {
                    // Restores pos: second escape reparsed on its own.
                    out.push('\u{fffd}');
                }
            },
            Flavor::Publish => match lo {
                Some(lo) if (0xdc00..0xe000).contains(&lo) => {
                    let c = 0x10000 + ((cp - 0xd800) << 10) + (lo - 0xdc00);
                    out.push(char::from_u32(c).unwrap_or('\u{fffd}'));
                    self.pos += 6;
                }
                _ => {
                    out.push('\u{fffd}');
                }
            },
            Flavor::SmallTools => match lo {
                Some(lo) if (0xdc00..0xe000).contains(&lo) => {
                    let c = 0x10000 + ((cp - 0xd800) << 10) + (lo - 0xdc00);
                    out.push(char::from_u32(c).unwrap_or('\u{fffd}'));
                    self.pos += 6;
                }
                Some(lo) => {
                    // Valid hex, not a low surrogate: small-tools
                    // emitted replacement + that char, consuming both.
                    out.push('\u{fffd}');
                    out.push(char::from_u32(lo).unwrap_or('\u{fffd}'));
                    self.pos += 6;
                }
                None => return Err(self.hex_err(second_esc)),
            },
            Flavor::GatesA => match lo {
                Some(lo) if (0xdc00..0xe000).contains(&lo) => {
                    let c = 0x10000 + ((cp - 0xd800) << 10) + (lo - 0xdc00);
                    out.push(char::from_u32(c).unwrap_or('\u{fffd}'));
                    // BUG PRESERVED (D-J9): gates-a advances 6 from
                    // the last hex digit of the first escape, then
                    // reparses the last hex digit of the second as
                    // a literal char ("𐀀0"). Advance 5 here so the
                    // main loop sees that digit.
                    self.pos += 5;
                }
                _ => {
                    out.push('\u{fffd}');
                }
            },
        }
        Ok(())
    }
    fn number(&mut self) -> Result<Value, ParseError> {
        let start = self.pos;
        if self.flavor == Flavor::SmallTools {
            // Lax grammar: -?digits*(.digits*)?([eE][+-]?digits*)?
            // Integer syntax is preserved exactly at any magnitude
            // (normalised: `01` -> `1`, `-0` -> `0`); float syntax
            // is f64. Parse failures (e.g. sign-only `-`) surface
            // the Rust error text verbatim.
            if self.peek() == Some('-') {
                self.pos += 1;
            }
            while self.peek().is_some_and(|c| c.is_ascii_digit()) {
                self.pos += 1;
            }
            let mut is_float = false;
            if self.peek() == Some('.') {
                is_float = true;
                self.pos += 1;
                while self.peek().is_some_and(|c| c.is_ascii_digit()) {
                    self.pos += 1;
                }
            }
            if matches!(self.peek(), Some('e' | 'E')) {
                is_float = true;
                self.pos += 1;
                if matches!(self.peek(), Some('+' | '-')) {
                    self.pos += 1;
                }
                while self.peek().is_some_and(|c| c.is_ascii_digit()) {
                    self.pos += 1;
                }
            }
            let text: String = self.chars[start..self.pos].iter().collect();
            if is_float {
                return text
                    .parse::<f64>()
                    .map(Value::Float)
                    .map_err(|e| ParseError(e.to_string()));
            }
            if text.bytes().any(|b| b.is_ascii_digit()) {
                return Ok(Value::Int(normalize_int(&text)));
            }
            return text
                .parse::<f64>()
                .map(Value::Float)
                .map_err(|e| ParseError(e.to_string()));
        }
        if self.flavor == Flavor::GatesA {
            // Lax: consume [-0-9.eE+]* then f64-parse.
            if self.peek() == Some('-') {
                self.pos += 1;
            }
            while self.pos < self.chars.len()
                && (self.chars[self.pos].is_ascii_digit()
                    || matches!(self.chars[self.pos], '.' | 'e' | 'E' | '+' | '-'))
            {
                self.pos += 1;
            }
            let raw: String = self.chars[start..self.pos].iter().collect();
            if raw.parse::<f64>().is_err() {
                return Err(ParseError(format!("bad number {raw}")));
            }
            let is_int = !raw.contains(['.', 'e', 'E']);
            return Ok(Value::RawNum(raw, is_int));
        }
        if self.peek() == Some('-') {
            self.pos += 1;
        }
        match self.peek() {
            Some('0') => self.pos += 1,
            Some(c) if c.is_ascii_digit() => {
                while self.peek().is_some_and(|c| c.is_ascii_digit()) {
                    self.pos += 1;
                }
            }
            _ => return Err(self.err_at("Expecting value", start)),
        }
        let strict = matches!(self.flavor, Flavor::Atlas | Flavor::Publish);
        let mut is_float = false;
        if self.peek() == Some('.') {
            if strict {
                is_float = true;
                self.pos += 1;
                if !self.peek().is_some_and(|c| c.is_ascii_digit()) {
                    return Err(self.err_at("Expecting value", start));
                }
                while self.peek().is_some_and(|c| c.is_ascii_digit()) {
                    self.pos += 1;
                }
            } else if self
                .chars
                .get(self.pos + 1)
                .is_some_and(|c| c.is_ascii_digit())
            {
                is_float = true;
                self.pos += 1;
                while self.peek().is_some_and(|c| c.is_ascii_digit()) {
                    self.pos += 1;
                }
            }
        }
        if matches!(self.peek(), Some('e' | 'E')) {
            if strict {
                is_float = true;
                self.pos += 1;
                if matches!(self.peek(), Some('+' | '-')) {
                    self.pos += 1;
                }
                if !self.peek().is_some_and(|c| c.is_ascii_digit()) {
                    return Err(self.err_at("Expecting value", start));
                }
                while self.peek().is_some_and(|c| c.is_ascii_digit()) {
                    self.pos += 1;
                }
            } else {
                let mut look = self.pos + 1;
                if matches!(self.chars.get(look), Some('+' | '-')) {
                    look += 1;
                }
                if self.chars.get(look).is_some_and(|c| c.is_ascii_digit()) {
                    is_float = true;
                    self.pos = look;
                    while self.peek().is_some_and(|c| c.is_ascii_digit()) {
                        self.pos += 1;
                    }
                }
            }
        }
        let text: String = self.chars[start..self.pos].iter().collect();
        Ok(match self.flavor {
            Flavor::Publish => Value::RawNum(text, !is_float),
            Flavor::Atlas => {
                if is_float {
                    Value::Float(text.parse().unwrap_or(f64::NAN))
                } else {
                    // Exact Int text at any magnitude (strict
                    // grammar already validated; `-0` -> `0`).
                    Value::Int(normalize_int(&text))
                }
            }
            _ => {
                if is_float {
                    Value::Float(text.parse::<f64>().unwrap_or(f64::NAN))
                } else if text == "-0" {
                    Value::Int("0".into())
                } else {
                    Value::Int(text)
                }
            }
        })
    }
}

// -------------------------------------------------------- serialising
#[derive(Clone, Copy)]
pub struct DumpsOpts {
    pub indent: Option<usize>,
    pub sort_keys: bool,
    pub ensure_ascii: bool,
    pub flavor: Flavor,
    /// Compact separators (",", ":") regardless of sort_keys.
    /// Canonical bytes set this; plain dumps never does, so
    /// small-tools dumps(sort_keys=true) keeps default separators
    /// while its canonical_bytes is compact.
    pub compact: bool,
}

pub fn dumps_opts(value: &Value, opts: &DumpsOpts) -> String {
    let mut out = String::new();
    write_value(&mut out, value, opts, 0);
    out
}
/// Canonical dumps = gates-b semantics.
pub fn dumps(value: &Value, indent: Option<usize>, sort_keys: bool, ensure_ascii: bool) -> String {
    dumps_opts(
        value,
        &DumpsOpts {
            indent,
            sort_keys,
            ensure_ascii,
            flavor: Flavor::GatesB,
            compact: false,
        },
    )
}
/// Publish/seal canonical: sort_keys, separators (",",":"),
/// ensure_ascii=False, duplicate keys deduped (publish) — seal
/// objects are already deduped; dedup is a no-op there. Float
/// spelling differs by flavor (publish lowercase nan/inf).
pub fn canonical_flavor(value: &Value, flavor: Flavor) -> Vec<u8> {
    dumps_opts(
        value,
        &DumpsOpts {
            indent: None,
            sort_keys: true,
            ensure_ascii: false,
            flavor,
            // Preserve prior outputs exactly: seal/publish were
            // already compact under sort_keys; small-tools
            // canonical_bytes is compact by definition.
            compact: matches!(flavor, Flavor::Seal | Flavor::Publish | Flavor::SmallTools),
        },
    )
    .into_bytes()
}

fn write_value(out: &mut String, value: &Value, opts: &DumpsOpts, depth: usize) {
    // Canonical separators apply when sort_keys && indent None for
    // seal/publish; gates-b/atlas keep default separators there.
    let canonical_sep = opts.indent.is_none()
        && (opts.compact
            || (opts.sort_keys && matches!(opts.flavor, Flavor::Seal | Flavor::Publish)));
    match value {
        Value::Null => out.push_str("null"),
        Value::Bool(true) => out.push_str("true"),
        Value::Bool(false) => out.push_str("false"),
        Value::Int(s) => out.push_str(s),
        Value::Float(f) => {
            if opts.flavor == Flavor::Publish {
                out.push_str(&float_repr_publish(*f));
            } else if f.is_nan() {
                out.push_str("NaN");
            } else if f.is_infinite() {
                out.push_str(if *f > 0.0 { "Infinity" } else { "-Infinity" });
            } else {
                out.push_str(&float_repr_flavor(*f, opts.flavor));
            }
        }
        Value::RawNum(raw, is_int) => {
            if *is_int {
                out.push_str(&normalize_int(raw));
            } else {
                out.push_str(&float_repr_flavor(
                    raw.parse::<f64>().unwrap_or(0.0),
                    opts.flavor,
                ));
            }
        }
        Value::Str(s) => write_string(out, s, opts.ensure_ascii),
        Value::Arr(items) => {
            if items.is_empty() {
                out.push_str("[]");
                return;
            }
            out.push('[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                sep(out, opts, depth + 1, i == 0, canonical_sep);
                write_value(out, item, opts, depth + 1);
            }
            close_sep(out, opts, depth);
            out.push(']');
        }
        Value::Obj(pairs) => {
            let deduped;
            let pairs: &[(String, Value)] = if opts.flavor == Flavor::Publish {
                deduped = dedup(pairs);
                &deduped
            } else {
                pairs
            };
            if pairs.is_empty() {
                out.push_str("{}");
                return;
            }
            let mut ordered: Vec<&(String, Value)> = pairs.iter().collect();
            if opts.sort_keys {
                ordered.sort_by(|a, b| a.0.cmp(&b.0));
            }
            out.push('{');
            for (i, (k, v)) in ordered.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                sep(out, opts, depth + 1, i == 0, canonical_sep);
                write_string(out, k, opts.ensure_ascii);
                out.push(':');
                if !canonical_sep {
                    out.push(' ');
                }
                write_value(out, v, opts, depth + 1);
            }
            close_sep(out, opts, depth);
            out.push('}');
        }
    }
}

fn sep(out: &mut String, opts: &DumpsOpts, depth: usize, first: bool, canonical_sep: bool) {
    match opts.indent {
        Some(n) => {
            out.push('\n');
            out.push_str(&" ".repeat(n * depth));
        }
        None => {
            if canonical_sep {
                // no spaces
            } else if !first {
                // Python json.dumps separators (", ", ": "): space
                // after the comma only, never before the first item.
                // (D-J7 leading-space bug retired 2026-12-26: it made
                // append_sealed_row/write_sealed_rows row bytes differ
                // from tools/integrity_seal.py.)
                out.push(' ');
            }
        }
    }
}
fn close_sep(out: &mut String, opts: &DumpsOpts, depth: usize) {
    if let Some(n) = opts.indent {
        out.push('\n');
        out.push_str(&" ".repeat(n * depth));
    }
}

fn write_string(out: &mut String, s: &str, ensure_ascii: bool) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c if ensure_ascii && (c as u32) > 0x7e => {
                let u = c as u32;
                if u <= 0xffff {
                    out.push_str(&format!("\\u{u:04x}"));
                } else {
                    let v = u - 0x10000;
                    out.push_str(&format!(
                        "\\u{:04x}\\u{:04x}",
                        0xd800 + (v >> 10),
                        0xdc00 + (v & 0x3ff)
                    ));
                }
            }
            c => out.push(c),
        }
    }
    out.push('"');
}
