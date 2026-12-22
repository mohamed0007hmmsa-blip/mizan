//! Chained nested layers v5 (prototype/diagnostic, integrated
//! 2026-12-21 heartbeat 21:46 rung, replacing v4).
//!
//! Each layer is an `n x n` symbol grid determined by an origin,
//! offset and step. Layer 0 uses its listed base parameters.
//! Layer `k >= 1` derives its parameters from two probe cells of
//! the solver's own layer `k - 1` grid through per-task random
//! coefficients stated literally in the prompt; every derived
//! component is deranged (shift at least 1) against its base, so
//! ignoring position, offset or step, not binding at all, binding
//! only the first transition, or applying the memorized fixed v3
//! formula cannot reproduce the ideal except by coincidence the
//! mandatory shortcut gate then refuses (see `extension_gate`).
//!
//! Scope, stated plainly: depth is 3..=6 only. Depth 2 is a
//! single transition and cannot distinguish sustained binding
//! from one bind, so it is rejected, not silently measured.
//! Sizes are 5, 9 and 11, the sizes the v5 attack evidence
//! covers. This branch is labelled prototype/diagnostic with
//! `headline=false` on every task until real-model twin-arm
//! evidence exists; it is not part of the fixed-ruler headline
//! and no general-intelligence claim is made for it.
//!
//! v5 kills the v4 row-pattern shortcut: each task states a
//! coupling `q` in 1..=6 and a deranged row permutation `pi`;
//! the internal cell index is
//! `(o + t*x + y + q*((x*y) mod n)) mod 7` and printed row `i`
//! is internal row `pi[i]` (probes in printed coordinates).
//! Named row-pattern/template/arithmetic attackers are in the
//! mandatory shortcut gate (see `extension_gate`), so an issued
//! task is one none of them reproduces. That bounds named
//! attackers only: stamina/per-cell-load on real models stays
//! unproven (coupling adds per-cell multiplication), every task
//! carries `stamina_claim=unproven-real-model`, and no
//! general-intelligence claim is made.
//!
//! Format fairness: the prompt states the exact output format
//! (depth*n lines, no spaces, no blank line between layers,
//! nothing else) and prints a full canonical skeleton. Blank
//! lines / edge whitespace alone are a form defect only under
//! the registry's declared line-whitespace equivalence, never
//! a verdict zero; the canonical ideal contains no blank lines
//! so normalization cannot change its meaning.

use crate::extension::{
    param, reject_unknown_params, ExtensionParams, ExtensionScore, ExtensionTask, TaskExtension,
};
use engine_core::pyrng::PyRandom;
use std::collections::HashSet;

/// Alphabet, indices 0..6 in this order (v5 design).
pub const ALPHABET: [char; 7] = ['.', '#', '+', 'o', 'x', '@', '%'];
/// Alphabet size.
pub const M: usize = 7;
/// Sizes covered by the v5 attack evidence.
pub const SIZES: [usize; 3] = [5, 9, 11];
/// Depth bounds: sustained binding needs at least 3 layers;
/// 6 is the deepest ladder rung attacked.
pub const MIN_DEPTH: usize = 3;
/// See [`MIN_DEPTH`].
pub const MAX_DEPTH: usize = 6;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Layer {
    base_or: usize,
    base_oc: usize,
    base_offset: usize,
    base_step: usize,
    probes: [(usize, usize); 2],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Coeffs {
    a: usize,
    b: usize,
    c: usize,
    d: usize,
    e: usize,
    f: usize,
    g: usize,
    h: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Spec {
    n: usize,
    layers: Vec<Layer>,
    coeffs: Coeffs,
    q: usize,
    pi: Vec<usize>,
}

fn gcd(mut x: usize, mut y: usize) -> usize {
    while y != 0 {
        (x, y) = (y, x % y);
    }
    x
}

fn parse_options(params: &ExtensionParams) -> Result<(usize, usize), String> {
    reject_unknown_params(params, &["size", "depth"], "chained-nested-v5")?;
    let size = match param(params, "size") {
        None => 9,
        Some(text) => {
            let value: usize = text
                .parse()
                .map_err(|_| "size must be one of 5, 9, 11".to_string())?;
            if !SIZES.contains(&value) {
                return Err(format!(
                    "size {value} not in {{5, 9, 11}}: only these sizes carry v5 attack evidence"
                ));
            }
            value
        }
    };
    let depth = match param(params, "depth") {
        None => MIN_DEPTH,
        Some(text) => {
            let value: usize = text
                .parse()
                .map_err(|_| format!("depth must be an integer in {MIN_DEPTH}..={MAX_DEPTH}"))?;
            if !(MIN_DEPTH..=MAX_DEPTH).contains(&value) {
                return Err(format!(
                    "depth {value} out of range {MIN_DEPTH}..={MAX_DEPTH}: depth below 3 is a single transition and cannot measure sustained binding"
                ));
            }
            value
        }
    };
    Ok((size, depth))
}

fn draw_coeffs(rng: &mut PyRandom, n: usize) -> Coeffs {
    let coprime: Vec<usize> = (1..n - 1).filter(|&x| gcd(x, n - 1) == 1).collect();
    let pick =
        |rng: &mut PyRandom, values: &[usize]| values[rng.randbelow(values.len() as u64) as usize];
    Coeffs {
        a: pick(rng, &coprime),
        b: rng.randbelow((n - 1) as u64) as usize,
        c: pick(rng, &coprime),
        d: rng.randbelow((n - 1) as u64) as usize,
        e: pick(rng, &[1, 5]),
        f: rng.randbelow(6) as usize,
        g: pick(rng, &[1, 2, 3, 4]),
        h: rng.randbelow(5) as usize,
    }
}

/// Derived parameters for one layer from probe values `v1, v2`.
/// Every component is deranged against its base: origin shifts
/// are in `1..n`, offset shift in `1..7`, step shift in `1..6`
/// (in step-index space), never 0.
fn derive(
    n: usize,
    coeffs: &Coeffs,
    base: &Layer,
    v1: usize,
    v2: usize,
) -> (usize, usize, usize, usize) {
    let b = v1 * M + v2;
    (
        (base.base_or + 1 + (coeffs.a * b + coeffs.b) % (n - 1)) % n,
        (base.base_oc + 1 + (coeffs.c * v1 + coeffs.d) % (n - 1)) % n,
        (base.base_offset + 1 + (coeffs.e * v2 + coeffs.f) % 6) % M,
        1 + (base.base_step + (coeffs.g * b + coeffs.h) % 5) % 6,
    )
}

fn coeffs_valid(n: usize, coeffs: &Coeffs) -> bool {
    coeffs.a >= 1
        && coeffs.a < n - 1
        && gcd(coeffs.a, n - 1) == 1
        && coeffs.b < n - 1
        && coeffs.c >= 1
        && coeffs.c < n - 1
        && gcd(coeffs.c, n - 1) == 1
        && coeffs.d < n - 1
        && matches!(coeffs.e, 1 | 5)
        && coeffs.f < 6
        && (1..=4).contains(&coeffs.g)
        && coeffs.h < 5
}

/// `(v1, v2) -> derived params` must be injective for every
/// layer, so distinct probe outcomes never collapse to the same
/// next layer (checked exhaustively over all 49 pairs).
fn derivation_injective(spec: &Spec) -> bool {
    spec.layers.iter().all(|base| {
        let seen: HashSet<(usize, usize, usize, usize)> = (0..M)
            .flat_map(|v1| (0..M).map(move |v2| derive(spec.n, &spec.coeffs, base, v1, v2)))
            .collect();
        seen.len() == M * M
    })
}

fn make_spec(seed: u64, n: usize, depth: usize) -> Spec {
    let mut rng = PyRandom::new(seed ^ 0x4348_4149_4E45_4434);
    let mut layers = Vec::with_capacity(depth);
    for _ in 0..depth {
        let first = rng.randbelow((n * n) as u64) as usize;
        let mut second = rng.randbelow((n * n - 1) as u64) as usize;
        if second >= first {
            second += 1;
        }
        layers.push(Layer {
            base_or: rng.randbelow(n as u64) as usize,
            base_oc: rng.randbelow(n as u64) as usize,
            base_offset: rng.randbelow(M as u64) as usize,
            base_step: 1 + rng.randbelow(6) as usize,
            probes: [(first / n, first % n), (second / n, second % n)],
        });
    }
    // Coefficients redraw deterministically until the derivation
    // is injective for this spec (Team C: 0/600 candidates needed
    // rejection; the bound only guards against an infinite loop).
    let mut coeffs = draw_coeffs(&mut rng, n);
    for _ in 0..10_000 {
        let spec = Spec {
            n,
            layers: layers.clone(),
            coeffs,
            q: 1,
            pi: (0..n).collect(),
        };
        if derivation_injective(&spec) {
            // v5: coupling q in 1..=6 and a deranged row
            // permutation, drawn after coefficients.
            let q = 1 + rng.randbelow(6) as usize;
            let pi = loop {
                let mut perm: Vec<usize> = (0..n).collect();
                for i in (1..n).rev() {
                    let j = rng.randbelow((i + 1) as u64) as usize;
                    perm.swap(i, j);
                }
                if perm.iter().enumerate().all(|(i, &v)| v != i) {
                    break perm;
                }
            };
            return Spec { q, pi, ..spec };
        }
        coeffs = draw_coeffs(&mut rng, n);
    }
    Spec {
        n,
        layers,
        coeffs,
        q: 1,
        pi: (0..n).collect(),
    }
}

fn grid(
    spec: &Spec,
    origin_r: usize,
    origin_c: usize,
    offset: usize,
    step: usize,
) -> Vec<Vec<char>> {
    let n = spec.n;
    let internal: Vec<Vec<char>> = (0..n)
        .map(|i| {
            let x = (i + n - origin_r) % n;
            (0..n)
                .map(|j| {
                    let y = (j + n - origin_c) % n;
                    ALPHABET[(offset + step * x + y + spec.q * ((x * y) % n)) % M]
                })
                .collect()
        })
        .collect();
    spec.pi.iter().map(|&row| internal[row].clone()).collect()
}

fn ideal_grids(spec: &Spec) -> Vec<Vec<Vec<char>>> {
    let mut grids: Vec<Vec<Vec<char>>> = Vec::with_capacity(spec.layers.len());
    for (k, base) in spec.layers.iter().enumerate() {
        let params = if k == 0 {
            (base.base_or, base.base_oc, base.base_offset, base.base_step)
        } else {
            let prev = &grids[k - 1];
            let probes = spec.layers[k - 1].probes;
            let value = |cell: (usize, usize)| {
                ALPHABET
                    .iter()
                    .position(|&c| c == prev[cell.0][cell.1])
                    .unwrap_or(0)
            };
            derive(
                spec.n,
                &spec.coeffs,
                base,
                value(probes[0]),
                value(probes[1]),
            )
        };
        grids.push(grid(spec, params.0, params.1, params.2, params.3));
    }
    grids
}

fn render_ideal(spec: &Spec) -> String {
    ideal_grids(spec)
        .iter()
        .map(|layer| {
            layer
                .iter()
                .map(|row| row.iter().collect::<String>())
                .collect::<Vec<_>>()
                .join("\n")
        })
        .collect::<Vec<_>>()
        .join("\n")
}

fn render_prompt(spec: &Spec) -> String {
    let (n, cf) = (spec.n, &spec.coeffs);
    let alphabet: String = ALPHABET.iter().collect();
    let mut lines: Vec<String> = vec![
        "CHAINED LAYERS V5".to_string(),
        format!("grid: {n}x{n}"),
        format!("alphabet: {alphabet} (symbol indices 0 to {} in this order)", M - 1),
        format!("depth: {}", spec.layers.len()),
        format!(
            "rule: a layer with origin (or,oc), offset o, and step t first forms an internal grid: at internal cell (i,j), rows and columns numbered from 0, with x = ((i-or) mod n) and y = ((j-oc) mod n), the symbol index is (o + t*x + y + {}*((x*y) mod n)) mod {M}, where n is the grid size. The printed grid then reorders the internal rows: printed row i is internal row pi[i], where pi = {:?} (0-based). Probe cells below use printed coordinates.",
            spec.q, spec.pi
        ),
        format!(
            "derivation: layer 0 uses its base parameters exactly. For each layer k>=1, look at your own printed layer k-1 grid: let v1 and v2 be the symbol indices at layer k-1's two probe cells, in the order listed, and let B = v1*{M} + v2. Layer k uses origin ((base_or + 1 + (({}*B + {}) mod {})) mod n, (base_oc + 1 + (({}*v1 + {}) mod {})) mod n), offset (base_offset + 1 + (({}*v2 + {}) mod 6)) mod {M}, and step 1 + ((base_step + (({}*B + {}) mod 5)) mod 6), where base_or, base_oc, base_offset, base_step are layer k's listed base parameters. Solve the layers in order.",
            cf.a, cf.b, n - 1, cf.c, cf.d, n - 1, cf.e, cf.f, cf.g, cf.h
        ),
    ];
    for (k, base) in spec.layers.iter().enumerate() {
        lines.push(format!(
            "layer {k}: base_or={} base_oc={} base_offset={} base_step={} probes=({},{}) ({},{})",
            base.base_or,
            base.base_oc,
            base.base_offset,
            base.base_step,
            base.probes[0].0,
            base.probes[0].1,
            base.probes[1].0,
            base.probes[1].1
        ));
    }
    lines.push(format!(
        "output: print {} lines in total: layer 0 as {n} lines of {n} symbols with no spaces, then layer 1 the same way, and so on in order, with no blank line between layers. Print nothing else: no headings and no extra text. Blank lines or leading/trailing whitespace alone count only as a form defect, never as wrong content. Canonical skeleton (each <row> is one row of {n} symbols; the first {n} rows are layer 0, the next {n} are layer 1, and so on):",
        n * spec.layers.len()
    ));
    for _ in 0..n * spec.layers.len() {
        lines.push("<row>".to_string());
    }
    lines.join("\n") + "\n"
}

/// Independent prompt parser for the certificate path: reads the
/// spec back from prompt text only (never from the seed).
fn parse_prompt(prompt: &str) -> Result<Spec, String> {
    let all_lines: Vec<&str> = prompt.lines().collect();
    // Issued prompts carry the registry fairness answer-form
    // block before the branch prompt; judge the branch part.
    let start = all_lines
        .iter()
        .position(|line| *line == "CHAINED LAYERS V5")
        .ok_or("prompt lacks CHAINED LAYERS V5 header")?;
    let lines: Vec<&str> = all_lines[start..].to_vec();
    let parse_after = |line: &str, marker: &str| -> Result<usize, String> {
        let rest = line
            .strip_prefix(marker)
            .ok_or_else(|| format!("line {line:?} lacks marker {marker:?}"))?;
        rest.trim()
            .parse::<usize>()
            .map_err(|_| format!("no number in line {line:?}"))
    };
    let grid_line = lines.get(1).ok_or("prompt too short")?;
    let n_text = grid_line
        .strip_prefix("grid: ")
        .and_then(|rest| rest.split_once('x'))
        .ok_or("bad grid line")?;
    let n: usize = n_text.0.parse().map_err(|_| "bad grid size")?;
    if n_text.1 != n_text.0 || !SIZES.contains(&n) {
        return Err(format!("grid size {n} not in {{5, 9, 11}}"));
    }
    let depth = parse_after(lines.get(3).ok_or("prompt too short")?, "depth: ")?;
    if !(MIN_DEPTH..=MAX_DEPTH).contains(&depth) {
        return Err(format!("depth {depth} outside {MIN_DEPTH}..={MAX_DEPTH}"));
    }
    // Coefficients from the derivation line, by literal markers.
    let derivation = lines
        .iter()
        .find(|line| line.starts_with("derivation:"))
        .ok_or("prompt lacks derivation line")?;
    let mut cursor = *derivation;
    let mut take = |marker: &str| -> Result<usize, String> {
        let at = cursor
            .find(marker)
            .ok_or_else(|| format!("derivation lacks marker {marker:?}"))?;
        cursor = &cursor[at + marker.len()..];
        let digits: String = cursor.chars().take_while(|c| c.is_ascii_digit()).collect();
        cursor = &cursor[digits.len()..];
        digits
            .parse::<usize>()
            .map_err(|_| format!("no coefficient after marker {marker:?}"))
    };
    let a = take("origin ((base_or + 1 + ((")?;
    let b = take("*B + ")?;
    let mod_a = take(") mod ")?;
    let c = take("(base_oc + 1 + ((")?;
    let d = take("*v1 + ")?;
    let mod_c = take(") mod ")?;
    let e = take("offset (base_offset + 1 + ((")?;
    let f = take("*v2 + ")?;
    let g = take("step 1 + ((base_step + ((")?;
    let h = take("*B + ")?;
    if mod_a != n - 1 || mod_c != n - 1 {
        return Err("derivation moduli do not match grid size".to_string());
    }
    let coeffs = Coeffs {
        a,
        b,
        c,
        d,
        e,
        f,
        g,
        h,
    };
    if !coeffs_valid(n, &coeffs) {
        return Err("derivation coefficients outside v5 ranges".to_string());
    }
    // Layer lines by prefix, in order.
    let mut layers = Vec::new();
    for line in lines.iter().filter(|line| line.starts_with("layer ")) {
        let mut fields = Vec::new();
        let mut rest = *line;
        for marker in [
            "layer ",
            ": base_or=",
            " base_oc=",
            " base_offset=",
            " base_step=",
            " probes=(",
            ",",
            ") (",
            ",",
        ] {
            let at = rest
                .find(marker)
                .ok_or_else(|| format!("layer line lacks marker {marker:?}"))?;
            rest = &rest[at + marker.len()..];
            let digits: String = rest.chars().take_while(|ch| ch.is_ascii_digit()).collect();
            if digits.is_empty() {
                return Err(format!("layer line {line:?} has a missing number"));
            }
            fields.push(digits.parse::<usize>().map_err(|_| "bad layer number")?);
            rest = &rest[digits.len()..];
        }
        if fields[0] != layers.len() {
            return Err("layer lines out of order".to_string());
        }
        let layer = Layer {
            base_or: fields[1],
            base_oc: fields[2],
            base_offset: fields[3],
            base_step: fields[4],
            probes: [(fields[5], fields[6]), (fields[7], fields[8])],
        };
        if layer.base_or >= n
            || layer.base_oc >= n
            || layer.base_offset >= M
            || !(1..=6).contains(&layer.base_step)
            || layer.probes.iter().any(|&(r, c)| r >= n || c >= n)
            || layer.probes[0] == layer.probes[1]
        {
            return Err(format!("layer line {line:?} out of range"));
        }
        layers.push(layer);
    }
    if layers.len() != depth {
        return Err(format!(
            "prompt states depth {depth} but lists {} layers",
            layers.len()
        ));
    }
    // Coupling q and row permutation pi from the rule line.
    let rule = lines
        .iter()
        .find(|line| line.starts_with("rule:"))
        .ok_or("prompt lacks rule line")?;
    let q_marker = "the symbol index is (o + t*x + y + ";
    let q_rest = rule
        .split(q_marker)
        .nth(1)
        .ok_or("rule line lacks coupling marker")?;
    let q_digits: String = q_rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    let q: usize = q_digits.parse().map_err(|_| "bad coupling q")?;
    if !(1..=6).contains(&q) || !q_rest[q_digits.len()..].starts_with("*((x*y) mod n)) mod 7") {
        return Err("coupling q outside 1..=6 or malformed".to_string());
    }
    let pi_text = rule
        .split("where pi = [")
        .nth(1)
        .and_then(|rest| rest.split(']').next())
        .ok_or("rule line lacks pi list")?;
    let pi: Vec<usize> = pi_text
        .split(", ")
        .map(|v| v.parse::<usize>().map_err(|_| "bad pi entry".to_string()))
        .collect::<Result<_, _>>()?;
    let mut sorted = pi.clone();
    sorted.sort_unstable();
    if pi.len() != n
        || sorted != (0..n).collect::<Vec<_>>()
        || pi.iter().enumerate().any(|(i, &v)| v == i)
    {
        return Err("pi is not a deranged permutation".to_string());
    }
    Ok(Spec {
        n,
        layers,
        coeffs,
        q,
        pi,
    })
}

/// The chained-nested-v5 extension (prototype/diagnostic).
pub struct ChainedNestedV5;

impl TaskExtension for ChainedNestedV5 {
    fn name(&self) -> &str {
        "chained-nested-v5"
    }

    fn description(&self) -> &str {
        "prototype/diagnostic (headline=false, no real-model evidence yet): chained symbol layers depth 3-6 with per-task nonlinear coupling q*((x*y) mod n) and deranged row permutation stated in the prompt, each layer's origin/offset/step derived from probe cells of the solver's own previous printed layer through per-task random coefficients stated in the prompt; named row-pattern/template/arithmetic attackers are gate-rejected, stamina on real models unproven"
    }

    fn uniqueness_obligation(&self) -> &str {
        "ideal is the deterministic function of the stated spec (base parameters, probe cells, stated random coefficients, coupling q in 1..=6, deranged row permutation pi) constructed with the task; certificate re-parses the prompt, re-renders it byte-for-byte and re-derives the ideal through a separate path; derivation (v1,v2)->params injective over all 49 probe pairs per layer and every derived component deranged vs base; depth>=3 only; prototype/diagnostic headline=false until real-model twin-arm evidence"
    }

    fn generate(&self, seed: u64, params: &ExtensionParams) -> Result<ExtensionTask, String> {
        let (size, depth) = parse_options(params)?;
        let spec = make_spec(seed, size, depth);
        if !derivation_injective(&spec) {
            return Err("could not draw injective derivation coefficients".to_string());
        }
        let cf = spec.coeffs;
        Ok(ExtensionTask {
            extension: self.name().to_string(),
            seed,
            params: params.to_vec(),
            prompt: render_prompt(&spec),
            ideal: render_ideal(&spec),
            unique: true,
            metadata: vec![
                ("track".into(), "chained-nested-v5".into()),
                ("headline".into(), "false".into()),
                (
                    "evidence_status".into(),
                    "prototype-diagnostic-no-real-model-evidence".into(),
                ),
                ("stamina_claim".into(), "unproven-real-model".into()),
                (
                    "row_pattern_shortcut".into(),
                    "named-row-pattern-attackers-gate-rejected-coupling-q-and-deranged-pi".into(),
                ),
                ("coupling_q".into(), spec.q.to_string()),
                ("row_permutation_pi".into(), format!("{:?}", spec.pi)),
                ("binding_claim".into(), "sustained-binding-depth>=3".into()),
                ("size".into(), size.to_string()),
                ("depth".into(), depth.to_string()),
                (
                    "coefficients".into(),
                    format!(
                        "a={} b={} c={} d={} e={} f={} g={} h={}",
                        cf.a, cf.b, cf.c, cf.d, cf.e, cf.f, cf.g, cf.h
                    ),
                ),
            ],
        })
    }

    fn verify_certificate(&self, task: &ExtensionTask) -> Result<bool, String> {
        if !task.unique || task.extension != self.name() {
            return Ok(false);
        }
        let (size, depth) = parse_options(&task.params)?;
        // Certificate path trusts the prompt text, not the seed:
        // parse it back, re-render byte-for-byte, re-derive.
        let raw = crate::fairness::raw_task(task);
        let spec = match parse_prompt(&raw.prompt) {
            Ok(spec) => spec,
            Err(_) => return Ok(false),
        };
        Ok(spec.n == size
            && spec.layers.len() == depth
            && derivation_injective(&spec)
            && render_prompt(&spec) == raw.prompt
            && render_ideal(&spec) == task.ideal
            && task.meta("headline") == Some("false")
            && task.meta("evidence_status") == Some("prototype-diagnostic-no-real-model-evidence")
            && task.meta("stamina_claim") == Some("unproven-real-model")
            && (1..=6).contains(&spec.q)
            && task.meta("coupling_q") == Some(spec.q.to_string().as_str())
            && task
                .meta("row_pattern_shortcut")
                .is_some_and(|label| label.starts_with("named-row-pattern-attackers")))
    }

    fn score(&self, task: &ExtensionTask, answer: &str) -> Result<ExtensionScore, String> {
        let (size, depth) = parse_options(&task.params)?;
        let spec = make_spec(task.seed, size, depth);
        let ideal = render_ideal(&spec);
        let exact = answer == ideal;
        // Content: positional cell agreement over the ideal's
        // cells; extra non-whitespace ink dilutes the denominator
        // so appended/duplicated answers cannot read perfect.
        let ideal_cells: Vec<char> = ideal.chars().filter(|c| !c.is_whitespace()).collect();
        let answer_cells: Vec<char> = answer.chars().filter(|c| !c.is_whitespace()).collect();
        let matches = ideal_cells
            .iter()
            .zip(answer_cells.iter())
            .filter(|(a, b)| a == b)
            .count();
        let denominator = ideal_cells.len().max(answer_cells.len()).max(1);
        let content = if exact {
            1.0
        } else {
            matches as f64 / denominator as f64
        };
        // Form: branch scorer is exact-string; the registry
        // applies the declared line-whitespace equivalence on
        // top (whitespace-only deviation -> verdict 1, form
        // capped 0.99). Here it reads content 1 / form 0.99,
        // a named form defect, never a content failure.
        let form = if exact {
            1.0
        } else if content == 1.0 {
            0.99
        } else {
            content
        };
        Ok(ExtensionScore {
            verdict: if exact { 1.0 } else { 0.0 },
            content_score: content,
            form_score: form,
            decoded_answer: None,
            classification: if exact {
                "chained_exact".into()
            } else if content == 1.0 {
                "chained_content_perfect_form_defect".into()
            } else if matches == 0 {
                "chained_all_cells_wrong".into()
            } else {
                format!("chained_partial_{matches}_of_{denominator}_cells")
            },
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::extension::Registry;

    fn params(pairs: &[(&str, &str)]) -> ExtensionParams {
        pairs
            .iter()
            .map(|(k, v)| (k.to_string(), v.to_string()))
            .collect()
    }

    #[test]
    fn depth_below_three_and_bad_sizes_are_refused() {
        let ext = ChainedNestedV5;
        for depth in ["0", "1", "2", "7", "64"] {
            assert!(
                ext.generate(1, &params(&[("depth", depth)])).is_err(),
                "depth {depth}"
            );
        }
        for size in ["3", "4", "7", "13"] {
            assert!(
                ext.generate(1, &params(&[("size", size)])).is_err(),
                "size {size}"
            );
        }
        assert!(ext.generate(1, &params(&[("bogus", "1")])).is_err());
        for size in ["5", "9", "11"] {
            for depth in ["3", "4", "5", "6"] {
                let task = ext
                    .generate(7, &params(&[("size", size), ("depth", depth)]))
                    .unwrap();
                assert_eq!(ext.score(&task, &task.ideal).unwrap().verdict, 1.0);
                assert!(ext.verify_certificate(&task).unwrap());
            }
        }
    }

    #[test]
    fn labels_are_prototype_not_headline_and_no_leak() {
        let registry = Registry::with_builtins();
        let task = registry
            .generate_task("chained-nested-v5", 424242, &Vec::new())
            .unwrap();
        assert_eq!(task.meta("headline"), Some("false"));
        assert_eq!(task.meta("stamina_claim"), Some("unproven-real-model"));
        assert!(task
            .meta("evidence_status")
            .unwrap()
            .contains("prototype-diagnostic"));
        assert!(task
            .meta("row_pattern_shortcut")
            .unwrap()
            .starts_with("named-row-pattern-attackers"));
        assert!(task.prompt.contains("*((x*y) mod n))"));
        assert!(task.prompt.contains("where pi = ["));
        let lowered = task.prompt.to_lowercase();
        assert!(!lowered.contains("seed"), "prompt leaks bookkeeping");
        assert!(!lowered.contains("task id"));
        assert!(!task.prompt.contains(&task.ideal));
        assert!(task.to_json().contains("\"shortcut_gate\": \"full:"));
        // Prompt states exact format + skeleton explicitly.
        assert!(task.prompt.contains("no blank line between layers"));
        assert!(task.prompt.contains("form defect"));
        assert!(task.prompt.contains("Canonical skeleton"));
    }

    #[test]
    fn prompt_round_trip_and_derangement_hold() {
        for seed in [1u64, 2, 3, 99, 123456] {
            for (size, depth) in [(5usize, 3usize), (9, 4), (11, 6)] {
                let spec = make_spec(seed, size, depth);
                let prompt = render_prompt(&spec);
                let parsed = parse_prompt(&prompt).unwrap();
                assert_eq!(parsed, spec);
                assert_eq!(render_prompt(&parsed), prompt);
                assert!(derivation_injective(&spec));
                // Every derived component deranged vs base, all
                // 49 probe outcomes, every layer.
                for base in &spec.layers {
                    for v1 in 0..M {
                        for v2 in 0..M {
                            let p = derive(size, &spec.coeffs, base, v1, v2);
                            assert_ne!(p.0, base.base_or);
                            assert_ne!(p.1, base.base_oc);
                            assert_ne!(p.2, base.base_offset);
                            assert_ne!(p.3, base.base_step);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn params_to_grid_injective_per_size() {
        for n in SIZES {
            for q in 1..=6usize {
                let spec = Spec {
                    n,
                    layers: Vec::new(),
                    coeffs: Coeffs {
                        a: 1,
                        b: 0,
                        c: 1,
                        d: 0,
                        e: 1,
                        f: 0,
                        g: 1,
                        h: 0,
                    },
                    q,
                    pi: (0..n).map(|i| (i + 1) % n).collect(),
                };
                let grids: HashSet<Vec<Vec<char>>> = (0..n)
                    .flat_map(|or| {
                        let spec = &spec;
                        (0..n).flat_map(move |oc| {
                            (0..M).flat_map(move |offset| {
                                (1..=6).map(move |step| grid(spec, or, oc, offset, step))
                            })
                        })
                    })
                    .collect();
                assert_eq!(grids.len(), n * n * M * 6, "size {n} q {q}");
            }
        }
    }

    #[test]
    fn whitespace_only_deviation_is_form_defect_not_content() {
        let ext = ChainedNestedV5;
        let task = ext.generate(42, &Vec::new()).unwrap();
        for variant in [
            format!("\n{}", task.ideal),
            format!("{}\n", task.ideal),
            task.ideal.replace("\n", "\n\n"),
        ] {
            let score = ext.score(&task, &variant).unwrap();
            assert_eq!(score.verdict, 0.0, "{variant:?}");
            assert_eq!(score.content_score, 1.0);
            assert_eq!(score.form_score, 0.99);
            assert_eq!(score.classification, "chained_content_perfect_form_defect");
        }
        // Through the registry, the declared equivalence lifts
        // a whitespace-only variant to verdict 1, form capped.
        // (Seed 42 is gate-refused: stale-probe coincides there,
        // which is the gate working; use an admitted seed.)
        let registry = Registry::with_builtins();
        let issued = registry
            .generate_task("chained-nested-v5", 424242, &Vec::new())
            .unwrap();
        let lifted = registry
            .score_task(
                "chained-nested-v5",
                &issued,
                &format!("\n{}\n", issued.ideal),
            )
            .unwrap();
        assert_eq!(lifted.verdict, 1.0);
        assert_eq!(lifted.content_score, 1.0);
        assert!(lifted.form_score < 1.0);
        // One cell wrong: content below 1, verdict 0.
        let mut chars: Vec<char> = task.ideal.chars().collect();
        chars[0] = if chars[0] == '.' { '#' } else { '.' };
        let wrong: String = chars.into_iter().collect();
        let score = ext.score(&task, &wrong).unwrap();
        assert_eq!(score.verdict, 0.0);
        assert!(score.content_score < 1.0);
        // No systematic mutation reads verdict 0 with 1/1.
        for mutation in crate::extension::systematic_mutations(&task.ideal) {
            let s = ext.score(&task, &mutation).unwrap();
            assert!(
                !(s.verdict == 0.0 && s.content_score == 1.0 && s.form_score == 1.0),
                "mutation {mutation:?}"
            );
            assert_eq!(s.verdict, 0.0, "mutation {mutation:?}");
        }
    }

    #[test]
    fn tampered_prompt_or_ideal_fails_certificate() {
        let ext = ChainedNestedV5;
        let task = ext.generate(11, &Vec::new()).unwrap();
        let mut tampered = task.clone();
        tampered.ideal = format!("{}x", task.ideal);
        assert!(!ext.verify_certificate(&tampered).unwrap());
        let mut tampered = task.clone();
        tampered.prompt = task.prompt.replace("depth: 3", "depth: 4");
        assert!(!ext.verify_certificate(&tampered).unwrap());
        let mut tampered = task;
        tampered.metadata.retain(|(k, _)| k != "headline");
        assert!(!ext.verify_certificate(&tampered).unwrap());
    }
}
