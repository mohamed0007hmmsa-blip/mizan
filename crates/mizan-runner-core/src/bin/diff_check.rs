//! Recompute every case in ../cases.tsv (expected values produced
//! by the original Python functions via ../differential.py) and
//! compare exactly. Exit 1 on any mismatch.

use mizan_runner_core::*;
use std::collections::BTreeSet;
use std::process::ExitCode;

fn unhex(s: &str) -> String {
    if s == "-" {
        return String::new();
    }
    let bytes: Vec<u8> = (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex"))
        .collect();
    String::from_utf8(bytes).expect("utf8")
}

fn parse_edges(s: &str) -> BTreeSet<(String, String, String)> {
    if s.is_empty() || s == "-" {
        return BTreeSet::new();
    }
    s.split(';')
        .map(|e| {
            let p: Vec<&str> = e.split(',').collect();
            (p[0].into(), p[1].into(), p[2].into())
        })
        .collect()
}

fn fmt_f(x: f64) -> String {
    // Rust Display is shortest round-trip: parsing it back yields
    // the identical f64, so the numeric comparison below is exact.
    format!("{x}")
}

fn main() -> ExitCode {
    let path = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "../cases.tsv".into());
    if path == "walk" {
        // walk <root> <suffix>: print walk_files output, one per line.
        let root = std::env::args().nth(2).expect("root");
        let suffix = std::env::args().nth(3).expect("suffix");
        for f in walk_files(std::path::Path::new(&root), &suffix) {
            println!("{f}");
        }
        return ExitCode::SUCCESS;
    }
    let text = std::fs::read_to_string(&path).expect("read cases");
    let (mut total, mut failed) = (0usize, 0usize);
    let mut check = |kind: &str, got: String, expected: String| {
        total += 1;
        // Float-bearing rows compare numerically field by field.
        let ok = if kind == "scoreplain" {
            let g: Vec<&str> = got.split('|').collect();
            let e: Vec<&str> = expected.split('|').collect();
            g.len() == e.len()
                && g.iter()
                    .zip(&e)
                    .all(|(a, b)| match (a.parse::<f64>(), b.parse::<f64>()) {
                        (Ok(x), Ok(y)) => x == y,
                        _ => a == b,
                    })
        } else {
            got == expected
        };
        if !ok {
            failed += 1;
            if failed <= 10 {
                eprintln!("MISMATCH {kind}: got {got:?} expected {expected:?}");
            }
        }
    };

    for line in text.lines() {
        let f: Vec<&str> = line.split('\t').collect();
        match f[0] {
            "provider" => check(
                "provider",
                is_provider_failure(&unhex(f[1])).to_string(),
                f[2].into(),
            ),
            "refusal" => check(
                "refusal",
                refusal_class(&unhex(f[1])).unwrap_or("none").into(),
                f[2].into(),
            ),
            "seedpolicy" => {
                let seq: Vec<char> = f[1].chars().collect();
                let start: i64 = f[2].parse().unwrap();
                let mut n = 0usize;
                let msg = |c: char| match c {
                    'I' => "one-letter distortion needs at least two alphabetic words",
                    'L' => "worked example would leak q",
                    'C' => "task refused admission to measurement: y",
                    _ => "gen: binary exploded",
                };
                // Python params {"level": 3} reprs as {'level': 3}.
                let r = gen_with_seed_policy("noise-distort-letter", start, "{'level': 3}", |s| {
                    let c = seq[n];
                    n += 1;
                    if c == '.' {
                        Ok(s)
                    } else {
                        Err(msg(c).to_string())
                    }
                });
                let got = match r {
                    Ok((_, seed, skipped)) => format!(
                        "ok:{seed}:{}",
                        skipped
                            .iter()
                            .map(|k| format!("{}/{}", k.seed, k.refusal_class))
                            .collect::<Vec<_>>()
                            .join(",")
                    ),
                    Err(e) => format!("err:{e}"),
                };
                check("seedpolicy", got, unhex(f[3]));
            }
            "stratified" => {
                let fams: Vec<&str> = if f[1] == "-" {
                    vec![]
                } else {
                    f[1].split(',').collect()
                };
                let got = stratified_indices(&fams)
                    .iter()
                    .map(|i| i.to_string())
                    .collect::<Vec<_>>()
                    .join(",");
                check(
                    "stratified",
                    if got.is_empty() { "-".into() } else { got },
                    f[2].into(),
                );
            }
            "permute" => {
                let got = match permute_prompt(&unhex(f[1])) {
                    Ok(p) => format!("ok:{p}"),
                    Err(e) => format!("err:{e}"),
                };
                check("permute", got, unhex(f[2]));
            }
            "unpermute" => check("unpermute", unpermute_reply(&unhex(f[1])), unhex(f[2])),
            "extract" => check(
                "extract",
                extract_grid(&unhex(f[1])).join("\u{1e}"),
                unhex(f[2]),
            ),
            "scoreplain" => {
                let ideal: Vec<String> = unhex(f[1]).split('\n').map(|s| s.to_string()).collect();
                let s = score_plain(
                    &ideal,
                    f[2].parse().unwrap(),
                    f[3].parse().unwrap(),
                    &unhex(f[4]),
                );
                let got = format!(
                    "{}|{}|{}|{}|{}|{}",
                    fmt_f(s.verdict),
                    fmt_f(s.content_score),
                    fmt_f(s.content_error_rate),
                    fmt_f(s.form_error_rate),
                    s.exact_ideal,
                    s.semantic_class
                );
                check("scoreplain", got, unhex(f[5]));
            }
            "semantic" => {
                let inp = unhex(f[1]);
                let p: Vec<&str> = inp.split('|').collect();
                let spec = match p[0] {
                    "arithmetic" => SemanticSpec::Arithmetic {
                        a: p[1].parse().unwrap(),
                        b: p[2].parse().unwrap(),
                        op: p[3].into(),
                    },
                    "glyph" => SemanticSpec::Glyph { ch: p[1].into() },
                    _ => SemanticSpec::Word { word: p[1].into() },
                };
                check("semantic", semantic_args(&spec).join("\u{1e}"), unhex(f[2]));
            }
            "pr" => {
                let limit: usize = f[1].parse().unwrap();
                let truth = parse_edges(&unhex(f[2]));
                let got_set = parse_edges(&unhex(f[3]));
                let r = precision_recall(&truth, &got_set, limit);
                let fmt_opt = |x: Option<f64>| match x {
                    None => "none".to_string(),
                    Some(v) => format!("{v:.4}"),
                };
                let fmt_ex = |v: &[(String, String, String)]| {
                    v.iter()
                        .map(|t| format!("{},{},{}", t.0, t.1, t.2))
                        .collect::<Vec<_>>()
                        .join(";")
                };
                let got = format!(
                    "{}|{}|{}|{}|{}|{}|{}|{}|{}",
                    r.truth,
                    r.got,
                    r.tp,
                    r.fp,
                    r.fn_,
                    fmt_opt(r.precision),
                    fmt_opt(r.recall),
                    fmt_ex(&r.fp_examples),
                    fmt_ex(&r.fn_examples)
                );
                check("pr", got, unhex(f[4]));
            }
            other => panic!("unknown case kind {other}"),
        }
    }
    println!("differential: {}/{} match", total - failed, total);
    if failed == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
