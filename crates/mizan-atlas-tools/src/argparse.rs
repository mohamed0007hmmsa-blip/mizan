//! Minimal argparse emulation: long options, unambiguous prefix
//! abbreviations, --opt=value, -h/--help, int conversion, and
//! argparse's error message shapes (exit 2, usage on stderr).

use std::collections::HashMap;

#[derive(Clone, Copy, PartialEq)]
pub enum Kind {
    Flag,
    Str,
    Int,
}

pub struct Spec {
    pub prog: &'static str,
    pub usage: &'static str, // full usage block (without trailing \n)
    pub help: &'static str,  // full --help output (without trailing \n)
    pub opts: &'static [(&'static str, Kind)],
}

pub struct Args {
    pub flags: HashMap<String, bool>,
    pub strs: HashMap<String, Option<String>>,
    pub ints: HashMap<String, Option<i64>>,
}

impl Args {
    pub fn flag(&self, name: &str) -> bool {
        self.flags.get(name).copied().unwrap_or(false)
    }
    pub fn get(&self, name: &str) -> Option<&str> {
        self.strs.get(name).and_then(|v| v.as_deref())
    }
    pub fn get_int(&self, name: &str, default: i64) -> i64 {
        self.ints.get(name).and_then(|v| *v).unwrap_or(default)
    }
}

fn fail(spec: &Spec, msg: String) -> ! {
    eprintln!("{}\n{}: error: {}", spec.usage, spec.prog, msg);
    std::process::exit(2);
}

pub fn parse(spec: &Spec, argv: &[String]) -> Args {
    let mut out = Args {
        flags: HashMap::new(),
        strs: HashMap::new(),
        ints: HashMap::new(),
    };
    let mut i = 0;
    let mut positional_only = false;
    let mut extras: Vec<String> = Vec::new();
    while i < argv.len() {
        let arg = &argv[i];
        i += 1;
        if positional_only {
            extras.push(arg.clone());
            continue;
        }
        if arg == "--" {
            positional_only = true;
            continue;
        }
        if arg == "-h" || arg == "--help" {
            println!("{}", spec.help);
            std::process::exit(0);
        }
        if let Some(long) = arg.strip_prefix("--") {
            let (name, inline_val) = match long.split_once('=') {
                Some((n, v)) => (n.to_string(), Some(v.to_string())),
                None => (long.to_string(), None),
            };
            // exact match wins; else unique prefix (argparse allow_abbrev)
            let exact = spec.opts.iter().find(|(n, _)| *n == name);
            let (opt_name, kind) = if let Some((n, k)) = exact {
                (*n, *k)
            } else if name == "help" {
                println!("{}", spec.help);
                std::process::exit(0);
            } else {
                let cands: Vec<&(&str, Kind)> = spec
                    .opts
                    .iter()
                    .filter(|(n, _)| n.starts_with(&name))
                    .collect();
                // argparse also considers --help as a candidate
                let help_cand = "help".starts_with(&name) && !name.is_empty();
                if cands.len() == 1 && !help_cand {
                    (cands[0].0, cands[0].1)
                } else if cands.is_empty() && help_cand {
                    println!("{}", spec.help);
                    std::process::exit(0);
                } else if cands.len() + help_cand as usize > 1 {
                    let mut names: Vec<String> = Vec::new();
                    if help_cand {
                        names.push("--help".to_string());
                    }
                    names.extend(cands.iter().map(|(n, _)| format!("--{n}")));
                    // argparse order: optionals in declaration order,
                    // help first (it is added first).
                    fail(
                        spec,
                        format!(
                            "ambiguous option: --{name} could match {}",
                            names.join(", ")
                        ),
                    );
                } else {
                    extras.push(arg.clone());
                    continue;
                }
            };
            match kind {
                Kind::Flag => {
                    if let Some(v) = inline_val {
                        fail(
                            spec,
                            format!(
                                "argument --{opt_name}: ignored explicit argument {}",
                                crate::py::repr_str(&v)
                            ),
                        );
                    }
                    out.flags.insert(opt_name.to_string(), true);
                }
                Kind::Str | Kind::Int => {
                    let val = if let Some(v) = inline_val {
                        v
                    } else if i < argv.len()
                        && (!argv[i].starts_with('-')
                            || argv[i] == "-"
                            || is_negative_number(&argv[i]))
                    {
                        let v = argv[i].clone();
                        i += 1;
                        v
                    } else {
                        fail(
                            spec,
                            format!("argument --{opt_name}: expected one argument"),
                        );
                    };
                    if kind == Kind::Int {
                        match parse_py_int(&val) {
                            Some(n) => {
                                out.ints.insert(opt_name.to_string(), Some(n));
                            }
                            None => fail(
                                spec,
                                format!(
                                    "argument --{opt_name}: invalid int value: {}",
                                    crate::py::repr_str(&val)
                                ),
                            ),
                        }
                    } else {
                        out.strs.insert(opt_name.to_string(), Some(val));
                    }
                }
            }
        } else if arg.starts_with('-') && arg.len() > 1 && !is_negative_number(arg) {
            // Unknown short option(s): argparse reports unrecognized.
            extras.push(arg.clone());
        } else {
            extras.push(arg.clone());
        }
    }
    if !extras.is_empty() {
        fail(
            spec,
            format!("unrecognized arguments: {}", extras.join(" ")),
        );
    }
    out
}

fn is_negative_number(s: &str) -> bool {
    let mut chars = s.chars();
    if chars.next() != Some('-') {
        return false;
    }
    let rest: String = chars.collect();
    !rest.is_empty()
        && rest.chars().all(|c| c.is_ascii_digit() || c == '.')
        && rest
            .chars()
            .next()
            .map(|c| c.is_ascii_digit())
            .unwrap_or(false)
}

/// Python int(str): surrounding whitespace, sign, underscores
/// between digits.
pub fn parse_py_int(s: &str) -> Option<i64> {
    let t = s.trim();
    let (sign, digits) = if let Some(d) = t.strip_prefix('-') {
        (-1i64, d)
    } else if let Some(d) = t.strip_prefix('+') {
        (1i64, d)
    } else {
        (1i64, t)
    };
    if digits.is_empty() || digits.starts_with('_') || digits.ends_with('_') {
        return None;
    }
    let mut val: i64 = 0;
    let mut prev_underscore = false;
    for c in digits.chars() {
        if c == '_' {
            if prev_underscore {
                return None;
            }
            prev_underscore = true;
            continue;
        }
        prev_underscore = false;
        let d = c.to_digit(10)? as i64;
        val = val.checked_mul(10)?.checked_add(d)?;
    }
    Some(sign * val)
}
