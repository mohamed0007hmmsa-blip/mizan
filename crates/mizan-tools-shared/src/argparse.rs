//! One argparse core for gates-b / atlas / seal / gates-a, with
//! each copy's genuine divergences kept explicit (REPORT.md
//! D-A1..D-A8): exit-vs-return, extras-vs-unrecognized, `--`
//! handling, negative-number value rules, short-cluster help,
//! `--help=x`, empty-name `--=x`, required/choices/append/int.
//!
//! Use the `compat` modules (re-exported from the crate root) for
//! drop-in migration; they preserve each crate's exact types.

use crate::pytext::{py_repr_str_flavor, ReprFlavor};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Flavor {
    GatesB,
    Atlas,
    Seal,
    GatesA,
}

pub enum Resolution {
    Help,
    Opt(usize),
    Ambiguous(Vec<String>),
    Unknown,
}

/// Resolve a long-option name against `opts` (+ implicit --help)
/// with flavor-exact abbreviation/ambiguity rules.
pub fn resolve_long(name: &str, opts: &[&str], flavor: Flavor) -> Resolution {
    match flavor {
        Flavor::GatesB => {
            let mut candidates: Vec<Option<usize>> = Vec::new();
            if "help".starts_with(name) {
                candidates.push(None);
            }
            for (i, long) in opts.iter().enumerate() {
                if *long == name {
                    candidates = vec![Some(i)];
                    break;
                }
                if long.starts_with(name) {
                    candidates.push(Some(i));
                }
            }
            if name == "help" {
                candidates = vec![None];
            }
            match candidates.len() {
                0 => Resolution::Unknown,
                1 => match candidates[0] {
                    None => Resolution::Help,
                    Some(i) => Resolution::Opt(i),
                },
                _ => Resolution::Ambiguous(
                    candidates
                        .iter()
                        .map(|c| match c {
                            None => "--help".to_string(),
                            Some(i) => format!("--{}", opts[*i]),
                        })
                        .collect(),
                ),
            }
        }
        Flavor::Atlas => {
            if let Some(i) = opts.iter().position(|n| *n == name) {
                return Resolution::Opt(i);
            }
            if name == "help" {
                return Resolution::Help;
            }
            let cands: Vec<usize> = opts
                .iter()
                .enumerate()
                .filter(|(_, n)| n.starts_with(name))
                .map(|(i, _)| i)
                .collect();
            let help_cand = "help".starts_with(name) && !name.is_empty();
            if cands.len() == 1 && !help_cand {
                Resolution::Opt(cands[0])
            } else if cands.is_empty() && help_cand {
                Resolution::Help
            } else if cands.len() + help_cand as usize > 1 {
                let mut names = Vec::new();
                if help_cand {
                    names.push("--help".to_string());
                }
                names.extend(cands.iter().map(|i| format!("--{}", opts[*i])));
                Resolution::Ambiguous(names)
            } else {
                Resolution::Unknown
            }
        }
        Flavor::Seal => {
            let exact: Vec<usize> = opts
                .iter()
                .enumerate()
                .filter(|(_, n)| **n == name)
                .map(|(i, _)| i)
                .collect();
            let matches: Vec<usize> = if !exact.is_empty() {
                exact
            } else if name == "help" {
                vec![]
            } else {
                opts.iter()
                    .enumerate()
                    .filter(|(_, n)| n.starts_with(name))
                    .map(|(i, _)| i)
                    .collect()
            };
            if matches.is_empty() {
                if "help".starts_with(name) && !name.is_empty() {
                    let also = opts.iter().filter(|n| n.starts_with(name)).count();
                    if also == 0 {
                        return Resolution::Help;
                    }
                }
                Resolution::Unknown
            } else if matches.len() > 1 {
                Resolution::Ambiguous(matches.iter().map(|i| format!("--{}", opts[*i])).collect())
            } else {
                Resolution::Opt(matches[0])
            }
        }
        Flavor::GatesA => {
            let mut candidates: Vec<Option<usize>> = Vec::new();
            if "help".starts_with(name) && !name.is_empty() {
                candidates.push(None);
            }
            for (i, long) in opts.iter().enumerate() {
                if long.starts_with(name) && !name.is_empty() {
                    candidates.push(Some(i));
                }
            }
            let exact = name == "help" || opts.contains(&name);
            if exact {
                if name == "help" {
                    Resolution::Help
                } else {
                    Resolution::Opt(opts.iter().position(|n| *n == name).unwrap())
                }
            } else if candidates.len() == 1 {
                match candidates[0] {
                    None => Resolution::Help,
                    Some(i) => Resolution::Opt(i),
                }
            } else if candidates.len() > 1 {
                Resolution::Ambiguous(
                    candidates
                        .iter()
                        .map(|c| match c {
                            None => "--help".to_string(),
                            Some(i) => format!("--{}", opts[*i]),
                        })
                        .collect(),
                )
            } else {
                Resolution::Unknown
            }
        }
    }
}

pub fn is_negative_number_atlas(s: &str) -> bool {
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

pub fn is_negative_number_gates_a(s: &str) -> bool {
    let rest = match s.strip_prefix('-') {
        Some(r) if !r.is_empty() => r,
        _ => return false,
    };
    if rest.chars().all(|c| c.is_ascii_digit()) {
        return true;
    }
    if let Some((a, b)) = rest.split_once('.') {
        return a.chars().all(|c| c.is_ascii_digit())
            && !b.is_empty()
            && b.chars().all(|c| c.is_ascii_digit());
    }
    false
}

pub fn looks_like_option_seal(token: &str) -> bool {
    if token.len() < 2 || !token.starts_with('-') {
        return false;
    }
    let rest = &token[1..];
    let negative_number = {
        let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
        !digits.is_empty()
            && (digits.len() == rest.len()
                || (rest[digits.len()..].starts_with('.')
                    && rest[digits.len() + 1..].chars().all(|c| c.is_ascii_digit())
                    && rest.len() > digits.len() + 1))
            || (rest.starts_with('.')
                && rest.len() > 1
                && rest[1..].chars().all(|c| c.is_ascii_digit()))
    };
    !negative_number
}

/// May `next` be consumed as an option value, per flavor?
pub fn value_acceptable(next: &str, flavor: Flavor) -> bool {
    match flavor {
        Flavor::GatesB => !(next.starts_with('-') && next.len() > 1),
        Flavor::Atlas => !next.starts_with('-') || next == "-" || is_negative_number_atlas(next),
        Flavor::Seal => !looks_like_option_seal(next),
        Flavor::GatesA => !next.starts_with('-') || next == "-" || is_negative_number_gates_a(next),
    }
}

// ============================================================ gates-b
pub mod gates_b {
    use super::*;

    pub struct OptSpec {
        pub long: &'static str,
        pub metavar: Option<&'static str>,
        pub help: &'static str,
    }
    pub struct Spec {
        pub prog: &'static str,
        pub description: &'static str,
        pub positional: Option<(&'static str, &'static str)>,
        pub options: &'static [OptSpec],
    }
    pub struct Parsed {
        pub positional: Option<String>,
        pub values: Vec<(&'static str, Option<String>)>,
    }
    impl Parsed {
        pub fn flag(&self, long: &str) -> bool {
            self.values.iter().any(|(n, _)| *n == long)
        }
        pub fn value(&self, long: &str) -> Option<&str> {
            self.values
                .iter()
                .rev()
                .find(|(n, _)| *n == long)
                .and_then(|(_, v)| v.as_deref())
        }
    }
    pub enum ParseOutcome {
        Ok(Parsed),
        Help,
        Error,
    }

    fn width() -> usize {
        std::env::var("COLUMNS")
            .ok()
            .and_then(|v| v.parse::<usize>().ok())
            .filter(|n| *n > 0)
            .unwrap_or(80)
            .saturating_sub(2)
            .max(11)
    }

    fn wrap(text: &str, width: usize, first_indent: &str, rest_indent: &str) -> Vec<String> {
        let mut chunks: Vec<(bool, String)> = Vec::new();
        for word in text.split_whitespace() {
            let mut start = 0;
            let bytes: Vec<char> = word.chars().collect();
            let mut first_piece = true;
            for i in 0..bytes.len() {
                if bytes[i] == '-' && i + 1 < bytes.len() {
                    chunks.push((
                        first_piece && !chunks.is_empty(),
                        bytes[start..=i].iter().collect(),
                    ));
                    first_piece = false;
                    start = i + 1;
                }
            }
            chunks.push((
                first_piece && !chunks.is_empty(),
                bytes[start..].iter().collect(),
            ));
        }
        let mut lines = Vec::new();
        let mut indent = first_indent.to_string();
        let mut line = indent.clone();
        let mut line_has_text = false;
        for (space_before, chunk) in chunks {
            let sep = if line_has_text && space_before { 1 } else { 0 };
            if line_has_text && line.chars().count() + sep + chunk.chars().count() > width {
                lines.push(line);
                indent = rest_indent.to_string();
                line = indent.clone();
                line_has_text = false;
            }
            if line_has_text && space_before {
                line.push(' ');
            }
            line.push_str(&chunk);
            line_has_text = true;
        }
        if line_has_text || lines.is_empty() {
            lines.push(line);
        }
        lines
    }

    fn usage_lines(spec: &Spec) -> Vec<String> {
        let w = width();
        let mut parts: Vec<String> = vec!["[-h]".to_string()];
        for opt in spec.options {
            parts.push(match opt.metavar {
                Some(m) => format!("[--{} {m}]", opt.long),
                None => format!("[--{}]", opt.long),
            });
        }
        if let Some((name, _)) = spec.positional {
            parts.push(format!("[{name}]"));
        }
        let prefix = "usage: ";
        let first = format!("{prefix}{}", spec.prog);
        let indent_len = if first.chars().count() as f64 > 0.75 * w as f64 {
            prefix.len()
        } else {
            first.chars().count()
        };
        let indent = " ".repeat(indent_len);
        let mut lines = Vec::new();
        let mut line = first;
        let mut has_part = false;
        for part in parts {
            if line.chars().count() + 1 + part.chars().count() > w
                && (has_part || indent_len == prefix.len())
            {
                lines.push(line);
                line = indent.clone();
            }
            line.push(' ');
            line.push_str(&part);
            has_part = true;
        }
        lines.push(line);
        lines
    }

    fn invocation(opt: &OptSpec) -> String {
        match opt.metavar {
            Some(m) => format!("--{} {m}", opt.long),
            None => format!("--{}", opt.long),
        }
    }

    pub fn help_text(spec: &Spec) -> String {
        let w = width();
        let mut out: Vec<String> = usage_lines(spec);
        out.push(String::new());
        out.extend(wrap(spec.description, w, "", ""));
        let max_help_position = 24usize.min((w.saturating_sub(20)).max(4));
        let mut invocations: Vec<String> = vec!["-h, --help".to_string()];
        invocations.extend(spec.options.iter().map(invocation));
        if let Some((name, _)) = spec.positional {
            invocations.push(name.to_string());
        }
        let action_max = invocations
            .iter()
            .map(|s| s.chars().count() + 2)
            .max()
            .unwrap_or(0);
        let help_position = (action_max + 2).min(max_help_position);
        let format_action = |inv: &str, help: &str, out: &mut Vec<String>| {
            if help.is_empty() {
                out.push(format!("  {inv}"));
                return;
            }
            let help_lines = wrap(
                help,
                w,
                &" ".repeat(help_position),
                &" ".repeat(help_position),
            );
            if inv.chars().count() + 2 + 2 <= help_position {
                let mut first = format!("  {inv}");
                while first.chars().count() < help_position {
                    first.push(' ');
                }
                first.push_str(help_lines[0].trim_start());
                out.push(first);
                out.extend(help_lines.into_iter().skip(1));
            } else {
                out.push(format!("  {inv}"));
                out.extend(help_lines);
            }
        };
        if let Some((name, help)) = spec.positional {
            out.push(String::new());
            out.push("positional arguments:".to_string());
            format_action(name, help, &mut out);
        }
        out.push(String::new());
        out.push("options:".to_string());
        format_action("-h, --help", "show this help message and exit", &mut out);
        for opt in spec.options {
            format_action(&invocation(opt), opt.help, &mut out);
        }
        out.join("\n") + "\n"
    }

    fn error_exit(spec: &Spec, message: &str) -> ParseOutcome {
        for line in usage_lines(spec) {
            eprintln!("{line}");
        }
        eprintln!("{}: error: {message}", spec.prog);
        ParseOutcome::Error
    }

    pub fn parse(spec: &Spec, argv: &[String]) -> ParseOutcome {
        let opts: Vec<&str> = spec.options.iter().map(|o| o.long).collect();
        let mut parsed = Parsed {
            positional: None,
            values: Vec::new(),
        };
        let mut unrecognized: Vec<String> = Vec::new();
        let mut only_positional = false;
        let mut i = 0;
        while i < argv.len() {
            let arg = &argv[i];
            i += 1;
            if only_positional || arg == "-" || !arg.starts_with('-') {
                if spec.positional.is_some() && parsed.positional.is_none() {
                    parsed.positional = Some(arg.clone());
                } else {
                    unrecognized.push(arg.clone());
                }
                continue;
            }
            if arg == "--" {
                only_positional = true;
                continue;
            }
            if let Some(long) = arg.strip_prefix("--") {
                let (name, explicit) = match long.split_once('=') {
                    Some((n, v)) => (n, Some(v.to_string())),
                    None => (long, None),
                };
                match resolve_long(name, &opts, Flavor::GatesB) {
                    Resolution::Unknown => unrecognized.push(arg.clone()),
                    Resolution::Help => {
                        if let Some(v) = explicit {
                            return error_exit(
                                spec,
                                &format!("argument -h/--help: ignored explicit argument '{v}'"),
                            );
                        }
                        print!("{}", help_text(spec));
                        return ParseOutcome::Help;
                    }
                    Resolution::Opt(idx) => {
                        let opt = &spec.options[idx];
                        match opt.metavar {
                            None => {
                                if let Some(v) = explicit {
                                    return error_exit(
                                        spec,
                                        &format!(
                                            "argument --{}: ignored explicit argument '{v}'",
                                            opt.long
                                        ),
                                    );
                                }
                                parsed.values.push((opt.long, None));
                            }
                            Some(_) => {
                                let value = if let Some(v) = explicit {
                                    Some(v)
                                } else if i < argv.len()
                                    && value_acceptable(&argv[i], Flavor::GatesB)
                                {
                                    let v = argv[i].clone();
                                    i += 1;
                                    Some(v)
                                } else {
                                    None
                                };
                                match value {
                                    Some(v) => parsed.values.push((opt.long, Some(v))),
                                    None => {
                                        return error_exit(
                                            spec,
                                            &format!(
                                                "argument --{}: expected one argument",
                                                opt.long
                                            ),
                                        );
                                    }
                                }
                            }
                        }
                    }
                    Resolution::Ambiguous(names) => {
                        return error_exit(
                            spec,
                            &format!(
                                "ambiguous option: --{name} could match {}",
                                names.join(", ")
                            ),
                        );
                    }
                }
                continue;
            }
            let cluster = &arg[1..];
            if cluster.starts_with('h') {
                print!("{}", help_text(spec));
                return ParseOutcome::Help;
            }
            unrecognized.push(arg.clone());
        }
        if !unrecognized.is_empty() {
            return error_exit(
                spec,
                &format!("unrecognized arguments: {}", unrecognized.join(" ")),
            );
        }
        ParseOutcome::Ok(parsed)
    }
}

// ============================================================== atlas
pub mod atlas {
    use super::*;
    use std::collections::HashMap;

    #[derive(Clone, Copy, PartialEq)]
    pub enum Kind {
        Flag,
        Str,
        Int,
    }
    pub struct Spec {
        pub prog: &'static str,
        pub usage: &'static str,
        pub help: &'static str,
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
        let opts: Vec<&str> = spec.opts.iter().map(|(n, _)| *n).collect();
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
                let (opt_name, kind) = match resolve_long(&name, &opts, Flavor::Atlas) {
                    Resolution::Help => {
                        println!("{}", spec.help);
                        std::process::exit(0);
                    }
                    Resolution::Opt(idx) => (spec.opts[idx].0, spec.opts[idx].1),
                    Resolution::Ambiguous(names) => fail(
                        spec,
                        format!(
                            "ambiguous option: --{name} could match {}",
                            names.join(", ")
                        ),
                    ),
                    Resolution::Unknown => {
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
                                    py_repr_str_flavor(&v, ReprFlavor::Lenient)
                                ),
                            );
                        }
                        out.flags.insert(opt_name.to_string(), true);
                    }
                    Kind::Str | Kind::Int => {
                        let val = if let Some(v) = inline_val {
                            v
                        } else if i < argv.len() && value_acceptable(&argv[i], Flavor::Atlas) {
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
                                        py_repr_str_flavor(&val, ReprFlavor::Lenient)
                                    ),
                                ),
                            }
                        } else {
                            out.strs.insert(opt_name.to_string(), Some(val));
                        }
                    }
                }
            } else if arg.starts_with('-') && arg.len() > 1 && !is_negative_number_atlas(arg) {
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

    pub fn parse_py_int(s: &str) -> Option<i64> {
        crate::pytext::py_int_flavor(s, false)
    }
}

// =============================================================== seal
pub mod seal {
    use super::*;
    use std::collections::HashMap;

    #[derive(Clone, Copy, PartialEq)]
    pub enum Action {
        Store,
        Append,
        Flag,
    }
    pub struct Opt {
        pub long: &'static str,
        pub action: Action,
        pub required: bool,
        pub choices: Option<&'static [&'static str]>,
    }
    impl Opt {
        pub const fn store(long: &'static str) -> Opt {
            Opt {
                long,
                action: Action::Store,
                required: false,
                choices: None,
            }
        }
        pub const fn required(long: &'static str) -> Opt {
            Opt {
                long,
                action: Action::Store,
                required: true,
                choices: None,
            }
        }
        pub const fn append(long: &'static str, required: bool) -> Opt {
            Opt {
                long,
                action: Action::Append,
                required,
                choices: None,
            }
        }
        pub const fn flag(long: &'static str) -> Opt {
            Opt {
                long,
                action: Action::Flag,
                required: false,
                choices: None,
            }
        }
        pub const fn choice(long: &'static str, choices: &'static [&'static str]) -> Opt {
            Opt {
                long,
                action: Action::Store,
                required: true,
                choices: Some(choices),
            }
        }
    }
    #[derive(Default)]
    pub struct Parsed {
        pub values: HashMap<&'static str, String>,
        pub lists: HashMap<&'static str, Vec<String>>,
        pub flags: Vec<&'static str>,
        pub extras: Vec<String>,
    }
    impl Parsed {
        pub fn get(&self, long: &str) -> Option<&str> {
            self.values.get(long).map(String::as_str)
        }
        pub fn flag(&self, long: &str) -> bool {
            self.flags.contains(&long)
        }
    }
    pub enum ParseOutcome {
        Ok(Parsed),
        Help,
        Error,
    }

    fn usage_of(help: &str) -> String {
        let mut lines = Vec::new();
        for line in help.lines() {
            if line.is_empty() {
                break;
            }
            lines.push(line);
        }
        lines.join("\n")
    }
    pub fn error_exit(help: &str, prog: &str, message: &str) -> ParseOutcome {
        eprintln!("{}\n{prog}: error: {message}", usage_of(help));
        ParseOutcome::Error
    }

    pub fn parse(args: &[String], opts: &[Opt], help: &str, prog: &str) -> ParseOutcome {
        let names: Vec<&str> = opts.iter().map(|o| o.long).collect();
        let mut parsed = Parsed::default();
        let mut i = 0;
        let mut only_positional = false;
        while i < args.len() {
            let token = &args[i];
            i += 1;
            if only_positional {
                parsed.extras.push(token.clone());
                continue;
            }
            if token == "--" {
                only_positional = true;
                continue;
            }
            if token == "-h"
                || token == "--help"
                || token == "--hel"
                || token == "--he"
                || token == "--h"
            {
                print!("{help}");
                return ParseOutcome::Help;
            }
            if !token.starts_with("--") {
                if looks_like_option_seal(token) && token[1..].starts_with('h') {
                    print!("{help}");
                    return ParseOutcome::Help;
                }
                parsed.extras.push(token.clone());
                continue;
            }
            let body = &token[2..];
            let (name, explicit) = match body.split_once('=') {
                Some((name, value)) => (name, Some(value.to_string())),
                None => (body, None),
            };
            let idx = match resolve_long(name, &names, Flavor::Seal) {
                Resolution::Help => {
                    print!("{help}");
                    return ParseOutcome::Help;
                }
                Resolution::Unknown => {
                    parsed.extras.push(token.clone());
                    continue;
                }
                Resolution::Ambiguous(names) => {
                    return error_exit(
                        help,
                        prog,
                        &format!(
                            "ambiguous option: --{name} could match {}",
                            names.join(", ")
                        ),
                    );
                }
                Resolution::Opt(idx) => idx,
            };
            let opt = &opts[idx];
            match opt.action {
                Action::Flag => {
                    if let Some(value) = explicit {
                        return error_exit(
                            help,
                            prog,
                            &format!(
                                "argument --{}: ignored explicit argument {}",
                                opt.long,
                                py_repr_str_flavor(&value, ReprFlavor::Seal)
                            ),
                        );
                    }
                    parsed.flags.push(opt.long);
                }
                Action::Store | Action::Append => {
                    let value = match explicit {
                        Some(value) => value,
                        None => {
                            if i >= args.len() || !value_acceptable(&args[i], Flavor::Seal) {
                                return error_exit(
                                    help,
                                    prog,
                                    &format!("argument --{}: expected one argument", opt.long),
                                );
                            }
                            let value = args[i].clone();
                            i += 1;
                            value
                        }
                    };
                    if let Some(choices) = opt.choices {
                        if !choices.contains(&value.as_str()) {
                            let listed: Vec<String> = choices
                                .iter()
                                .map(|c| py_repr_str_flavor(c, ReprFlavor::Seal))
                                .collect();
                            return error_exit(
                                help,
                                prog,
                                &format!(
                                    "argument --{}: invalid choice: {} (choose from {})",
                                    opt.long,
                                    py_repr_str_flavor(&value, ReprFlavor::Seal),
                                    listed.join(", ")
                                ),
                            );
                        }
                    }
                    if opt.action == Action::Append {
                        parsed.lists.entry(opt.long).or_default().push(value);
                    } else {
                        parsed.values.insert(opt.long, value);
                    }
                }
            }
        }
        let missing: Vec<String> = opts
            .iter()
            .filter(|o| o.required)
            .filter(|o| match o.action {
                Action::Append => !parsed.lists.contains_key(o.long),
                _ => !parsed.values.contains_key(o.long),
            })
            .map(|o| format!("--{}", o.long))
            .collect();
        if !missing.is_empty() {
            return error_exit(
                help,
                prog,
                &format!(
                    "the following arguments are required: {}",
                    missing.join(", ")
                ),
            );
        }
        ParseOutcome::Ok(parsed)
    }
}

// ============================================================ gates-a
pub mod gates_a {
    use super::*;

    pub struct OptSpec {
        pub long: &'static str,
        pub takes_value: bool,
    }
    pub enum ParseOutcome {
        Help,
        Error(String),
        Ok(Vec<(String, Option<String>)>),
    }

    pub fn parse_args(
        prog: &str,
        usage_args: &str,
        specs: &[OptSpec],
        argv: &[String],
    ) -> ParseOutcome {
        let opts: Vec<&str> = specs.iter().map(|s| s.long).collect();
        let usage = format!("usage: {} {}\n", prog, usage_args);
        let err = |msg: String| ParseOutcome::Error(format!("{}{}: error: {}\n", usage, prog, msg));
        let mut found: Vec<(String, Option<String>)> = Vec::new();
        let mut unrecognized: Vec<String> = Vec::new();
        let mut i = 0usize;
        while i < argv.len() {
            let arg = &argv[i];
            i += 1;
            if arg == "--" {
                if i < argv.len() {
                    unrecognized.push("--".to_string());
                    unrecognized.extend(argv[i..].iter().cloned());
                }
                break;
            }
            if let Some(long) = arg.strip_prefix("--") {
                let (name, inline_val) = match long.split_once('=') {
                    Some((n, v)) => (n, Some(v.to_string())),
                    None => (long, None),
                };
                match resolve_long(name, &opts, Flavor::GatesA) {
                    Resolution::Unknown => unrecognized.push(arg.clone()),
                    Resolution::Help => {
                        if let Some(v) = inline_val {
                            return err(format!(
                                "argument -h/--help: ignored explicit argument {}",
                                py_repr_str_flavor(&v, ReprFlavor::Lenient)
                            ));
                        }
                        return ParseOutcome::Help;
                    }
                    Resolution::Ambiguous(names) => {
                        return err(format!(
                            "ambiguous option: --{} could match {}",
                            name,
                            names.join(", ")
                        ));
                    }
                    Resolution::Opt(idx) => {
                        let spec = &specs[idx];
                        if spec.takes_value {
                            let value = if let Some(v) = inline_val {
                                v
                            } else if i < argv.len() && value_acceptable(&argv[i], Flavor::GatesA) {
                                let v = argv[i].clone();
                                i += 1;
                                v
                            } else {
                                return err(format!(
                                    "argument --{}: expected one argument",
                                    spec.long
                                ));
                            };
                            found.push((spec.long.to_string(), Some(value)));
                        } else {
                            if let Some(v) = inline_val {
                                return err(format!(
                                    "argument --{}: ignored explicit argument {}",
                                    spec.long,
                                    py_repr_str_flavor(&v, ReprFlavor::Lenient)
                                ));
                            }
                            found.push((spec.long.to_string(), None));
                        }
                    }
                }
            } else if arg.starts_with('-') && arg.len() > 1 && !is_negative_number_gates_a(arg) {
                let mut bad = false;
                let mut help = false;
                for ch in arg[1..].chars() {
                    if ch == 'h' && !bad {
                        help = true;
                        break;
                    }
                    bad = true;
                }
                if help {
                    return ParseOutcome::Help;
                }
                unrecognized.push(arg.clone());
            } else {
                unrecognized.push(arg.clone());
            }
        }
        if !unrecognized.is_empty() {
            return err(format!(
                "unrecognized arguments: {}",
                unrecognized.join(" ")
            ));
        }
        ParseOutcome::Ok(found)
    }
}
