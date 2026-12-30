//! Atlas self-binding gate (Mohamed's triple binding applied to Atlas
//! itself, integrated into the product 2026-12-27).
//!
//! Denominator, declared explicitly (38 named segments, locked
//! 2026-12-30, denominator lock v3 CI-repair expansion, obligations
//! lock v4; supersedes the 36-segment denominator lock v2): the 35
//! segments of crate `mizan-atlas-tools` in
//! `proof-map/proof-map.json`, the two `reproduce_atlas` segments
//! in `mizan-small-tools` (items 36-37), and this gate segment itself
//! (`crates/mizan-gates-a/src/bin/check_atlas_selfbind.rs`,
//! denominator item 38 of 38), bound to the same standard. Its
//! expected fingerprint lives outside this file (proof-map,
//! registry, explanation, Lean), so self-binding has no
//! fixed-point problem and no in-file self-hash constant. The
//! other `mizan-gates-a` segments are enumerated in
//! `OUTSIDE_DENOMINATOR`; every other crate's segments are outside
//! this denominator by declaration (38 named segments only, of
//! 238 proof-map entries at expansion lock time).
//!
//! What is bound, per segment: source SHA-256, proof-card SHA-256,
//! correspondence level, proof-map Lean link, contract text
//! (pre/post/effects/panic/gap, hash-bound), the extracted item list
//! (see `SCOPE`), a deterministic explanation listing every extracted
//! item, and a Lean theorem in `lean/AtlasSelfBind.lean` stating the
//! model-level `Valid` predicate for exactly those values.
//!
//! Honest scope, inseparable from any count this gate prints:
//! model-level binding plus sampled behavioral obligations plus a
//! local hash-chain anchor. It proves the registry, explanation,
//! Lean statement and current source/card fingerprints agree, that
//! at least 282 registered behavioral obligations (at least 4 per
//! segment, at least 8 in each segment with at least 50 extracted
//! fn, distinct target fn at least 130 of the extracted-fn total,
//! each with a named planted fault whose find-string occurs
//! exactly once in the code under test) are mapped to real tests, and that the bound artifact set matches the latest entry
//! of the append-only anchor chain in
//! `proof-map/atlas-anchor.json`. It does NOT prove the Rust code
//! correct, does NOT prove Rust = Lean execution equivalence, and
//! obligations are sampled executable checks, not completeness.
//! The anchor detects a coordinated rewrite of the bound set only
//! while the anchor file itself is intact; rewriting the anchor
//! file too is detected only once an anchor root is published
//! outside the repo, which is a pending decision for Mohamed (no
//! key is generated in his identity; see
//! `crates/mizan-gates-a/atlas-anchor-design.md`).
//!
//! Modes: default verifies byte-for-byte against deterministic
//! regeneration from the live product tree and verifies the anchor
//! chain (fail-closed on drift, missing or tampered anchor);
//! `--anchor-check` runs the same verification; `--write`
//! regenerates the three bound artifacts
//! (`proof-map/atlas-selfbind-registry.json`,
//! `proof-map/ATLAS-SELFBIND-EXPLANATION.md`,
//! `lean/AtlasSelfBind.lean`) and never writes the anchor file, so
//! a regenerated tree fails verification until the deliberate,
//! visible `--anchor-append` act chains the new root.
//! Regeneration never edits the proof-map: classification stays a
//! reviewed human act, and verify fails until the proof-map itself
//! declares the Lean link.

use mizan_gates_a::gate_root;
use mizan_tools_shared::hash::sha256_hex;
use mizan_tools_shared::json::{dumps, parse, Value};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

const LEAN_FILE: &str = "AtlasSelfBind.lean";
const REGISTRY_REL: &str = "proof-map/atlas-selfbind-registry.json";
const EXPLANATION_REL: &str = "proof-map/ATLAS-SELFBIND-EXPLANATION.md";
const LEAN_REL: &str = "lean/AtlasSelfBind.lean";
const ANCHOR_REL: &str = "proof-map/atlas-anchor.json";
const OBLIGATIONS_REL: &str = "crates/mizan-gates-a/atlas-obligations.json";
const ANCHOR_SCHEMA: &str = "atlas-anchor/1";
/// Canonical anchor note, pinned exact (repair2 H3): the top-level
/// `note` in atlas-anchor.json must equal this text byte-for-byte;
/// a forged or missing note refuses fail-closed. The note is not
/// part of any entry root, so pinning it changes no seq1-9 root and
/// rewrites no history; it only stops a false external-publication
/// claim riding in unchecked file text.
const ANCHOR_NOTE: &str = "Append-only hash chain over the Atlas \
self-binding bound set (named segments; the denominator size is bound \
per entry in its segments field and root, so historical entries keep \
the denominator size of their time). --write never writes this \
file; --anchor-append is the deliberate rebind act. external_anchor null = \
chained locally, not yet published outside the repo (pending Mohamed \
decision; no key generated in his identity). Rewriting this file too is \
detected only once a root exists outside the repo.";
/// The pre-expansion canonical note (seq1-10, 26-segment
/// denominator). Accepted as an exact historical string so the
/// rung10 expansion can append seq11 without rewriting history;
/// any other note still refuses. `--anchor-append` writes the
/// current `ANCHOR_NOTE`.
const LEGACY_ANCHOR_NOTE: &str = "Append-only hash chain over the Atlas \
self-binding bound set (26 named segments). --write never writes this \
file; --anchor-append is the deliberate rebind act. external_anchor null = \
chained locally, not yet published outside the repo (pending Mohamed \
decision; no key generated in his identity). Rewriting this file too is \
detected only once a root exists outside the repo.";
const OBLIGATIONS_SCHEMA: &str = "atlas-obligations/1";
const GENESIS_PREV: &str = "0000000000000000000000000000000000000000000000000000000000000000";
/// Locked denominator (2026-12-30, denominator lock v3 CI-repair
/// expansion; obligations lock v4): 35
/// `mizan-atlas-tools` segments (items 1-35; fragment12 and
/// depth16 targets added explicitly) plus the 2 `reproduce_atlas`
/// segments in `mizan-small-tools` (items 36-37) plus this gate segment in
/// `mizan-gates-a` (item 38), named explicitly so the denominator
/// cannot drift or shrink silently. Any `mizan-atlas-tools`
/// proof-map segment not named here fails the gate, as does any
/// `mizan-gates-a` segment neither named here nor enumerated in
/// `OUTSIDE_DENOMINATOR`; renaming/removing a named segment fails.
const DENOMINATOR: [&str; 38] = [
    "crates/mizan-atlas-tools/src/argparse.rs",
    "crates/mizan-atlas-tools/src/atlas_contract.rs",
    "crates/mizan-atlas-tools/src/atlas_gate.rs",
    "crates/mizan-atlas-tools/src/atlas_graph.rs",
    "crates/mizan-atlas-tools/src/atlas_impact.rs",
    "crates/mizan-atlas-tools/src/atlas_items.rs",
    "crates/mizan-atlas-tools/src/atlas_modes.rs",
    "crates/mizan-atlas-tools/src/atlas_premise.rs",
    "crates/mizan-atlas-tools/src/atlas_repair.rs",
    "crates/mizan-atlas-tools/src/atlas_toml.rs",
    "crates/mizan-atlas-tools/src/atlas_write.rs",
    "crates/mizan-atlas-tools/src/bin/atlas_remote_diff.rs",
    "crates/mizan-atlas-tools/src/bin/code_atlas.rs",
    "crates/mizan-atlas-tools/src/bin/gen_code_map.rs",
    "crates/mizan-atlas-tools/src/globmatch.rs",
    "crates/mizan-atlas-tools/src/hash.rs",
    "crates/mizan-atlas-tools/src/json.rs",
    "crates/mizan-atlas-tools/src/lib.rs",
    "crates/mizan-atlas-tools/src/py.rs",
    "crates/mizan-atlas-tools/src/toml.rs",
    "crates/mizan-atlas-tools/tests/atlas_cli.rs",
    "crates/mizan-atlas-tools/tests/atlas_repair.rs",
    "crates/mizan-atlas-tools/tests/ported_atlas_remote_diff.rs",
    "crates/mizan-atlas-tools/src/atlas_general_gate.rs",
    "crates/mizan-atlas-tools/src/bin/atlas_general_gate.rs",
    "crates/mizan-atlas-tools/tests/atlas_behavioral_binding.rs",
    "crates/mizan-atlas-tools/tests/atlas_general_gate_cli.rs",
    "crates/mizan-atlas-tools/tests/atlas_general_gate_oracle.rs",
    "crates/mizan-atlas-tools/tests/atlas_obligations.rs",
    "crates/mizan-atlas-tools/tests/atlas_obligations_lib.rs",
    "crates/mizan-atlas-tools/tests/atlas_obligations_rung2.rs",
    "crates/mizan-atlas-tools/tests/atlas_partition_binding.rs",
    "crates/mizan-atlas-tools/tests/atlas_scoped_binding.rs",
    "crates/mizan-atlas-tools/src/atlas_fragment12.rs",
    "crates/mizan-atlas-tools/tests/atlas_depth16_targets.rs",
    "crates/mizan-small-tools/src/reproduce_atlas.rs",
    "crates/mizan-small-tools/src/bin/reproduce_atlas.rs",
    "crates/mizan-gates-a/src/bin/check_atlas_selfbind.rs",
];
/// The other `mizan-gates-a` segments, enumerated so the residual
/// inside the gate's own crate is a list, not prose. Segments of
/// every other crate are outside this denominator by declaration;
/// the denominator is the 38 named segments only.
const OUTSIDE_DENOMINATOR: [&str; 13] = [
    "crates/mizan-gates-a/src/axiom_gate.rs",
    "crates/mizan-gates-a/src/bin/atlas_snapshot_bind.rs",
    "crates/mizan-gates-a/src/bin/check_axiom_gate.rs",
    "crates/mizan-gates-a/src/bin/check_organization.rs",
    "crates/mizan-gates-a/src/bin/check_proof_map.rs",
    "crates/mizan-gates-a/src/lib.rs",
    "crates/mizan-gates-a/tests/atlas_obligations.rs",
    "crates/mizan-gates-a/tests/atlas_snapshot_bind.rs",
    "crates/mizan-gates-a/tests/atlas_obligations_rung2.rs",
    "crates/mizan-gates-a/tests/axiom_gate.rs",
    "crates/mizan-gates-a/tests/denominator_lock.rs",
    "crates/mizan-gates-a/tests/ported_check_organization.rs",
    "crates/mizan-gates-a/tests/silent_green.rs",
];
const OUTSIDE_NOTE: &str = "the gate segment \
crates/mizan-gates-a/src/bin/check_atlas_selfbind.rs was outside the \
denominator before 2026-12-28 and is inside it now (denominator item 38 \
of 38), bound to the same standard; the two reproduce_atlas segments in \
mizan-small-tools are denominator items 36-37 of 38. Declared residual: \
the 13 other mizan-gates-a segments listed in outside_denominator, and \
every segment of every other crate, are outside this denominator by \
declaration; this binding covers the 38 named segments only, not the \
whole proof-map.";
const SCOPE: &str = "line-anchored syntactic extraction, leading \
whitespace trimmed per line (trim_start), so indented items, including \
methods inside impl/trait blocks, ARE counted when the trimmed line \
shape matches: optional pub/pub(..) (a pub/pub(..) may also appear \
among the qualifiers), then qualifiers \
(default/async/unsafe/const/extern) in any order -- const is a \
qualifier only when the next word is a qualifier, pub, or an item \
kind (fn/struct/enum/trait/type/static/mod/union), otherwise const \
is itself the item kind (const NAME) -- then one of \
fn/struct/enum/trait/type/const/static/mod/union plus its name \
(static mut NAME is recorded as static:NAME; mut is not the name), \
or a macro_rules! definition with or without a preceding \
pub/pub(..), recorded with the `macro:` prefix plus \
its name; source order, duplicates kept; the fn subset must equal \
the proof-map functions count per segment. Excluded and not claimed \
covered: use/re-export lines, impl headers themselves (not extracted \
items; a trait declaration line is extracted as trait:name), \
closures, macro invocations and macro-generated items, and items \
whose kind and name do not appear at the start of the trimmed line \
after the optional visibility and qualifiers above. Lines inside \
comments/strings matching the shape ARE counted (declared extractor \
option A, 2026-12-28; the scope is syntactic, not elaborator-based, \
so a string-continuation line whose trimmed text matches the shape \
is counted as a phantom item, bound as extracted, not claimed real; \
rung8 phantom inventory over the then-26 segments found exactly 4 such \
items and all 4 were removed by reflowing the string literals with \
byte-identical string content, leaving 0 known phantoms in those 26; \
the 10 rung10 expansion segments had that phantom inventory at rung11: 5 phantoms found (1 fn in atlas_general_gate, 4 non-fn in atlas_general_gate_oracle) and all 5 removed by reflowing the string literals with byte-identical string content, leaving 0 known phantoms in the prior 36). \
Residual shapes, exact behaviour, pinned by unit tests in this gate \
and in check_proof_map count_functions, which implements the same \
fn-shape definition so the two counters agree on every probe: a \
name on the next line after the fn keyword is not counted; a \
digit-led name (fn 123) is not counted; a non-ASCII name is \
truncated at the first non-ASCII character (fn cafe-with-acute is \
recorded with the ASCII prefix only, and a name starting non-ASCII \
is not counted); a raw identifier is recorded as its first ASCII \
word (fn r#match is recorded as fn:r). Repair2 shapes, exact \
behaviour, pinned in both bins: a const before an extern, \
default, const, pub or kind word counts the following item with \
no bogus const:* item and no missed fn (the const-extern, \
const-default, const-const and const-pub fn shapes record \
fn:name; the const-trait shape records trait:T); the static-mut \
shapes record static:NAME with the real name; the pub-macro_rules \
shape records macro:NAME. Names are ASCII identifier prefixes \
only, not full Rust identifiers";
const CLAIM_SCOPE: &str = "Model-level binding plus sampled behavioral \
obligations plus local hash-chain anchor, for the 38 named segments \
only: source+card fingerprints, contract text, extracted-item list, \
deterministic explanation and Lean Valid statement agree; at least 282 \
registered behavioral obligations (at least 4 per segment, at least 8 \
in each segment with at least 50 extracted fn, distinct target fn at \
least 130 of the extracted-fn total, each with a named planted fault) \
are mapped to executable tests, which are sampled \
checks, not Rust=Lean execution proof, not code correctness, not \
completeness over the extracted-fn denominator; the append-only anchor \
chain in proof-map/atlas-anchor.json (outside the --write regeneration \
path) detects a coordinated rewrite of the bound set while the anchor \
file is intact, and rewriting the anchor file too is detected only \
once an anchor root is published outside the repo (pending Mohamed \
decision; no key generated in his identity).";
const PRE: &str = "Caller supplies inputs in the shapes this segment's public \
interface accepts; no stronger precondition is proven here.";
const GENERAL_THEOREMS: [&str; 19] = [
    "tamper_hash_invalid",
    "borrowed_theorem_invalid",
    "missing_item_invalid",
    "extra_explanation_item_invalid",
    "empty_pre_invalid",
    "empty_post_invalid",
    "empty_effects_invalid",
    "empty_panic_invalid",
    "empty_gap_invalid",
    "fn_count_mismatch_invalid",
    "item_count_mismatch_invalid",
    "unbound_proof_map_invalid",
    "obligation_count_zero_invalid",
    "coordinated_rewrite_rebinds",
    "valid_does_not_imply_code_correctness",
    "valid_does_not_imply_rust_eq_lean",
    "valid_does_not_imply_explanation_true",
    "valid_does_not_imply_obligations_pass",
    "theorem_names_nodup",
];
const TAIL_THEOREMS: [&str; 4] = [
    "segments_nodup",
    "segment_count",
    "total_fn_count",
    "total_item_count",
];

#[derive(Clone, Debug)]
struct Seg {
    segment: String,
    source: String,
    card: String,
    crate_name: String,
    level: String,
    proof_map_lean: Vec<String>,
    sha256: String,
    card_sha256: String,
    lines: usize,
    items: Vec<String>,
    fn_count: usize,
    contract: Vec<(String, String)>,
    contract_sha256: String,
    lean_theorem: String,
    explanation: String,
    obligation_count: usize,
}

fn slug(source: &str) -> String {
    // Atlas-tools slugs keep their historical form; other crates keep
    // the crate name in the slug so e.g. the two reproduce_atlas
    // segments get distinct slugs that cannot collide with the 33.
    let s = source
        .strip_prefix("crates/mizan-atlas-tools/")
        .or_else(|| source.strip_prefix("crates/"))
        .unwrap_or(source)
        .replace('/', "_")
        .trim_end_matches(".rs")
        .to_string();
    s.chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect()
}

fn is_ident_start(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_'
}
fn is_ident(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

/// Split off a leading identifier/keyword; returns (word, rest).
fn take_word(s: &str) -> Option<(&str, &str)> {
    let s = s.trim_start();
    let mut end = 0;
    for (i, c) in s.char_indices() {
        if i == 0 {
            if !is_ident_start(c) {
                return None;
            }
        } else if !is_ident(c) {
            break;
        }
        end = i + c.len_utf8();
    }
    if end == 0 {
        None
    } else {
        Some((&s[..end], &s[end..]))
    }
}

/// Extract one item from a single line, per the declared `SCOPE`.
fn extract_line(line: &str) -> Option<String> {
    let mut s = line.trim_start();
    if let Some(rest) = s.strip_prefix("macro_rules!") {
        let (name, _) = take_word(rest)?;
        return Some(format!("macro:{name}"));
    }
    // Optional visibility: pub or pub(crate) / pub(super) / pub(in ..).
    if let Some((w, rest)) = take_word(s) {
        if w == "pub" {
            let r = rest.trim_start();
            if let Some(inner) = r.strip_prefix('(') {
                let close = inner.find(')')?;
                s = inner[close + 1..].trim_start();
            } else {
                s = r;
            }
        }
    }
    // Qualifiers in any order, pub/pub(..) included (repair2: const
    // pub fn, async pub fn). `const` is a qualifier only when what
    // follows is a qualifier, pub, or an item kind (repair2: const
    // extern/default/const fn and const trait no longer emit a bogus
    // const:* item or miss the fn); otherwise it is the item kind
    // itself (const NAME).
    loop {
        let (w, rest) = take_word(s)?;
        match w {
            "default" | "async" | "unsafe" => s = rest.trim_start(),
            "pub" => {
                let r = rest.trim_start();
                if let Some(inner) = r.strip_prefix('(') {
                    let close = inner.find(')')?;
                    s = inner[close + 1..].trim_start();
                } else {
                    s = r;
                }
            }
            "extern" => {
                let r = rest.trim_start();
                if let Some(q) = r.strip_prefix('"') {
                    let close = q.find('"')?;
                    s = q[close + 1..].trim_start();
                } else {
                    s = r;
                }
            }
            "const" => {
                let next = take_word(rest).map(|(n, _)| n).unwrap_or("");
                if [
                    "fn", "async", "unsafe", "extern", "default", "const", "pub", "struct", "enum",
                    "trait", "type", "static", "mod", "union",
                ]
                .contains(&next)
                {
                    s = rest.trim_start();
                } else {
                    break;
                }
            }
            _ => break,
        }
    }
    // pub macro_rules! (repair2): macro definition after visibility
    // or qualifiers, recorded exactly like the line-initial form.
    if let Some(rest) = s.strip_prefix("macro_rules!") {
        let (name, _) = take_word(rest)?;
        return Some(format!("macro:{name}"));
    }
    let (kind, rest) = take_word(s)?;
    if ![
        "fn", "struct", "enum", "trait", "type", "const", "static", "mod", "union",
    ]
    .contains(&kind)
    {
        return None;
    }
    // `const fn` was consumed above; a bare `fn` here is the kind.
    let (name, rest) = take_word(rest)?;
    // static mut NAME (repair2): mut is not the name.
    let name = if kind == "static" && name == "mut" {
        take_word(rest)?.0
    } else {
        name
    };
    Some(format!("{kind}:{name}"))
}

fn extract_items(text: &str) -> Vec<String> {
    text.lines().filter_map(extract_line).collect()
}

fn count_occurrences(text: &str, needle: &str) -> usize {
    text.matches(needle).count()
}

fn effects_text(text: &str) -> String {
    format!(
        "Syntactic occurrences in source text (may include comments, \
         strings and tests; not an effect proof and not effect \
         completeness): std::fs/fs:: = {}, std::process/process:: = {}, \
         std::env/env:: = {}, Command:: = {}. No effect-freedom claim.",
        count_occurrences(text, "std::fs") + count_occurrences(text, "fs::"),
        count_occurrences(text, "std::process") + count_occurrences(text, "process::"),
        count_occurrences(text, "std::env") + count_occurrences(text, "env::"),
        count_occurrences(text, "Command::"),
    )
}

fn panic_text(text: &str) -> String {
    format!(
        "Syntactic occurrences in source text (may include comments, \
         strings and tests): .unwrap( = {}, .expect( = {}, panic!( = {}, \
         todo!/unimplemented! = {}. Not proven panic-free; no \
         panic-freedom claim.",
        count_occurrences(text, ".unwrap("),
        count_occurrences(text, ".expect("),
        count_occurrences(text, "panic!("),
        count_occurrences(text, "todo!(") + count_occurrences(text, "unimplemented!("),
    )
}

fn contract_value(contract: &[(String, String)]) -> Value {
    Value::Obj(
        contract
            .iter()
            .map(|(k, v)| (k.clone(), Value::Str(v.clone())))
            .collect(),
    )
}

fn explanation(seg: &Seg) -> String {
    let get = |k: &str| {
        seg.contract
            .iter()
            .find(|(n, _)| n == k)
            .map(|(_, v)| v.as_str())
            .unwrap_or("")
    };
    let mut lines = vec![
        format!(
            "Segment {} ({}, crate {}, {} lines, sha256 {}).",
            seg.segment, seg.source, seg.crate_name, seg.lines, seg.sha256
        ),
        format!("Proof card: {} (sha256 {}).", seg.card, seg.card_sha256),
        format!(
            "Level in proof-map: {}; lean links in proof-map: [{}].",
            seg.level,
            seg.proof_map_lean.join(", ")
        ),
        format!("Contract pre: {}", get("pre")),
        format!("Contract post: {}", get("post")),
        format!("Contract effects: {}", get("effects")),
        format!("Contract panic: {}", get("panic")),
        format!("Gap: {}", get("gap")),
        format!("Contract sha256: {}", seg.contract_sha256),
        format!("Lean theorem: {} (lean/{})", seg.lean_theorem, LEAN_FILE),
        format!(
            "Behavioral obligations registered for this segment: {} ({}; \
             sampled executable checks with named planted faults, not \
             completeness over the extracted items below)",
            seg.obligation_count, OBLIGATIONS_REL
        ),
        format!(
            "Extracted items ({}, of which fn {}, scope: {}):",
            seg.items.len(),
            seg.fn_count,
            SCOPE
        ),
    ];
    if seg.items.is_empty() {
        lines.push("- (none extracted in declared scope)".to_string());
    } else {
        for item in &seg.items {
            let (kind, name) = item.split_once(':').unwrap_or((item.as_str(), ""));
            lines.push(format!("- {kind} {name}"));
        }
    }
    lines.join("\n")
}

fn lean_quote(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{{{:x}}}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn lean_list(items: &[String]) -> String {
    let inner: Vec<String> = items.iter().map(|i| lean_quote(i)).collect();
    format!("[{}]", inner.join(", "))
}

fn lean_text(segs: &[Seg]) -> String {
    let total_fn: usize = segs.iter().map(|s| s.fn_count).sum();
    let total_items: usize = segs.iter().map(|s| s.items.len()).sum();
    let mut out = String::new();
    out.push_str(
        "/-\n\
         Atlas self-binding, model level only. Plain Lean, no Mathlib.\n\
         Generated deterministically by the product gate\n\
         `cargo run --locked -p mizan-gates-a --bin check_atlas_selfbind -- --write`\n\
         and verified byte-for-byte by the same gate without `--write`\n\
         (wired in CI traceability). Toolchain: leanprover/lean4:v4.36.0.\n\
         \n\
         Denominator, declared (38 named segments, locked 2026-12-30,\n\
         denominator lock v3 CI-repair expansion, obligations lock v4): the 35 segments of crate mizan-atlas-tools in\n\
         proof-map/proof-map.json, the two reproduce_atlas segments in\n\
         mizan-small-tools (items 36-37), and the gate segment\n\
         crates/mizan-gates-a/src/bin/check_atlas_selfbind.rs itself\n\
         (item 38 of 38), bound to the same standard. Declared residual:\n\
         the 13 other mizan-gates-a segments enumerated in the registry\n\
         outside_denominator list, and every segment of every other\n\
         crate, are outside this denominator by declaration.\n\
         \n\
         Valid = source fingerprint, theorem name, extracted-item list,\n\
         explanation item list, fn/item counts and proof-map Lean link all\n\
         agree, every contract field is non-empty, and the segment carries\n\
         at least one registered behavioral obligation. Valid does NOT\n\
         imply Rust code correctness, does NOT imply Rust = Lean execution\n\
         equivalence, does NOT imply the explanation text is true, and\n\
         does NOT imply the registered obligations pass when executed;\n\
         all four refutations are proved below. This file alone still\n\
         cannot detect a coordinated rewrite of every bound artifact\n\
         (`coordinated_rewrite_rebinds`): detection comes from the local\n\
         append-only hash-chain anchor in proof-map/atlas-anchor.json,\n\
         outside the regeneration path, and only while that anchor file\n\
         is intact; external publication of an anchor root is a pending\n\
         decision for Mohamed, no key generated in his identity.\n\
         \n\
         Explicit external assumptions (not proved in this file): SHA-256\n\
         collision resistance; the checker binary and its declared syntactic\n\
         extraction scope; the Lean kernel/toolchain; the truth of the\n\
         proof-map capability/gap classification text, which is bound as\n\
         declared text, not proved; an honest CI/runner actually executing\n\
         the gate. Every theorem below carries its hypotheses in its\n\
         statement; no empirical axiom is declared or used.\n\
         -/\n\n\
         set_option maxRecDepth 100000\n\n\
         structure Binding where\n  \
         segment : String\n  source : String\n  sha256 : String\n  \
         cardSha256 : String\n  level : String\n  theoremName : String\n  \
         items : List String\n  explanationItems : List String\n  \
         fnCount : Nat\n  itemCount : Nat\n  proofMapLean : List String\n  \
         pre : String\n  post : String\n  effects : String\n  panic : String\n  \
         gap : String\n  contractSha256 : String\n  obligationCount : Nat\n\
         deriving DecidableEq, Repr\n\n\
         def Valid (b : Binding) (expectedSha expectedTheorem : String)\n    \
         (expectedFn expectedItems : Nat) : Prop :=\n  \
         b.sha256 = expectedSha ∧\n  b.theoremName = expectedTheorem ∧\n  \
         b.items = b.explanationItems ∧\n  b.fnCount = expectedFn ∧\n  \
         b.itemCount = expectedItems ∧\n  \
         \"AtlasSelfBind.lean\" ∈ b.proofMapLean ∧\n  \
         b.pre ≠ \"\" ∧ b.post ≠ \"\" ∧ b.effects ≠ \"\" ∧ b.panic ≠ \"\" ∧\n  \
         b.gap ≠ \"\" ∧ b.level ≠ \"\" ∧ b.obligationCount ≠ 0\n\n",
    );
    out.push_str(
        "theorem tamper_hash_invalid (b : Binding) (s t : String) (f i : Nat)\n    \
         (h : b.sha256 ≠ s) : ¬ Valid b s t f i := fun hv => h hv.1\n\n\
         theorem borrowed_theorem_invalid (b : Binding) (s t : String) (f i : Nat)\n    \
         (h : b.theoremName ≠ t) : ¬ Valid b s t f i := fun hv => h hv.2.1\n\n\
         theorem missing_item_invalid (b : Binding) (s t x : String) (f i : Nat)\n    \
         (hx : x ∈ b.items) (hm : x ∉ b.explanationItems) :\n    \
         ¬ Valid b s t f i := fun hv => hm (hv.2.2.1 ▸ hx)\n\n\
         theorem extra_explanation_item_invalid (b : Binding) (s t x : String)\n    \
         (f i : Nat) (hx : x ∈ b.explanationItems) (hm : x ∉ b.items) :\n    \
         ¬ Valid b s t f i := fun hv => hm (hv.2.2.1 ▸ hx)\n\n\
         theorem empty_pre_invalid (b : Binding) (s t : String) (f i : Nat)\n    \
         (h : b.pre = \"\") : ¬ Valid b s t f i := fun hv => hv.2.2.2.2.2.2.1 h\n\n\
         theorem empty_post_invalid (b : Binding) (s t : String) (f i : Nat)\n    \
         (h : b.post = \"\") : ¬ Valid b s t f i := fun hv => hv.2.2.2.2.2.2.2.1 h\n\n\
         theorem empty_effects_invalid (b : Binding) (s t : String) (f i : Nat)\n    \
         (h : b.effects = \"\") : ¬ Valid b s t f i :=\n  \
         fun hv => hv.2.2.2.2.2.2.2.2.1 h\n\n\
         theorem empty_panic_invalid (b : Binding) (s t : String) (f i : Nat)\n    \
         (h : b.panic = \"\") : ¬ Valid b s t f i :=\n  \
         fun hv => hv.2.2.2.2.2.2.2.2.2.1 h\n\n\
         theorem empty_gap_invalid (b : Binding) (s t : String) (f i : Nat)\n    \
         (h : b.gap = \"\") : ¬ Valid b s t f i :=\n  \
         fun hv => hv.2.2.2.2.2.2.2.2.2.2.1 h\n\n\
         theorem fn_count_mismatch_invalid (b : Binding) (s t : String) (f i : Nat)\n    \
         (h : b.fnCount ≠ f) : ¬ Valid b s t f i := fun hv => h hv.2.2.2.1\n\n\
         theorem item_count_mismatch_invalid (b : Binding) (s t : String) (f i : Nat)\n    \
         (h : b.itemCount ≠ i) : ¬ Valid b s t f i := fun hv => h hv.2.2.2.2.1\n\n\
         theorem unbound_proof_map_invalid (b : Binding) (s t : String) (f i : Nat)\n    \
         (h : \"AtlasSelfBind.lean\" ∉ b.proofMapLean) :\n    \
         ¬ Valid b s t f i := fun hv => h hv.2.2.2.2.2.1\n\n\
         theorem obligation_count_zero_invalid (b : Binding) (s t : String)\n    \
         (f i : Nat) (h : b.obligationCount = 0) : ¬ Valid b s t f i :=\n  \
         fun hv => hv.2.2.2.2.2.2.2.2.2.2.2.2 h\n\n\
         /-- Refutation of any anchor reading of this file alone: rewriting\n\
         the bound fingerprint (and the expected value with it) rebinds.\n\
         Detection of a coordinated rewrite needs the anchor chain outside\n\
         the regenerated bound set, and external publication beyond that. -/\n\
         theorem coordinated_rewrite_rebinds (b : Binding) (s s' t : String)\n    \
         (f i : Nat) (h : Valid b s t f i) :\n    \
         Valid { b with sha256 := s' } s' t f i :=\n  \
         ⟨rfl, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,\n   \
         h.2.2.2.2.2.2⟩\n\n",
    );
    for seg in segs {
        let get = |k: &str| {
            seg.contract
                .iter()
                .find(|(n, _)| n == k)
                .map(|(_, v)| v.as_str())
                .unwrap_or("")
        };
        out.push_str(&format!(
            "def binding_{} : Binding where\n  segment := {}\n  source := {}\n  \
             sha256 := {}\n  cardSha256 := {}\n  level := {}\n  \
             theoremName := {}\n  items := {}\n  explanationItems := {}\n  \
             fnCount := {}\n  itemCount := {}\n  proofMapLean := {}\n  \
             pre := {}\n  post := {}\n  effects := {}\n  panic := {}\n  \
             gap := {}\n  contractSha256 := {}\n  obligationCount := {}\n\n\
             theorem {} :\n    Valid binding_{} {} {} {} {} := by\n  \
             refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide\n\n",
            seg.segment,
            lean_quote(&seg.segment),
            lean_quote(&seg.source),
            lean_quote(&seg.sha256),
            lean_quote(&seg.card_sha256),
            lean_quote(&seg.level),
            lean_quote(&seg.lean_theorem),
            lean_list(&seg.items),
            lean_list(&seg.items),
            seg.fn_count,
            seg.items.len(),
            lean_list(&seg.proof_map_lean),
            lean_quote(get("pre")),
            lean_quote(get("post")),
            lean_quote(get("effects")),
            lean_quote(get("panic")),
            lean_quote(get("gap")),
            lean_quote(&seg.contract_sha256),
            seg.obligation_count,
            seg.lean_theorem,
            seg.segment,
            lean_quote(&seg.sha256),
            lean_quote(&seg.lean_theorem),
            seg.fn_count,
            seg.items.len(),
        ));
    }
    let names: Vec<String> = segs.iter().map(|s| s.lean_theorem.clone()).collect();
    let seg_names: Vec<String> = segs.iter().map(|s| s.segment.clone()).collect();
    let first = &segs[0];
    out.push_str(&format!(
        "def allTheoremNames : List String := {}\n\
         def allSegments : List String := {}\n\
         def allFnCounts : List Nat := [{}]\n\
         def allItemCounts : List Nat := [{}]\n\n\
         theorem theorem_names_nodup : allTheoremNames.Nodup := by decide\n\
         theorem segments_nodup : allSegments.Nodup := by decide\n\
         theorem segment_count : allSegments.length = {} := by decide\n\
         theorem total_fn_count : allFnCounts.sum = {} := by decide\n\
         theorem total_item_count : allItemCounts.sum = {} := by decide\n\n\
         /-- Refutation: model-level Valid does not imply code correctness. -/\n\
         theorem valid_does_not_imply_code_correctness :\n    \
         ¬ ∀ (b : Binding) (s t : String) (f i : Nat) (Correct : Binding → Prop),\n        \
         Valid b s t f i → Correct b := by\n  intro h\n  \
         exact h binding_{} _ _ _ _ (fun _ => False) {}\n\n\
         /-- Refutation: model-level Valid does not imply Rust = Lean. -/\n\
         theorem valid_does_not_imply_rust_eq_lean :\n    \
         ¬ ∀ (b : Binding) (s t : String) (f i : Nat) (RustEqLean : Prop),\n        \
         Valid b s t f i → RustEqLean := by\n  intro h\n  \
         exact h binding_{} _ _ _ _ False {}\n\n\
         /-- Refutation: Valid does not imply the explanation text is true;\n\
         completeness of the item list is bound, truth of prose is not. -/\n\
         theorem valid_does_not_imply_explanation_true :\n    \
         ¬ ∀ (b : Binding) (s t : String) (f i : Nat)\n        \
         (ExplanationTrue : Binding → Prop),\n        \
         Valid b s t f i → ExplanationTrue b := by\n  intro h\n  \
         exact h binding_{} _ _ _ _ (fun _ => False) {}\n\n\
         /-- Refutation: Valid binds that obligations are registered, not\n\
         that they pass; execution evidence is the wired test run. -/\n\
         theorem valid_does_not_imply_obligations_pass :\n    \
         ¬ ∀ (b : Binding) (s t : String) (f i : Nat)\n        \
         (ObligationsPass : Binding → Prop),\n        \
         Valid b s t f i → ObligationsPass b := by\n  intro h\n  \
         exact h binding_{} _ _ _ _ (fun _ => False) {}\n\n",
        lean_list(&names),
        lean_list(&seg_names),
        segs.iter()
            .map(|s| s.fn_count.to_string())
            .collect::<Vec<_>>()
            .join(", "),
        segs.iter()
            .map(|s| s.items.len().to_string())
            .collect::<Vec<_>>()
            .join(", "),
        segs.len(),
        total_fn,
        total_items,
        first.segment,
        first.lean_theorem,
        first.segment,
        first.lean_theorem,
        first.segment,
        first.lean_theorem,
        first.segment,
        first.lean_theorem,
    ));
    // #print axioms for every theorem, in declaration order groups:
    // general (minus the three refutations, printed after segment
    // theorems to match declaration order), segments, tail, refutations.
    let mut prints: Vec<&str> = GENERAL_THEOREMS[..14].to_vec();
    prints.extend(segs.iter().map(|s| s.lean_theorem.as_str()));
    prints.push("theorem_names_nodup");
    prints.extend(TAIL_THEOREMS.iter().copied());
    prints.extend(GENERAL_THEOREMS[14..18].iter().copied());
    for name in prints {
        out.push_str(&format!("#print axioms {name}\n"));
    }
    out
}

fn registry_text(
    root: &Path,
    segs: &[Seg],
    proof_map_entries: usize,
    obligations_total: usize,
    obligations_distinct_fn: usize,
    obligations_sha256: &str,
) -> String {
    let total_fn: usize = segs.iter().map(|s| s.fn_count).sum();
    let total_items: usize = segs.iter().map(|s| s.items.len()).sum();
    let bindings: Vec<Value> = segs
        .iter()
        .map(|s| {
            Value::obj(vec![
                ("segment", Value::s(&s.segment)),
                ("source", Value::s(&s.source)),
                ("card", Value::s(&s.card)),
                ("crate", Value::s(&s.crate_name)),
                ("level", Value::s(&s.level)),
                (
                    "proof_map_lean",
                    Value::Arr(s.proof_map_lean.iter().map(|x| Value::s(x)).collect()),
                ),
                ("sha256", Value::s(&s.sha256)),
                ("card_sha256", Value::s(&s.card_sha256)),
                ("lines", Value::usize(s.lines)),
                (
                    "items",
                    Value::Arr(s.items.iter().map(|x| Value::s(x)).collect()),
                ),
                ("fn_count", Value::usize(s.fn_count)),
                ("item_count", Value::usize(s.items.len())),
                ("extraction_scope", Value::s(SCOPE)),
                ("contract", contract_value(&s.contract)),
                ("contract_sha256", Value::s(&s.contract_sha256)),
                ("lean_theorem", Value::s(&s.lean_theorem)),
                ("obligation_count", Value::usize(s.obligation_count)),
                ("explanation", Value::s(&s.explanation)),
            ])
        })
        .collect();
    let _ = root;
    let reg = Value::obj(vec![
        ("schema", Value::s("atlas-selfbind/4")),
        ("product", Value::s("symbol-intelligence-2/rust")),
        (
            "denominator",
            Value::s(
                "38 named segments (locked 2026-12-30, denominator lock v3 CI-repair expansion, obligations lock v4): the 35 \
                 segments of crate mizan-atlas-tools, the 2 reproduce_atlas \
                 segments of crate mizan-small-tools (items 36-37), and the \
                 gate segment crates/mizan-gates-a/src/bin/\
                 check_atlas_selfbind.rs (item 38 of 38), in \
                 proof-map/proof-map.json",
            ),
        ),
        (
            "denominator_segments",
            Value::Arr(DENOMINATOR.iter().map(|x| Value::s(x)).collect()),
        ),
        (
            "denominator_crates",
            Value::Arr(vec![
                Value::s("mizan-atlas-tools"),
                Value::s("mizan-small-tools"),
                Value::s("mizan-gates-a"),
            ]),
        ),
        ("proof_map_entries_total", Value::usize(proof_map_entries)),
        ("segments", Value::usize(segs.len())),
        (
            "outside_denominator",
            Value::Arr(
                OUTSIDE_DENOMINATOR
                    .iter()
                    .map(|src| Value::s(src))
                    .collect(),
            ),
        ),
        ("outside_denominator_note", Value::s(OUTSIDE_NOTE)),
        ("total_fn_extracted", Value::usize(total_fn)),
        ("total_items_extracted", Value::usize(total_items)),
        ("extraction_scope", Value::s(SCOPE)),
        ("lean_toolchain", Value::s("leanprover/lean4:v4.36.0")),
        (
            "obligations",
            Value::obj(vec![
                ("file", Value::s(OBLIGATIONS_REL)),
                ("schema", Value::s(OBLIGATIONS_SCHEMA)),
                ("total", Value::usize(obligations_total)),
                ("distinct_target_fn", Value::usize(obligations_distinct_fn)),
                ("distinct_target_fn_denominator", Value::usize(total_fn)),
                (
                    "floors",
                    Value::s(
                        "at least 282 total, at least 4 per segment, at \
                         least 8 in each segment with at least 50 extracted \
                         fn, distinct target fn at least 130; distinct \
                         counts (segment, target_fn) pairs whose target is \
                         an extracted fn of that segment, excluding \
                         src_lib, the reproduce_atlas bin and the thirteen \
                         test segments, which pin surface/behavior and \
                         contribute 0; a target_fn counts toward \
                         distinct only when its leaf name appears as a \
                         word inside the named test function body with \
                         comments and strings stripped, and at most 4 \
                         target_fns per obligation outside src_lib \
                         (naming-inflation guard: naming an extracted fn \
                         in the registry, a comment, a string or the \
                         planted-fault file earns no distinct credit; \
                         still not proof the test exercises it)",
                    ),
                ),
                (
                    "segments_covered",
                    Value::usize(segs.iter().filter(|s| s.obligation_count > 0).count()),
                ),
                ("sha256", Value::s(obligations_sha256)),
                (
                    "scope",
                    Value::s(
                        "sampled executable checks with named planted faults; \
                         not completeness over total_fn_extracted",
                    ),
                ),
            ]),
        ),
        (
            "anchor",
            Value::obj(vec![
                ("file", Value::s(ANCHOR_REL)),
                ("schema", Value::s(ANCHOR_SCHEMA)),
                (
                    "verification",
                    Value::s(
                        "default gate run and --anchor-check verify the \
                         append-only hash chain fail-closed under a strict \
                         schema (unknown or duplicate fields at top level \
                         or in any entry refuse; external_anchor must be \
                         null pending Mohamed decision -- a non-null \
                         object is refused fail-closed whatever root it \
                         claims, matching, mismatching or malformed, \
                         because no external root is verified against \
                         any outside system; the top-level note is \
                         pinned to the exact canonical text in the gate \
                         (the pre-expansion 26-segment note is accepted \
                         as an exact historical string until the \
                         rung10 append rewrites it), a forged or \
                         missing note refuses, and the note is not part \
                         of any entry root so pinning it rewrites no \
                         history; historical entries keep their own \
                         denominator size in segments and root, the \
                         latest entry must match the current \
                         denominator); --write never writes the \
                         anchor file; --anchor-append is the deliberate \
                         rebind act",
                    ),
                ),
                (
                    "external_publication",
                    Value::s(
                        "pending Mohamed decision; no key generated in his \
                         identity; rewriting the anchor file too is detected \
                         only once an anchor root exists outside the repo",
                    ),
                ),
                (
                    "design",
                    Value::s("crates/mizan-gates-a/atlas-anchor-design.md"),
                ),
            ]),
        ),
        ("claim_scope", Value::s(CLAIM_SCOPE)),
        ("bindings", Value::Arr(bindings)),
    ]);
    format!("{}\n", dumps(&reg, Some(2), false, false))
}

fn explanation_text(segs: &[Seg]) -> String {
    format!(
        "# Atlas self-binding explanation (deterministically generated by \
         check_atlas_selfbind --write; verified byte-for-byte by the same \
         gate in CI)\n\nDenominator: {} named segments (locked 2026-12-30, \
         denominator lock v3 CI-repair expansion, obligations lock v4): the 35 segments of crate mizan-atlas-tools, the 2 \
         reproduce_atlas segments of crate mizan-small-tools (items \
         36-37), and the gate segment itself (item 38 of 38). Outside the \
         denominator: {} Claim scope: {}\n\n{}\n",
        segs.len(),
        OUTSIDE_NOTE,
        CLAIM_SCOPE,
        segs.iter()
            .map(|s| s.explanation.as_str())
            .collect::<Vec<_>>()
            .join("\n\n")
    )
}

struct Built {
    segs: Vec<Seg>,
    proof_map_entries: usize,
    proof_map_projection_sha256: String,
    obligations_total: usize,
    obligations_distinct_fn: usize,
    obligations_sha256: String,
    errors: Vec<String>,
}

fn get_str<'a>(v: &'a Value, key: &str) -> Option<&'a str> {
    v.get_last(key).and_then(|x| x.as_str())
}
fn get_usize(v: &Value, key: &str) -> Option<usize> {
    match v.get_last(key) {
        Some(Value::Int(n)) => n.parse().ok(),
        Some(Value::RawNum(n, _)) => n.parse().ok(),
        _ => None,
    }
}

// Load and validate the behavioral-obligation registry. Every
// obligation must name a denominator segment, target fn name(s)
// whose leaf name appears in the test source or the planted-fault
// file (blind-review naming check), at most 4 target_fns outside
// src_lib and no duplicates; a target counts toward the distinct
// floor only when its leaf name appears as a word inside the
// named test function body with comments and strings stripped
// (redo2 naming-inflation guard: the planted-fault file mentions
// every extracted fn by construction, so naming alone there, in
// a comment, or in a string earns no distinct credit; this is
// still a naming check, not proof the test exercises the fn),
// an executable test in one of the wired obligation test files,
// and a planted
// fault (exact find/replace) in the code under test, never in
// the test file itself, whose find-string occurs exactly once
// today. A registry that rots (renamed test, moved fault site,
// dropped segment) fails the gate instead of silently keeping
// the claim. Returns (per-segment counts, total, file sha256).

/// Strict-schema key check: value must be an object, every key
/// must be allowed, no key may repeat, every required key must be
/// present. Unknown/duplicate fields refuse instead of being
/// silently ignored by get_last lookups (redo2).
fn strict_keys(
    v: &Value,
    allowed: &[&str],
    required: &[&str],
    ctx: &str,
    errors: &mut Vec<String>,
) {
    let Some(pairs) = v.as_obj() else {
        errors.push(format!("{ctx}: not an object (strict schema; refusing)"));
        return;
    };
    let mut seen: Vec<&str> = Vec::new();
    for (k, _) in pairs {
        if seen.contains(&k.as_str()) {
            errors.push(format!(
                "{ctx}: duplicate field {k:?} (strict schema; refusing)"
            ));
        }
        seen.push(k.as_str());
        if !allowed.contains(&k.as_str()) {
            errors.push(format!(
                "{ctx}: unknown field {k:?} (strict schema; refusing)"
            ));
        }
    }
    for req in required {
        if !seen.contains(req) {
            errors.push(format!(
                "{ctx}: missing field {req:?} (strict schema; refusing)"
            ));
        }
    }
}

/// Blank out Rust comments and string/char literals, preserving
/// length and newlines, so brace matching and word search see
/// code only. Raw strings and nested block comments handled;
/// lifetimes are kept (a quote that does not close as a char
/// literal within a few chars is not a literal).
fn strip_rust_comments_strings(src: &str) -> String {
    let chars: Vec<char> = src.chars().collect();
    let mut out: Vec<char> = chars.clone();
    let blank = |out: &mut Vec<char>, from: usize, to: usize| {
        for c in out.iter_mut().take(to).skip(from) {
            if *c != '\n' {
                *c = ' ';
            }
        }
    };
    let mut i = 0usize;
    while i < chars.len() {
        if chars[i] == '/' && chars.get(i + 1) == Some(&'/') {
            let start = i;
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
            blank(&mut out, start, i);
        } else if chars[i] == '/' && chars.get(i + 1) == Some(&'*') {
            let start = i;
            let mut depth = 0usize;
            while i < chars.len() {
                if chars[i] == '/' && chars.get(i + 1) == Some(&'*') {
                    depth += 1;
                    i += 2;
                } else if chars[i] == '*' && chars.get(i + 1) == Some(&'/') {
                    depth -= 1;
                    i += 2;
                    if depth == 0 {
                        break;
                    }
                } else {
                    i += 1;
                }
            }
            blank(&mut out, start, i);
        } else if chars[i] == 'r'
            && (i == 0 || !(chars[i - 1].is_alphanumeric() || chars[i - 1] == '_'))
            && {
                let mut j = i + 1;
                while chars.get(j) == Some(&'#') {
                    j += 1;
                }
                chars.get(j) == Some(&'"')
            }
        {
            let start = i;
            let mut j = i + 1;
            let mut hashes = 0usize;
            while chars.get(j) == Some(&'#') {
                hashes += 1;
                j += 1;
            }
            j += 1; // opening quote
            i = j;
            while i < chars.len() {
                if chars[i] == '"' && (0..hashes).all(|h| chars.get(i + 1 + h) == Some(&'#')) {
                    i += 1 + hashes;
                    break;
                }
                i += 1;
            }
            blank(&mut out, start, i);
        } else if chars[i] == '"' {
            let start = i;
            i += 1;
            while i < chars.len() {
                if chars[i] == '\\' {
                    i += 2;
                } else if chars[i] == '"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            blank(&mut out, start, i.min(chars.len()));
        } else if chars[i] == '\'' {
            // Char literal only if it closes within a few chars.
            let mut j = i + 1;
            if chars.get(j) == Some(&'\\') {
                j += 2;
            } else {
                j += 1;
            }
            if chars.get(j) == Some(&'\'') {
                blank(&mut out, i, j + 1);
                i = j + 1;
            } else {
                i += 1;
            }
        } else {
            i += 1;
        }
    }
    out.into_iter().collect()
}

/// The named test function's body with comments/strings stripped,
/// or empty when not found. Brace matching runs on stripped code.
fn test_fn_body_stripped(src: &str, test: &str) -> String {
    let stripped = strip_rust_comments_strings(src);
    let Some(pos) = stripped.find(&format!("fn {test}(")) else {
        return String::new();
    };
    let Some(open) = stripped[pos..].find('{') else {
        return String::new();
    };
    let start = pos + open;
    let mut depth = 0i64;
    for (off, c) in stripped[start..].char_indices() {
        match c {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    return stripped[start..start + off + 1].to_string();
                }
            }
            _ => {}
        }
    }
    String::new()
}

fn contains_word(haystack: &str, word: &str) -> bool {
    if word.is_empty() {
        return false;
    }
    let bytes: Vec<char> = haystack.chars().collect();
    let needle: Vec<char> = word.chars().collect();
    if needle.len() > bytes.len() {
        return false;
    }
    let word_char = |c: char| c.is_alphanumeric() || c == '_';
    (0..=bytes.len() - needle.len()).any(|i| {
        bytes[i..i + needle.len()] == needle[..]
            && (i == 0 || !word_char(bytes[i - 1]))
            && (i + needle.len() >= bytes.len() || !word_char(bytes[i + needle.len()]))
    })
}

type ObligationsLoad = (
    Vec<(String, usize)>,
    usize,
    String,
    Vec<(String, Vec<(String, bool)>)>,
);

fn load_obligations(root: &Path, errors: &mut Vec<String>) -> ObligationsLoad {
    let mut counts: Vec<(String, usize)> =
        DENOMINATOR.iter().map(|src| (slug(src), 0usize)).collect();
    let path = root.join(OBLIGATIONS_REL);
    let data = match std::fs::read(&path) {
        Ok(d) => d,
        Err(e) => {
            errors.push(format!(
                "{OBLIGATIONS_REL}: {e} (obligation registry missing)"
            ));
            return (counts, 0, String::new(), Vec::new());
        }
    };
    let sha = sha256_hex(&data);
    let text = String::from_utf8_lossy(&data).into_owned();
    let doc = match parse(&text) {
        Ok(v) => v,
        Err(e) => {
            errors.push(format!("{OBLIGATIONS_REL}: parse error {}", e.0));
            return (counts, 0, sha, Vec::new());
        }
    };
    strict_keys(
        &doc,
        &["schema", "note", "obligations"],
        &["schema", "obligations"],
        OBLIGATIONS_REL,
        errors,
    );
    if get_str(&doc, "schema") != Some(OBLIGATIONS_SCHEMA) {
        errors.push(format!(
            "{OBLIGATIONS_REL}: schema {:?} != {OBLIGATIONS_SCHEMA}",
            get_str(&doc, "schema")
        ));
    }
    let items = match doc.get_last("obligations") {
        Some(Value::Arr(a)) => a.clone(),
        _ => {
            errors.push(format!("{OBLIGATIONS_REL}: no obligations array"));
            return (counts, 0, sha, Vec::new());
        }
    };
    let mut ids: Vec<String> = Vec::new();
    let mut targets: Vec<(String, Vec<(String, bool)>)> = Vec::new();
    for item in &items {
        let id = get_str(item, "id").unwrap_or("").to_string();
        if id.is_empty() || ids.contains(&id) {
            errors.push(format!(
                "{OBLIGATIONS_REL}: empty or duplicate obligation id {id:?}"
            ));
            continue;
        }
        ids.push(id.clone());
        strict_keys(
            item,
            &[
                "id",
                "segment",
                "behavior",
                "package",
                "test_file",
                "test",
                "target_fns",
                "planted_fault",
            ],
            &[
                "id",
                "segment",
                "behavior",
                "package",
                "test_file",
                "test",
                "target_fns",
                "planted_fault",
            ],
            &format!("{OBLIGATIONS_REL}: obligation {id}"),
            errors,
        );
        let segment = get_str(item, "segment").unwrap_or("");
        match counts.iter_mut().find(|(name, _)| name == segment) {
            Some((_, n)) => *n += 1,
            None => errors.push(format!(
                "{OBLIGATIONS_REL}: obligation {id} names segment {segment:?} \
                 outside the locked 38-segment denominator"
            )),
        }
        if get_str(item, "behavior").unwrap_or("").trim().is_empty() {
            errors.push(format!(
                "{OBLIGATIONS_REL}: obligation {id} has empty behavior"
            ));
        }
        let target_fns: Vec<String> = match item.get_last("target_fns") {
            Some(Value::Arr(a)) => a
                .iter()
                .filter_map(|v| v.as_str().map(|x| x.to_string()))
                .collect(),
            _ => Vec::new(),
        };
        if target_fns.is_empty() || target_fns.iter().any(|t| t.trim().is_empty()) {
            errors.push(format!(
                "{OBLIGATIONS_REL}: obligation {id} has no target_fns"
            ));
        }
        if segment != "src_lib" && target_fns.len() > 4 {
            errors.push(format!(
                "{OBLIGATIONS_REL}: obligation {id} names {} target_fns, \
                 above the cap of 4 outside src_lib (naming-inflation guard)",
                target_fns.len()
            ));
        }
        for (a, t) in target_fns.iter().enumerate() {
            if target_fns[..a].contains(t) {
                errors.push(format!(
                    "{OBLIGATIONS_REL}: obligation {id} repeats target_fn {t}"
                ));
            }
        }
        let package = get_str(item, "package").unwrap_or("");
        if !["mizan-atlas-tools", "mizan-gates-a"].contains(&package) {
            errors.push(format!(
                "{OBLIGATIONS_REL}: obligation {id} package {package:?} is not a \
                 wired obligation test package"
            ));
        }
        let test_file = get_str(item, "test_file").unwrap_or("");
        if ![
            "crates/mizan-atlas-tools/tests/atlas_obligations.rs",
            "crates/mizan-atlas-tools/tests/atlas_obligations_rung2.rs",
            "crates/mizan-atlas-tools/tests/atlas_obligations_lib.rs",
            "crates/mizan-gates-a/tests/atlas_obligations.rs",
            "crates/mizan-gates-a/tests/atlas_obligations_rung2.rs",
        ]
        .contains(&test_file)
        {
            errors.push(format!(
                "{OBLIGATIONS_REL}: obligation {id} test_file {test_file:?} is not \
                 a wired obligation test file"
            ));
        }
        let test = get_str(item, "test").unwrap_or("");
        let test_src = match std::fs::read_to_string(root.join(test_file)) {
            Ok(src) => {
                if !src.contains(&format!("fn {test}(")) {
                    errors.push(format!(
                        "{OBLIGATIONS_REL}: obligation {id} test {test} not found in {test_file}"
                    ));
                }
                src
            }
            Err(e) => {
                errors.push(format!(
                    "{OBLIGATIONS_REL}: obligation {id}: {test_file}: {e}"
                ));
                String::new()
            }
        };
        let fault = item
            .get_last("planted_fault")
            .cloned()
            .unwrap_or(Value::Null);
        strict_keys(
            &fault,
            &["description", "file", "find", "replace"],
            &["description", "file", "find", "replace"],
            &format!("{OBLIGATIONS_REL}: obligation {id} planted_fault"),
            errors,
        );
        let fault_file = get_str(&fault, "file").unwrap_or("");
        let find = get_str(&fault, "find").unwrap_or("");
        let replace = get_str(&fault, "replace").unwrap_or("");
        if get_str(&fault, "description")
            .unwrap_or("")
            .trim()
            .is_empty()
            || fault_file.is_empty()
            || find.is_empty()
            || replace.is_empty()
            || find == replace
        {
            errors.push(format!(
                "{OBLIGATIONS_REL}: obligation {id} planted fault is incomplete"
            ));
            continue;
        }
        if fault_file == test_file {
            errors.push(format!(
                "{OBLIGATIONS_REL}: obligation {id} planted fault is in its own \
                 test file, not in the code under test"
            ));
        }
        let fault_src = match std::fs::read_to_string(root.join(fault_file)) {
            Ok(src) => {
                let n = src.matches(find).count();
                if n != 1 {
                    errors.push(format!(
                        "{OBLIGATIONS_REL}: obligation {id} planted-fault find-string \
                         occurs {n} times in {fault_file}, expected exactly 1"
                    ));
                }
                src
            }
            Err(e) => {
                errors.push(format!(
                    "{OBLIGATIONS_REL}: obligation {id}: {fault_file}: {e}"
                ));
                String::new()
            }
        };
        let body = test_fn_body_stripped(&test_src, test);
        let mut credited: Vec<(String, bool)> = Vec::new();
        for target in &target_fns {
            let leaf = target.rsplit("::").next().unwrap_or(target);
            if !test_src.contains(leaf) && !fault_src.contains(leaf) {
                errors.push(format!(
                    "{OBLIGATIONS_REL}: obligation {id} target_fn {target} \
                     leaf name {leaf} appears in neither {test_file} nor \
                     {fault_file} (naming check against distinct-fn \
                     inflation)"
                ));
            }
            credited.push((target.clone(), contains_word(&body, leaf)));
        }
        targets.push((segment.to_string(), credited));
    }
    if items.len() < 282 {
        errors.push(format!(
            "{OBLIGATIONS_REL}: {} obligations, below the locked floor of 282",
            items.len()
        ));
    }
    for (name, n) in &counts {
        if *n < 4 {
            errors.push(format!(
                "{OBLIGATIONS_REL}: segment {name} carries {n} behavioral \
                 obligations, below the locked floor of 4 per segment"
            ));
        }
    }
    (counts, items.len(), sha, targets)
}

fn build(root: &Path) -> Result<Built, String> {
    let pm_path = root.join("proof-map/proof-map.json");
    let pm_text =
        std::fs::read_to_string(&pm_path).map_err(|e| format!("{}: {e}", pm_path.display()))?;
    let pm = parse(&pm_text).map_err(|e| format!("proof-map.json: {}", e.0))?;
    let entries = pm
        .get_last("entries")
        .and_then(|v| match v {
            Value::Arr(a) => Some(a.clone()),
            _ => None,
        })
        .ok_or("proof-map.json: no entries array")?;
    let mut errors = Vec::new();
    // Locked denominator: every named segment must be in the
    // proof-map exactly once, and no mizan-atlas-tools segment may
    // exist outside the named list (no silent denominator drift,
    // shrink, rename or skip).
    for src in DENOMINATOR {
        let n = entries
            .iter()
            .filter(|e| get_str(e, "source") == Some(src))
            .count();
        if n != 1 {
            errors.push(format!(
                "denominator segment {src} appears {n} times in proof-map, \
                 expected exactly 1; redeclare the denominator explicitly"
            ));
        }
    }
    for e in &entries {
        let src = get_str(e, "source").unwrap_or("");
        if get_str(e, "crate") == Some("mizan-atlas-tools") && !DENOMINATOR.contains(&src) {
            errors.push(format!(
                "mizan-atlas-tools segment {src} is not in the locked \
                 38-segment denominator; redeclare the denominator explicitly"
            ));
        }
        if get_str(e, "crate") == Some("mizan-gates-a")
            && !DENOMINATOR.contains(&src)
            && !OUTSIDE_DENOMINATOR.contains(&src)
        {
            errors.push(format!(
                "mizan-gates-a segment {src} is neither denominator item 38 \
                 nor enumerated in outside_denominator; declare it explicitly"
            ));
        }
    }
    for src in OUTSIDE_DENOMINATOR {
        let n = entries
            .iter()
            .filter(|e| get_str(e, "source") == Some(src))
            .count();
        if n != 1 {
            errors.push(format!(
                "outside_denominator segment {src} appears {n} times in \
                 proof-map, expected exactly 1"
            ));
        }
    }
    let (obligation_counts, obligations_total, obligations_sha256, obligation_targets) =
        load_obligations(root, &mut errors);
    // Canonical projection of the 38 denominator proof-map entries
    // (whole entry objects, sorted by source, keys sorted, compact):
    // the anchor binds this, so a coordinated proof-map rewrite of a
    // denominator entry is detected while other tracks' entries stay
    // outside this track's fingerprint.
    let mut projection: Vec<Value> = entries
        .iter()
        .filter(|e| {
            get_str(e, "source")
                .map(|src| DENOMINATOR.contains(&src))
                .unwrap_or(false)
        })
        .cloned()
        .collect();
    projection.sort_by(|a, b| get_str(a, "source").cmp(&get_str(b, "source")));
    let proof_map_projection_sha256 =
        sha256_hex(dumps(&Value::Arr(projection), None, true, false).as_bytes());
    let mut segs = Vec::new();
    for src in DENOMINATOR {
        let Some(e) = entries.iter().find(|e| get_str(e, "source") == Some(src)) else {
            continue;
        };
        let source = get_str(e, "source").unwrap_or("").to_string();
        let card = get_str(e, "card").unwrap_or("").to_string();
        let crate_name = get_str(e, "crate").unwrap_or("").to_string();
        let level = get_str(e, "level").unwrap_or("").to_string();
        if level.is_empty()
            || get_str(e, "capability").unwrap_or("").is_empty()
            || get_str(e, "gap").unwrap_or("").is_empty()
        {
            errors.push(format!(
                "{source}: empty level/capability/gap in proof-map; \
                 contract fields must be non-empty"
            ));
        }
        let verify: Vec<String> = match e.get_last("verify") {
            Some(Value::Arr(a)) => a
                .iter()
                .filter_map(|x| x.as_str().map(|s| s.to_string()))
                .collect(),
            _ => Vec::new(),
        };
        if !verify.iter().any(|v| v.contains("check_atlas_selfbind")) {
            errors.push(format!(
                "{source}: proof-map verify list {verify:?} does not include \
                 check_atlas_selfbind"
            ));
        }
        let proof_map_lean: Vec<String> = match e.get_last("lean") {
            Some(Value::Arr(a)) => a
                .iter()
                .filter_map(|x| x.as_str().map(|s| s.to_string()))
                .collect(),
            _ => Vec::new(),
        };
        // The binding link must be declared exactly once; additional
        // declared Lean links for the same segment (e.g. the
        // behavioral/partition/scoped binding models added by the
        // rung10 expansion) are preserved and bound in the registry
        // and Lean statement, not erased to force a singleton list.
        if proof_map_lean.iter().filter(|l| *l == LEAN_FILE).count() != 1 {
            errors.push(format!(
                "{source}: proof-map lean is {proof_map_lean:?}, expected \
                 {LEAN_FILE:?} declared exactly once (binding must be \
                 declared in the proof-map, not only in this registry)"
            ));
        }
        let data = std::fs::read(root.join(&source)).map_err(|err| format!("{source}: {err}"))?;
        let text = String::from_utf8_lossy(&data).into_owned();
        let sha = sha256_hex(&data);
        if get_str(e, "sha256") != Some(sha.as_str()) {
            errors.push(format!(
                "{source}: fingerprint drift, proof-map sha256 != current source"
            ));
        }
        let lines = text.lines().count();
        if get_usize(e, "lines") != Some(lines) {
            errors.push(format!(
                "{source}: proof-map lines {:?} != current {lines}",
                get_usize(e, "lines")
            ));
        }
        let items = extract_items(&text);
        let fn_count = items.iter().filter(|i| i.starts_with("fn:")).count();
        if get_usize(e, "functions") != Some(fn_count) {
            errors.push(format!(
                "{source}: extracted fn {fn_count} != proof-map functions {:?} \
                 (extraction scope and proof-map definition diverged)",
                get_usize(e, "functions")
            ));
        }
        let card_data = std::fs::read(root.join(&card)).map_err(|err| format!("{card}: {err}"))?;
        let contract = vec![
            ("pre".to_string(), PRE.to_string()),
            (
                "post".to_string(),
                get_str(e, "capability").unwrap_or("").to_string(),
            ),
            ("effects".to_string(), effects_text(&text)),
            ("panic".to_string(), panic_text(&text)),
            (
                "gap".to_string(),
                get_str(e, "gap").unwrap_or("").to_string(),
            ),
        ];
        let contract_sha256 =
            sha256_hex(dumps(&contract_value(&contract), None, true, false).as_bytes());
        let segment = slug(&source);
        let mut seg = Seg {
            lean_theorem: format!("atlas_selfbind_{segment}_valid"),
            segment: segment.clone(),
            source,
            card,
            crate_name,
            level,
            proof_map_lean,
            sha256: sha,
            card_sha256: sha256_hex(&card_data),
            lines,
            items,
            fn_count,
            contract,
            contract_sha256,
            explanation: String::new(),
            obligation_count: obligation_counts
                .iter()
                .find(|(name, _)| *name == segment)
                .map(|(_, n)| *n)
                .unwrap_or(0),
        };
        seg.explanation = explanation(&seg);
        segs.push(seg);
    }
    // Slugs/theorem names must be unique across the denominator
    // (the two reproduce_atlas segments included).
    for i in 0..segs.len() {
        for j in i + 1..segs.len() {
            if segs[i].segment == segs[j].segment || segs[i].lean_theorem == segs[j].lean_theorem {
                errors.push(format!(
                    "slug/theorem collision: {} vs {}",
                    segs[i].source, segs[j].source
                ));
            }
        }
    }
    // Locked floors that need extracted fn counts: at least 8
    // obligations in each segment with at least 50 extracted fn,
    // and distinct target fn at least 130. Distinct counts
    // (segment, target_fn) pairs whose target is an extracted fn
    // of that segment AND whose leaf name appears as a word in
    // the named test body (comments/strings stripped), excluding
    // src_lib (0 fn), the
    // reproduce_atlas bin (1 fn) and the eleven test segments,
    // which pin surface/behavior and contribute 0.
    let mut distinct: Vec<(String, String)> = Vec::new();
    for seg in &segs {
        if seg.fn_count >= 50 && seg.obligation_count < 8 {
            errors.push(format!(
                "{OBLIGATIONS_REL}: segment {} has {} extracted fn but only \
                 {} obligations, below the locked floor of 8 for big segments",
                seg.segment, seg.fn_count, seg.obligation_count
            ));
        }
        let counted = !matches!(
            seg.segment.as_str(),
            "src_lib"
                | "mizan_small_tools_src_bin_reproduce_atlas"
                | "tests_atlas_cli"
                | "tests_atlas_repair"
                | "tests_ported_atlas_remote_diff"
                | "tests_atlas_behavioral_binding"
                | "tests_atlas_general_gate_cli"
                | "tests_atlas_general_gate_oracle"
                | "tests_atlas_obligations"
                | "tests_atlas_obligations_lib"
                | "tests_atlas_obligations_rung2"
                | "tests_atlas_partition_binding"
                | "tests_atlas_scoped_binding"
        );
        if counted {
            for (segment, fns) in &obligation_targets {
                if segment == &seg.segment {
                    for (f, body_named) in fns {
                        if *body_named && seg.items.iter().any(|i| i == &format!("fn:{f}")) {
                            let pair = (seg.segment.clone(), f.clone());
                            if !distinct.contains(&pair) {
                                distinct.push(pair);
                            }
                        }
                    }
                }
            }
        }
    }
    if distinct.len() < 130 {
        errors.push(format!(
            "{OBLIGATIONS_REL}: distinct target fn {} below the locked \
             floor of 130",
            distinct.len()
        ));
    }
    Ok(Built {
        obligations_distinct_fn: distinct.len(),
        segs,
        proof_map_entries: entries.len(),
        proof_map_projection_sha256,
        obligations_total,
        obligations_sha256,
        errors,
    })
}

/// Strip Lean comments (nested block + line), string-aware.
fn strip_lean_comments(src: &str) -> String {
    let bytes: Vec<char> = src.chars().collect();
    let mut out = String::new();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == '"' {
            out.push(bytes[i]);
            i += 1;
            while i < bytes.len() {
                out.push(bytes[i]);
                if bytes[i] == '\\' && i + 1 < bytes.len() {
                    out.push(bytes[i + 1]);
                    i += 2;
                    continue;
                }
                let done = bytes[i] == '"';
                i += 1;
                if done {
                    break;
                }
            }
        } else if bytes[i] == '-' && i + 1 < bytes.len() && bytes[i + 1] == '-' {
            while i < bytes.len() && bytes[i] != '\n' {
                out.push(' ');
                i += 1;
            }
        } else if bytes[i] == '/' && i + 1 < bytes.len() && bytes[i + 1] == '-' {
            let mut depth = 1;
            out.push_str("  ");
            i += 2;
            while i < bytes.len() && depth > 0 {
                if bytes[i] == '/' && i + 1 < bytes.len() && bytes[i + 1] == '-' {
                    depth += 1;
                    out.push_str("  ");
                    i += 2;
                } else if bytes[i] == '-' && i + 1 < bytes.len() && bytes[i + 1] == '/' {
                    depth -= 1;
                    out.push_str("  ");
                    i += 2;
                } else {
                    out.push(if bytes[i] == '\n' { '\n' } else { ' ' });
                    i += 1;
                }
            }
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    out
}

fn lean_structural_errors(lean_src: &str, segs: &[Seg]) -> Vec<String> {
    let mut errors = Vec::new();
    let stripped = strip_lean_comments(lean_src);
    // Forbidden tokens outside comments and strings.
    let mut no_strings = String::new();
    let mut chars = stripped.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '"' {
            no_strings.push_str("\"\"");
            while let Some(d) = chars.next() {
                if d == '\\' {
                    let _ = chars.next();
                } else if d == '"' {
                    break;
                }
            }
        } else {
            no_strings.push(c);
        }
    }
    for tok in ["sorry", "sorryAx", "admit", "axiom", "native_decide"] {
        let found = no_strings
            .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .any(|w| w == tok);
        if found {
            errors.push(format!(
                "lean/{LEAN_FILE}: forbidden token {tok} outside comments/strings"
            ));
        }
    }
    // Declaration inventory, in order.
    let mut decls: Vec<String> = Vec::new();
    let mut prints: Vec<String> = Vec::new();
    for line in stripped.lines() {
        if let Some(rest) = line.strip_prefix("#print axioms ") {
            prints.push(rest.trim().to_string());
            continue;
        }
        for kw in ["structure ", "def ", "theorem "] {
            if let Some(rest) = line.strip_prefix(kw) {
                if let Some((name, _)) = take_word(rest) {
                    decls.push(format!("{} {name}", kw.trim()));
                }
            }
        }
    }
    let mut expected: Vec<String> = vec!["structure Binding".into(), "def Valid".into()];
    expected.extend(
        GENERAL_THEOREMS[..14]
            .iter()
            .map(|t| format!("theorem {t}")),
    );
    for s in segs {
        expected.push(format!("def binding_{}", s.segment));
        expected.push(format!("theorem {}", s.lean_theorem));
    }
    expected.push("def allTheoremNames".into());
    expected.push("def allSegments".into());
    expected.push("def allFnCounts".into());
    expected.push("def allItemCounts".into());
    expected.push("theorem theorem_names_nodup".into());
    expected.extend(TAIL_THEOREMS.iter().map(|t| format!("theorem {t}")));
    expected.extend(
        GENERAL_THEOREMS[14..18]
            .iter()
            .map(|t| format!("theorem {t}")),
    );
    if decls != expected {
        errors.push(format!(
            "lean/{LEAN_FILE}: declaration inventory mismatch (got {}, expected {})",
            decls.len(),
            expected.len()
        ));
    }
    let theorem_count = expected
        .iter()
        .filter(|d| d.starts_with("theorem "))
        .count();
    if prints.len() != theorem_count {
        errors.push(format!(
            "lean/{LEAN_FILE}: #print axioms lines {} != theorems {theorem_count}",
            prints.len()
        ));
    }
    errors
}

// ---- Anchor: append-only hash chain outside the bound set ----
//
// The bound set (sources, cards, proof-map denominator entries,
// registry, explanation, Lean, obligation registry) can be
// rewritten consistently and regenerated; the model-level binding
// alone rebinds (proved in Lean). The anchor file is NOT written
// by --write: each entry chains prev_root to a root over the
// snapshot hashes below, so verification against the latest entry
// detects a coordinated rewrite of the bound set while the anchor
// file is intact. Rewriting the anchor file too is detected only
// once a root is published outside the repo (pending Mohamed
// decision, no key generated; see atlas-anchor-design.md).

const ANCHOR_FIELDS: [&str; 8] = [
    "registry_sha256",
    "explanation_sha256",
    "lean_sha256",
    "proof_map_projection_sha256",
    "sources_root",
    "cards_root",
    "gate_source_sha256",
    "obligations_sha256",
];

fn file_sha256(root: &Path, rel: &str) -> Result<String, String> {
    std::fs::read(root.join(rel))
        .map(|d| sha256_hex(&d))
        .map_err(|e| format!("{rel}: {e}"))
}

fn anchor_snapshot(root: &Path, built: &Built) -> Result<Vec<(String, String)>, String> {
    let sources = built
        .segs
        .iter()
        .map(|s| format!("{}\0{}\n", s.source, s.sha256))
        .collect::<String>();
    let cards = built
        .segs
        .iter()
        .map(|s| format!("{}\0{}\n", s.card, s.card_sha256))
        .collect::<String>();
    let gate_sha = built
        .segs
        .iter()
        .find(|s| s.segment == "mizan_gates_a_src_bin_check_atlas_selfbind")
        .map(|s| s.sha256.clone())
        .unwrap_or_default();
    Ok(vec![
        ("registry_sha256".into(), file_sha256(root, REGISTRY_REL)?),
        (
            "explanation_sha256".into(),
            file_sha256(root, EXPLANATION_REL)?,
        ),
        ("lean_sha256".into(), file_sha256(root, LEAN_REL)?),
        (
            "proof_map_projection_sha256".into(),
            built.proof_map_projection_sha256.clone(),
        ),
        ("sources_root".into(), sha256_hex(sources.as_bytes())),
        ("cards_root".into(), sha256_hex(cards.as_bytes())),
        ("gate_source_sha256".into(), gate_sha),
        (
            "obligations_sha256".into(),
            built.obligations_sha256.clone(),
        ),
    ])
}

fn anchor_root(prev_root: &str, segments: usize, snapshot: &[(String, String)]) -> String {
    // The denominator size is bound per entry: historical entries
    // (seq1-10, 26 segments) keep their original roots after the
    // rung10 expansion to 36; a new entry binds the size of its
    // own time. Recomputing an old root with today's denominator
    // would rewrite history, so it is never done.
    let mut canon = format!("prev_root\0{prev_root}\nsegments\0{segments}\n");
    for field in ANCHOR_FIELDS {
        let value = snapshot
            .iter()
            .find(|(k, _)| k == field)
            .map(|(_, v)| v.as_str())
            .unwrap_or("");
        canon.push_str(&format!("{field}\0{value}\n"));
    }
    sha256_hex(canon.as_bytes())
}

fn anchor_entry_value(
    seq: usize,
    prev_root: &str,
    segments: usize,
    snapshot: &[(String, String)],
) -> Value {
    let mut pairs: Vec<(String, Value)> = vec![
        ("seq".into(), Value::usize(seq)),
        ("prev_root".into(), Value::s(prev_root)),
    ];
    for field in ANCHOR_FIELDS {
        let value = snapshot
            .iter()
            .find(|(k, _)| k == field)
            .map(|(_, v)| v.clone())
            .unwrap_or_default();
        pairs.push((field.into(), Value::Str(value)));
    }
    pairs.push(("segments".into(), Value::usize(segments)));
    pairs.push((
        "root".into(),
        Value::s(&anchor_root(prev_root, segments, snapshot)),
    ));
    pairs.push(("external_anchor".into(), Value::Null));
    Value::Obj(pairs)
}

/// Verify chain linkage and every entry root, plus the pinned
/// top-level note (repair2 H3: forged/missing note refuses).
/// Returns the latest entry on success. Any defect is a named
/// error (fail-closed).
fn anchor_verify_chain(note: Option<&str>, entries: &[Value]) -> Result<Value, Vec<String>> {
    let mut errors = Vec::new();
    if note != Some(ANCHOR_NOTE) && note != Some(LEGACY_ANCHOR_NOTE) {
        errors.push(format!(
            "{ANCHOR_REL}: note is missing or != the pinned canonical \
             note text (refusing; a forged note claiming external \
             publication does not pass)"
        ));
    }
    if entries.is_empty() {
        return Err(vec![format!(
            "{ANCHOR_REL}: anchor chain is empty; refusing (fail-closed)"
        )]);
    }
    let mut prev = GENESIS_PREV.to_string();
    let mut prev_segments = 0usize;
    for (i, entry) in entries.iter().enumerate() {
        let seq = i + 1;
        strict_keys(
            entry,
            &[
                "seq",
                "prev_root",
                "registry_sha256",
                "explanation_sha256",
                "lean_sha256",
                "proof_map_projection_sha256",
                "sources_root",
                "cards_root",
                "gate_source_sha256",
                "obligations_sha256",
                "segments",
                "root",
                "external_anchor",
            ],
            &[
                "seq",
                "prev_root",
                "registry_sha256",
                "explanation_sha256",
                "lean_sha256",
                "proof_map_projection_sha256",
                "sources_root",
                "cards_root",
                "gate_source_sha256",
                "obligations_sha256",
                "segments",
                "root",
                "external_anchor",
            ],
            &format!("{ANCHOR_REL}: entry {seq}"),
            &mut errors,
        );
        if get_usize(entry, "seq") != Some(seq) {
            errors.push(format!(
                "{ANCHOR_REL}: entry {} seq {:?} != {seq}",
                i,
                get_usize(entry, "seq")
            ));
        }
        if get_str(entry, "prev_root") != Some(prev.as_str()) {
            errors.push(format!(
                "{ANCHOR_REL}: entry {seq} prev_root does not chain to the \
                 previous root (history rewritten or truncated)"
            ));
        }
        // Historical denominator sizes stand (seq1-10: 26); the
        // size must be positive and never shrink along the chain.
        // That the latest entry matches today's denominator is
        // checked in anchor_verify, so a stale chain fails
        // verification until the deliberate append.
        let entry_segments = get_usize(entry, "segments").unwrap_or(0);
        if entry_segments == 0 || entry_segments < prev_segments {
            errors.push(format!(
                "{ANCHOR_REL}: entry {seq} segments {:?} is zero or \
                 shrinks below the previous entry's {prev_segments}",
                get_usize(entry, "segments")
            ));
        }
        prev_segments = entry_segments;
        match entry.get_last("external_anchor") {
            Some(Value::Null) => {}
            Some(obj @ Value::Obj(_)) => {
                strict_keys(
                    obj,
                    &["kind", "root", "locator"],
                    &["kind", "root", "locator"],
                    &format!("{ANCHOR_REL}: entry {seq} external_anchor"),
                    &mut errors,
                );
                let root_ok = get_str(obj, "root")
                    .is_some_and(|r| r.len() == 64 && r.chars().all(|c| c.is_ascii_hexdigit()));
                if !root_ok
                    || get_str(obj, "kind").is_none_or(|k| k.trim().is_empty())
                    || get_str(obj, "locator").is_none_or(|l| l.trim().is_empty())
                {
                    errors.push(format!(
                        "{ANCHOR_REL}: entry {seq} external_anchor object \
                         must name a non-empty kind and locator and a \
                         64-hex root (strict schema; refusing)"
                    ));
                }
                // Fail-closed (rung8 bar 3): no external anchor has
                // been published and no key exists in Mohamed's
                // identity, so a non-null external_anchor object is
                // refused whatever root it claims -- matching the
                // entry root, mismatching it, or malformed. The
                // claimed root is never verified against any outside
                // system, and accepting it would let a forged object
                // pass as external evidence. Only null (pending) is
                // accepted until Mohamed's external-anchor decision.
                errors.push(format!(
                    "{ANCHOR_REL}: entry {seq} external_anchor object \
                     refused fail-closed: external publication is \
                     pending Mohamed decision and no external root is \
                     verified against any outside system, so only \
                     external_anchor null is accepted"
                ));
            }
            _ => errors.push(format!(
                "{ANCHOR_REL}: entry {seq} external_anchor must be null \
                 (pending) or an object naming the external root"
            )),
        }
        let snapshot: Vec<(String, String)> = ANCHOR_FIELDS
            .iter()
            .map(|f| (f.to_string(), get_str(entry, f).unwrap_or("").to_string()))
            .collect();
        for (field, value) in &snapshot {
            if value.len() != 64 || !value.chars().all(|c| c.is_ascii_hexdigit()) {
                errors.push(format!(
                    "{ANCHOR_REL}: entry {seq} field {field} is not a sha256 hex digest"
                ));
            }
        }
        let recomputed = anchor_root(&prev, entry_segments, &snapshot);
        if get_str(entry, "root") != Some(recomputed.as_str()) {
            errors.push(format!(
                "{ANCHOR_REL}: entry {seq} root mismatch (anchor entry tampered)"
            ));
        }
        prev = get_str(entry, "root").unwrap_or("").to_string();
    }
    if errors.is_empty() {
        Ok(entries[entries.len() - 1].clone())
    } else {
        Err(errors)
    }
}

fn anchor_load(root: &Path) -> Result<(Option<String>, Vec<Value>), Vec<String>> {
    let path = root.join(ANCHOR_REL);
    let text = std::fs::read_to_string(&path).map_err(|e| {
        vec![format!(
            "{ANCHOR_REL}: {e} (anchor missing; refusing, fail-closed)"
        )]
    })?;
    let doc = parse(&text).map_err(|e| {
        vec![format!(
            "{ANCHOR_REL}: parse error {} (anchor corrupted; refusing)",
            e.0
        )]
    })?;
    let mut strict_errors = Vec::new();
    strict_keys(
        &doc,
        &["schema", "note", "entries"],
        &["schema", "note", "entries"],
        ANCHOR_REL,
        &mut strict_errors,
    );
    if !strict_errors.is_empty() {
        return Err(strict_errors);
    }
    if get_str(&doc, "schema") != Some(ANCHOR_SCHEMA) {
        return Err(vec![format!(
            "{ANCHOR_REL}: schema {:?} != {ANCHOR_SCHEMA} (refusing)",
            get_str(&doc, "schema")
        )]);
    }
    match doc.get_last("entries") {
        Some(Value::Arr(a)) => Ok((get_str(&doc, "note").map(|n| n.to_string()), a.clone())),
        _ => Err(vec![format!(
            "{ANCHOR_REL}: no entries array (anchor corrupted; refusing)"
        )]),
    }
}

/// Verify the live tree against the latest anchor entry. Returns
/// (seq, root) on success; named errors otherwise.
fn anchor_verify(root: &Path, built: &Built) -> Result<(usize, String), Vec<String>> {
    let (note, entries) = anchor_load(root)?;
    let latest = anchor_verify_chain(note.as_deref(), &entries)?;
    let snapshot = anchor_snapshot(root, built).map_err(|e| vec![e])?;
    let mut errors = Vec::new();
    if get_usize(&latest, "segments") != Some(DENOMINATOR.len()) {
        errors.push(format!(
            "{ANCHOR_REL}: latest anchor entry segments {:?} != {} \
             (denominator expanded or shrunk without the deliberate \
             --anchor-append act; chain is stale)",
            get_usize(&latest, "segments"),
            DENOMINATOR.len()
        ));
    }
    for (field, value) in &snapshot {
        if get_str(&latest, field) != Some(value.as_str()) {
            errors.push(format!(
                "{ANCHOR_REL}: latest anchor entry field {field} != live tree \
                 (bound set rewritten or regenerated without the deliberate \
                 --anchor-append act; coordinated rewrite detected while the \
                 anchor file is intact)"
            ));
        }
    }
    if errors.is_empty() {
        Ok((
            get_usize(&latest, "seq").unwrap_or(0),
            get_str(&latest, "root").unwrap_or("").to_string(),
        ))
    } else {
        Err(errors)
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Verify,
    Write,
    AnchorAppend,
}

fn run(root: &Path, mode: Mode) -> Result<i32, String> {
    let built = build(root)?;
    let segs = &built.segs;
    let artifacts: [(&str, String); 3] = [
        (
            REGISTRY_REL,
            registry_text(
                root,
                segs,
                built.proof_map_entries,
                built.obligations_total,
                built.obligations_distinct_fn,
                &built.obligations_sha256,
            ),
        ),
        (EXPLANATION_REL, explanation_text(segs)),
        (LEAN_REL, lean_text(segs)),
    ];
    let mut errors = built.errors.clone();
    let mut anchor_info: Option<(usize, String)> = None;
    if mode == Mode::AnchorAppend {
        // The deliberate rebind act: refuse unless the tree is
        // internally consistent (build clean, artifacts equal
        // regeneration), then chain the new root visibly. An
        // existing chain must verify first; appending never
        // repairs a tampered chain silently.
        for (rel, expected) in &artifacts {
            match std::fs::read_to_string(root.join(rel)) {
                Ok(actual) if actual == *expected => {}
                Ok(_) => errors.push(format!(
                    "{rel} != deterministic regeneration; run --write and \
                     review before --anchor-append"
                )),
                Err(e) => errors.push(format!("{rel}: {e}")),
            }
        }
        if errors.is_empty() {
            match anchor_snapshot(root, &built) {
                Ok(snapshot) => {
                    let existing = if root.join(ANCHOR_REL).exists() {
                        match anchor_load(root).and_then(|(note, e)| {
                            anchor_verify_chain(note.as_deref(), &e).map(|latest| (e, latest))
                        }) {
                            Ok(pair) => Some(pair),
                            Err(errs) => {
                                errors.extend(errs);
                                None
                            }
                        }
                    } else {
                        None
                    };
                    if errors.is_empty() {
                        let (mut entries, seq, prev) = match &existing {
                            Some((entries, latest)) => (
                                entries.clone(),
                                get_usize(latest, "seq").unwrap_or(0) + 1,
                                get_str(latest, "root").unwrap_or("").to_string(),
                            ),
                            None => (Vec::new(), 1, GENESIS_PREV.to_string()),
                        };
                        let already = existing.as_ref().is_some_and(|(_, latest)| {
                            snapshot
                                .iter()
                                .all(|(f, v)| get_str(latest, f) == Some(v.as_str()))
                        });
                        if already {
                            let (_, latest) = existing.unwrap();
                            anchor_info = Some((
                                get_usize(&latest, "seq").unwrap_or(0),
                                get_str(&latest, "root").unwrap_or("").to_string(),
                            ));
                            println!(
                                "ATLAS ANCHOR already chained seq={} root={} \
                                 (no append; external publication pending)",
                                anchor_info.as_ref().unwrap().0,
                                anchor_info.as_ref().unwrap().1
                            );
                        } else {
                            let entry =
                                anchor_entry_value(seq, &prev, DENOMINATOR.len(), &snapshot);
                            let root_hash = get_str(&entry, "root").unwrap_or("").to_string();
                            entries.push(entry);
                            let doc = Value::obj(vec![
                                ("schema", Value::s(ANCHOR_SCHEMA)),
                                ("note", Value::s(ANCHOR_NOTE)),
                                ("entries", Value::Arr(entries)),
                            ]);
                            let path = root.join(ANCHOR_REL);
                            if let Some(parent) = path.parent() {
                                std::fs::create_dir_all(parent)
                                    .map_err(|e| format!("{}: {e}", parent.display()))?;
                            }
                            std::fs::write(
                                &path,
                                format!("{}\n", dumps(&doc, Some(2), false, false)),
                            )
                            .map_err(|e| format!("{}: {e}", path.display()))?;
                            println!(
                                "ATLAS ANCHOR appended seq={seq} root={root_hash} \
                                 prev_root={prev} external_anchor=null \
                                 (publication pending Mohamed decision)"
                            );
                            anchor_info = Some((seq, root_hash));
                        }
                    }
                }
                Err(e) => errors.push(e),
            }
        }
    } else if mode == Mode::Write {
        for (rel, text) in &artifacts {
            let path = root.join(rel);
            if let Some(parent) = path.parent() {
                std::fs::create_dir_all(parent)
                    .map_err(|e| format!("{}: {e}", parent.display()))?;
            }
            std::fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
            println!("wrote {rel} ({} bytes)", text.len());
        }
    } else {
        for (rel, expected) in &artifacts {
            match std::fs::read_to_string(root.join(rel)) {
                Ok(actual) if actual == *expected => {}
                Ok(_) => errors.push(format!(
                    "{rel} != deterministic regeneration from the live product \
                     tree (drift or hand edit; regenerate with --write after review)"
                )),
                Err(e) => errors.push(format!("{rel}: {e}")),
            }
        }
        if let Ok(lean_src) = std::fs::read_to_string(root.join(LEAN_REL)) {
            errors.extend(lean_structural_errors(&lean_src, segs));
        }
    }
    if mode != Mode::AnchorAppend {
        match anchor_verify(root, &built) {
            Ok(info) => anchor_info = Some(info),
            Err(errs) => errors.extend(errs),
        }
    }
    let total_fn: usize = segs.iter().map(|s| s.fn_count).sum();
    let total_items: usize = segs.iter().map(|s| s.items.len()).sum();
    let empty = segs.iter().filter(|s| s.items.is_empty()).count();
    let theorems = GENERAL_THEOREMS.len() + TAIL_THEOREMS.len() + segs.len();
    if errors.is_empty() {
        println!(
            "ATLAS SELFBIND {} segments={}/{} \
             crates=mizan-atlas-tools+mizan-small-tools+mizan-gates-a \
             fn_extracted={} \
             items_extracted={} segments_without_items={} theorems={} \
             proof_map_entries={} outside_denominator={} obligations={} \
             distinct_target_fn={}/{} anchor_seq={} anchor_root={} external_anchor=pending scope=\
             model-level binding plus sampled behavioral obligations plus \
             local hash-chain anchor, not Rust=Lean, not code correctness",
            match mode {
                Mode::Write => "WRITTEN",
                Mode::AnchorAppend => "ANCHOR-APPENDED",
                Mode::Verify => "OK",
            },
            segs.len(),
            DENOMINATOR.len(),
            total_fn,
            total_items,
            empty,
            theorems,
            built.proof_map_entries,
            OUTSIDE_DENOMINATOR.len(),
            built.obligations_total,
            built.obligations_distinct_fn,
            total_fn,
            anchor_info.as_ref().map(|(seq, _)| *seq).unwrap_or(0),
            anchor_info
                .as_ref()
                .map(|(_, root)| root.as_str())
                .unwrap_or(""),
        );
        Ok(0)
    } else {
        for e in &errors {
            eprintln!("FAIL {e}");
        }
        eprintln!(
            "ATLAS SELFBIND FAIL errors={} segments={} scope=model-level \
             binding plus sampled obligations plus local anchor",
            errors.len(),
            segs.len()
        );
        Ok(1)
    }
}

fn main() -> ExitCode {
    let argv: Vec<String> = std::env::args().skip(1).collect();
    let mut mode = Mode::Verify;
    let mut mode_set = false;
    let mut root: Option<PathBuf> = None;
    let mut i = 0;
    while i < argv.len() {
        match argv[i].as_str() {
            "--write" | "--anchor-check" | "--anchor-append" => {
                if mode_set {
                    eprintln!("--write/--anchor-check/--anchor-append are mutually exclusive");
                    return ExitCode::from(2);
                }
                mode_set = true;
                mode = match argv[i].as_str() {
                    "--write" => Mode::Write,
                    "--anchor-append" => Mode::AnchorAppend,
                    _ => Mode::Verify,
                };
            }
            "--root" => {
                i += 1;
                match argv.get(i) {
                    Some(v) => root = Some(PathBuf::from(v)),
                    None => {
                        eprintln!("--root needs a path");
                        return ExitCode::from(2);
                    }
                }
            }
            "-h" | "--help" => {
                println!(
                    "usage: check_atlas_selfbind [--write|--anchor-check|\
                     --anchor-append] [--root PATH]\n\
                     default/--anchor-check: verify Atlas self-binding against \
                     deterministic regeneration and the anchor chain \
                     (fail-closed)\n--write: regenerate registry, explanation \
                     and lean/{LEAN_FILE} (never writes the anchor file)\n\
                     --anchor-append: chain the current bound-set root into \
                     {ANCHOR_REL} (deliberate rebind act)"
                );
                return ExitCode::from(0);
            }
            other => {
                eprintln!("unknown argument: {other}");
                return ExitCode::from(2);
            }
        }
        i += 1;
    }
    let root = root.unwrap_or_else(gate_root);
    match run(&root, mode) {
        Ok(code) => ExitCode::from(code as u8),
        Err(msg) => {
            eprintln!("FAIL {msg}");
            ExitCode::from(1)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extracts_all_kinds_and_qualifiers() {
        let text = "pub fn a() {}\nfn b() {}\npub(crate) async unsafe fn c() {}\nconst fn d() {}\nconst MAX: usize = 3;\npub struct S;\nenum E { A }\npub trait T {}\ntype Alias = u8;\nstatic COUNT: u8 = 0;\npub mod inner {}\nunion U { x: u8 }\nmacro_rules! m { () => {} }\n    fn method(&self) {}\npub use std::fmt;\nimpl S {}\nlet x = 1;\n";
        assert_eq!(
            extract_items(text),
            vec![
                "fn:a",
                "fn:b",
                "fn:c",
                "fn:d",
                "const:MAX",
                "struct:S",
                "enum:E",
                "trait:T",
                "type:Alias",
                "static:COUNT",
                "mod:inner",
                "union:U",
                "macro:m",
                "fn:method",
            ]
        );
    }

    #[test]
    fn extractor_fn_shape_probes_match_declared_scope() {
        // Rung8 bar 1 acceptance probes: check_proof_map
        // count_functions pins the same table with the same counts,
        // so extractor fn == counter on every probe.
        let counted = [
            "const fn a() {}",
            "pub const fn a() {}",
            "const unsafe fn a() {}",
            "unsafe async fn a() {}",
            "extern \"C\" fn a() {}",
            "pub extern \"C\" fn a() {}",
            "extern fn a() {}",
            "default fn a() {}",
            "default unsafe fn a() {}",
            "\tconst fn a() {}",
            "fn a() {}",
            "pub fn a() {}",
            "pub(crate) fn a() {}",
            "async fn a() {}",
            "unsafe fn a() {}",
            "async unsafe fn a() {}",
            "pub(in crate::x) fn a() {}",
        ];
        for probe in counted {
            assert_eq!(extract_items(probe), vec!["fn:a"], "probe {probe:?}");
        }
        // Declared residuals, exact behaviour (see SCOPE).
        assert_eq!(extract_items("fn\nname() {}"), Vec::<String>::new());
        assert_eq!(extract_items("fn 123() {}"), Vec::<String>::new());
        assert_eq!(extract_items("fn café() {}"), vec!["fn:caf"]);
        assert_eq!(extract_items("fn r#match() {}"), vec!["fn:r"]);
        let continuation = format!("let s = \"a\\\n{}fn phantom() {{}}\";", " ".repeat(12));
        assert_eq!(extract_items(&continuation), vec!["fn:phantom"]);
        // Repair2 H1 shapes: identical table pinned in check_proof_map
        // count_functions with the same fn counts; no bogus const:*
        // item, no missed fn, real static/macro names.
        for probe in [
            "const extern fn a() {}",
            "const extern \"C\" fn a() {}",
            "const default fn a() {}",
            "const const fn a() {}",
            "const pub fn a() {}",
            "const pub(crate) fn a() {}",
            "async pub fn a() {}",
            "pub pub fn a() {}",
        ] {
            assert_eq!(extract_items(probe), vec!["fn:a"], "probe {probe:?}");
        }
        assert_eq!(extract_items("const trait T {}"), vec!["trait:T"]);
        assert_eq!(
            extract_items("static mut COUNT: u8 = 0;"),
            vec!["static:COUNT"]
        );
        assert_eq!(
            extract_items("pub static mut COUNT: u8 = 0;"),
            vec!["static:COUNT"]
        );
        assert_eq!(
            extract_items("pub macro_rules! m { () => {} }"),
            vec!["macro:m"]
        );
        assert_eq!(
            extract_items("pub(crate) macro_rules! m { () => {} }"),
            vec!["macro:m"]
        );
        assert_eq!(extract_items("const MAX: usize = 3;"), vec!["const:MAX"]);
    }

    #[test]
    fn forged_external_anchor_objects_refuse_fail_closed() {
        let snap: Vec<(String, String)> = ANCHOR_FIELDS
            .iter()
            .map(|f| (f.to_string(), "a".repeat(64)))
            .collect();
        let honest = anchor_entry_value(1, GENESIS_PREV, DENOMINATOR.len(), &snap);
        assert!(anchor_verify_chain(Some(ANCHOR_NOTE), std::slice::from_ref(&honest)).is_ok());
        let entry_root = get_str(&honest, "root").unwrap_or("").to_string();
        for claimed in ["a".repeat(64), entry_root.clone(), "not-hex".to_string()] {
            let mut forged = honest.clone();
            if let Value::Obj(pairs) = &mut forged {
                for (k, v) in pairs.iter_mut() {
                    if k == "external_anchor" {
                        *v = Value::obj(vec![
                            ("kind", Value::s("forged")),
                            ("root", Value::s(&claimed)),
                            ("locator", Value::s("nowhere")),
                        ]);
                    }
                }
            }
            let errs = anchor_verify_chain(Some(ANCHOR_NOTE), &[forged]).unwrap_err();
            assert!(
                errs.iter()
                    .any(|e| e.contains("entry 1") && e.contains("external_anchor")),
                "claimed {claimed}: {errs:?}"
            );
        }
        // Malformed shapes refuse too: extra field, empty locator.
        for bad_obj in [
            Value::obj(vec![
                ("kind", Value::s("x")),
                ("root", Value::s(&entry_root)),
                ("locator", Value::s("y")),
                ("extra", Value::s("z")),
            ]),
            Value::obj(vec![
                ("kind", Value::s("x")),
                ("root", Value::s(&entry_root)),
                ("locator", Value::s("")),
            ]),
        ] {
            let mut forged = honest.clone();
            if let Value::Obj(pairs) = &mut forged {
                for (k, v) in pairs.iter_mut() {
                    if k == "external_anchor" {
                        *v = bad_obj.clone();
                    }
                }
            }
            assert!(anchor_verify_chain(Some(ANCHOR_NOTE), &[forged]).is_err());
        }
    }

    #[test]
    fn slug_derives_from_source_path() {
        assert_eq!(
            slug("crates/mizan-atlas-tools/src/bin/code_atlas.rs"),
            "src_bin_code_atlas"
        );
        assert_eq!(slug("crates/mizan-atlas-tools/src/lib.rs"), "src_lib");
        // The two reproduce_atlas segments: distinct slugs, no
        // collision with each other or with the atlas-tools 23.
        assert_eq!(
            slug("crates/mizan-small-tools/src/reproduce_atlas.rs"),
            "mizan_small_tools_src_reproduce_atlas"
        );
        assert_eq!(
            slug("crates/mizan-small-tools/src/bin/reproduce_atlas.rs"),
            "mizan_small_tools_src_bin_reproduce_atlas"
        );
        assert_eq!(
            slug("crates/mizan-gates-a/src/bin/check_atlas_selfbind.rs"),
            "mizan_gates_a_src_bin_check_atlas_selfbind"
        );
        let mut slugs: Vec<String> = DENOMINATOR.iter().map(|s| slug(s)).collect();
        slugs.sort();
        slugs.dedup();
        assert_eq!(slugs.len(), 38);
        assert_eq!(DENOMINATOR.len(), 38);
        assert_eq!(OUTSIDE_DENOMINATOR.len(), 13);
        assert!(!OUTSIDE_DENOMINATOR.contains(&DENOMINATOR[35]));
    }

    #[test]
    fn lib_segment_has_mod_items_not_empty() {
        let text = "pub mod a;\npub mod b;\n";
        assert_eq!(extract_items(text), vec!["mod:a", "mod:b"]);
    }

    #[test]
    fn lean_quote_escapes() {
        assert_eq!(lean_quote("a\"b\\c\nd"), "\"a\\\"b\\\\c\\nd\"");
    }

    #[test]
    fn structural_check_rejects_sorry_and_missing_prints() {
        let errs = lean_structural_errors("theorem x : True := by sorry\n", &[]);
        assert!(errs.iter().any(|e| e.contains("sorry")));
        assert!(errs.iter().any(|e| e.contains("inventory")));
    }

    #[test]
    fn anchor_chain_verifies_and_tamper_fails() {
        let snap: Vec<(String, String)> = ANCHOR_FIELDS
            .iter()
            .map(|f| (f.to_string(), "a".repeat(64)))
            .collect();
        let e1 = anchor_entry_value(1, GENESIS_PREV, DENOMINATOR.len(), &snap);
        let root1 = get_str(&e1, "root").unwrap_or("").to_string();
        let mut snap2 = snap.clone();
        snap2[0].1 = "b".repeat(64);
        let e2 = anchor_entry_value(2, &root1, DENOMINATOR.len(), &snap2);
        assert!(anchor_verify_chain(Some(ANCHOR_NOTE), &[e1.clone(), e2.clone()]).is_ok());
        // Repair2 H3: forged or missing note refuses, named.
        for bad_note in [Some("published externally, trust me"), None] {
            let errs = anchor_verify_chain(bad_note, &[e1.clone(), e2.clone()]).unwrap_err();
            assert!(errs.iter().any(|e| e.contains("note")), "{errs:?}");
        }
        // Tampered snapshot field in entry 2 breaks its root.
        let mut bad = e2.clone();
        if let Value::Obj(pairs) = &mut bad {
            for (k, v) in pairs.iter_mut() {
                if k == "registry_sha256" {
                    *v = Value::s(&"c".repeat(64));
                }
            }
        }
        assert!(anchor_verify_chain(Some(ANCHOR_NOTE), &[e1.clone(), bad]).is_err());
        // Truncated / reordered history breaks linkage.
        assert!(anchor_verify_chain(Some(ANCHOR_NOTE), &[e2]).is_err());
        assert!(anchor_verify_chain(Some(ANCHOR_NOTE), &[]).is_err());
        // Root depends on prev_root and on every snapshot field.
        assert_ne!(
            anchor_root(GENESIS_PREV, DENOMINATOR.len(), &snap),
            anchor_root(&root1, DENOMINATOR.len(), &snap)
        );
        assert_ne!(
            anchor_root(GENESIS_PREV, DENOMINATOR.len(), &snap),
            anchor_root(GENESIS_PREV, DENOMINATOR.len(), &snap2)
        );
        // Rung10 expansion: a historical 26-segment entry keeps its
        // root and chains into a 36-segment entry; the legacy note
        // is accepted as an exact historical string, and a
        // shrinking denominator along the chain refuses.
        let old = anchor_entry_value(1, GENESIS_PREV, 26, &snap);
        let old_root = get_str(&old, "root").unwrap_or("").to_string();
        let new = anchor_entry_value(2, &old_root, DENOMINATOR.len(), &snap2);
        assert!(anchor_verify_chain(Some(LEGACY_ANCHOR_NOTE), &[old.clone(), new]).is_ok());
        let shrunk = anchor_entry_value(2, &old_root, 25, &snap2);
        assert!(anchor_verify_chain(Some(ANCHOR_NOTE), &[old, shrunk]).is_err());
    }

    #[test]
    fn effects_and_panic_counts_are_syntactic() {
        let text = "std::fs::read(p).unwrap(); panic!(\"x\");";
        assert!(effects_text(text).contains("std::fs/fs:: = 2"));
        assert!(panic_text(text).contains(".unwrap( = 1"));
        assert!(panic_text(text).contains("panic!( = 1"));
    }
}
