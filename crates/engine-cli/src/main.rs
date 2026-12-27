//! CLI for the Rust engine port.
//!
//! * `gen --seed N --family F --size WxH [--content multi]
//!   [--deviations D]` -- one JSON object
//!   `{seed,family,width,height,unique,ideal_rows,rules,prompt,
//!   prompt_symbol,description}` (`ideal_rows` are the canonical
//!   `color=symbol` rows; `rules` are `{kind,params}` objects).
//!   No-exceptions certificate gate: when no attempt proves a
//!   unique ideal, or the generated task's certificate does not
//!   re-verify from its own rules+ideal, this is a loud error —
//!   an uncertified task is never emitted for measurement. The
//!   same gate applies to `semantic`, `custom`, `compositional`
//!   (emission and verdicts) and `score` (the rebuilt task must
//!   re-prove uniqueness before any verdict is produced).
//! * `semantic --kind arithmetic --a 47 --b 58 --op +` -- similar
//!   JSON (`--kind glyph --ch ي`, `--kind word --word AB`).
//! * `custom` -- reads a custom-question JSON spec from stdin
//!   (engine/custom.py format) and prints the task JSON
//!   `{kind,task_id,seed,width,height,unique,answer_text,
//!   answer_type,candidates,bbox,part_bboxes,filled,ideal_rows,
//!   prompt,prompt_style,leak_allowed,description}`. Input may
//!   instead be a wrapper `{"spec": {...}, "answers": [...]}`;
//!   then `verdicts` (verify_custom_answer per answer) is added.
//!   Invalid specs exit nonzero with the spec errors on stderr.
//! * `compositional --seed N [--answers-stdin]` -- compositional
//!   task JSON `{kind,task_id,seed,width,height,unique,filled,
//!   ideal_rows,prompt,description,parts:[...]}`; with
//!   `--answers-stdin`, stdin is a JSON array of answer strings
//!   and `verdicts` (joint verdict + per-part diagnostics) is
//!   added.
//! * `battery (--preset easy|medium|hard|extreme | --profile
//!   profile.json) [--count N] [--seed-start S]
//!   [--strict-distinct | --allow-collisions]
//!   [--seed-encoding slot|grid_index]
//!   [--max-attempts-per-slot N]` -- customizable
//!   task/difficulty battery: rotates through every combination
//!   of the declared parameter grid (families x sizes x contents
//!   x symbols) with fresh seeds, stratified execution order.
//!   Strict-distinct is the default: duplicate prompt+ideal
//!   candidates advance the seed deterministically and are
//!   counted (`seeds_consumed`/`seeds_skipped`); exhaustion of a
//!   finite task space is a loud error, never an emitted
//!   collision. `grid_index` encoding derives the parameter
//!   combination from the seed (`grid[seed % grid_size]`).
//!   Profile JSON keys: preset, families, sizes, contents,
//!   symbols, permutation, seed_start, count, custom_specs,
//!   strict_distinct, seed_encoding, max_attempts_per_slot.
//!   `--view executor|scorer|legacy` (default legacy, the
//!   schema-2 file carrying seed+ideal, scorer-side only):
//!   executor emits the schema-3 executor view (task_ref +
//!   prompt only, no seed/ideal/answer — the file the tested
//!   model/runner may see), scorer emits the schema-3 scorer
//!   view binding task_refs to seed/ideal/provenance under
//!   one binding_hash shared with the executor view.
//! * `score [--profile profile.json]` -- reads JSON from stdin
//!   `{task:{...gen output...}, answer:"..."}` and prints
//!   `{verdict,content_score,form_score,content_error_rate,
//!   form_error_rate,profile,exact_ideal,penalty,relative_score}`.
//!   The task is rebuilt from its canonical `description`; the
//!   answer format is word format when it contains `=` or `,`,
//!   else symbol format. The optional scoring profile (file via
//!   `--profile`, or a `"profile"` object in the stdin JSON)
//!   adjusts only the relative layer: verdict and the proven
//!   ideal are fixed core and cannot be configured. An optional
//!   `"semantic_correct"` boolean feeds the semantic weight.
//!
//! * `extension list|validate|gen|battery|score` -- complexity
//!   extensions on the extension contract (engine-extensions):
//!   `list` names registered extensions with their uniqueness
//!   obligations; `validate --name N` probes the contract
//!   invariants; `gen --name N --seed S [--param k=v ...]` emits
//!   one task `{extension,seed,params,unique,prompt,ideal,
//!   metadata}` (`--view executor|scorer` emits the schema-3
//!   views instead); `battery --name N --count C --seed-start S
//!   [--param k=v ...] [--view executor|scorer|legacy]` emits a
//!   strict-distinct battery from a validated extension
//!   (crosslingual-invariance always through secret-mapped
//!   seeds + shuffled presentation, breaking its 4680 seed
//!   period and ideal-triple order leak); `score --name N --seed S [--param k=v
//!   ...]` reads `{"answer": "..."}` from stdin, regenerates the
//!   task deterministically and prints verdict + content/form +
//!   classification. Every measurement entry point here (`gen`,
//!   `battery`, `score`, `hunt`, `break`) goes through the
//!   registry's certified APIs (`Registry::generate_task` /
//!   `generate_battery` / `score_task`, the last certifying via
//!   `Registry::certify_task` before scoring): no task is ever
//!   emitted or scored from a direct `extension.generate` /
//!   `extension.score` call, and an uncertified task (unproven
//!   uniqueness, forged certificate, nondeterminism) is a loud
//!   error, never a silently emitted or scored task.
//!   Extensions: `noise-channel`
//!   (style|density|language|kind|question|answer),
//!   `mixed-language` (style|languages|source|data_file|form|
//!   separator|question|answer) over a built-in dataset of
//!   over 1000 entries plus optional user data files, and
//!   `glyph-drawing` (letter|alphabet|mode|ink|dot|empty|
//!   margin), and `relational-rules` (level|mode|size|symbols|
//!   rules): dynamic per-seed rules between symbols interlocked
//!   with a colour law, one CSP-certified unique board. `extension dataset [--data-file path]` reports
//!   built-in (and user) dataset size, distinct count, forms.
//!
//! * `leaderboard [--format md|json] [--require-provenance]
//!   [--official-scorer scorer.json [--official-executor
//!   executor.json] [--max-provider-error-fraction F]]
//!   LABEL=results.jsonl [--note LABEL=text] ...` --
//!   leaderboard by capability
//!   track (spatial 2D, noise/multilingual, glyph drawing,
//!   semantic/compositional, custom question, READ economy)
//!   from result JSONL files; per-track strict/content/error
//!   first, overall only alongside them, never one merged
//!   number alone. Duplicate scored rows collapse only when
//!   identical; provider errors are counted separately.
//!   With `--official-scorer`, admission is official:
//!   exact-once against the scorer battery registry, every
//!   reply re-scored, provider-error rows only with
//!   provider-failure text + usage_present:false under the
//!   attrition bound (default 0.5), diagnostic
//!   headline=false rows refused; `--official-executor`
//!   cross-checks the executor view against the scorer file.
//!   Row-only mode stays diagnostic.
//! * `analyze LABEL=results.jsonl ...` -- provider-neutral
//!   offline replay/report over existing result JSONL (no
//!   provider calls, headline ruler unchanged): per-label
//!   strict rate + Wilson 95% interval, identical-duplicate
//!   collapse with partial/error rows counted, repeatability
//!   across attempts of one id, descriptive difficulty bands
//!   by family/track/level, noise-dose curve by density/level
//!   with trapezoidal area, correctness-gated READ Pareto
//!   frontier (model_length vs economy), and cross-lingual
//!   invariance when language/pair_id fields are present
//!   (explicit `no_data` otherwise). Output is one JSON object.
//!
//! * `adaptive --track T [--budget N] [--outcomes 1010]
//!   [--ladder]` -- dynamic-difficulty staircase: 21 monotone
//!   levels per track (size/coupling/permutation/dose/density/
//!   languages/length/deviations), binary-search ceiling finding,
//!   uncertainty-aware stopping. `--outcomes` replays recorded
//!   strict outcomes (1=pass, 0=fail) at the controller's probe
//!   levels and reports bracket/ceiling/uncertainty/next probe;
//!   `--ladder` prints every level's parameters. Adaptivity picks
//!   the next difficulty only; the verdict ruler is unchanged.
//! * `escalate [--start L] [--budget N] [--outcomes 1110]` --
//!   open-ended ceiling escalation past 100%: exponential climb
//!   while passing, binary-search bracket after first failure;
//!   passing everything reports `ceiling_above_tested` (lower
//!   bound only), never a located ceiling.
//! * `attack --observations task:track:family:axis:level:seed:
//!   outcome:kind,... [--away N]` -- collect systematic error
//!   patterns and design same-family targeted probes (confirm
//!   eased/hardened, away-from-pattern on other axes, strength
//!   escalation). Diagnostic/adversarial only.
//! * `compare --a OBS --b OBS [--allow-intersection]` -- two
//!   models on the same task ids: shared/exclusive systematic
//!   weaknesses and discordant tasks, exact counts.
//! * `manual` -- user-authored test with SEPARATE user criteria
//!   (Mohamed, 2026-12-19): stdin JSON
//!   `{"suite":{name,bands,items:[{id,question,ideal_answer,
//!   possible:[{answer,fraction|points,label}],rubric:[{name,
//!   terms,points}],max_points,pass_fraction,match,family,axis,
//!   modality,level}]},"answers":{id:answer},"model":"A"}` or
//!   `"models":{"A":{...},"B":{...}}` for two-model error-pattern
//!   comparison on the user's own test. Threshold bands map a
//!   reached fraction to the user's label/mapped score. Manual
//!   results are never headline (`headline:false`,
//!   `unique_ideal_proven:false` in every report).
//!
//! Std only: JSON emit/parse is hand-rolled below.

use engine::adaptive::{ladder_json, AdaptiveState, Track};
use engine::battery::{
    battery_canary, derive_secret_seed, generate_battery, seed_commitment, task_fingerprint,
    BatteryProfile,
};
use engine::binding::{
    core_battery_views, cross_check_views, extension_battery_views, generate_crosslingual_battery,
    official_registry, parse_scorer_json, validate_executor_json, CROSSLINGUAL_EXTENSION,
};
use engine::compositional::{generate_compositional_task, CompositionalOptions};
use engine::custom::{generate_custom_task, JsonValue};
use engine::dataset::{builtin_dataset, distinct_count, load_user_dataset};
use engine::diagnostic::{parse_observations, profile_json};
use engine::drawing::{generate_propagation_task, PropagationOptions};
use engine::error_patterns::{
    attack_report_json, attack_rounds_json, escalation_input_guard, full_comparison_json,
    parse_attack_rounds, parse_pattern_observations, EscalationState,
};
use engine::extension::{ExtensionParams, Registry};
use engine::json_str;
use engine::manual_tests::manual_from_json;
use engine::scoring::{score_with_profile, ScoringProfile};
use engine::semantic::{
    generate_arithmetic_task, generate_glyph_task, generate_word_task, plain_rows, SemanticOptions,
};
use engine::textgen;
use engine::thinking_trace::{space_from_json, trace_from_json};
use engine::uniqueness::verify_task_certificate;
use engine::verify::verify_answer;
use engine_complexity::shortcut_gate::{fill_baseline_violations, gate_task};
use engine_core::{fmt_f64, valid_json_number};
use std::io::Read;
use std::process::ExitCode;

fn main() -> ExitCode {
    // `std::env::args` panics on a non-UTF-8 argument (fuzz
    // 2026-12-23); collect via args_os and refuse loudly.
    let mut args: Vec<String> = Vec::new();
    for (i, arg) in std::env::args_os().skip(1).enumerate() {
        match arg.into_string() {
            Ok(a) => args.push(a),
            Err(_) => {
                eprintln!("error: argument {} is not valid UTF-8", i + 1);
                return ExitCode::FAILURE;
            }
        }
    }
    match run(&args) {
        Ok(out) => {
            // Broken pipe (piping to `head`) is a clean exit,
            // not a println! panic (prior fuzz round).
            use std::io::Write as _;
            let mut stdout = std::io::stdout().lock();
            match writeln!(stdout, "{out}") {
                Ok(()) => ExitCode::SUCCESS,
                Err(e) if e.kind() == std::io::ErrorKind::BrokenPipe => ExitCode::SUCCESS,
                Err(e) => {
                    eprintln!("error: writing stdout: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::FAILURE
        }
    }
}

fn run(args: &[String]) -> Result<String, String> {
    match args.first().map(|s| s.as_str()) {
        Some("gen") => cmd_gen(&args[1..]),
        Some("semantic") => cmd_semantic(&args[1..]),
        Some("score") => cmd_score(&args[1..]),
        Some("custom") => cmd_custom(&args[1..]),
        Some("compositional") => cmd_compositional(&args[1..]),
        Some("battery") => cmd_battery(&args[1..]),
        Some("extension") => cmd_extension(&args[1..]),
        Some("leaderboard") => cmd_leaderboard(&args[1..]),
        Some("analyze") => cmd_analyze(&args[1..]),
        Some("adaptive") => cmd_adaptive(&args[1..]),
        Some("diagnose") => cmd_diagnose(&args[1..]),
        Some("escalate") => cmd_escalate(&args[1..]),
        Some("attack") => cmd_attack(&args[1..]),
        Some("compare") => cmd_compare(&args[1..]),
        Some("manual") => cmd_manual(&args[1..]),
        Some("trace") => cmd_trace(&args[1..]),
        Some("space") => cmd_space(&args[1..]),
        Some("attack-rounds") => cmd_attack_rounds(&args[1..]),
        Some("ui") => engine::ui::cmd_ui(&args[1..]),
        // Double-clicking the downloaded binary (no arguments)
        // opens the easy UI directly: non-programmers never see
        // a usage error or need a terminal (Mohamed, 2026-12-18).
        None => engine::ui::cmd_ui(&[]),
        _ => Err(
            "usage: symbol-engine gen --seed N --family F --size WxH [--content multi] [--deviations D] | semantic --kind arithmetic --a A --b B --op OP | score [--profile profile.json] < stdin.json | custom < spec.json | compositional --seed N [--answers-stdin] | battery (--preset P | --profile profile.json) [--count N] [--seed-start S] [--view executor|scorer|legacy] | extension list|validate|gen|battery|score --name N [--seed S] [--count C] [--seed-start S] [--view executor|scorer|legacy] [--param k=v ...] | leaderboard [--format md|json] [--require-provenance] [--official-scorer scorer.json [--official-executor executor.json] [--max-provider-error-fraction F]] LABEL=results.jsonl [--note LABEL=text] | analyze LABEL=results.jsonl [LABEL=results.jsonl ...] | adaptive --track T [--budget N] [--outcomes 1010] [--ladder] | diagnose --observations track:axis:level:outcome,... | escalate [--start L] [--budget N] [--outcomes 1110] | attack --observations task:track:family:axis:level:seed:outcome:kind,... [--away N] | compare --a OBS --b OBS [--allow-intersection] | manual < suite.json | trace < traces.json | space < space.json | attack-rounds --rounds level:tasks:passes,... [--start L] | ui [--host H] [--port P]"
                .into(),
        ),
    }
}

fn cmd_adaptive(args: &[String]) -> Result<String, String> {
    validate_args(
        "adaptive",
        args,
        &["--track", "--budget", "--outcomes"],
        &["--ladder"],
        &[],
    )?;
    let track = Track::parse(&flag(args, "--track").unwrap_or_else(|| "spatial".into()))?;
    // Parse budget/outcomes before the ladder shortcut: a junk
    // --budget beside --ladder was silently ignored.
    let budget: usize = cap_usize(
        "adaptive",
        "--budget",
        flag(args, "--budget")
            .map(|v| v.parse().map_err(|_| "bad --budget".to_string()))
            .transpose()?
            .unwrap_or(32),
        100_000,
    )?;
    let outcomes = flag(args, "--outcomes").unwrap_or_default();
    if outcomes.len() > 100_000 {
        return Err("adaptive: --outcomes exceeds the 100000 limit".into());
    }
    if args.iter().any(|a| a == "--ladder") {
        if flag(args, "--budget").is_some() || flag(args, "--outcomes").is_some() {
            return Err("adaptive: --ladder takes only --track".into());
        }
        return Ok(ladder_json(track));
    }
    let mut state = AdaptiveState::new(track, budget)?;
    let probed = state.replay(&outcomes)?;
    let probed_json = probed
        .iter()
        .map(|l| l.to_string())
        .collect::<Vec<_>>()
        .join(",");
    let report = state.to_json();
    Ok(format!(
        "{{\"probed_levels\":[{}],\"report\":{}}}",
        probed_json, report
    ))
}

fn cmd_diagnose(args: &[String]) -> Result<String, String> {
    validate_args("diagnose", args, &["--observations"], &[], &[])?;
    let text = flag(args, "--observations")
        .ok_or("diagnose requires --observations track:axis:level:outcome,...")?;
    let rows = parse_observations(&text)?;
    Ok(profile_json(&rows))
}

fn cmd_escalate(args: &[String]) -> Result<String, String> {
    validate_args(
        "escalate",
        args,
        &["--start", "--budget", "--outcomes"],
        &[],
        &[],
    )?;
    // Open-ended ceiling escalation: 100% only raises a lower
    // bound; the engine keeps climbing exponentially until a
    // failure brackets the ceiling or the budget ends.
    let start: u64 = flag(args, "--start")
        .map(|v| v.parse().map_err(|_| "bad --start".to_string()))
        .transpose()?
        .unwrap_or(0);
    let budget: usize = flag(args, "--budget")
        .map(|v| v.parse().map_err(|_| "bad --budget".to_string()))
        .transpose()?
        .unwrap_or(32);
    let outcomes = flag(args, "--outcomes").unwrap_or_default();
    escalation_input_guard(start, budget, &outcomes)?;
    let mut state = EscalationState::new(start, budget)?;
    let probed = state.replay(&outcomes)?;
    let probed_json = probed
        .iter()
        .map(|l| l.to_string())
        .collect::<Vec<_>>()
        .join(",");
    Ok(format!(
        "{{\"probed_levels\":[{}],\"report\":{}}}",
        probed_json,
        state.to_json()
    ))
}

fn cmd_attack(args: &[String]) -> Result<String, String> {
    validate_args("attack", args, &["--observations", "--away"], &[], &[])?;
    // Error-pattern attack design: collect systematic patterns,
    // plan same-family targeted probes (confirm + away-from-
    // pattern + strength escalation). Diagnostic only.
    let text = flag(args, "--observations").ok_or(
        "attack requires --observations task:track:family:axis:level:seed:outcome:kind,...",
    )?;
    let away: usize = cap_usize(
        "attack",
        "--away",
        flag(args, "--away")
            .map(|v| v.parse().map_err(|_| "bad --away".to_string()))
            .transpose()?
            .unwrap_or(3),
        100_000,
    )?;
    if text.len() > 1_000_000 {
        return Err("attack: --observations exceeds the 1000000 limit".into());
    }
    let rows = parse_pattern_observations(&text)?;
    Ok(attack_report_json(&rows, away))
}

fn cmd_compare(args: &[String]) -> Result<String, String> {
    validate_args(
        "compare",
        args,
        &["--a", "--b"],
        &["--allow-intersection"],
        &[],
    )?;
    // Two models, same tasks: exact error-pattern comparison.
    let a_text = flag(args, "--a").ok_or("compare requires --a OBS --b OBS")?;
    let b_text = flag(args, "--b").ok_or("compare requires --a OBS --b OBS")?;
    if a_text.len() > 1_000_000 || b_text.len() > 1_000_000 {
        return Err("compare: observations exceed the 1000000 limit".into());
    }
    let a = parse_pattern_observations(&a_text)?;
    let b = parse_pattern_observations(&b_text)?;
    let allow = args.iter().any(|x| x == "--allow-intersection");
    full_comparison_json(&a, &b, allow)
}

fn cmd_manual(args: &[String]) -> Result<String, String> {
    validate_args("manual", args, &[], &[], &[])?;
    // User-authored test, separate criteria, never headline.
    let input = read_stdin()?;
    let value = JsonValue::parse(&input).map_err(|e| format!("invalid JSON: {e}"))?;
    manual_from_json(&value)
}

fn cmd_trace(args: &[String]) -> Result<String, String> {
    validate_args("trace", args, &[], &[], &[])?;
    // Thinking-pattern tracking: premise DAG, first error,
    // cascade, shortest effective path, effort/tokens, diff,
    // temporal error patterns. Diagnostic, never headline.
    let input = read_stdin()?;
    let value = JsonValue::parse(&input).map_err(|e| format!("invalid JSON: {e}"))?;
    trace_from_json(&value)
}

fn cmd_space(args: &[String]) -> Result<String, String> {
    validate_args("space", args, &[], &[], &[])?;
    // Generalized possibility space, any modality: check_no_ideal
    // (executable verifiers, no ideal), brute_force (enumerate),
    // proven_ideal (no-good cut uniqueness), generate (witness
    // produced directly with the puzzle).
    let input = read_stdin()?;
    let value = JsonValue::parse(&input).map_err(|e| format!("invalid JSON: {e}"))?;
    space_from_json(&value)
}

fn cmd_attack_rounds(args: &[String]) -> Result<String, String> {
    validate_args("attack-rounds", args, &["--rounds", "--start"], &[], &[])?;
    // Escalate rounds until a confirmed 0% round; higher
    // surviving rounds = higher attack score.
    let text =
        flag(args, "--rounds").ok_or("attack-rounds requires --rounds level:tasks:passes,...")?;
    let start: u64 = flag(args, "--start")
        .map(|v| v.parse().map_err(|_| "bad --start".to_string()))
        .transpose()?
        .unwrap_or(0);
    let rounds = parse_attack_rounds(&text)?;
    Ok(attack_rounds_json(&rounds, start))
}

fn cmd_leaderboard(args: &[String]) -> Result<String, String> {
    // Duplicate --format was first-wins silent (fuzz round 2,
    // 2026-12-23): the rendered format could differ from the
    // last one the operator typed.
    if args.iter().filter(|a| *a == "--format").count() > 1 {
        return Err("duplicate --format".into());
    }
    if args.iter().filter(|a| *a == "--require-provenance").count() > 1 {
        return Err("duplicate --require-provenance".into());
    }
    for flag_name in [
        "--official-scorer",
        "--official-executor",
        "--max-provider-error-fraction",
    ] {
        if args.iter().filter(|a| *a == flag_name).count() > 1 {
            return Err(format!("duplicate {flag_name}"));
        }
    }
    let format = flag(args, "--format").unwrap_or_else(|| "md".to_string());
    if format != "md" && format != "json" {
        return Err(format!("bad --format {format:?} (expected md|json)"));
    }
    let require_provenance = args.iter().any(|a| a == "--require-provenance");
    let mut notes: Vec<(String, String)> = Vec::new();
    let mut inputs: Vec<(String, String)> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--format" => {
                // A trailing --format with no value must not be
                // silently ignored (falling back to md).
                args.get(i + 1).ok_or("--format needs md|json")?;
                i += 2;
            }
            "--require-provenance" => i += 1,
            "--official-scorer" | "--official-executor" | "--max-provider-error-fraction" => {
                args.get(i + 1)
                    .ok_or_else(|| format!("{} needs a value", args[i]))?;
                i += 2;
            }
            "--note" => {
                let spec = args.get(i + 1).ok_or("--note needs LABEL=text")?;
                let (label, text) = spec.split_once('=').ok_or("--note needs LABEL=text")?;
                if label.trim().is_empty() {
                    return Err("--note label must not be empty".into());
                }
                if label.chars().any(char::is_control) || text.chars().any(char::is_control) {
                    return Err("--note label/text must not contain control characters".into());
                }
                if notes.iter().any(|(l, _)| l == label) {
                    return Err(format!("duplicate --note for label {label:?}"));
                }
                notes.push((label.to_string(), text.to_string()));
                i += 2;
            }
            spec if spec.starts_with('-') => {
                return Err(format!(
                    "unknown leaderboard argument {spec:?} (expected --format, --require-provenance, --official-scorer, --official-executor, --max-provider-error-fraction, --note, or LABEL=results.jsonl)"
                ));
            }
            spec => {
                let (label, path) = spec
                    .split_once('=')
                    .ok_or("leaderboard inputs are LABEL=results.jsonl")?;
                if label.trim().is_empty() || path.is_empty() {
                    return Err(format!(
                        "bad leaderboard input {spec:?} (expected LABEL=results.jsonl)"
                    ));
                }
                if label.chars().any(char::is_control) {
                    return Err(format!(
                        "leaderboard label {label:?} contains control characters"
                    ));
                }
                // Labels render verbatim into the markdown
                // report; metacharacters inject structure
                // (prior fuzz round). Note text stays free.
                if label
                    .chars()
                    .any(|c| matches!(c, '|' | '`' | '<' | '>' | '[' | ']'))
                    || label.trim_start().starts_with('#')
                {
                    return Err(format!(
                        "leaderboard label {label:?} contains markdown metacharacters"
                    ));
                }
                let label = label.trim();
                // Duplicate labels would merge two result files
                // under one model name (analyze already refuses).
                if inputs.iter().any(|(l, _)| l == label) {
                    return Err(format!("duplicate leaderboard label {label:?}"));
                }
                inputs.push((label.to_string(), path.to_string()));
                i += 1;
            }
        }
    }
    if inputs.is_empty() {
        return Err("leaderboard needs at least one LABEL=results.jsonl".into());
    }
    for (label, _) in &notes {
        if !inputs.iter().any(|(l, _)| l == label) {
            return Err(format!(
                "--note label {label:?} has no matching leaderboard input"
            ));
        }
    }
    // Official admission (red/blue 2026-12-26): with
    // --official-scorer, rows are bound exact-once to the
    // scorer battery registry and every reply is re-scored;
    // self-reported scores alone never admit. Without it,
    // row-only mode is diagnostic (provenance flag or not).
    let official = match flag(args, "--official-scorer") {
        Some(scorer_path) => {
            let scorer_text = read_file_capped(&scorer_path)?;
            let scorer = parse_scorer_json(&scorer_text)?;
            if let Some(executor_path) = flag(args, "--official-executor") {
                let executor_text = read_file_capped(&executor_path)?;
                let executor = validate_executor_json(&executor_text)?;
                cross_check_views(&executor, &scorer)?;
            }
            let max_fraction: f64 = match flag(args, "--max-provider-error-fraction") {
                Some(v) => v
                    .parse()
                    .map_err(|_| "bad --max-provider-error-fraction".to_string())?,
                None => 0.5,
            };
            if !(0.0..=1.0).contains(&max_fraction) {
                return Err(format!(
                    "--max-provider-error-fraction {max_fraction} outside [0, 1]"
                ));
            }
            Some((
                official_registry(&scorer)?,
                scorer.binding_hash,
                max_fraction,
            ))
        }
        None => {
            if flag(args, "--official-executor").is_some()
                || flag(args, "--max-provider-error-fraction").is_some()
            {
                return Err(
                    "--official-executor/--max-provider-error-fraction need --official-scorer"
                        .into(),
                );
            }
            None
        }
    };
    let mut entries = Vec::new();
    for (label, path) in &inputs {
        let text = read_file_capped(path)?;
        let note = notes
            .iter()
            .find(|(l, _)| l == label)
            .map(|(_, t)| t.as_str())
            .unwrap_or("");
        match &official {
            Some((registry, binding_hash, max_fraction)) => {
                let bound_note = if note.is_empty() {
                    format!(
                        "official-bound scorer binding {}",
                        &binding_hash[..binding_hash.len().min(16)]
                    )
                } else {
                    format!(
                        "{note} (official-bound scorer binding {})",
                        &binding_hash[..binding_hash.len().min(16)]
                    )
                };
                let (entry, _stats) = engine::leaderboard::entry_from_official_batch(
                    label,
                    &bound_note,
                    &text,
                    registry,
                    *max_fraction,
                )?;
                entries.push(entry);
            }
            None => entries.push(engine::leaderboard::entry_from_jsonl_with_provenance(
                label,
                note,
                &text,
                require_provenance,
            )?),
        }
    }
    Ok(if format == "json" {
        engine::leaderboard::render_json(&entries)
    } else {
        engine::leaderboard::render_markdown(&entries)
    })
}

fn cmd_analyze(args: &[String]) -> Result<String, String> {
    if args.is_empty() {
        return Err("analyze needs at least one LABEL=results.jsonl".into());
    }
    let mut inputs: Vec<(String, String)> = Vec::new();
    for spec in args {
        if spec.starts_with('-') {
            return Err(format!(
                "unknown analyze argument {spec:?} (expected LABEL=results.jsonl)"
            ));
        }
        let (label, path) = spec
            .split_once('=')
            .ok_or("analyze inputs are LABEL=results.jsonl")?;
        if label.trim().is_empty() || path.is_empty() {
            return Err(format!(
                "bad analyze input {spec:?} (expected LABEL=results.jsonl)"
            ));
        }
        if label.chars().any(char::is_control) {
            return Err(format!(
                "analyze label {label:?} contains control characters"
            ));
        }
        // `A` and ` A` are the same label, not two inputs
        // (prior fuzz round).
        let label = label.trim();
        // Duplicate labels merged two files under one model
        // name (leaderboard already refused; analyze did not).
        if inputs.iter().any(|(l, _)| l == label) {
            return Err(format!("duplicate analyze label {label:?}"));
        }
        let text = read_file_capped(path)?;
        inputs.push((label.to_string(), text));
    }
    let analyses = engine::analysis::analyze_inputs(&inputs)?;
    Ok(engine::analysis::render_json(&analyses))
}

fn flag(args: &[String], name: &str) -> Option<String> {
    args.windows(2).find(|w| w[0] == name).map(|w| w[1].clone())
}

/// Strict argument shape for one subcommand (fuzz 2026-12-23):
/// unknown flags, positional junk, duplicated flags and a
/// trailing value-flag with no value were all silently ignored
/// or defaulted, so a mistyped command ran a different
/// measurement than requested. Every subcommand now declares
/// its flags; anything else is a loud error before any work.
/// `repeatable` flags (only `--param`) may occur more than once.
fn validate_args(
    cmd: &str,
    args: &[String],
    value_flags: &[&str],
    bool_flags: &[&str],
    repeatable: &[&str],
) -> Result<(), String> {
    let mut seen: Vec<&str> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        if bool_flags.contains(&a) {
            if seen.contains(&a) {
                return Err(format!("{cmd}: duplicate flag {a}"));
            }
            seen.push(a);
            i += 1;
        } else if value_flags.contains(&a) || repeatable.contains(&a) {
            if !repeatable.contains(&a) && seen.contains(&a) {
                return Err(format!("{cmd}: duplicate flag {a}"));
            }
            seen.push(a);
            if i + 1 >= args.len() {
                return Err(format!("{cmd}: {a} needs a value"));
            }
            i += 2;
        } else {
            return Err(format!("{cmd}: unknown argument {a:?}"));
        }
    }
    Ok(())
}

/// Loud upper bound for count-like inputs: an absurd count
/// (battery --count 999999999) aborted the process on a
/// 576 GB allocation attempt instead of erroring (fuzz
/// 2026-12-23). Bounds are generous versus every real battery
/// (hundreds of tasks) and only refuse work no run can finish.
fn cap_usize(cmd: &str, name: &str, value: usize, max: usize) -> Result<usize, String> {
    if value > max {
        Err(format!("{cmd}: {name} {value} exceeds the {max} limit"))
    } else {
        Ok(value)
    }
}

const MAX_STDIN_BYTES: u64 = 16 * 1024 * 1024;
const MAX_FILE_BYTES: u64 = 64 * 1024 * 1024;
const MAX_ANSWERS: usize = 1_000;
const MAX_ANSWER_CHARS: usize = 1_000_000;

fn check_answers(cmd: &str, answers: &[String]) -> Result<(), String> {
    if answers.len() > MAX_ANSWERS {
        return Err(format!(
            "{cmd}: {} answers exceeds the {MAX_ANSWERS} limit",
            answers.len()
        ));
    }
    let total: usize = answers.iter().map(|a| a.chars().count()).sum();
    if total > 4 * MAX_ANSWER_CHARS {
        return Err(format!(
            "{cmd}: answers total {total} chars exceeds the {} limit",
            4 * MAX_ANSWER_CHARS
        ));
    }
    if let Some(a) = answers
        .iter()
        .find(|a| a.chars().count() > MAX_ANSWER_CHARS)
    {
        return Err(format!(
            "{cmd}: an answer of {} chars exceeds the {MAX_ANSWER_CHARS} limit",
            a.chars().count()
        ));
    }
    Ok(())
}

/// Read a whole file with a size cap (results/profile/seen-set
/// files): unbounded reads let a stray huge file exhaust memory.
fn read_file_capped(path: &str) -> Result<String, String> {
    // Cap the read itself, not only the metadata: /dev/zero
    // reports length 0 and then streams forever, and a file
    // can grow between stat and read (fuzz round 2,
    // 2026-12-23: leaderboard A=/dev/zero hung unbounded).
    let file = std::fs::File::open(path).map_err(|e| format!("cannot read {path}: {e}"))?;
    let mut text = String::new();
    std::io::Read::take(&mut &file, MAX_FILE_BYTES + 1)
        .read_to_string(&mut text)
        .map_err(|e| format!("cannot read {path}: {e}"))?;
    if text.len() as u64 > MAX_FILE_BYTES {
        return Err(format!(
            "file {path} exceeds the {MAX_FILE_BYTES} byte limit"
        ));
    }
    Ok(text)
}

/// No-exceptions certificate admission at CLI measurement
/// entry points: re-prove the unique-ideal certificate from
/// the task's own rules+ideal; refuse loudly otherwise.
fn admit_certificate_task(task: &engine::program::Task, context: &str) -> Result<(), String> {
    verify_task_certificate(task)
        .map(|_| ())
        .map_err(|e| format!("{context}: refusing uncertified measurement task: {e}"))
}

/// Partial shortcut gate for semantic/compositional/custom
/// issuance: their retained rules are private constraints, so
/// only the four prompt-visible fill baselines may gate them
/// (see `engine_complexity::shortcut_gate::
/// PROMPT_VISIBLE_FILL_BASELINES`). A degenerate fill-solved
/// ideal is refused loudly; the partial label is emitted in
/// the output JSON by the caller.
fn admit_partial_shortcut_gate(task: &engine::program::Task, context: &str) -> Result<(), String> {
    let violations = fill_baseline_violations(task);
    if violations.is_empty() {
        Ok(())
    } else {
        Err(format!(
            "{context}: shortcut gate (partial, fill baselines): ideal is reproduced by prompt-visible fill baseline(s) {violations:?}; refusing to emit a degenerate measurement task"
        ))
    }
}

/// Core drawing admission additionally requires exact
/// prompt-to-rules correspondence: a unique certificate over
/// internal rules is not enough if the printed prompt states
/// different semantics.
fn admit_core_task(task: &engine::program::Task, context: &str) -> Result<(), String> {
    admit_certificate_task(task, context)?;
    let correspondence = engine::prompt_ast::check_correspondence(task);
    if !correspondence.passed() {
        return Err(format!(
            "{context}: prompt correspondence gate: refusing unique task whose printed prompt does not exactly state its scored rules: mismatches={:?} gaps={:?}",
            correspondence.mismatches,
            correspondence.gaps.iter().map(|g| g.label()).collect::<Vec<_>>()
        ));
    }
    Ok(())
}

fn cmd_gen(args: &[String]) -> Result<String, String> {
    validate_args(
        "gen",
        args,
        &["--seed", "--family", "--size", "--content", "--deviations"],
        &[],
        &[],
    )?;
    let seed: u64 = flag(args, "--seed")
        .ok_or("--seed required")?
        .parse()
        .map_err(|_| "bad --seed".to_string())?;
    let family = flag(args, "--family").ok_or("--family required")?;
    let size = flag(args, "--size").unwrap_or_else(|| "13x13".to_string());
    let (w, h) = size
        .split_once('x')
        .ok_or_else(|| format!("bad --size {size:?} (expected WxH)"))?;
    let width: usize = w.parse().map_err(|_| "bad --size width".to_string())?;
    let height: usize = h.parse().map_err(|_| "bad --size height".to_string())?;
    let opts = PropagationOptions {
        seed: Some(seed),
        width: Some(width),
        height: Some(height),
        family: Some(family.clone()),
        content: flag(args, "--content"),
        deviations: match flag(args, "--deviations") {
            Some(d) => Some(d.parse().map_err(|_| "bad --deviations".to_string())?),
            None => None,
        },
        ..Default::default()
    };
    let task = generate_propagation_task(&opts)?;
    match task {
        None => Err(format!(
            "gen seed {seed} family {family:?}: no certified unique-ideal              task could be generated; refusing to emit an uncertified task"
        )),
        Some(task) => {
            admit_core_task(&task, "gen")?;
            // Mandatory shortcut gate (2026-12-21): gen issues
            // the exact seed requested, so a cheap-solved task
            // is refused loudly instead of silently advancing
            // to a different seed/task than requested.
            let gate = gate_task(&task);
            if !gate.admitted {
                return Err(format!(
                    "gen seed {seed} family {family:?}: shortcut gate rejected this task (violations={:?}, uniqueness_broken_by={:?}); refusing to emit a cheap-solved measurement task — request another seed",
                    gate.violations, gate.uniqueness_broken_by
                ));
            }
            let ideal_rows: Vec<String> = task
                .ideal
                .rows_as_text()
                .iter()
                .map(|r| json_str(r))
                .collect();
            let rules: Vec<String> = task.rules.iter().map(|r| r.to_json()).collect();
            Ok(format!(
                "{{\"seed\": {}, \"family\": {}, \"width\": {}, \"height\": {}, \"unique\": {}, \"ideal_rows\": [{}], \"rules\": [{}], \"prompt\": {}, \"prompt_symbol\": {}, \"description\": {}, \"shortcut_gate\": {}}}",
                seed,
                json_str(&family),
                task.width,
                task.height,
                task.unique,
                ideal_rows.join(", "),
                rules.join(", "),
                json_str(&task.prompt),
                json_str(&textgen::prompt_symbol(&task)),
                json_str(&task.description),
                json_str("full:13-cheap-baselines-admitted")
            ))
        }
    }
}

/// `--view executor|scorer|legacy` (default legacy): legacy
/// is the historical schema-2 file (seed+ideal, scorer-side
/// only, still scorable); executor/scorer are the schema-3
/// split views. An unknown view is a loud error, never a
/// silent fallback to the answer-carrying file.
fn view_flag(args: &[String]) -> Result<String, String> {
    let view = flag(args, "--view").unwrap_or_else(|| "legacy".to_string());
    match view.as_str() {
        "executor" | "scorer" | "legacy" => Ok(view),
        other => Err(format!(
            "bad --view {other:?} (expected executor|scorer|legacy)"
        )),
    }
}

fn cmd_battery(args: &[String]) -> Result<String, String> {
    validate_args(
        "battery",
        args,
        &[
            "--preset",
            "--profile",
            "--count",
            "--seed-start",
            "--seed-encoding",
            "--max-attempts-per-slot",
            "--view",
        ],
        &["--strict-distinct", "--allow-collisions"],
        &[],
    )?;
    if flag(args, "--preset").is_some() && flag(args, "--profile").is_some() {
        return Err("battery: --preset and --profile are mutually exclusive".into());
    }
    if args.iter().any(|a| a == "--strict-distinct")
        && args.iter().any(|a| a == "--allow-collisions")
    {
        return Err(
            "battery: --strict-distinct and --allow-collisions are mutually exclusive".into(),
        );
    }
    let mut profile = if let Some(path) = flag(args, "--profile") {
        let text = read_file_capped(&path)?;
        BatteryProfile::from_json(&text)?
    } else if let Some(name) = flag(args, "--preset") {
        BatteryProfile::preset(&name)?
    } else {
        return Err("battery requires --preset or --profile".into());
    };
    if let Some(c) = flag(args, "--count") {
        profile.count = c.parse().map_err(|_| "bad --count".to_string())?;
    }
    if let Some(s) = flag(args, "--seed-start") {
        profile.seed_start = s.parse().map_err(|_| "bad --seed-start".to_string())?;
    }
    if args.iter().any(|a| a == "--strict-distinct") {
        profile.strict_distinct = true;
    }
    if args.iter().any(|a| a == "--allow-collisions") {
        profile.strict_distinct = false;
    }
    if let Some(enc) = flag(args, "--seed-encoding") {
        profile.seed_encoding = enc;
    }
    if let Some(n) = flag(args, "--max-attempts-per-slot") {
        profile.max_attempts_per_slot = n
            .parse()
            .map_err(|_| "bad --max-attempts-per-slot".to_string())?;
    }
    cap_usize("battery", "count", profile.count, 10_000)?;
    cap_usize(
        "battery",
        "max_attempts_per_slot",
        profile.max_attempts_per_slot,
        1_000_000,
    )?;
    let view = view_flag(args)?;
    let battery = generate_battery(&profile)?;
    match view.as_str() {
        "legacy" => Ok(battery.to_json(&profile)),
        _ => {
            let views = core_battery_views(&battery, profile.seed_start, profile.headline);
            Ok(if view == "executor" {
                views.executor_json
            } else {
                views.scorer_json
            })
        }
    }
}

fn extension_params(args: &[String]) -> Result<ExtensionParams, String> {
    let mut params = Vec::new();
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--param" {
            let pair = args.get(i + 1).ok_or("--param needs a k=v value")?;
            let (key, value) = pair
                .split_once('=')
                .ok_or_else(|| format!("bad --param {pair:?} (expected k=v)"))?;
            if key.is_empty() {
                return Err(format!("bad --param {pair:?} (empty key)"));
            }
            if params.iter().any(|(k, _)| k == key) {
                return Err(format!("duplicate --param key {key:?}"));
            }
            params.push((key.to_string(), value.to_string()));
            i += 2;
        } else {
            i += 1;
        }
    }
    Ok(params)
}

/// Score one answer against an extension task through the
/// registry gate only. `Registry::score_task` certifies the
/// task first (`Registry::certify_task`: mandatory certificate
/// verification, independent admission checks, exact
/// regeneration from seed+params), so a forged, tampered or
/// uncertified task can never produce a verdict here; the
/// refusal is a loud error. Never call `extension.score`
/// directly from a measurement entry point.
fn score_certified_extension_task(
    registry: &Registry,
    name: &str,
    task: &engine::extension::ExtensionTask,
    answer: &str,
) -> Result<String, String> {
    Ok(registry.score_task(name, task, answer)?.to_json())
}

fn cmd_extension(args: &[String]) -> Result<String, String> {
    let registry = Registry::with_builtins();
    let sub = args.first().map(|s| s.as_str()).unwrap_or("");
    let rest = if args.is_empty() { &[][..] } else { &args[1..] };
    match sub {
        "dataset" => {
            validate_args("extension dataset", rest, &["--data-file"], &[], &[])?;
            let builtin = builtin_dataset();
            let mut forms: Vec<(String, usize)> = Vec::new();
            for entry in &builtin {
                match forms.iter_mut().find(|(form, _)| *form == entry.form) {
                    Some((_, count)) => *count += 1,
                    None => forms.push((entry.form.clone(), 1)),
                }
            }
            let forms_json: Vec<String> = forms
                .iter()
                .map(|(form, count)| format!("{}: {}", json_str(form), count))
                .collect();
            let user_json = match flag(rest, "--data-file") {
                Some(path) => {
                    let user = load_user_dataset(&path)?;
                    format!(
                        ", \"user\": {{\"count\": {}, \"distinct\": {}}}",
                        user.len(),
                        distinct_count(&user)
                    )
                }
                None => String::new(),
            };
            Ok(format!(
                "{{\"builtin\": {{\"count\": {}, \"distinct\": {}, \"forms\": {{{}}}}}{}}}",
                builtin.len(),
                distinct_count(&builtin),
                forms_json.join(", "),
                user_json
            ))
        }
        "list" => {
            validate_args("extension list", rest, &[], &[], &[])?;
            let entries: Vec<String> = registry
                .names()
                .iter()
                .map(|name| {
                    let ext = registry
                        .get(name)
                        .ok_or_else(|| format!("registered extension {name:?} does not resolve"))?;
                    Ok(format!(
                        "{{\"name\": {}, \"description\": {}, \"uniqueness_obligation\": {}}}",
                        json_str(ext.name()),
                        json_str(ext.description()),
                        json_str(ext.uniqueness_obligation())
                    ))
                })
                .collect::<Result<Vec<String>, String>>()?;
            Ok(format!("{{\"extensions\": [{}]}}", entries.join(", ")))
        }
        "validate" => {
            validate_args("extension validate", rest, &["--name", "--seed-start"], &[], &[])?;
            let name = flag(rest, "--name").ok_or("--name required")?;
            let seed_start: u64 = flag(rest, "--seed-start")
                .unwrap_or_else(|| "1000".to_string())
                .parse()
                .map_err(|_| "bad --seed-start".to_string())?;
            Ok(registry.validate(&name, seed_start, 8)?.to_json())
        }
        "gen" => {
            validate_args(
                "extension gen",
                rest,
                &["--name", "--seed", "--view"],
                &[],
                &["--param"],
            )?;
            let name = flag(rest, "--name").ok_or("--name required")?;
            let seed: u64 = flag(rest, "--seed")
                .ok_or("--seed required")?
                .parse()
                .map_err(|_| "bad --seed".to_string())?;
            let view = view_flag(rest)?;
            // Certified generation only: an uncertified task is
            // refused loudly, never emitted for measurement.
            // Legacy view carries seed+ideal+metadata and is
            // scorer-side only; executor view is the schema-3
            // prompt-only file.
            let task = registry.generate_task(&name, seed, &extension_params(rest)?)?;
            match view.as_str() {
                "legacy" => Ok(task.to_json()),
                _ => {
                    let views =
                        extension_battery_views(&[task], seed, false, false, &[], &[]);
                    Ok(if view == "executor" {
                        views.executor_json
                    } else {
                        views.scorer_json
                    })
                }
            }
        }
        "battery" => {
            validate_args(
                "extension battery",
                rest,
                &["--name", "--count", "--seed-start", "--seen-set-file", "--view"],
                &["--headline"],
                &["--param"],
            )?;
            let name = flag(rest, "--name").ok_or("--name required")?;
            let count: usize = cap_usize(
                "extension battery",
                "--count",
                flag(rest, "--count")
                    .unwrap_or_else(|| "10".to_string())
                    .parse()
                    .map_err(|_| "bad --count".to_string())?,
                10_000,
            )?;
            // Gap-3 headline protocol for extension batteries:
            // --headline requires an explicit secret large
            // --seed-start (>= 2^63), a gated branch, and a
            // mandatory --seen-set-file; slot seeds derive
            // from the secret and the output carries the hash
            // commitment + manifest canary. Without --headline
            // the historical diagnostic stream is labelled
            // headline:false in the wrapper.
            let headline = rest.iter().any(|a| a == "--headline");
            if headline {
                let secret: u64 = flag(rest, "--seed-start")
                    .ok_or("headline battery requires explicit secret --seed-start")?
                    .parse()
                    .map_err(|_| "bad --seed-start".to_string())?;
                if secret < (1u64 << 63) {
                    return Err(
                        "headline battery requires secret --seed-start >= 2^63; \
                         the public default stream is diagnostic-only"
                            .into(),
                    );
                }
                if !engine_extensions::extension_gate::is_gated(&name) {
                    return Err(format!(
                        "headline battery excludes ungated branch {name:?} \
                         (headline=false by construction)"
                    ));
                }
                let seen_path = flag(rest, "--seen-set-file")
                    .ok_or("headline battery requires --seen-set-file")?;
                if std::fs::metadata(&seen_path).is_ok_and(|m| m.len() > MAX_FILE_BYTES) {
                    return Err(format!(
                        "seen-set file {seen_path:?} exceeds the {MAX_FILE_BYTES} byte limit"
                    ));
                }
                let prior: std::collections::HashSet<String> =
                    match std::fs::read_to_string(&seen_path) {
                        Ok(text) => text
                            .lines()
                            .map(|l| l.trim().to_string())
                            .filter(|l| !l.is_empty())
                            .collect(),
                        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                            std::collections::HashSet::new()
                        }
                        Err(e) => {
                            return Err(format!(
                                "seen-set file {seen_path:?} unreadable: {e}"
                            ))
                        }
                    };
                let start = derive_secret_seed(secret, 0);
                let battery = registry.generate_battery(
                    &name,
                    start,
                    count,
                    &extension_params(rest)?,
                    4096,
                )?;
                let fingerprints: Vec<String> = battery
                    .tasks
                    .iter()
                    .map(|t| task_fingerprint(&t.prompt, &t.ideal))
                    .collect();
                if let Some(dup) = fingerprints.iter().find(|f| prior.contains(*f)) {
                    return Err(format!(
                        "headline battery refused: task fingerprint {dup} already \
                         in seen-set {seen_path:?}; advance the secret slot, \
                         never re-emit a seen task"
                    ));
                }
                let mut append = String::new();
                for f in &fingerprints {
                    append.push_str(f);
                    append.push('\n');
                }
                std::fs::OpenOptions::new()
                    .create(true)
                    .append(true)
                    .open(&seen_path)
                    .and_then(|mut file| {
                        use std::io::Write;
                        file.write_all(append.as_bytes())
                    })
                    .map_err(|e| format!("seen-set append failed: {e}; battery not emitted"))?;
                let view = view_flag(rest)?;
                return Ok(match view.as_str() {
                    "legacy" => format!(
                        "{{\"headline\": true, \"seed_commitment\": {}, \"canary\": {}, \"seen_set_file\": {}, \"seen_prior\": {}, \"battery\": {}}}",
                        json_str(&seed_commitment(secret, count)),
                        json_str(&battery_canary(secret, count)),
                        json_str(&seen_path),
                        prior.len(),
                        battery.to_json()
                    ),
                    // Executor view carries the public seed
                    // commitment only; the canary stays in the
                    // scorer view (manifest custody), never in
                    // the file the executor holds.
                    _ => {
                        let views = extension_battery_views(
                            &battery.tasks,
                            secret,
                            true,
                            true,
                            &[(
                                "seed_commitment",
                                json_str(&seed_commitment(secret, count)),
                            )],
                            &[
                                (
                                    "seed_commitment",
                                    json_str(&seed_commitment(secret, count)),
                                ),
                                ("canary", json_str(&battery_canary(secret, count))),
                                ("seen_set_file", json_str(&seen_path)),
                                ("seen_prior", prior.len().to_string()),
                            ],
                        );
                        if view == "executor" {
                            views.executor_json
                        } else {
                            views.scorer_json
                        }
                    }
                });
            }
            let seed_start: u64 = flag(rest, "--seed-start")
                .unwrap_or_else(|| "1".to_string())
                .parse()
                .map_err(|_| "bad --seed-start".to_string())?;
            let view = view_flag(rest)?;
            let params = extension_params(rest)?;
            // Cross-lingual batteries never use the
            // consecutive-seed stream: its 4680 period and
            // ideal-triple adjacency are measured leaks
            // (red/blue 2026-12-26). Mapped seeds + shuffled
            // presentation in every view; secrecy only when
            // seed_start is a secret large value, labelled
            // secret_seed accordingly.
            if name == CROSSLINGUAL_EXTENSION {
                let battery =
                    generate_crosslingual_battery(&registry, seed_start, count, &params)?;
                let secret_seed = seed_start >= (1u64 << 63);
                return Ok(match view.as_str() {
                    "legacy" => {
                        let entries: Vec<String> =
                            battery.tasks.iter().map(|t| t.to_json()).collect();
                        format!(
                            "{{\"headline\": false, \"battery\": {{\"extension\": {}, \"count\": {}, \"strict_distinct\": true, \"seeds_consumed\": {}, \"seeds_skipped\": {}, \"distinct_tasks\": {}, \"collisions\": 0, \"gate_candidates\": 0, \"gate_rejected_shortcut\": 0, \"gate_duplicates_skipped\": 0, \"presentation\": \"secret-mapped-seeds+shuffled-no-adjacent-ideal-v1\", \"secret_seed\": {}, \"entries\": [{}], \"shortcut_gate\": {}}}}}",
                            json_str(&name),
                            battery.tasks.len(),
                            battery.seeds_consumed,
                            battery.seeds_skipped,
                            battery.tasks.len(),
                            secret_seed,
                            entries.join(", "),
                            json_str(
                                &engine_extensions::extension_gate::shortcut_gate_label(&name),
                            )
                        )
                    }
                    _ => {
                        let views = extension_battery_views(
                            &battery.tasks,
                            seed_start,
                            secret_seed,
                            false,
                            &[(
                                "presentation",
                                json_str("secret-mapped-seeds+shuffled-no-adjacent-ideal-v1"),
                            )],
                            &[(
                                "presentation",
                                json_str("secret-mapped-seeds+shuffled-no-adjacent-ideal-v1"),
                            )],
                        );
                        if view == "executor" {
                            views.executor_json
                        } else {
                            views.scorer_json
                        }
                    }
                });
            }
            let battery = registry.generate_battery(&name, seed_start, count, &params, 4096)?;
            Ok(match view.as_str() {
                "legacy" => format!(
                    "{{\"headline\": false, \"battery\": {}}}",
                    battery.to_json()
                ),
                _ => {
                    let views = extension_battery_views(
                        &battery.tasks,
                        seed_start,
                        seed_start >= (1u64 << 63),
                        false,
                        &[],
                        &[],
                    );
                    if view == "executor" {
                        views.executor_json
                    } else {
                        views.scorer_json
                    }
                }
            })
        }
        "score" => {
            validate_args("extension score", rest, &["--name", "--seed"], &[], &["--param"])?;
            let name = flag(rest, "--name").ok_or("--name required")?;
            let seed: u64 = flag(rest, "--seed")
                .ok_or("--seed required")?
                .parse()
                .map_err(|_| "bad --seed".to_string())?;
            // Regenerate through certified generation, then score
            // through the registry gate (which re-certifies the
            // task before any verdict is produced).
            let task = registry.generate_task(&name, seed, &extension_params(rest)?)?;
            let input = read_stdin()?;
            let value = Json::parse(&input)?;
            let answer = value
                .get("answer")
                .and_then(|v| v.as_str())
                .ok_or("extension score input needs an \"answer\" string")?;
            score_certified_extension_task(&registry, &name, &task, answer)
        }
        "hunt" => {
            validate_args(
                "extension hunt",
                rest,
                &["--name", "--seed-start", "--budget", "--outcomes", "--flaw"],
                &[],
                &["--param"],
            )?;
            // Adversarial weakness hunting (relational-rules):
            // manual seed/budget/params, auto escalation and
            // flaw targeting; emits the next certified task.
            let name = flag(rest, "--name").ok_or("--name required")?;
            if name != "relational-rules" {
                return Err("hunt is currently defined for relational-rules".into());
            }
            let seed_start: u64 = flag(rest, "--seed-start")
                .unwrap_or_else(|| "1".to_string())
                .parse()
                .map_err(|_| "bad --seed-start".to_string())?;
            let budget: usize = cap_usize(
                "extension hunt",
                "--budget",
                flag(rest, "--budget")
                    .unwrap_or_else(|| "20".to_string())
                    .parse()
                    .map_err(|_| "bad --budget".to_string())?,
                1_000_000,
            )?;
            let outcomes = flag(rest, "--outcomes").unwrap_or_default();
            let flaw = flag(rest, "--flaw").unwrap_or_else(|| "unknown".to_string());
            let plan = engine::relational::hunt_plan(
                seed_start,
                budget,
                &extension_params(rest)?,
                &outcomes,
                &flaw,
            )?;
            // The hunted task is a measurement task: certified
            // generation only, refused loudly if uncertified.
            let task = registry.generate_task(&name, plan.next_seed, &plan.next_params)?;
            Ok(format!(
                "{{\"status\": {}, \"attempts\": {}, \"failures\": {}, \"flaw_seed\": {}, \"next_seed\": {}, \"budget\": {}, \"fairness\": \"fresh seeds, ideal never in prompt, bounded budget; flaw_found is bounded failure evidence, not absolute superiority\", \"task\": {}}}",
                json_str(&plan.status),
                plan.attempts,
                plan.failures,
                plan.flaw_seed
                    .map(|v| v.to_string())
                    .unwrap_or_else(|| "null".into()),
                plan.next_seed,
                budget,
                task.to_json()
            ))
        }
        "break" => {
            validate_args(
                "extension break",
                rest,
                &[
                    "--name",
                    "--count",
                    "--level-lo",
                    "--level-hi",
                    "--seed-start",
                    "--outcomes",
                ],
                &[],
                &["--param"],
            )?;
            // Inference-breaking test: 50 questions, zero
            // target, smallest breaking threshold, score from
            // threshold. Manual count/range/mode/seed; auto
            // allocation. Outcomes: level:pass pairs or a 0/1
            // string aligned with the allocation.
            let name = flag(rest, "--name").ok_or("--name required")?;
            if name != "relational-rules" {
                return Err("break is currently defined for relational-rules".into());
            }
            let count: usize = flag(rest, "--count")
                .unwrap_or_else(|| "50".to_string())
                .parse()
                .map_err(|_| "bad --count".to_string())?;
            let lo: usize = flag(rest, "--level-lo")
                .unwrap_or_else(|| "0".to_string())
                .parse()
                .map_err(|_| "bad --level-lo".to_string())?;
            let hi: usize = flag(rest, "--level-hi")
                .unwrap_or_else(|| "20".to_string())
                .parse()
                .map_err(|_| "bad --level-hi".to_string())?;
            let seed_start: u64 = flag(rest, "--seed-start")
                .unwrap_or_else(|| "1".to_string())
                .parse()
                .map_err(|_| "bad --seed-start".to_string())?;
            // count 0 / lo > hi silently emitted an empty
            // battery; a huge count hung generating tasks.
            if count == 0 || count > 10_000 {
                return Err(format!(
                    "extension break: --count {count} outside 1..=10000"
                ));
            }
            if lo > hi || hi > 100_000 {
                return Err(format!(
                    "extension break: level range {lo}..={hi} is empty or over the 100000 limit"
                ));
            }
            let allocation = engine::relational::break_allocation(count, lo, hi);
            let outcomes = flag(rest, "--outcomes").unwrap_or_default();
            if outcomes.is_empty() {
                // Emit the 50-question battery plan (tasks). Every
                // emitted task passes certified generation; one
                // uncertified task aborts the whole battery loudly
                // instead of entering measurement.
                let mut tasks = Vec::new();
                for (i, level) in allocation.iter().enumerate() {
                    let mut params = extension_params(rest)?;
                    params.retain(|(k, _)| k != "level");
                    params.push(("level".into(), level.to_string()));
                    let seed = seed_start.checked_add(i as u64).ok_or_else(|| {
                        format!("break seed overflow at task {i} from seed-start {seed_start}")
                    })?;
                    tasks.push(registry.generate_task(&name, seed, &params)?.to_json());
                }
                Ok(format!(
                    "{{\"count\": {}, \"allocation\": {:?}, \"tasks\": [{}]}}",
                    count,
                    allocation,
                    tasks.join(", ")
                ))
            } else {
                if outcomes.len() != allocation.len()
                    || !outcomes.chars().all(|c| c == '0' || c == '1')
                {
                    return Err(format!(
                        "outcomes must be {} 0/1 characters aligned with allocation",
                        allocation.len()
                    ));
                }
                let results: Vec<(usize, bool)> = allocation
                    .iter()
                    .zip(outcomes.chars())
                    .map(|(&l, c)| (l, c == '1'))
                    .collect();
                let report = engine::relational::break_report(&results);
                Ok(format!(
                    "{{\"attempted\": {}, \"passes\": {}, \"breaking_level\": {}, \"last_pass_level\": {}, \"threshold_score\": {}, \"score_interval\": [{}, {}], \"status\": {}, \"note\": \"threshold index inside this engine, not a general-intelligence proof\"}}",
                    report.attempted,
                    report.passes,
                    report
                        .breaking_level
                        .map(|v| v.to_string())
                        .unwrap_or_else(|| "null".into()),
                    report
                        .last_pass_level
                        .map(|v| v.to_string())
                        .unwrap_or_else(|| "null".into()),
                    // Via fmt_f64: an empty-evidence report's
                    // NaN threshold/interval renders null with
                    // status "no_data", never a bare NaN token.
                    fmt_f64(report.threshold_score),
                    fmt_f64(report.score_interval.0),
                    fmt_f64(report.score_interval.1),
                    json_str(&report.status)
                ))
            }
        }
        _ => Err(
            "usage: symbol-engine extension list|validate|gen|battery|score|dataset|hunt|break --name N [--seed S] [--count C] [--seed-start S] [--budget B] [--outcomes 101] [--flaw plan|execution|colour|form] [--param k=v ...]"
                .into(),
        ),
    }
}

fn cmd_semantic(args: &[String]) -> Result<String, String> {
    validate_args(
        "semantic",
        args,
        &["--kind", "--a", "--b", "--op", "--ch", "--word"],
        &[],
        &[],
    )?;
    let kind = flag(args, "--kind").ok_or("--kind required")?;
    let opts = SemanticOptions::default();
    let sem = match kind.as_str() {
        "arithmetic" => {
            let a: i64 = flag(args, "--a")
                .ok_or("--a required")?
                .parse()
                .map_err(|_| "bad --a".to_string())?;
            let b: i64 = flag(args, "--b")
                .ok_or("--b required")?
                .parse()
                .map_err(|_| "bad --b".to_string())?;
            let op = flag(args, "--op").unwrap_or_else(|| "+".to_string());
            // Overflow is checked in the generator itself
            // (root fix, fuzz 2026-12-23); no duplicate guard.
            generate_arithmetic_task(a, b, &op, &opts)?
        }
        "glyph" => {
            let ch = flag(args, "--ch").ok_or("--ch required")?;
            if ch.chars().count() > 8 {
                return Err("glyph --ch takes a single character".into());
            }
            generate_glyph_task(&ch, &opts)?
        }
        "word" => {
            let word = flag(args, "--word").ok_or("--word required")?;
            if word.chars().count() > 1_000 {
                return Err("word --word exceeds the 1000 character limit".into());
            }
            generate_word_task(&word, &opts)?
        }
        other => return Err(format!("unknown semantic kind {other:?}")),
    };
    admit_certificate_task(&sem.task, "semantic")?;
    admit_partial_shortcut_gate(&sem.task, "semantic")?;
    let ideal_rows: Vec<String> = plain_rows(&sem).iter().map(|r| json_str(r)).collect();
    Ok(format!(
        "{{\"kind\": {}, \"width\": {}, \"height\": {}, \"unique\": {}, \"answer_text\": {}, \"ideal_rows\": [{}], \"prompt\": {}, \"bbox\": [{}, {}, {}, {}], \"filled\": {}, \"shortcut_gate\": {}}}",
        json_str(&sem.kind),
        sem.task.width,
        sem.task.height,
        sem.task.unique,
        json_str(&sem.answer_text),
        ideal_rows.join(", "),
        json_str(sem.prompt()),
        sem.bbox.0,
        sem.bbox.1,
        sem.bbox.2,
        sem.bbox.3,
        sem.ideal().n_filled(),
        json_str("partial:4-prompt-visible-fill-baselines-admitted;rule-reading-baselines-not-applicable-private-constraints")
    ))
}

fn cmd_score(args: &[String]) -> Result<String, String> {
    // Reject unknown flags loudly: a mistyped profile flag must
    // never silently fall back to the default measurement.
    validate_args("score", args, &["--profile"], &[], &[])?;
    let input = read_stdin()?;
    let value = Json::parse(&input)?;
    let task_json = value
        .get("task")
        .ok_or("score input needs a \"task\" object")?;
    let description = task_json
        .get("description")
        .and_then(|v| v.as_str())
        .ok_or("task.description required to rebuild the task")?;
    let answer = value
        .get("answer")
        .and_then(|v| v.as_str())
        .ok_or("score input needs an \"answer\" string")?;
    // Profile precedence: --profile file, then stdin "profile"
    // object, then the default profile (historical behaviour).
    let profile = if let Some(path) = flag(args, "--profile") {
        let text = read_file_capped(&path)?;
        ScoringProfile::from_json(&text)
            .map_err(|e| format!("invalid scoring profile {path:?}: {e}"))?
    } else if let Some(profile_json) = value.get("profile") {
        ScoringProfile::from_json(&profile_json.to_json())
            .map_err(|e| format!("invalid scoring profile in stdin: {e}"))?
    } else {
        ScoringProfile::default()
    };
    let semantic_correct = match value.get("semantic_correct") {
        Some(Json::Bool(b)) => Some(*b),
        Some(_) => return Err("\"semantic_correct\" must be a boolean".into()),
        None => None,
    };
    let task = textgen::parse_description(description)?;
    admit_core_task(&task, "score")?;
    let format = if answer.contains('=') || answer.contains(',') {
        "word"
    } else {
        "symbol"
    };
    let result = verify_answer(&task, answer, format);
    let n_answer_lines = answer.lines().count();
    let scored = score_with_profile(
        &result,
        semantic_correct,
        task.height.max(n_answer_lines),
        &profile,
    )?;
    Ok(format!(
        "{{\"verdict\": {}, \"content_score\": {}, \"form_score\": {}, \"content_error_rate\": {}, \"form_error_rate\": {}, \"profile\": {}, \"exact_ideal\": {}, \"penalty\": {}, \"relative_score\": {}}}",
        fmt_f64(result.verdict),
        fmt_f64(result.content_score),
        fmt_f64(result.form_score),
        fmt_f64(result.content_error_rate()),
        fmt_f64(result.form_error_rate()),
        json_str(&scored.profile_name),
        scored.exact_ideal,
        fmt_f64(scored.penalty),
        fmt_f64(scored.relative_score)
    ))
}

fn read_stdin() -> Result<String, String> {
    // Capped: an unbounded stdin read let a stray huge input
    // exhaust memory before any parser saw it (fuzz 2026-12-23).
    let mut input = String::new();
    std::io::Read::take(&mut std::io::stdin(), MAX_STDIN_BYTES + 1)
        .read_to_string(&mut input)
        .map_err(|e| e.to_string())?;
    if input.len() as u64 > MAX_STDIN_BYTES {
        return Err(format!(
            "stdin input exceeds the {MAX_STDIN_BYTES} byte limit"
        ));
    }
    Ok(input)
}

fn rows_json(rows: &[String]) -> String {
    let inner: Vec<String> = rows.iter().map(|r| json_str(r)).collect();
    format!("[{}]", inner.join(", "))
}

fn cmd_custom(args: &[String]) -> Result<String, String> {
    validate_args("custom", args, &[], &[], &[])?;
    let input = read_stdin()?;
    let value = JsonValue::parse(&input).map_err(|e| format!("invalid JSON: {e}"))?;
    // Wrapper {"spec": ..., "answers": [...]} vs a bare spec
    // (a bare spec can never carry those keys: unknown-key error).
    let (spec, answers): (JsonValue, Option<Vec<String>>) =
        match (value.get("spec"), value.get("answers")) {
            (Some(spec), answers) => {
                let answers = match answers {
                    Some(JsonValue::Arr(items)) => Some(
                        items
                            .iter()
                            .map(|v| {
                                v.as_str()
                                    .map(|s| s.to_string())
                                    .ok_or_else(|| "answers must be strings".to_string())
                            })
                            .collect::<Result<Vec<String>, String>>()?,
                    ),
                    Some(_) => return Err("answers must be a list of strings".into()),
                    None => None,
                };
                (spec.clone(), answers)
            }
            _ => (value, None),
        };
    if let Some(list) = &answers {
        check_answers("custom", list)?;
    }
    let task = generate_custom_task(&spec, true, 2).map_err(|e| e.to_string())?;
    admit_certificate_task(&task.task, "custom")?;
    admit_partial_shortcut_gate(&task.task, "custom")?;
    let candidates: Vec<String> = task.candidates.iter().map(|c| json_str(c)).collect();
    let part_bboxes: Vec<String> = task
        .part_bboxes
        .iter()
        .map(|b| format!("[{}, {}, {}, {}]", b.0, b.1, b.2, b.3))
        .collect();
    let verdicts = match &answers {
        Some(answers) => {
            let inner: Vec<String> = answers
                .iter()
                .map(|a| task.verify_custom_answer(a).to_json())
                .collect();
            format!(", \"verdicts\": [{}]", inner.join(", "))
        }
        None => String::new(),
    };
    Ok(format!(
        "{{\"kind\": \"custom\", \"task_id\": {}, \"seed\": {}, \"width\": {}, \"height\": {}, \"unique\": {}, \"answer_text\": {}, \"answer_type\": {}, \"candidates\": [{}], \"bbox\": [{}, {}, {}, {}], \"part_bboxes\": [{}], \"filled\": {}, \"ideal_rows\": {}, \"prompt\": {}, \"prompt_style\": {}, \"leak_allowed\": {}, \"description\": {}, \"shortcut_gate\": {}{}}}",
        json_str(&task.task.task_id),
        task.task.seed,
        task.task.width,
        task.task.height,
        task.task.unique,
        json_str(&task.answer_text),
        json_str(&task.answer_type),
        candidates.join(", "),
        task.bbox.0,
        task.bbox.1,
        task.bbox.2,
        task.bbox.3,
        part_bboxes.join(", "),
        task.ideal().n_filled(),
        rows_json(&task.ideal_plain_rows()),
        json_str(task.prompt()),
        json_str(&task.prompt_style),
        task.leak_allowed,
        json_str(&task.task.description),
        json_str("partial:4-prompt-visible-fill-baselines-admitted;rule-reading-baselines-not-applicable-private-constraints"),
        verdicts
    ))
}

fn cmd_compositional(args: &[String]) -> Result<String, String> {
    validate_args(
        "compositional",
        args,
        &["--seed"],
        &["--answers-stdin"],
        &[],
    )?;
    let seed: u64 = flag(args, "--seed")
        .ok_or("--seed required")?
        .parse()
        .map_err(|_| "bad --seed".to_string())?;
    let comp = generate_compositional_task(seed, &CompositionalOptions::default())?;
    admit_certificate_task(&comp.task, "compositional")?;
    admit_partial_shortcut_gate(&comp.task, "compositional")?;
    let answers: Option<Vec<String>> = if args.iter().any(|a| a == "--answers-stdin") {
        let input = read_stdin()?;
        match JsonValue::parse(&input).map_err(|e| format!("invalid JSON: {e}"))? {
            JsonValue::Arr(items) => Some(
                items
                    .iter()
                    .map(|v| {
                        v.as_str()
                            .map(|s| s.to_string())
                            .ok_or_else(|| "answers must be strings".to_string())
                    })
                    .collect::<Result<Vec<String>, String>>()?,
            ),
            _ => return Err("answers stdin must be a JSON array".into()),
        }
    } else {
        None
    };
    if let Some(list) = &answers {
        check_answers("compositional", list)?;
    }
    let opt_str = |v: &Option<String>| match v {
        Some(s) => json_str(s),
        None => "null".to_string(),
    };
    let opt_int = |v: &Option<i64>| match v {
        Some(n) => n.to_string(),
        None => "null".to_string(),
    };
    let parts: Vec<String> = comp
        .parts
        .iter()
        .map(|p| {
            let inner = match &p.inner_bbox {
                Some(b) => format!("[{}, {}, {}, {}]", b.0, b.1, b.2, b.3),
                None => "null".to_string(),
            };
            format!(
                "{{\"index\": {}, \"kind\": {}, \"request\": {}, \"answer_text\": {}, \"relation\": {}, \"anchor\": {}, \"anchor2\": {}, \"symbol\": {}, \"dot_symbol\": {}, \"language\": {}, \"bbox\": [{}, {}, {}, {}], \"inner_bbox\": {}}}",
                p.index,
                json_str(&p.kind),
                json_str(&p.request),
                opt_str(&p.answer_text),
                opt_str(&p.relation),
                opt_int(&p.anchor),
                opt_int(&p.anchor2),
                json_str(&p.symbol),
                opt_str(&p.dot_symbol),
                opt_str(&p.language),
                p.bbox.0,
                p.bbox.1,
                p.bbox.2,
                p.bbox.3,
                inner
            )
        })
        .collect();
    let verdicts = match &answers {
        Some(answers) => {
            let inner: Vec<String> = answers
                .iter()
                .map(|a| comp.verify_compositional_answer(a).to_json())
                .collect();
            format!(", \"verdicts\": [{}]", inner.join(", "))
        }
        None => String::new(),
    };
    Ok(format!(
        "{{\"kind\": \"compositional\", \"task_id\": {}, \"seed\": {}, \"width\": {}, \"height\": {}, \"unique\": {}, \"filled\": {}, \"ideal_rows\": {}, \"prompt\": {}, \"description\": {}, \"parts\": [{}], \"shortcut_gate\": {}{}}}",
        json_str(&comp.task.task_id),
        comp.task.seed,
        comp.task.width,
        comp.task.height,
        comp.task.unique,
        comp.ideal().n_filled(),
        rows_json(&comp.plain_rows()),
        json_str(comp.prompt()),
        json_str(&comp.task.description),
        parts.join(", "),
        json_str("partial:4-prompt-visible-fill-baselines-admitted;rule-reading-baselines-not-applicable-private-constraints"),
        verdicts
    ))
}

// ---------------------------------------------------------------------------
// Minimal JSON parser (objects, arrays, strings, numbers, bool, null)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
// Full JSON value model for stdin specs; not every variant's
// payload is read by every subcommand.
#[allow(dead_code)]
enum Json {
    Null,
    Bool(bool),
    Num(f64),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

impl Json {
    fn get(&self, key: &str) -> Option<&Json> {
        match self {
            Json::Obj(pairs) => pairs.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    fn as_str(&self) -> Option<&str> {
        match self {
            Json::Str(s) => Some(s),
            _ => None,
        }
    }

    /// Re-serialise (used to hand a stdin `"profile"` object to
    /// the profile parser, which validates it strictly).
    fn to_json(&self) -> String {
        match self {
            Json::Null => "null".into(),
            Json::Bool(b) => b.to_string(),
            Json::Num(n) => fmt_f64(*n),
            Json::Str(s) => json_str(s),
            Json::Arr(items) => {
                let inner: Vec<String> = items.iter().map(|v| v.to_json()).collect();
                format!("[{}]", inner.join(", "))
            }
            Json::Obj(pairs) => {
                let inner: Vec<String> = pairs
                    .iter()
                    .map(|(k, v)| format!("{}: {}", json_str(k), v.to_json()))
                    .collect();
                format!("{{{}}}", inner.join(", "))
            }
        }
    }

    fn parse(text: &str) -> Result<Json, String> {
        let chars: Vec<char> = text.chars().collect();
        let mut pos = 0usize;
        let value = Self::parse_value_depth(&chars, &mut pos, 0)?;
        Self::skip_ws(&chars, &mut pos);
        if pos != chars.len() {
            return Err(format!("trailing characters at {pos} in JSON input"));
        }
        Ok(value)
    }

    fn skip_ws(chars: &[char], pos: &mut usize) {
        // JSON whitespace is exactly space/tab/LF/CR; Unicode
        // whitespace (NBSP, VT, FF) was silently accepted
        // (fuzz round 2, 2026-12-23).
        while *pos < chars.len() && matches!(chars[*pos], ' ' | '\t' | '\n' | '\r') {
            *pos += 1;
        }
    }

    fn parse_value_depth(chars: &[char], pos: &mut usize, depth: usize) -> Result<Json, String> {
        // Fuzz 2026-12-21: deep-nested JSON overflowed the stack
        // (abort). Bound nesting like the custom parser (128).
        if depth > 128 {
            return Err("JSON nesting deeper than 128".to_string());
        }
        Self::skip_ws(chars, pos);
        match chars.get(*pos) {
            Some('{') => {
                *pos += 1;
                let mut pairs = Vec::new();
                // HashSet, not a linear scan per key: 50k keys
                // inside the 16 MiB stdin cap took >20 s
                // quadratic (fuzz round 2, 2026-12-23).
                let mut seen_keys: std::collections::HashSet<String> =
                    std::collections::HashSet::new();
                Self::skip_ws(chars, pos);
                if chars.get(*pos) == Some(&'}') {
                    *pos += 1;
                    return Ok(Json::Obj(pairs));
                }
                loop {
                    let key = match Self::parse_value_depth(chars, pos, depth + 1)? {
                        Json::Str(s) => s,
                        _ => return Err("object key must be a string".into()),
                    };
                    Self::skip_ws(chars, pos);
                    if chars.get(*pos) != Some(&':') {
                        return Err("expected ':' in object".into());
                    }
                    *pos += 1;
                    let value = Self::parse_value_depth(chars, pos, depth + 1)?;
                    // Duplicate keys: first-wins silently scored
                    // a different task/profile than the sender's
                    // last value (fuzz 2026-12-23).
                    if !seen_keys.insert(key.clone()) {
                        return Err(format!("duplicate key {key:?} in JSON input"));
                    }
                    pairs.push((key, value));
                    Self::skip_ws(chars, pos);
                    match chars.get(*pos) {
                        Some(',') => *pos += 1,
                        Some('}') => {
                            *pos += 1;
                            return Ok(Json::Obj(pairs));
                        }
                        _ => return Err("expected ',' or '}' in object".into()),
                    }
                }
            }
            Some('[') => {
                *pos += 1;
                let mut items = Vec::new();
                Self::skip_ws(chars, pos);
                if chars.get(*pos) == Some(&']') {
                    *pos += 1;
                    return Ok(Json::Arr(items));
                }
                loop {
                    items.push(Self::parse_value_depth(chars, pos, depth + 1)?);
                    Self::skip_ws(chars, pos);
                    match chars.get(*pos) {
                        Some(',') => *pos += 1,
                        Some(']') => {
                            *pos += 1;
                            return Ok(Json::Arr(items));
                        }
                        _ => return Err("expected ',' or ']' in array".into()),
                    }
                }
            }
            Some('"') => Ok(Json::Str(Self::parse_string(chars, pos)?)),
            Some('t') => Self::parse_literal(chars, pos, "true", Json::Bool(true)),
            Some('f') => Self::parse_literal(chars, pos, "false", Json::Bool(false)),
            Some('n') => Self::parse_literal(chars, pos, "null", Json::Null),
            Some(c) if *c == '-' || c.is_ascii_digit() => {
                let start = *pos;
                while *pos < chars.len()
                    && (chars[*pos].is_ascii_digit()
                        || matches!(chars[*pos], '-' | '+' | '.' | 'e' | 'E'))
                {
                    *pos += 1;
                }
                let text: String = chars[start..*pos].iter().collect();
                // Strict JSON number grammar: the loose scan
                // accepted 01, 1., -.5, 1-2 shapes f64 parsing
                // then half-accepted (fuzz 2026-12-23).
                if !valid_json_number(&text) {
                    return Err(format!("bad number {text:?}"));
                }
                // Note: 1e999 parses to +inf and re-serialises
                // as null (pinned by
                // fmt_f64_never_emits_bare_nonfinite_json_tokens);
                // the profile parser then rejects the null
                // weight loudly, so no silent score change.
                text.parse::<f64>()
                    .map(Json::Num)
                    .map_err(|_| format!("bad number {text:?}"))
            }
            _ => Err(format!("unexpected character at {pos} in JSON input")),
        }
    }

    fn parse_literal(
        chars: &[char],
        pos: &mut usize,
        literal: &str,
        value: Json,
    ) -> Result<Json, String> {
        let lit: Vec<char> = literal.chars().collect();
        if chars.len() >= *pos + lit.len() && chars[*pos..*pos + lit.len()] == lit[..] {
            *pos += lit.len();
            Ok(value)
        } else {
            Err(format!("bad literal at {pos} in JSON input"))
        }
    }

    fn parse_string(chars: &[char], pos: &mut usize) -> Result<String, String> {
        // chars[*pos] == '"'
        *pos += 1;
        let mut out = String::new();
        loop {
            match chars.get(*pos) {
                None => return Err("unterminated string in JSON input".into()),
                Some('"') => {
                    *pos += 1;
                    return Ok(out);
                }
                Some('\\') => {
                    *pos += 1;
                    match chars.get(*pos) {
                        Some('"') => out.push('"'),
                        Some('\\') => out.push('\\'),
                        Some('/') => out.push('/'),
                        Some('b') => out.push('\u{8}'),
                        Some('f') => out.push('\u{c}'),
                        Some('n') => out.push('\n'),
                        Some('r') => out.push('\r'),
                        Some('t') => out.push('\t'),
                        Some('u') => {
                            // Exactly 4 hex digits and a valid
                            // surrogate pairing: short escapes and
                            // lone surrogates were silently
                            // rewritten to U+FFFD or a wrong
                            // character (fuzz 2026-12-23).
                            let hex4 = |chars: &[char], at: usize| -> Result<u32, String> {
                                let hex: String =
                                    chars.get(at..at + 4).unwrap_or(&[]).iter().collect();
                                if hex.len() != 4 || !hex.chars().all(|c| c.is_ascii_hexdigit()) {
                                    return Err("bad \\u escape".to_string());
                                }
                                u32::from_str_radix(&hex, 16)
                                    .map_err(|_| "bad \\u escape".to_string())
                            };
                            let code = hex4(chars, *pos + 1)?;
                            *pos += 4;
                            if (0xD800..0xDC00).contains(&code) {
                                if chars.get(*pos + 1) == Some(&'\\')
                                    && chars.get(*pos + 2) == Some(&'u')
                                {
                                    let low = hex4(chars, *pos + 3)?;
                                    if !(0xDC00..0xE000).contains(&low) {
                                        return Err("bad low surrogate in JSON string".into());
                                    }
                                    *pos += 6;
                                    let c = 0x10000 + ((code - 0xD800) << 10) + (low - 0xDC00);
                                    out.push(
                                        char::from_u32(c)
                                            .ok_or("bad surrogate pair in JSON string")?,
                                    );
                                } else {
                                    return Err("lone high surrogate in JSON string".into());
                                }
                            } else if (0xDC00..0xE000).contains(&code) {
                                return Err("lone low surrogate in JSON string".into());
                            } else {
                                out.push(char::from_u32(code).ok_or("bad \\u escape")?);
                            }
                        }
                        _ => return Err("bad escape in JSON string".into()),
                    }
                    *pos += 1;
                }
                Some(c) if (*c as u32) < 0x20 => {
                    return Err("control character in JSON string".into());
                }
                Some(c) => {
                    out.push(*c);
                    *pos += 1;
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(parts: &[&str]) -> Vec<String> {
        parts.iter().map(|s| s.to_string()).collect()
    }

    #[test]
    fn leaderboard_argument_fairness_guards_are_loud() {
        // Duplicate labels, orphan/duplicate notes, unknown
        // flags, and valueless --format are refused before any
        // file is read (paths need not exist for these).
        for bad in [
            vec!["leaderboard", "A=x.jsonl", "A=y.jsonl"],
            vec!["leaderboard", "A=x.jsonl", "--note", "GHOST=hi"],
            vec![
                "leaderboard",
                "A=x.jsonl",
                "--note",
                "A=one",
                "--note",
                "A=two",
            ],
            vec!["leaderboard", "A=x.jsonl", "--bogus"],
            vec!["leaderboard", "A=x.jsonl", "--format"],
            vec!["leaderboard", "=x.jsonl"],
            vec!["leaderboard", "A="],
        ] {
            assert!(run(&args(&bad)).is_err(), "args: {bad:?}");
        }
    }

    #[test]
    fn gen_shortcut_gate_refuses_cheap_solved_tiling_seed() {
        // Tiling 25x25 single-content: some seeds are solved
        // exactly by position-copy baselines. gen must refuse
        // those seeds loudly (never emit, never silently change
        // seed) and label admitted output full-gated.
        let (mut refused, mut admitted) = (0usize, 0usize);
        for seed in 20261221..20261241u64 {
            let out = run(&args(&[
                "gen",
                "--seed",
                &seed.to_string(),
                "--family",
                "tiling",
                "--size",
                "25x25",
                "--content",
                "single",
            ]));
            match out {
                Ok(json) => {
                    admitted += 1;
                    assert!(json.contains("full:13-cheap-baselines-admitted"), "{json}");
                }
                Err(e) => {
                    assert!(e.contains("shortcut gate"), "seed {seed}: {e}");
                    refused += 1;
                }
            }
        }
        assert!(refused > 0, "expected cheap-solved seeds in range");
        assert!(admitted > 0, "expected admitted seeds in range");
        assert_eq!(refused + admitted, 20);
    }

    #[test]
    fn extension_gen_emits_only_certified_unique_task() {
        let out = run(&args(&[
            "extension",
            "gen",
            "--name",
            "noise-channel",
            "--seed",
            "7",
        ]))
        .expect("certified gen succeeds");
        assert!(out.contains("\"extension\": \"noise-channel\""), "{out}");
        assert!(out.contains("\"unique\": true"), "{out}");
    }

    #[test]
    fn extension_gen_unknown_extension_is_loud_error() {
        let err = run(&args(&[
            "extension",
            "gen",
            "--name",
            "no-such-extension",
            "--seed",
            "7",
        ]))
        .expect_err("unknown extension must fail loudly");
        assert!(err.contains("unknown extension"), "{err}");
    }

    #[test]
    fn extension_score_certified_ideal_passes_and_tampered_task_is_refused() {
        let registry = Registry::with_builtins();
        let task = registry
            .generate_task("noise-channel", 7, &Vec::new())
            .expect("certified task");
        let ideal = task.ideal.clone();
        let out = score_certified_extension_task(&registry, "noise-channel", &task, &ideal)
            .expect("certified score succeeds");
        assert!(out.contains("\"verdict\": 1"), "{out}");

        // A tampered ideal must never reach a verdict: the
        // registry certifies (and refuses) before scoring.
        let mut tampered = task;
        tampered.ideal = format!("{ideal} tampered");
        let err =
            score_certified_extension_task(&registry, "noise-channel", &tampered, &tampered.ideal)
                .expect_err("tampered task must be refused, not scored");
        assert!(err.contains("refused admission"), "{err}");
    }

    #[test]
    fn extension_battery_hunt_and_break_emit_certified_tasks() {
        let battery = run(&args(&[
            "extension",
            "battery",
            "--name",
            "noise-channel",
            "--count",
            "2",
            "--seed-start",
            "1",
        ]))
        .expect("certified battery succeeds");
        assert_eq!(battery.matches("\"unique\": true").count(), 2, "{battery}");

        let hunt = run(&args(&[
            "extension",
            "hunt",
            "--name",
            "relational-rules",
            "--seed-start",
            "1",
            "--budget",
            "5",
            "--param",
            "level=0",
        ]))
        .expect("certified hunt succeeds");
        assert!(hunt.contains("\"unique\": true"), "{hunt}");

        let brk = run(&args(&[
            "extension",
            "break",
            "--name",
            "relational-rules",
            "--count",
            "2",
            "--level-lo",
            "0",
            "--level-hi",
            "1",
            "--seed-start",
            "1",
        ]))
        .expect("certified break battery succeeds");
        assert_eq!(brk.matches("\"unique\": true").count(), 2, "{brk}");
    }

    #[test]
    fn fmt_f64_never_emits_bare_nonfinite_json_tokens() {
        // Empty-evidence reports carry NaN upstream; any score
        // field reaching JSON must render null (no data), never
        // a bare NaN/inf token that breaks JSON parsing.
        assert_eq!(fmt_f64(f64::NAN), "null");
        assert_eq!(fmt_f64(f64::INFINITY), "null");
        assert_eq!(fmt_f64(f64::NEG_INFINITY), "null");
        assert_eq!(fmt_f64(0.0), "0");
        assert_eq!(fmt_f64(1.0), "1");
        assert_eq!(fmt_f64(0.25), "0.25");
        // Re-serialising a stdin number that overflowed f64
        // (1e999) stays valid JSON.
        let parsed = Json::parse("{\"profile\":{\"w\":1e999}}").unwrap();
        let reserialised = parsed.get("profile").unwrap().to_json();
        assert_eq!(reserialised, "{\"w\": null}");
    }

    #[test]
    fn break_report_outcomes_render_finite_or_null() {
        // Non-monotone evidence (fail at 0, pass above) still
        // renders a finite threshold with its qualified status;
        // the empty-report NaN path renders null, not NaN.
        let out = run(&args(&[
            "extension",
            "break",
            "--name",
            "relational-rules",
            "--count",
            "2",
            "--level-lo",
            "0",
            "--level-hi",
            "1",
            "--outcomes",
            "01",
        ]))
        .expect("break report succeeds");
        assert!(!out.contains("NaN") && !out.contains("inf"), "{out}");
        assert!(out.contains("\"threshold_score\":"), "{out}");
    }

    #[test]
    fn fuzz_strict_args_caps_and_json_are_loud() {
        // Unknown/duplicate/trailing flags and positional junk
        // used to be silently ignored or defaulted (2026-12-23).
        for bad in [
            vec!["gen", "--seed", "1", "--family", "tiling", "--bogus"],
            vec!["gen", "--seed", "1", "--seed", "2", "--family", "tiling"],
            vec!["gen", "--seed", "1", "--family", "tiling", "--size"],
            vec!["gen", "junk", "--seed", "1", "--family", "tiling"],
            vec![
                "semantic",
                "--kind",
                "arithmetic",
                "--a",
                "1",
                "--b",
                "2",
                "--bogus",
            ],
            vec!["compositional", "--seed", "7", "--bogus"],
            vec!["battery", "--preset", "easy", "--count", "1", "--bogus"],
            vec!["battery", "--preset", "easy", "--count"],
            vec![
                "battery",
                "--preset",
                "easy",
                "--count",
                "1",
                "--strict-distinct",
                "--allow-collisions",
            ],
            vec!["adaptive", "--track"],
            vec!["adaptive", "--track", "spatial", "--bogus"],
            vec!["escalate", "--bogus"],
            vec!["diagnose", "--observations", "spatial:size:4:1", "--bogus"],
            vec!["attack-rounds", "--rounds", "0:10:5", "--bogus"],
            vec!["extension", "list", "junk"],
            vec![
                "extension",
                "gen",
                "--name",
                "noise-channel",
                "--seed",
                "7",
                "--bogus",
            ],
            vec![
                "extension",
                "gen",
                "--name",
                "noise-channel",
                "--seed",
                "7",
                "--param",
                "=v",
            ],
            vec![
                "extension",
                "gen",
                "--name",
                "noise-channel",
                "--seed",
                "7",
                "--param",
                "style=a",
                "--param",
                "style=b",
            ],
            vec!["custom", "--bogus"],
            vec!["manual", "--bogus"],
            vec!["trace", "--bogus"],
            vec!["space", "--bogus"],
            vec!["score", "--profile", "a.json", "--profile", "b.json"],
            // Caps: absurd counts aborted/hung instead of erroring.
            vec!["battery", "--preset", "easy", "--count", "999999999"],
            vec![
                "extension",
                "battery",
                "--name",
                "noise-channel",
                "--count",
                "999999999",
            ],
            vec![
                "extension",
                "break",
                "--name",
                "relational-rules",
                "--count",
                "0",
            ],
            vec![
                "extension",
                "break",
                "--name",
                "relational-rules",
                "--count",
                "2",
                "--level-lo",
                "5",
                "--level-hi",
                "1",
            ],
            vec![
                "escalate",
                "--start",
                "18446744073709551615",
                "--outcomes",
                "111",
            ],
            vec!["analyze", "A=/tmp/x.jsonl", "A=/tmp/y.jsonl"],
            vec!["analyze", " =/tmp/x.jsonl"],
        ] {
            assert!(run(&args(&bad)).is_err(), "args: {bad:?}");
        }
        // Arithmetic extremes panicked in the generator.
        for bad in [
            vec![
                "semantic",
                "--kind",
                "arithmetic",
                "--a",
                "9223372036854775807",
                "--b",
                "9223372036854775807",
                "--op",
                "+",
            ],
            vec![
                "semantic",
                "--kind",
                "arithmetic",
                "--a",
                "9223372036854775807",
                "--b",
                "0",
                "--op",
                "+",
            ],
            vec![
                "semantic",
                "--kind",
                "arithmetic",
                "--a",
                "-9223372036854775808",
                "--b",
                "-1",
                "--op",
                "*",
            ],
        ] {
            assert!(run(&args(&bad)).is_err(), "args: {bad:?}");
        }
        // Strict JSON: duplicates, control chars, lone
        // surrogates, loose numbers.
        for bad in [
            "{\"a\":1,\"a\":2}",
            "{\"a\":\"x\ny\"}",
            "{\"a\":\"\\ud800\"}",
            "{\"a\":\"\\ud800\\u0041\"}",
            "{\"a\":\"\\u12\"}",
            "{\"a\":01}",
            "{\"a\":1.}",
            "{\"a\":-.5}",
        ] {
            assert!(Json::parse(bad).is_err(), "json: {bad:?}");
        }
        assert!(Json::parse("{\"a\":1.5e3}").is_ok());
        assert!(Json::parse("{\"a\":\"\\ud83d\\ude42\"}").is_ok());
    }

    #[test]
    fn fuzz_round2_capped_read_dup_format_and_json_are_loud() {
        // Duplicate leaderboard flags were first-wins silent.
        for bad in [
            vec![
                "leaderboard",
                "--format",
                "json",
                "--format",
                "md",
                "A=/tmp/x",
            ],
            vec![
                "leaderboard",
                "--require-provenance",
                "--require-provenance",
                "A=/tmp/x",
            ],
            vec!["leaderboard", "A|B=/tmp/x"],
            vec!["leaderboard", "[x](http://evil.example)=/tmp/x"],
            vec!["analyze", " A =/tmp/x", "A=/tmp/y"],
        ] {
            assert!(run(&args(&bad)).is_err(), "args: {bad:?}");
        }
        // JSON: Unicode whitespace is not JSON whitespace.
        for bad in ["{\"a\":\u{a0}1}", "{\"a\":\u{b}1}"] {
            assert!(Json::parse(bad).is_err(), "json: {bad:?}");
        }
        // Many distinct keys parse (duplicate check is not
        // quadratic); a late duplicate still rejects.
        let mut many = String::from("{");
        for i in 0..20_000 {
            if i > 0 {
                many.push(',');
            }
            many.push_str(&format!("\"k{i}\":0"));
        }
        many.push('}');
        assert!(Json::parse(&many).is_ok());
        let dup = format!("{},\"k0\":1}}", &many[..many.len() - 1]);
        assert!(Json::parse(&dup).is_err());
        // Capped read: /dev/zero reports length 0 in metadata
        // but streams forever; the read itself is capped.
        #[cfg(unix)]
        assert!(read_file_capped("/dev/zero").is_err());
    }

    #[test]
    fn empirical_laws_validate_args_and_caps() {
        // Correspondence for lean/EmpiricalCliUi.lean: accepted
        // argv consumes exactly its declared flags; caps are
        // iff value <= max; answer caps are monotone.
        let a = args(&["--seed", "1", "--ladder"]);
        assert!(validate_args("t", &a, &["--seed"], &["--ladder"], &[]).is_ok());
        for bad in [
            vec!["--seed"],
            vec!["--seed", "1", "--seed", "2"],
            vec!["--ladder", "--ladder"],
            vec!["junk"],
            vec!["--unknown", "1"],
        ] {
            assert!(
                validate_args("t", &args(&bad), &["--seed"], &["--ladder"], &[]).is_err(),
                "{bad:?}"
            );
        }
        // Repeatable flag may repeat; non-repeatable may not.
        let rep = args(&["--param", "a=1", "--param", "b=2"]);
        assert!(validate_args("t", &rep, &[], &[], &["--param"]).is_ok());
        for v in [0usize, 1, 10, 10_000, 10_001, usize::MAX] {
            assert_eq!(cap_usize("t", "--n", v, 10_000).is_ok(), v <= 10_000);
        }
        assert!(check_answers("t", &["x".to_string()]).is_ok());
        assert!(check_answers("t", &vec!["x".to_string(); MAX_ANSWERS + 1]).is_err());
        assert!(valid_json_number("0"));
        assert!(valid_json_number("-0.5e+10"));
        for bad in ["", "-", "01", "1.", ".5", "+1", "1e", "1e+", "--1", "1..2"] {
            assert!(!valid_json_number(bad), "{bad:?}");
        }
        // fmt_f64: non-finite is null (no data), never a bare
        // NaN/inf token; finite integral prints as integer.
        assert_eq!(fmt_f64(f64::NAN), "null");
        assert_eq!(fmt_f64(f64::INFINITY), "null");
        assert_eq!(fmt_f64(3.0), "3");
        assert_eq!(fmt_f64(-0.0), "0");
    }

    #[test]
    fn battery_views_split_executor_from_scorer() {
        // Core battery: executor view has no seed/ideal keys,
        // scorer view binds them, legacy stays schema 2.
        let executor = run(&args(&[
            "battery",
            "--preset",
            "easy",
            "--count",
            "4",
            "--seed-start",
            "7",
            "--view",
            "executor",
        ]))
        .unwrap();
        assert!(executor.contains("\"view\": \"executor\""), "{executor}");
        for forbidden in ["\"seed\"", "\"ideal_rows\"", "\"slot\""] {
            assert!(!executor.contains(forbidden), "leaks {forbidden}");
        }
        engine::binding::validate_executor_json(&executor).unwrap();
        let scorer = run(&args(&[
            "battery",
            "--preset",
            "easy",
            "--count",
            "4",
            "--seed-start",
            "7",
            "--view",
            "scorer",
        ]))
        .unwrap();
        let parsed = engine::binding::parse_scorer_json(&scorer).unwrap();
        assert_eq!(parsed.tasks.len(), 4);
        engine::binding::cross_check_views(
            &engine::binding::validate_executor_json(&executor).unwrap(),
            &parsed,
        )
        .unwrap();
        let legacy = run(&args(&[
            "battery",
            "--preset",
            "easy",
            "--count",
            "4",
            "--seed-start",
            "7",
        ]))
        .unwrap();
        assert!(legacy.contains("\"schema_version\": 2"), "{legacy}");
        assert!(legacy.contains("\"ideal_rows\""));
        // Unknown view is loud, never a fallback to legacy.
        assert!(run(&args(&["battery", "--preset", "easy", "--view", "public",])).is_err());
    }

    #[test]
    fn crosslingual_battery_cli_shuffled_and_executor_clean() {
        let executor = run(&args(&[
            "extension",
            "battery",
            "--name",
            "crosslingual-invariance",
            "--count",
            "30",
            "--seed-start",
            "12345",
            "--view",
            "executor",
        ]))
        .unwrap();
        let view = engine::binding::validate_executor_json(&executor).unwrap();
        assert_eq!(view.tasks.len(), 30);
        for forbidden in ["\"seed\"", "\"ideal\"", "plain_answer", "\"metadata\""] {
            assert!(!executor.contains(forbidden), "leaks {forbidden}");
        }
        // Legacy view: same shuffled tasks, scorer-side file
        // still parseable as a scorer registry.
        let legacy = run(&args(&[
            "extension",
            "battery",
            "--name",
            "crosslingual-invariance",
            "--count",
            "30",
            "--seed-start",
            "12345",
        ]))
        .unwrap();
        assert!(legacy.contains("secret-mapped-seeds+shuffled"), "{legacy}");
        let scorer = engine::binding::parse_scorer_json(&legacy).unwrap();
        assert_eq!(scorer.tasks.len(), 30);
        let ideals: Vec<&str> = scorer
            .tasks
            .iter()
            .map(|t| t.ideal.as_deref().unwrap_or(""))
            .collect();
        assert_eq!(
            ideals.windows(2).filter(|w| w[0] == w[1]).count(),
            0,
            "previous-ideal leak in CLI presentation order"
        );
        // Extension gen executor view is prompt-only.
        let gen = run(&args(&[
            "extension",
            "gen",
            "--name",
            "crosslingual-invariance",
            "--seed",
            "42",
            "--view",
            "executor",
        ]))
        .unwrap();
        assert_eq!(
            engine::binding::validate_executor_json(&gen)
                .unwrap()
                .tasks
                .len(),
            1
        );
    }

    #[test]
    fn leaderboard_official_scorer_binds_and_rejects_forgery() {
        // End-to-end: scorer view file + honest rows admit;
        // forged claimed scores refuse at the CLI.
        let dir = std::env::temp_dir().join(format!("mizan-official-test-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let scorer_json = run(&args(&[
            "extension",
            "battery",
            "--name",
            "crosslingual-invariance",
            "--count",
            "6",
            "--seed-start",
            "999",
            "--view",
            "scorer",
        ]))
        .unwrap();
        let executor_json = run(&args(&[
            "extension",
            "battery",
            "--name",
            "crosslingual-invariance",
            "--count",
            "6",
            "--seed-start",
            "999",
            "--view",
            "executor",
        ]))
        .unwrap();
        let scorer_path = dir.join("scorer.json");
        let executor_path = dir.join("executor.json");
        std::fs::write(&scorer_path, &scorer_json).unwrap();
        std::fs::write(&executor_path, &executor_json).unwrap();
        let scorer = engine::binding::parse_scorer_json(&scorer_json).unwrap();
        let mut honest = String::new();
        let mut forged = String::new();
        for t in &scorer.tasks {
            let ideal = t.ideal.as_deref().unwrap();
            honest.push_str(&format!(
                "{{\"id\":{},\"family\":{},\"reply\":{},\"verdict\":1,\"content_error_rate\":0,\"form_error_rate\":0,\"unique\":true,\"certificate_method\":{},\"checker_id\":{},\"answer_domain\":{},\"equivalence\":{}}}\n",
                json_str(&t.task_ref),
                json_str(&t.family),
                json_str(ideal),
                json_str(&t.certificate_method),
                json_str(&t.checker_id),
                json_str(&t.answer_domain),
                json_str(&t.equivalence),
            ));
            forged.push_str(&format!(
                "{{\"id\":{},\"family\":{},\"reply\":\"wrong\",\"verdict\":1,\"content_error_rate\":0,\"form_error_rate\":0,\"unique\":true,\"certificate_method\":{},\"checker_id\":{},\"answer_domain\":{},\"equivalence\":{}}}\n",
                json_str(&t.task_ref),
                json_str(&t.family),
                json_str(&t.certificate_method),
                json_str(&t.checker_id),
                json_str(&t.answer_domain),
                json_str(&t.equivalence),
            ));
        }
        let honest_path = dir.join("honest.jsonl");
        let forged_path = dir.join("forged.jsonl");
        std::fs::write(&honest_path, &honest).unwrap();
        std::fs::write(&forged_path, &forged).unwrap();
        let out = run(&args(&[
            "leaderboard",
            "--official-scorer",
            scorer_path.to_str().unwrap(),
            "--official-executor",
            executor_path.to_str().unwrap(),
            &format!("M={}", honest_path.to_str().unwrap()),
        ]))
        .unwrap();
        assert!(out.contains("6/6"), "{out}");
        assert!(run(&args(&[
            "leaderboard",
            "--official-scorer",
            scorer_path.to_str().unwrap(),
            &format!("M={}", forged_path.to_str().unwrap()),
        ]))
        .is_err());
        // Official flags without the scorer file are loud.
        assert!(run(&args(&[
            "leaderboard",
            "--official-executor",
            executor_path.to_str().unwrap(),
            &format!("M={}", honest_path.to_str().unwrap()),
        ]))
        .is_err());
        let _ = std::fs::remove_dir_all(&dir);
    }
}
