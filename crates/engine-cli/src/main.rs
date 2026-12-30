//! CLI for the Rust engine port.
//!
//! * `--help` / `-h` / `help` / `help <command>` /
//!   `<command> --help` -- newcomer help whose status block
//!   is derived live from the headline gate (diagnostic only
//!   while it refuses); `--version` prints name, version and
//!   the same status line. No arguments opens the easy UI.
//!   Unknown commands/flags are short errors pointing at
//!   `--help`, never the old one-line usage dump.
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
//! * Headline seen-set files are canonical-form only: empty, or
//!   64-char lowercase hex fingerprint lines (extension; `v1`
//!   core lines also accepted there) / `v1` lines only (core),
//!   LF or CRLF endings, declared UTF-8/16/32 encodings for
//!   extension and UTF-8 without BOM for core. Anything else is
//!   refused explicitly before burning; restore the canonical
//!   form or rotate the file, never re-emit. If stderr is a
//!   regular file, an early error is held until the program
//!   proves that file is not the seen-set or the command has
//!   no seen-set; failing before that proof leaves it empty.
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
use engine_core::{fmt_f64, sha256_hex, valid_json_number};
use std::io::Read;
use std::process::ExitCode;

fn main() -> ExitCode {
    // Held early error (yellow D-FINAL-LOCK, 2026-12-28):
    // if stderr is a regular file at startup, fd 2 is held
    // on /dev/null until the program proves that file is
    // not the seen-set (different device+inode identity) or
    // that the parsed invocation has no seen-set at all.
    // Only then is the original stderr restored and any
    // error written there, in order. An invocation that
    // fails before either proof (unknown command, bad
    // profile, duplicate flag, any mention form in any
    // file) leaves the regular error file empty and exits
    // nonzero; rerun in a terminal to see the reason. If
    // stderr proves to be the seen-set itself, it stays
    // silenced for the whole run. No mention form is ever
    // scanned: the error simply cannot touch a regular
    // file before identity is proven.
    REAL_STDOUT_DELIVERY.with(|flag| flag.set(true));
    init_stderr_gate();
    let raw_args: Vec<std::ffi::OsString> = std::env::args_os().skip(1).collect();
    // `std::env::args` panics on a non-UTF-8 argument (fuzz
    // 2026-12-23); collect via args_os and refuse loudly.
    let mut args: Vec<String> = Vec::new();
    for (i, arg) in raw_args.into_iter().enumerate() {
        match arg.into_string() {
            Ok(a) => args.push(a),
            Err(_) => {
                // Held stderr is /dev/null here, so this is
                // discarded before any identity proof.
                eprintln!("error: argument {} is not valid UTF-8", i + 1);
                return ExitCode::FAILURE;
            }
        }
    }
    // Delivery is part of the command (red S38/S39,
    // 2026-12-28): a headline battery appends its seen-set
    // fingerprints before printing, so a write/flush failure
    // (including a broken pipe) must roll that append back
    // and exit nonzero -- never claim success for a battery
    // that was not delivered, and never burn tasks silently.
    // The writer is the raw fd 1, not `io::stdout()` (red
    // attack5 S09-S12): the std stdout layer silently
    // swallows EBADF, so a read-only, pipe-read-end, or
    // O_PATH stdout used to report success over a battery
    // nobody received and a burn that stood. A raw `File`
    // on the same fd surfaces the error, `run_to_writer`
    // counts zero delivered bytes, and the append rolls
    // back. A closed fd 1 is replaced by /dev/null by the
    // Rust runtime before main; the seen-set paths refuse
    // a /dev/null stdout before burning (see
    // `validate_stdout_writable`).
    let result = {
        #[cfg(unix)]
        {
            use std::os::unix::io::FromRawFd as _;
            // SAFETY: fd 1 is the process stdout; ManuallyDrop
            // keeps ownership with the process, we only write.
            let mut writer = std::mem::ManuallyDrop::new(unsafe { std::fs::File::from_raw_fd(1) });
            run_to_writer(&args, &mut *writer)
        }
        #[cfg(not(unix))]
        {
            let mut stdout = std::io::stdout().lock();
            run_to_writer(&args, &mut stdout)
        }
    };
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            // Best-effort raw fd 2 (never panics; held or
            // silenced stderr is /dev/null, so an unproven
            // or seen-set-aliased error is discarded instead
            // of polluting a regular file; exit code fails).
            #[cfg(unix)]
            {
                use std::io::Write as _;
                use std::os::unix::io::FromRawFd as _;
                // SAFETY: fd 2 is the process stderr;
                // ManuallyDrop keeps ownership with the process.
                let mut stderr =
                    std::mem::ManuallyDrop::new(unsafe { std::fs::File::from_raw_fd(2) });
                let _ = writeln!(stderr, "error: {e}");
            }
            #[cfg(not(unix))]
            eprintln!("error: {e}");
            ExitCode::FAILURE
        }
    }
}

thread_local! {
    /// True only in the real binary, where delivery really
    /// goes to fd 1. The seen-set stdout-writability and
    /// stderr-silencing checks key on the process's actual
    /// standard streams, so they run only then; the
    /// in-process test entry (`run`, `run_to_writer` with a
    /// caller-supplied writer) delivers to memory/a test
    /// writer, where fd 1 is the test harness's, not the
    /// battery's destination.
    static REAL_STDOUT_DELIVERY: std::cell::Cell<bool> =
        const { std::cell::Cell::new(false) };
}

fn real_stdout_delivery() -> bool {
    REAL_STDOUT_DELIVERY.with(|flag| flag.get())
}

/// One row of the newcomer help table: (name, usage, purpose,
/// example). Usage lines are lifted from the module doc above
/// and the subcommands' declared flags, so help invents no new
/// syntax. The all-19 dispatch test pins this table against
/// `run`'s dispatch: a command added to one and not the other
/// fails the test instead of drifting silently.
const COMMAND_HELP: [(&str, &str, &str, &str); 20] = [
    (
        "gen",
        "symbol-engine gen --seed N --family F [--size WxH] [--content multi] [--deviations D]",
        "Generate one spatial drawing task (scorer-side JSON: seed + ideal).",
        "symbol-engine gen --seed 1 --family symmetry --size 5x5",
    ),
    (
        "semantic",
        "symbol-engine semantic --kind arithmetic --a A --b B --op OP | --kind glyph --ch C | --kind word --word W",
        "Generate one semantic task (arithmetic / glyph / word drawn in symbols).",
        "symbol-engine semantic --kind arithmetic --a 47 --b 58 --op +",
    ),
    (
        "score",
        "symbol-engine score [--profile profile.json] < score-input.json",
        "Score one answer: stdin JSON {task: <gen output>, answer: \"...\"}.",
        "symbol-engine score < score-input.json  # needs your score-input.json file",
    ),
    (
        "custom",
        "symbol-engine custom < spec.json",
        "Turn a custom-question JSON spec on stdin into a task.",
        "symbol-engine custom < spec.json  # needs your spec.json file",
    ),
    (
        "compositional",
        "symbol-engine compositional --seed N [--answers-stdin]",
        "Generate one compositional task; --answers-stdin also scores answers.",
        "symbol-engine compositional --seed 1",
    ),
    (
        "coupled",
        "symbol-engine coupled --seed N [--size small|medium|large] [--view executor|scorer] [--answer TEXT] (key: env MIZAN_COUPLED_KEY)",
        "Issue one compositionally coupled diagnostic task; executor view has no seed/answer, scorer view carries certificate.",
        "MIZAN_COUPLED_KEY=... symbol-engine coupled --seed 1 --size large --view executor",
    ),
    (
        "battery",
        "symbol-engine battery (--preset easy|medium|hard|extreme | --profile profile.json) [--count N] [--seed-start S] [--seed-encoding E] [--max-attempts-per-slot N] [--view executor|scorer|legacy] [--strict-distinct | --allow-collisions]",
        "Generate a stratified core battery; --view executor is the model-facing file.",
        "symbol-engine battery --preset easy --count 4 --seed-start 7 --view executor",
    ),
    (
        "extension",
        "symbol-engine extension list|validate|gen|battery|score|dataset|hunt|break [--name N] [--seed S] [--count C] [--seed-start S] [--view executor|scorer|legacy] [--headline --seen-set-file F] [--data-file F] [--budget N] [--flaw F] [--level-lo N] [--level-hi N] [--outcomes O] [--param k=v ...]",
        "Complexity extensions (noise, mixed language, glyph, relational, ...): list them first; battery --headline needs a secret --seed-start >= 2^63 and --seen-set-file.",
        "symbol-engine extension list",
    ),
    (
        "leaderboard",
        "symbol-engine leaderboard [--format md|json] [--require-provenance] [--official-scorer scorer.json [--official-executor executor.json] [--max-provider-error-fraction F]] LABEL=results.jsonl [--note LABEL=text] ...",
        "Per-track report from result JSONL files (diagnostic while the headline gate refuses).",
        "symbol-engine leaderboard M=results.jsonl  # needs your results.jsonl file",
    ),
    (
        "analyze",
        "symbol-engine analyze LABEL=results.jsonl [LABEL=results.jsonl ...]",
        "Offline replay/report over existing result JSONL (no provider calls).",
        "symbol-engine analyze M=results.jsonl  # needs your results.jsonl file",
    ),
    (
        "adaptive",
        "symbol-engine adaptive [--track T] [--budget N] [--outcomes 1010] [--ladder]",
        "Dynamic-difficulty staircase; --ladder prints every level of a track.",
        "symbol-engine adaptive --track spatial --ladder",
    ),
    (
        "diagnose",
        "symbol-engine diagnose --observations track:axis:level:outcome,...",
        "Weakness profile from recorded outcomes (diagnostic only).",
        "symbol-engine diagnose --observations spatial:size:4:1,spatial:size:5:0",
    ),
    (
        "escalate",
        "symbol-engine escalate [--start L] [--budget N] [--outcomes 1110]",
        "Open-ended ceiling escalation past 100% (diagnostic only).",
        "symbol-engine escalate --start 0 --budget 4 --outcomes 1110",
    ),
    (
        "attack",
        "symbol-engine attack --observations task:track:family:axis:level:seed:outcome:kind,... [--away N]",
        "Design targeted probes from systematic error patterns (diagnostic only).",
        "symbol-engine attack --observations t1:spatial:symmetry:size:4:1:0:content",
    ),
    (
        "compare",
        "symbol-engine compare --a OBS --b OBS [--allow-intersection]",
        "Compare two models on the same task ids, exact counts.",
        "symbol-engine compare --a t1:spatial:symmetry:size:4:1:0:content --b t1:spatial:symmetry:size:4:1:1:none",
    ),
    (
        "manual",
        "symbol-engine manual < suite.json",
        "User-authored test with separate user criteria; never headline.",
        "symbol-engine manual < suite.json  # needs your suite.json file",
    ),
    (
        "trace",
        "symbol-engine trace < traces.json",
        "Thinking-pattern tracking over premise traces (diagnostic only).",
        "symbol-engine trace < traces.json  # needs your traces.json file",
    ),
    (
        "space",
        "symbol-engine space < space.json",
        "Generalized possibility-space checks from a JSON spec on stdin.",
        "symbol-engine space < space.json  # needs your space.json file",
    ),
    (
        "attack-rounds",
        "symbol-engine attack-rounds --rounds level:tasks:passes,... [--start L]",
        "Escalate rounds until a confirmed 0% round (diagnostic only).",
        "symbol-engine attack-rounds --rounds 0:10:5,1:10:2",
    ),
    (
        "ui",
        "symbol-engine ui [--host H] [--port P]",
        "Easy local web UI for non-programmers (also opens with no arguments).",
        "symbol-engine ui --port 7878  # opens a local server; Ctrl-C to stop",
    ),
];

/// Command groups for top-level help, in workflow order (not
/// alphabetical): start, generate, score/report, diagnose.
const HELP_GROUPS: [(&str, &[&str]); 4] = [
    ("Start", &["ui", "extension"]),
    (
        "Generate tasks",
        &[
            "gen",
            "semantic",
            "custom",
            "compositional",
            "coupled",
            "battery",
        ],
    ),
    (
        "Score and report",
        &["score", "leaderboard", "analyze", "manual"],
    ),
    (
        "Diagnose and attack (diagnostic only)",
        &[
            "adaptive",
            "diagnose",
            "escalate",
            "attack",
            "compare",
            "trace",
            "space",
            "attack-rounds",
        ],
    ),
];

fn command_help_row(
    name: &str,
) -> Option<&'static (&'static str, &'static str, &'static str, &'static str)> {
    COMMAND_HELP.iter().find(|row| row.0 == name)
}

/// The honest status line shared by --help, --version and
/// per-command help. Counts are derived live from
/// `engine::leaderboard::headline_status()` (the gate itself),
/// never written by hand, so the text cannot go stale-false
/// if the gate ever passes: it flips to ALLOWED by itself.
fn status_line() -> String {
    let status = engine::leaderboard::headline_status();
    if status.allowed() {
        format!(
            "Status: headline ALLOWED (pass {}/{}, fail {}/{} branches; anticheat/memorization gate + branch-validity). Quote per-track rows beside any overall number, never the overall alone.",
            status.passing(),
            status.required(),
            status.failing(),
            status.required()
        )
    } else {
        format!(
            "Status: DIAGNOSTIC ONLY -- headline REFUSED (pass {}/{}, fail {}/{} branches; anticheat/memorization gate + branch-validity). Do not quote any number from this tool as a headline score.",
            status.passing(),
            status.required(),
            status.failing(),
            status.required()
        )
    }
}

/// The "Next step" sentence, conditional on the live gate
/// (red C02, 2026-12-28): the diagnostic wording must not
/// survive on the same screen the day the gate allows a
/// headline, so it is chosen by `allowed()`, never constant.
fn next_step_sentence(allowed: bool) -> &'static str {
    if allowed {
        "Next step: start with the examples below; every branch passed both the anticheat/memorization gate and branch-validity -- quote per-track rows beside any overall number, never the overall alone."
    } else {
        "Next step: start with the examples below; a headline needs every branch to pass both the anticheat/memorization gate and branch-validity, and until then every report from this tool is diagnostic."
    }
}

/// Canonical seen-set form + held-error effect, declared in
/// help wherever a headline battery is described (yellow
/// D-FINAL-LOCK): the honest cost is stated, not hidden.
const SEEN_SET_HELP: &str = "Seen-set files must be in canonical form: empty, or lines of one 64-character lowercase hex fingerprint (extension battery, which also accepts core v1 lines) or v1 lines only (core battery), LF or CRLF endings; extension files may be UTF-8, UTF-16LE/BE, or UTF-32LE/BE with or without a BOM, core files UTF-8 without a BOM and newline-terminated. Anything else is refused explicitly before burning -- restore the canonical form or rotate the seen-set, and do not re-emit. If stderr is redirected to a regular file, an early error is held back until the program proves that file is not the seen-set or that a command with no seen-set has parsed all its inputs; an invocation that fails before that proof leaves the error file empty -- rerun in a terminal to see the reason.\n";

fn help_text() -> String {
    let mut out = format!(
        "symbol-engine {} -- Mizan, a fixed-ruler measurement engine for language-model general capabilities (text tasks, fresh from a seed).\n\n{}\n{}\n\nStart here:\n  symbol-engine            (no arguments: opens the easy local UI)\n  symbol-engine extension list\n  symbol-engine gen --seed 1 --family symmetry --size 5x5\n  symbol-engine adaptive --track spatial --ladder\n\nWarning: generation output is scorer-side -- it contains the seed and the ideal answer, so never show it to the model being tested. The file the model may see is the executor view: --view executor (battery, extension gen|battery).\n",
        env!("CARGO_PKG_VERSION"),
        status_line(),
        next_step_sentence(engine::leaderboard::headline_status().allowed())
    );
    for (group, names) in HELP_GROUPS {
        out.push_str(&format!("\n{group}:\n"));
        for name in names {
            if let Some(row) = command_help_row(name) {
                out.push_str(&format!("  {:<16} {}\n", row.0, row.2));
            }
        }
    }
    out.push_str(&format!("\n{SEEN_SET_HELP}"));
    out.push_str(
        "\nMore help:\n  symbol-engine help <command>\n  symbol-engine <command> --help\n  symbol-engine --version\n",
    );
    out
}

fn command_help_text(name: &str) -> String {
    // Callers only pass table names (route resolves first).
    let row = command_help_row(name).expect("command help row exists");
    let mut out = format!(
        "symbol-engine {} -- {}\n\nUsage: {}\n\nExample:\n  {}\n",
        row.0, row.2, row.1, row.3
    );
    if matches!(name, "battery" | "extension") {
        out.push_str(&format!("\n{SEEN_SET_HELP}"));
    }
    if matches!(
        name,
        "gen" | "semantic" | "custom" | "compositional" | "battery" | "extension"
    ) {
        out.push_str(
            "\nWarning: generation output is scorer-side -- it contains the seed and the ideal answer, so never show it to the model being tested. The file the model may see is the executor view: --view executor (battery, extension gen|battery).\n",
        );
    }
    out.push_str(&format!(
        "\n{}\nRun `symbol-engine --help` for all commands.\n",
        status_line()
    ));
    out
}

fn version_text() -> String {
    format!(
        "symbol-engine {}\n{}",
        env!("CARGO_PKG_VERSION"),
        status_line()
    )
}

/// Quote an unknown command/topic for a short error: debug
/// escaping (control characters cannot inject lines) and a
/// 64-char cap (a megabyte argument stays a short error).
fn quoted_capped(s: &str) -> String {
    let mut truncated: String = s.chars().take(64).collect();
    if s.chars().count() > 64 {
        truncated.push('…');
    }
    format!("{truncated:?}")
}

/// Where one argv goes, decided before any subcommand runs --
/// so `<command> --help` never reads stdin, generates, or
/// launches the UI, and help wins wherever it appears in a
/// known command's arguments (`gen --seed --help` is help,
/// not a generation with a missing seed value).
#[derive(Debug, PartialEq, Eq)]
enum Route {
    /// No arguments: the easy UI (Mohamed, 2026-12-18).
    Ui,
    TopHelp,
    Version,
    CommandHelp(&'static str),
    Dispatch,
    Unknown(String),
    HelpError(String),
}

/// Junk beside a command's --help (red H10-H12, 2026-12-28):
/// anything after the --help/-h token, or a positional token
/// before it that cannot belong to the command (not an
/// extension subcommand, not a leaderboard/analyze LABEL=path
/// input, not a flag's value). Flag-shaped tokens before
/// --help are left to the command's own validation on a real
/// run; help itself never executes anything.
fn help_junk(cmd: &str, rest: &[String]) -> bool {
    // Boolean flags take no value, so a following positional
    // is junk, not their value.
    const BOOL_FLAGS: [&str; 7] = [
        "--headline",
        "--strict-distinct",
        "--allow-collisions",
        "--ladder",
        "--require-provenance",
        "--allow-intersection",
        "--answers-stdin",
    ];
    let mut i = 0;
    while i < rest.len() {
        let a = rest[i].as_str();
        if a == "--help" || a == "-h" {
            return i + 1 != rest.len();
        } else if a.starts_with('-') && a.len() > 1 {
            // A value flag consumes the next non-flag token
            // (which may be a negative number or `-`).
            if !BOOL_FLAGS.contains(&a)
                && rest.get(i + 1).is_some_and(|v| {
                    !v.starts_with('-')
                        || v.len() == 1
                        || v[1..].starts_with(|c: char| c.is_ascii_digit())
                })
            {
                i += 2;
            } else {
                i += 1;
            }
        } else if (cmd == "extension"
            && i == 0
            && matches!(
                a,
                "list" | "validate" | "gen" | "battery" | "score" | "dataset" | "hunt" | "break"
            ))
            || (matches!(cmd, "leaderboard" | "analyze") && a.contains('='))
        {
            i += 1;
        } else {
            return true;
        }
    }
    false
}

fn route(args: &[String]) -> Route {
    let Some(first) = args.first().map(|s| s.as_str()) else {
        return Route::Ui;
    };
    match first {
        // Top-level help/version take no arguments: trailing
        // junk is a loud error, never silently ignored
        // (blind D-REVIEW residual, 2026-12-28). Help inside
        // a known command still wins wherever it appears.
        "--help" | "-h" if args.len() == 1 => Route::TopHelp,
        "--help" | "-h" => {
            Route::HelpError("--help takes no arguments; run: symbol-engine --help".into())
        }
        "--version" | "-V" if args.len() == 1 => Route::Version,
        "--version" | "-V" => {
            Route::HelpError("--version takes no arguments; run: symbol-engine --help".into())
        }
        "help" => match &args[1..] {
            [] => Route::TopHelp,
            // `help help` (git habit, red A03): top help.
            [topic] if topic == "--help" || topic == "-h" || topic == "help" => Route::TopHelp,
            [topic] => match command_help_row(topic.as_str()) {
                Some(row) => Route::CommandHelp(row.0),
                None => Route::HelpError(format!(
                    "unknown help topic {}; run: symbol-engine --help",
                    quoted_capped(topic.as_str())
                )),
            },
            _ => Route::HelpError("help takes one command name; run: symbol-engine --help".into()),
        },
        name => match command_help_row(name) {
            Some(row) => {
                if name == "extension" && args.get(1).map(|s| s.as_str()) == Some("help") {
                    // `extension help` (red A04): the extension
                    // command has subcommands, so newcomers try
                    // this first; extra words stay a loud error,
                    // even with a trailing --help (red H11).
                    if args.len() == 2 {
                        Route::CommandHelp(row.0)
                    } else {
                        Route::HelpError(
                            "extension help takes no arguments; run: symbol-engine extension --help"
                                .into(),
                        )
                    }
                } else if args[1..].iter().any(|a| a == "--help" || a == "-h") {
                    // Help wins on an otherwise valid command
                    // (`gen --seed --help`, a full headline
                    // battery plus --help: help, no burn), but
                    // junk beside help is a loud error, never
                    // silently ignored (red H10/H12): tokens
                    // after --help, and positional junk before
                    // it that is not a subcommand, a LABEL=path
                    // input, or a flag value.
                    if help_junk(name, &args[1..]) {
                        Route::HelpError(format!(
                            "{name} --help takes no junk arguments; run: symbol-engine {name} --help"
                        ))
                    } else {
                        Route::CommandHelp(row.0)
                    }
                } else {
                    Route::Dispatch
                }
            }
            None => Route::Unknown(first.to_string()),
        },
    }
}

/// HOLE-B2 (2026-12-28): the extension-battery wrapper's
/// `headline` value is derived, never a constant. It is true
/// only when every emitted task carries exactly one
/// `headline=true` label AND the headline gate currently
/// allows a headline; a diagnostic branch (tasks labelled
/// `headline=false`) under the secret-seed protocol therefore
/// wraps as `headline: false` plus `headline_protocol: true`,
/// which preserves the protocol information without claiming
/// a headline. Scope: this extension wrapper in main.rs; the
/// core battery profile flag in battery.rs is untouched here.
fn derived_wrapper_headline(
    tasks: &[engine::extension::ExtensionTask],
    gate_allowed: bool,
) -> bool {
    gate_allowed
        && !tasks.is_empty()
        && tasks.iter().all(|task| {
            let labels: Vec<&str> = task
                .metadata
                .iter()
                .filter(|(key, _)| key == "headline")
                .map(|(_, value)| value.as_str())
                .collect();
            labels == ["true"]
        })
}

/// A seen-set append that has happened but whose battery has
/// not been delivered yet (red S38/S39). The OS lock guard on
/// the opened seen-set file itself is held until delivery
/// succeeds (commit: drop, releasing the lock; the append
/// stands) or fails before any byte was delivered (rollback:
/// truncate the same opened file back to its pre-append
/// length). Rollback works through the held file handle, never
/// through the path, so a path swapped in during delivery
/// (red attack3 R04/R05) is never deleted or truncated; if the
/// file grew or its tail changed under us (foreign append,
/// R12), rollback refuses to truncate and the burn stands.
/// Thread-local because `run` is the in-process test entry
/// point and tests run in parallel; the binary is
/// single-threaded here.
struct SeenRollback {
    lock: SeenLockGuard,
    orig_len: u64,
    /// Full expected content (prior snapshot bytes + append)
    /// taken under the lock (red attack6 B01/B12, blind
    /// review6 R2/R3): identity of the path alone cannot see
    /// an in-place edit, truncation, or same-length
    /// replacement of the burn lines during delivery, so
    /// commit and rollback both re-read the whole file
    /// through the locked handle and compare byte-for-byte
    /// before any success or truncation is declared.
    expected: Vec<u8>,
}

/// Read a whole opened seen-set file, capped at `cap + 1`
/// bytes so a foreign growth cannot exhaust memory; the
/// caller compares against its snapshot, so an over-cap
/// read simply never matches a capped snapshot.
fn read_seen_bytes_capped(file: &std::fs::File, cap: u64) -> std::io::Result<Vec<u8>> {
    use std::io::{Read as _, Seek as _};
    let mut handle = file;
    handle.seek(std::io::SeekFrom::Start(0))?;
    let mut bytes = Vec::new();
    std::io::Read::take(&mut handle, cap + 1).read_to_end(&mut bytes)?;
    Ok(bytes)
}

impl SeenRollback {
    /// True only when the locked file's full current content
    /// is exactly the snapshot-plus-append taken under the
    /// lock. Any in-place edit, truncation, same-length
    /// replacement, or foreign append makes this false.
    fn content_still_expected(&self) -> bool {
        match read_seen_bytes_capped(&self.lock.file, self.expected.len() as u64) {
            Ok(current) => current == self.expected,
            Err(_) => false,
        }
    }

    /// Roll back a failed append itself: the file may hold
    /// the exact prior snapshot plus a prefix of the append
    /// (torn write). Only that shape may truncate; any
    /// other content is a foreign change and refuses.
    fn rollback_partial_append(self) -> Result<(), String> {
        let current = read_seen_bytes_capped(&self.lock.file, MAX_FILE_BYTES).unwrap_or_default();
        let prior = &self.expected[..self.orig_len as usize];
        let torn_prefix = current.starts_with(prior)
            && current.len() <= self.expected.len()
            && current[self.orig_len as usize..]
                == self.expected[self.orig_len as usize..current.len()];
        if !torn_prefix {
            drop(self.lock);
            return Err("seen-set rollback refused: the seen-set content changed \
                 during the append; burn may stand -- restore the original \
                 seen-set file, do not re-emit this battery, and advance \
                 the secret slot"
                .to_string());
        }
        let result = self
            .lock
            .file
            .set_len(self.orig_len)
            .and_then(|()| self.lock.file.sync_all())
            .map_err(|e| format!("seen-set rollback truncate failed: {e}"));
        drop(self.lock);
        result
    }

    fn rollback(self) -> Result<(), String> {
        let result = (|| {
            // Rollback may truncate only the exact bytes this
            // process appended onto the exact prior snapshot.
            // If the content changed in place during delivery
            // (zeroed, replaced same-length, foreign append),
            // truncating could erase the evidence and let the
            // same secret re-emit: refuse, burn stands, and
            // say do not re-emit.
            if !self.content_still_expected() {
                return Err("seen-set rollback refused: the seen-set content changed \
                     during delivery; burn stands -- restore the original \
                     seen-set file, do not re-emit this battery, and advance \
                     the secret slot"
                    .to_string());
            }
            self.lock
                .file
                .set_len(self.orig_len)
                .map_err(|e| format!("seen-set rollback truncate failed: {e}"))?;
            self.lock
                .file
                .sync_all()
                .map_err(|e| format!("seen-set rollback sync failed: {e}"))?;
            if !self.lock.path_still_same_file() || self.lock.path_swapped_during_lock() {
                return Err(
                    "seen-set path was replaced during delivery; rollback applied \
                     to the original file only -- do not re-emit this battery"
                        .to_string(),
                );
            }
            Ok(())
        })();
        drop(self.lock);
        result
    }
}

thread_local! {
    static PENDING_SEEN_ROLLBACK: std::cell::RefCell<Option<SeenRollback>> =
        const { std::cell::RefCell::new(None) };
}

fn set_pending_seen_rollback(pending: SeenRollback) {
    PENDING_SEEN_ROLLBACK.with(|slot| {
        // A previous pending append on this thread means a
        // caller forgot to deliver/commit; commit it (drop
        // the lock) rather than leaking the lockfile.
        let _ = slot.borrow_mut().replace(pending);
    });
}

fn take_pending_seen_rollback() -> Option<SeenRollback> {
    PENDING_SEEN_ROLLBACK.with(|slot| slot.borrow_mut().take())
}

/// Commit a delivered battery's burn, rechecking path
/// identity first (blind D-REVIEW4 swap-during-delivery):
/// if the seen-set path was replaced while delivery was
/// blocked, the burn stands in the original file, which
/// the path may no longer reach, so a later run from that
/// path could re-emit. Success must not be silent then:
/// the delivery stands (it was seen), the burn stands,
/// and the caller gets an explicit error saying the burn
/// may not be reachable from the path, to restore the
/// original seen-set file, and never to re-emit. A swap
/// after this recheck, or deleting/truncating the file
/// after any delivery, is custody of the seen-set file
/// itself, which no local file protocol can prevent
/// without an external anchor.
fn commit_pending_seen(delivered: bool) -> Result<(), String> {
    match take_pending_seen_rollback() {
        Some(pending) => {
            // Success requires all three under the lock: the
            // path still names the opened file, it was never
            // swapped away and back while the lock was held
            // (monitor thread; a second run in the swapped-in
            // file would otherwise double-emit silently, blind
            // review6 R1), and the full content is byte-for-
            // byte the prior snapshot plus this append (an
            // in-place zero/replace/foreign append during
            // delivery, red attack6 B01/B12). Any difference
            // is an explicit error that says do not re-emit,
            // never a silent success. A swap-and-restore
            // shorter than the monitor poll interval, or an
            // edit-and-restore of the exact bytes, after this
            // final check is custody of the local file.
            let replaced =
                !pending.lock.path_still_same_file() || pending.lock.path_swapped_during_lock();
            let content_ok = pending.content_still_expected();
            if !replaced && content_ok {
                drop(pending);
                return Ok(());
            }
            let seen_path = pending.lock.seen_path.clone();
            drop(pending);
            Err(format!(
                "{}seen-set {seen_path:?} {} during delivery; \
                 the burn stands but may not be reachable from that path -- \
                 restore the original seen-set file before any further \
                 headline battery, do not re-emit this battery, and advance \
                 the secret slot",
                if delivered {
                    "battery delivered, but "
                } else {
                    ""
                },
                if replaced && !content_ok {
                    "path was replaced and its content changed"
                } else if replaced {
                    "path was replaced"
                } else {
                    "content changed in place"
                }
            ))
        }
        None => Ok(()),
    }
}

/// Run and deliver to `writer`: write + flush are part of
/// the command. A write/flush failure before any byte was
/// accepted by the writer (including a broken pipe closed
/// from the start) rolls a pending seen-set append back, so
/// an undelivered headline battery burns nothing and the same
/// secret slot can be retried (red S38/S39). Once any byte
/// has been accepted, delivery may have been seen, so the
/// burn stands and the battery must never be re-emitted
/// (red attack3 R01, blind review3 partial delivery): the
/// error says so explicitly instead of claiming "not burned".
fn run_to_writer(args: &[String], writer: &mut dyn std::io::Write) -> Result<(), String> {
    struct CountingWriter<'a> {
        inner: &'a mut dyn std::io::Write,
        delivered: u64,
    }
    impl std::io::Write for CountingWriter<'_> {
        fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
            let n = self.inner.write(buf)?;
            self.delivered += n as u64;
            Ok(n)
        }
        fn flush(&mut self) -> std::io::Result<()> {
            self.inner.flush()
        }
    }
    // Delivery is part of EVERY command that writes output
    // (red attack6 D09 help/version; blind review7 R2-R4
    // gen / extension list / non-headline battery): a
    // closed fd 1 is replaced by /dev/null by the runtime
    // before main, and a sink device (/dev/null, /dev/zero,
    // /dev/urandom, /dev/full, ...), an unlinked regular
    // file, or an unwritable descriptor (read-only, pipe
    // read end, O_PATH) used to exit 0 over output nobody
    // received. Refuse before any work -- no generation,
    // no stdin read, no burn -- so the exit code never
    // claims a delivery that cannot be read. Declared
    // exception: the interactive `ui` command (and the
    // no-argument UI route) serves a browser and may
    // legitimately run with stdout discarded; its own
    // output is not the deliverable. Only in the real
    // binary; in-process delivery goes to a caller writer.
    let interactive_ui = route(args) == Route::Ui
        || (route(args) == Route::Dispatch && args.first().map(|s| s.as_str()) == Some("ui"));
    if real_stdout_delivery() && !interactive_ui {
        if let Some(reason) = stdout_delivery_refusal() {
            return Err(format!(
                "writing stdout: stdout is {reason}; refusing before \
                 running the command -- redirect stdout to a writable \
                 named file, pipe, socket, or terminal; output was \
                 not delivered"
            ));
        }
    }
    match run_inner(args) {
        Ok(out) => {
            let mut counting = CountingWriter {
                inner: writer,
                delivered: 0,
            };
            use std::io::Write as _;
            let delivered_result = counting
                .write_all(out.as_bytes())
                .and_then(|()| counting.write_all(b"\n"))
                .and_then(|()| counting.flush());
            let delivered = counting.delivered;
            match delivered_result {
                // Commit: dropping the guard releases the OS
                // lock; the append stands. Path identity is
                // rechecked before success is declared, so a
                // path swapped in during a blocked delivery
                // errors loudly instead of succeeding silently
                // over a burn the path no longer reaches.
                Ok(()) => commit_pending_seen(true),
                Err(e) if delivered > 0 => {
                    // Partial delivery: some bytes reached the
                    // writer, so the tasks may have been seen.
                    // The burn stands; never roll back into a
                    // re-emission. A path replaced during the
                    // delivery is named too: the burn may not
                    // be reachable from that path.
                    let burn_note = match take_pending_seen_rollback() {
                        Some(pending) => {
                            let replaced = !pending.lock.path_still_same_file()
                                || pending.lock.path_swapped_during_lock()
                                || !pending.content_still_expected();
                            let seen_path = pending.lock.seen_path.clone();
                            drop(pending);
                            format!(
                                "; {delivered} bytes were already delivered, so the \
                                 seen-set burn stands and this battery must not be \
                                 re-emitted; advance the secret slot{}",
                                if replaced {
                                    format!(
                                        "; seen-set path {seen_path:?} was replaced \
                                         during delivery and the burn may not be \
                                         reachable from that path -- restore the \
                                         original seen-set file"
                                    )
                                } else {
                                    String::new()
                                }
                            )
                        }
                        None => String::new(),
                    };
                    Err(format!("writing stdout: {e}{burn_note}"))
                }
                Err(e) => {
                    let rollback_note = match take_pending_seen_rollback() {
                        Some(pending) => match pending.rollback() {
                            Ok(()) => "; seen-set append rolled back, battery not burned",
                            Err(re) => {
                                return Err(format!(
                                    "writing stdout: {e}; {re}; seen-set may be burned"
                                ))
                            }
                        },
                        None => "",
                    };
                    Err(format!("writing stdout: {e}{rollback_note}"))
                }
            }
        }
        Err(e) => {
            // Defensive: no command should set a pending
            // append and then error, but if one ever does,
            // the append must not stand undelivered.
            if let Some(pending) = take_pending_seen_rollback() {
                let _ = pending.rollback();
            }
            Err(e)
        }
    }
}

/// In-process entry point (tests): receiving the text is
/// delivery, so a pending seen-set append commits here.
/// The binary goes through `run_to_writer`, where delivery
/// can fail and roll back.
#[cfg(test)]
fn run(args: &[String]) -> Result<String, String> {
    let out = run_inner(args);
    match out {
        Ok(text) => commit_pending_seen(false).map(|()| text),
        Err(e) => {
            if let Some(pending) = take_pending_seen_rollback() {
                let _ = pending.rollback();
            }
            Err(e)
        }
    }
}

fn run_inner(args: &[String]) -> Result<String, String> {
    // Help/version/unknown are routed before dispatch, so
    // `score --help` never blocks on stdin and `ui --help`
    // never launches the UI.
    match route(args) {
        Route::Ui => {
            // No arguments: parsed, and no seen-set exists.
            prove_no_seen_file();
            return engine::ui::cmd_ui(&[]);
        }
        Route::TopHelp => return Ok(help_text()),
        Route::Version => return Ok(version_text()),
        Route::CommandHelp(name) => return Ok(command_help_text(name)),
        Route::HelpError(e) => return Err(e),
        Route::Unknown(name) => {
            return Err(format!(
                "unknown command {}; run: symbol-engine --help",
                quoted_capped(&name)
            ))
        }
        Route::Dispatch => {}
    }
    match args.first().map(|s| s.as_str()) {
        Some("gen") => cmd_gen(&args[1..]),
        Some("semantic") => cmd_semantic(&args[1..]),
        Some("score") => cmd_score(&args[1..]),
        Some("custom") => cmd_custom(&args[1..]),
        Some("compositional") => cmd_compositional(&args[1..]),
        Some("coupled") => cmd_coupled(&args[1..]),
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
        // ui flag errors point at ui help like every other
        // command (blind D-REVIEW residual); wrapped here in
        // main only, ui.rs stays untouched.
        Some("ui") => {
            // The ui grammar (--host/--port pairs) carries no
            // seen-set; a well-formed ui invocation releases
            // a held error file before ui's own validation.
            if ui_args_well_formed(&args[1..]) {
                prove_no_seen_file();
            }
            engine::ui::cmd_ui(&args[1..]).map_err(|e| format!("{e}; run: symbol-engine ui --help"))
        }
        // Double-clicking the downloaded binary (no arguments)
        // opens the easy UI directly: non-programmers never see
        // a usage error or need a terminal (Mohamed, 2026-12-18).
        // `route` sends no-args here as Route::Ui; this arm
        // keeps the dispatch match total.
        None => engine::ui::cmd_ui(&[]),
        _ => Err(format!(
            "unknown command {}; run: symbol-engine --help",
            quoted_capped(args.first().map(|s| s.as_str()).unwrap_or(""))
        )),
    }
}

/// The declared ui grammar from the help table: `--host H`
/// and `--port P` value pairs, each at most once, nothing
/// else. Used only to release a held error file; ui itself
/// still validates values in ui.rs.
fn ui_args_well_formed(args: &[String]) -> bool {
    let mut seen: Vec<&str> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let flag = args[i].as_str();
        if !matches!(flag, "--host" | "--port") || seen.contains(&flag) {
            return false;
        }
        seen.push(flag);
        if i + 1 >= args.len() || args[i + 1].starts_with("--") {
            return false;
        }
        i += 2;
    }
    true
}

/// Coupled diagnostic issuance (agi-coupled-v5, root14):
/// compositionally coupled rule induction, certificate-proven
/// unique ideal, leak gate at issuance. Diagnostic only,
/// headline refused. Key comes from env MIZAN_COUPLED_KEY
/// (>=16 bytes, never printed); executor view carries no
/// seed, answer, or certificate hash.
fn cmd_coupled(args: &[String]) -> Result<String, String> {
    use engine_complexity::agi_coupled5::{
        answer_text, issue_task, prompt_leaks, registry_entry, score_submission, verify_cert,
        CoupledSize,
    };
    validate_args(
        "coupled",
        args,
        &["--seed", "--size", "--view", "--answer"],
        &[],
        &[],
    )?;
    let seed: u64 = flag(args, "--seed")
        .ok_or("coupled requires --seed N")?
        .parse()
        .map_err(|_| "coupled: bad --seed".to_string())?;
    let (size, size_name) = match flag(args, "--size").as_deref() {
        None | Some("large") => (CoupledSize::Large, "large"),
        Some("small") => (CoupledSize::Small, "small"),
        Some("medium") => (CoupledSize::Medium, "medium"),
        Some(other) => {
            return Err(format!(
            "coupled: bad --size {other:?} (small|medium|large); run: symbol-engine coupled --help"
        ))
        }
    };
    let view = flag(args, "--view").unwrap_or_else(|| "executor".into());
    if view != "executor" && view != "scorer" {
        return Err(format!(
            "coupled: bad --view {view:?} (executor|scorer); run: symbol-engine coupled --help"
        ));
    }
    let answer = flag(args, "--answer");
    if answer.is_some() && view != "scorer" {
        return Err("coupled: --answer scoring needs --view scorer".into());
    }
    let key = std::env::var("MIZAN_COUPLED_KEY")
        .map_err(|_| "coupled: env MIZAN_COUPLED_KEY required (>=16 bytes, secret)".to_string())?;
    if key.len() < 16 {
        return Err("coupled: env MIZAN_COUPLED_KEY too short (>=16 bytes)".into());
    }
    let task = issue_task(key.as_bytes(), seed, size)
        .ok_or("coupled: issuance refused, no certified unique task for this seed")?;
    if !verify_cert(key.as_bytes(), &task) || task.cert.fitting_pairs != 1 {
        return Err("coupled: certificate verification failed; refusing to issue".into());
    }
    if prompt_leaks(&task) {
        return Err("coupled: leak gate failed; refusing to issue".into());
    }
    prove_no_seen_file();
    let reg = registry_entry();
    if view == "executor" {
        return Ok(format!(
            "{{\"headline\":false,\"family\":{},\"size\":{},\"prompt\":{}}}",
            json_str(reg.id),
            json_str(size_name),
            json_str(&task.prompt)
        ));
    }
    let score = match &answer {
        Some(text) => format!(",\"score\":{}", score_submission(&task, text)),
        None => String::new(),
    };
    Ok(format!(
        "{{\"headline\":false,\"family\":{},\"size\":{},\"seed\":{},\"prompt\":{},\"answer\":{},\"cert\":{{\"fitting_pairs\":{},\"hash_hex\":{}}},\"cert_valid\":true{}}}",
        json_str(reg.id),
        json_str(size_name),
        seed,
        json_str(&task.prompt),
        json_str(&answer_text(&task)),
        task.cert.fitting_pairs,
        json_str(&task.cert.hash_hex),
        score
    ))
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
        prove_no_seen_file();
        return Ok(ladder_json(track));
    }
    let mut state = AdaptiveState::new(track, budget)?;
    let probed = state.replay(&outcomes)?;
    prove_no_seen_file();
    let probed_json = probed
        .iter()
        .map(|l| l.to_string())
        .collect::<Vec<_>>()
        .join(",");
    let report = state.to_json();
    Ok(format!(
        "{{\"probed_levels\":[{probed_json}],\"report\":{report}}}"
    ))
}

fn cmd_diagnose(args: &[String]) -> Result<String, String> {
    validate_args("diagnose", args, &["--observations"], &[], &[])?;
    let text = flag(args, "--observations")
        .ok_or("diagnose requires --observations track:axis:level:outcome,...")?;
    let rows = parse_observations(&text)?;
    prove_no_seen_file();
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
    prove_no_seen_file();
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
    prove_no_seen_file();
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
    prove_no_seen_file();
    full_comparison_json(&a, &b, allow)
}

fn cmd_manual(args: &[String]) -> Result<String, String> {
    validate_args("manual", args, &[], &[], &[])?;
    // User-authored test, separate criteria, never headline.
    let input = read_stdin()?;
    let value = JsonValue::parse(&input).map_err(|e| format!("invalid JSON: {e}"))?;
    let out = manual_from_json(&value)?;
    prove_no_seen_file();
    Ok(out)
}

fn cmd_trace(args: &[String]) -> Result<String, String> {
    validate_args("trace", args, &[], &[], &[])?;
    // Thinking-pattern tracking: premise DAG, first error,
    // cascade, shortest effective path, effort/tokens, diff,
    // temporal error patterns. Diagnostic, never headline.
    let input = read_stdin()?;
    let value = JsonValue::parse(&input).map_err(|e| format!("invalid JSON: {e}"))?;
    let out = trace_from_json(&value)?;
    prove_no_seen_file();
    Ok(out)
}

fn cmd_space(args: &[String]) -> Result<String, String> {
    validate_args("space", args, &[], &[], &[])?;
    // Generalized possibility space, any modality: check_no_ideal
    // (executable verifiers, no ideal), brute_force (enumerate),
    // proven_ideal (no-good cut uniqueness), generate (witness
    // produced directly with the puzzle).
    let input = read_stdin()?;
    let value = JsonValue::parse(&input).map_err(|e| format!("invalid JSON: {e}"))?;
    let out = space_from_json(&value)?;
    prove_no_seen_file();
    Ok(out)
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
    prove_no_seen_file();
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
                // silently ignored (falling back to md), and a
                // flag-like value is a missing value (S40/S41).
                let value = args.get(i + 1).ok_or("--format needs md|json")?;
                if value.starts_with("--") {
                    return Err(format!(
                        "--format needs a value, got flag-like {value:?}; run: symbol-engine leaderboard --help"
                    ));
                }
                i += 2;
            }
            "--require-provenance" => i += 1,
            "--official-scorer" | "--official-executor" | "--max-provider-error-fraction" => {
                let value = args
                    .get(i + 1)
                    .ok_or_else(|| format!("{} needs a value", args[i]))?;
                if value.starts_with("--") {
                    return Err(format!(
                        "{} needs a value, got flag-like {value:?}; run: symbol-engine leaderboard --help",
                        args[i]
                    ));
                }
                i += 2;
            }
            "--note" => {
                let spec = args.get(i + 1).ok_or("--note needs LABEL=text")?;
                if spec.starts_with("--") {
                    return Err(format!(
                        "--note needs a value, got flag-like {spec:?}; run: symbol-engine leaderboard --help"
                    ));
                }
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
                    "unknown leaderboard argument {spec:?} (expected --format, --require-provenance, --official-scorer, --official-executor, --max-provider-error-fraction, --note, or LABEL=results.jsonl); run: symbol-engine leaderboard --help"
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
    // All input files parsed; leaderboard has no seen-set.
    prove_no_seen_file();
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
                "unknown analyze argument {spec:?} (expected LABEL=results.jsonl); run: symbol-engine analyze --help"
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
        inputs.push((label.to_string(), path.to_string()));
    }
    let inputs: Vec<(String, String)> = inputs
        .into_iter()
        .map(|(label, path)| read_file_capped(&path).map(|text| (label, text)))
        .collect::<Result<_, _>>()?;
    let analyses = engine::analysis::analyze_inputs(&inputs)?;
    // All input files parsed; analyze has no seen-set.
    prove_no_seen_file();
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
            // A value starting with `--` is a flag the user
            // forgot to give a value to, never a value (red
            // S40/S41): `--seen-set-file --headline` used to
            // create a file literally named `--headline` and
            // switch the headline protocol on, and `--param
            // --headline` was misread the same way. Reject
            // loudly; negative numbers (`-1`) stay values.
            let value = args[i + 1].as_str();
            if value.starts_with("--") {
                return Err(format!(
                    "{cmd}: {a} needs a value, got flag-like {value:?}; run: symbol-engine {} --help",
                    cmd.split_whitespace().next().unwrap_or(cmd)
                ));
            }
            i += 2;
        } else {
            // Point at this command's help (top-level name for
            // "extension battery"-style subcommands).
            let top = cmd.split_whitespace().next().unwrap_or(cmd);
            return Err(format!(
                "{cmd}: unknown argument {a:?}; run: symbol-engine {top} --help"
            ));
        }
    }
    // Grammar only: a held error file is NOT released
    // here. Input values, files, and stdin are not parsed
    // yet, and a mention of the seen-set inside any of
    // them must not let a parse refusal pollute it. Each
    // command releases via prove_no_seen_file() only after
    // all its inputs have parsed successfully (the two
    // seen-set carriers prove identity at their seen path
    // instead).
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

/// Seen-set identity lock (red S37, attack3 A01/A02/A08/A12,
/// blind review3 hardlink): an OS advisory lock on the opened
/// seen-set file itself -- `flock` on Unix, `LockFileEx` on
/// Windows, declared directly against the system libraries
/// the binary already links, so no new dependency and the
/// declared MSRV is unchanged (`File::lock` needs a newer
/// std than the workspace MSRV). Identity is the file, not a
/// path-derived name: hardlink aliases, symlinks (including a
/// dangling symlink whose target this open creates), and
/// relative/absolute spellings of one file all serialise on
/// the same lock, while a seen-set literally named `X.lock`
/// is an ordinary file that never collides with `X`. There is
/// no lockfile to go stale, be deleted under a live holder,
/// or poison: a killed holder's lock is released by the OS.
/// The whole read-check-append-deliver sequence runs under
/// the lock, so concurrent processes with the same secret
/// serialise and exactly one emits. Platforms with neither
/// mechanism refuse loudly instead of emitting unprotected.
/// On-disk encoding of the prior seen-set, detected when it
/// is read under the lock (red attack5 V03): a Windows
/// editor saving UTF-16LE must not make every prior
/// fingerprint invisible, and the append must be written
/// back in the same encoding or the file becomes a mixed
/// encoding no later read can parse whole.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SeenEncoding {
    Utf8,
    Utf16Le,
    Utf16Be,
    Utf32Le,
    Utf32Be,
}

impl SeenEncoding {
    fn encode(self, text: &str) -> Vec<u8> {
        match self {
            SeenEncoding::Utf8 => text.as_bytes().to_vec(),
            SeenEncoding::Utf16Le => text
                .encode_utf16()
                .flat_map(|unit| unit.to_le_bytes())
                .collect(),
            SeenEncoding::Utf16Be => text
                .encode_utf16()
                .flat_map(|unit| unit.to_be_bytes())
                .collect(),
            SeenEncoding::Utf32Le => text
                .chars()
                .flat_map(|c| (c as u32).to_le_bytes())
                .collect(),
            SeenEncoding::Utf32Be => text
                .chars()
                .flat_map(|c| (c as u32).to_be_bytes())
                .collect(),
        }
    }
}

#[derive(Debug)]
struct SeenLockGuard {
    file: std::fs::File,
    seen_path: String,
    encoding: SeenEncoding,
    /// Full content snapshot taken the moment the lock was
    /// acquired (red attack6 B01/B12): the prior bytes every
    /// later check compares against. `None` only when the
    /// file exceeds the size cap, which the read path then
    /// refuses explicitly before any burn.
    snapshot: Option<Vec<u8>>,
    /// Path-swap monitor (blind review6 R1): while the lock
    /// is held a thread polls whether the path still names
    /// the opened file, so a swap-away-and-back with a second
    /// emission in between is an explicit error at commit
    /// instead of a silent double emission. Poll interval
    /// 2 ms; a swap-and-restore completing inside one
    /// interval is a declared residual, as is any change
    /// after the final commit check (local-file custody).
    /// Unix only; on other platforms this stays false and
    /// the scope is declared Linux/Unix.
    monitor_stop: Option<std::sync::Arc<std::sync::atomic::AtomicBool>>,
    monitor_swapped: std::sync::Arc<std::sync::atomic::AtomicBool>,
    monitor: Option<std::thread::JoinHandle<()>>,
}

impl SeenLockGuard {
    /// True when the path still names the opened file (Unix
    /// device+inode). A swapped-in replacement is a different
    /// file: rollback must not touch it, and a lock taken on a
    /// file the path no longer names must be retaken.
    fn path_still_same_file(&self) -> bool {
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt as _;
            match (self.file.metadata(), std::fs::metadata(&self.seen_path)) {
                (Ok(opened), Ok(named)) => {
                    opened.dev() == named.dev() && opened.ino() == named.ino()
                }
                _ => false,
            }
        }
        #[cfg(not(unix))]
        {
            true
        }
    }

    fn path_swapped_during_lock(&self) -> bool {
        self.monitor_swapped
            .load(std::sync::atomic::Ordering::SeqCst)
    }
}

impl Drop for SeenLockGuard {
    fn drop(&mut self) {
        if let Some(stop) = &self.monitor_stop {
            stop.store(true, std::sync::atomic::Ordering::SeqCst);
        }
        if let Some(monitor) = self.monitor.take() {
            let _ = monitor.join();
        }
        unlock_seen_file(&self.file);
    }
}

/// Start the path-swap monitor for a held lock (Unix).
/// Identity is device+inode of the path versus the opened
/// file; a parent-directory symlink swap that still resolves
/// to the same file never fires.
fn spawn_seen_path_monitor(guard: &mut SeenLockGuard) {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt as _;
        let Ok(opened) = guard.file.metadata() else {
            return;
        };
        let identity = (opened.dev(), opened.ino());
        let path = guard.seen_path.clone();
        let stop = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let swapped = guard.monitor_swapped.clone();
        let stop_thread = stop.clone();
        guard.monitor_stop = Some(stop);
        guard.monitor = Some(std::thread::spawn(move || {
            while !stop_thread.load(std::sync::atomic::Ordering::SeqCst) {
                let same = match std::fs::metadata(&path) {
                    Ok(named) => named.dev() == identity.0 && named.ino() == identity.1,
                    Err(_) => false,
                };
                if !same {
                    swapped.store(true, std::sync::atomic::Ordering::SeqCst);
                }
                std::thread::sleep(std::time::Duration::from_millis(2));
            }
        }));
    }
    #[cfg(not(unix))]
    {
        let _ = guard;
    }
}

/// Stable identity of an opened file: Unix device+inode,
/// Windows volume serial + file index. `None` when the
/// platform or handle cannot name one (a pipe/console
/// stdout, an unsupported platform); callers treat `None`
/// as "not proven the same file", never as a match.
fn opened_file_identity(file: &std::fs::File) -> Option<(u64, u64)> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt as _;
        file.metadata().ok().map(|m| (m.dev(), m.ino()))
    }
    #[cfg(windows)]
    {
        use std::os::windows::io::AsRawHandle as _;
        handle_file_identity(file.as_raw_handle())
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = file;
        None
    }
}

#[cfg(windows)]
fn handle_file_identity(handle: *mut std::ffi::c_void) -> Option<(u64, u64)> {
    extern "system" {
        fn GetFileInformationByHandle(handle: *mut std::ffi::c_void, info: *mut u32) -> i32;
    }
    // BY_HANDLE_FILE_INFORMATION as u32 words: attributes,
    // 3x FILETIME (2 words each), volume serial, size
    // high/low, links, file index high/low = 13 words.
    // Volume serial is word 7, file index words 11-12.
    let mut info = [0u32; 13];
    let rc = unsafe { GetFileInformationByHandle(handle, info.as_mut_ptr()) };
    if rc == 0 {
        return None;
    }
    Some((
        u64::from(info[7]),
        (u64::from(info[11]) << 32) | u64::from(info[12]),
    ))
}

/// Identity of a standard stream itself, by fstat on a
/// duplicate of its fd (Unix) or standard handle
/// (Windows), so every alias spelling -- the seen-set
/// path itself, a hardlink or symlink to the redirect
/// target, `/dev/stdout`, `/dev/fd/1` -- compares by the
/// file it names, not by its spelling. (`which` is the
/// Unix fd: 1 stdout, 2 stderr.)
fn std_stream_file_identity(which: i32) -> Option<(u64, u64)> {
    #[cfg(unix)]
    {
        use std::os::unix::io::FromRawFd as _;
        extern "C" {
            fn dup(fd: i32) -> i32;
        }
        let fd = unsafe { dup(which) };
        if fd < 0 {
            return None;
        }
        // SAFETY: fd is a fresh duplicate owned by us.
        let file = unsafe { std::fs::File::from_raw_fd(fd) };
        opened_file_identity(&file)
    }
    #[cfg(windows)]
    {
        extern "system" {
            fn GetStdHandle(which: i32) -> *mut std::ffi::c_void;
        }
        // STD_OUTPUT_HANDLE = -11, STD_ERROR_HANDLE = -12.
        let handle = unsafe { GetStdHandle(if which == 2 { -12 } else { -11 }) };
        if handle.is_null() || handle as isize == -1 {
            return None;
        }
        handle_file_identity(handle)
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = which;
        None
    }
}

/// Spellings that name a standard stream by construction,
/// refused before generation whatever the stream currently
/// is; the identity check below catches every other alias.
/// `Some(1)` stdout, `Some(2)` stderr.
fn std_alias_path(seen_path: &str) -> Option<i32> {
    match seen_path {
        "/dev/stdout" | "/dev/fd/1" | "/proc/self/fd/1" | "/proc/thread-self/fd/1" => Some(1),
        "/dev/stderr" | "/dev/fd/2" | "/proc/self/fd/2" | "/proc/thread-self/fd/2" => Some(2),
        _ => None,
    }
}

#[cfg(test)]
fn is_stdout_alias_path(seen_path: &str) -> bool {
    std_alias_path(seen_path).is_some()
}

/// Held early error gate (yellow D-FINAL-LOCK, 2026-12-28).
/// The enumeration root is dead: no argv token, profile
/// literal, file extension, or mention spelling is scanned
/// to decide whether an error may be written. Instead, if
/// stderr is a regular file at startup, fd 2 is held on
/// /dev/null (the original descriptor is saved) until one
/// of two proofs: the actual seen-set file's device+inode
/// identity differs from stderr's, or argument parsing has
/// completed for an invocation that provably has no
/// seen-set. Proof restores the original stderr, so the
/// error that follows is written there in order. Failure
/// before either proof discards the error (nonzero exit,
/// regular error file empty; declared in help). Proof that
/// stderr IS the seen-set silences it for the whole run.
/// A panic before proof goes to /dev/null with the held
/// error: declared residual. Unix scope; on other
/// platforms the gate stays open (Windows unmeasured).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum StderrGateState {
    Open,
    Held,
    Released,
    Silenced,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum StderrGateEvent {
    NoSeenFile,
    SeenDifferent,
    SeenSame,
}

/// Pure gate transitions, pinned by unit test: held
/// releases only on a proof, same-identity silences from
/// any state, silenced is terminal.
fn gate_transition(state: StderrGateState, event: StderrGateEvent) -> StderrGateState {
    match (state, event) {
        (StderrGateState::Silenced, _) => StderrGateState::Silenced,
        (_, StderrGateEvent::SeenSame) => StderrGateState::Silenced,
        (StderrGateState::Held, _) => StderrGateState::Released,
        (state, _) => state,
    }
}

type StderrGateCell = (StderrGateState, i32, Option<(u64, u64)>);

thread_local! {
    static STDERR_GATE: std::cell::Cell<StderrGateCell> =
        const { std::cell::Cell::new((StderrGateState::Open, -1, None)) };
}

fn stderr_gate() -> StderrGateCell {
    STDERR_GATE.with(|gate| gate.get())
}

fn set_stderr_gate(state: StderrGateState, saved_fd: i32, identity: Option<(u64, u64)>) {
    STDERR_GATE.with(|gate| gate.set((state, saved_fd, identity)));
}

/// Identity stderr had at startup, before any holding
/// redirect; falls back to the live stream identity when
/// the gate was never initialised (in-process tests).
fn stderr_identity() -> Option<(u64, u64)> {
    stderr_gate().2.or_else(|| std_stream_file_identity(2))
}

#[cfg(unix)]
fn redirect_stderr_to_null() {
    #[allow(clippy::manual_c_str_literals)] // c"" literals postdate the declared MSRV
    extern "C" {
        fn open(path: *const std::ffi::c_char, flags: i32, ...) -> i32;
        fn dup2(oldfd: i32, newfd: i32) -> i32;
        fn close(fd: i32) -> i32;
    }
    // O_WRONLY = 1 on Linux and macOS/BSD.
    let fd = unsafe { open(c"/dev/null".as_ptr().cast(), 1) };
    if fd >= 0 {
        unsafe {
            dup2(fd, 2);
            if fd > 2 {
                close(fd);
            }
        }
    }
}

/// At startup in the real binary: capture stderr identity;
/// hold fd 2 on /dev/null when it is a regular file.
fn init_stderr_gate() {
    if !real_stdout_delivery() {
        return;
    }
    #[cfg(unix)]
    {
        use std::os::unix::io::FromRawFd as _;
        extern "C" {
            fn dup(fd: i32) -> i32;
            fn close(fd: i32) -> i32;
        }
        let saved = unsafe { dup(2) };
        if saved < 0 {
            return;
        }
        // SAFETY: saved is a fresh duplicate owned by us;
        // ManuallyDrop keeps it open for a later restore.
        let file = std::mem::ManuallyDrop::new(unsafe { std::fs::File::from_raw_fd(saved) });
        let identity = opened_file_identity(&file);
        let regular = file.metadata().is_ok_and(|m| m.is_file());
        if regular {
            set_stderr_gate(StderrGateState::Held, saved, identity);
            redirect_stderr_to_null();
        } else {
            unsafe { close(saved) };
            set_stderr_gate(StderrGateState::Open, -1, identity);
        }
    }
    #[cfg(not(unix))]
    {
        set_stderr_gate(StderrGateState::Open, -1, std_stream_file_identity(2));
    }
}

fn apply_gate_event(event: StderrGateEvent) {
    if !real_stdout_delivery() {
        return;
    }
    let (state, saved_fd, identity) = stderr_gate();
    let next = gate_transition(state, event);
    if next == state {
        return;
    }
    #[cfg(unix)]
    {
        extern "C" {
            fn dup2(oldfd: i32, newfd: i32) -> i32;
            fn close(fd: i32) -> i32;
        }
        match next {
            StderrGateState::Released => {
                if saved_fd >= 0 {
                    unsafe {
                        dup2(saved_fd, 2);
                        close(saved_fd);
                    }
                }
                set_stderr_gate(next, -1, identity);
            }
            StderrGateState::Silenced => {
                redirect_stderr_to_null();
                if saved_fd >= 0 {
                    unsafe { close(saved_fd) };
                }
                set_stderr_gate(next, -1, identity);
            }
            _ => set_stderr_gate(next, saved_fd, identity),
        }
    }
    #[cfg(not(unix))]
    {
        let _ = saved_fd;
        set_stderr_gate(next, -1, identity);
    }
}

/// Argument parsing completed and the invocation provably
/// has no seen-set: release a held regular error file.
fn prove_no_seen_file() {
    apply_gate_event(StderrGateEvent::NoSeenFile);
}

/// The actual seen-set path is known after parsing: same
/// identity as stderr silences for the run, different
/// identity releases the held error file. A seen path
/// that names no file also releases: the regular stderr
/// file exists (the redirect created it before exec), so
/// it is provably not the absent seen-set file; the
/// identity recheck under the lock still refuses if the
/// path is swapped onto stderr before any burn.
fn prove_seen_relation(seen_path: &str) {
    if !real_stdout_delivery() {
        return;
    }
    if std_alias_path(seen_path) == Some(2) {
        apply_gate_event(StderrGateEvent::SeenSame);
        return;
    }
    match path_file_identity(seen_path) {
        Some(seen) => {
            if let Some(stderr) = stderr_identity() {
                if seen == stderr {
                    apply_gate_event(StderrGateEvent::SeenSame);
                } else {
                    apply_gate_event(StderrGateEvent::SeenDifferent);
                }
            }
        }
        None => {
            if matches!(
                std::fs::metadata(seen_path),
                Err(e) if e.kind() == std::io::ErrorKind::NotFound
            ) {
                apply_gate_event(StderrGateEvent::SeenDifferent);
            }
        }
    }
}

/// Silence stderr when it aliases the seen-set file. Safe
/// at any moment (including a pre-parse peek at a profile
/// or flag value): it only ever silences on proven same
/// identity, never releases. Release happens only at the
/// post-parse proof points.
fn silence_stderr_if_seen_alias(seen_path: &str) {
    if !real_stdout_delivery() {
        return;
    }
    if std_alias_path(seen_path) == Some(2) {
        apply_gate_event(StderrGateEvent::SeenSame);
        return;
    }
    if let (Some(seen), Some(stderr)) = (path_file_identity(seen_path), stderr_identity()) {
        if seen == stderr {
            apply_gate_event(StderrGateEvent::SeenSame);
        }
    }
}

fn silence_stderr() {
    apply_gate_event(StderrGateEvent::SeenSame);
}

/// Refuse a seen-set path that names a standard stream by
/// construction. Stderr is silenced first whenever it
/// aliases the seen-set (including seen=/dev/stdout with
/// stderr redirected onto the same file), so the refusal
/// itself cannot write into the file stderr names (blind
/// D-REVIEW5, red attack6 A11).
fn refuse_std_alias_path(seen_path: &str) -> Result<(), String> {
    // Post-parse proof point: different identity releases a
    // held error file, same identity silences it.
    prove_seen_relation(seen_path);
    match std_alias_path(seen_path) {
        Some(_) => Err(format!(
            "seen-set file {seen_path:?} is stdout/stderr itself; refusing \
             before burning any task -- redirect stdout to a \
             different file; battery not emitted"
        )),
        None => Ok(()),
    }
}

/// Refuse, before any burn, when stdout (or stderr, whose
/// error text is the same hazard in miniature) is the
/// seen-set file itself (red attack4 partial): delivery
/// would write the battery JSON into the seen-set --
/// appending it after the fingerprints, or, under a
/// truncating redirect whose offset starts at zero,
/// overwriting the fingerprints just burned so the same
/// secret slot re-emits. Identity is device+inode of the
/// opened seen-set versus fstat of the stream, so
/// hardlink, symlink, relative/absolute, and
/// `/dev/stdout` aliases all fire. A stderr match silences
/// stderr before the error is returned, so printing the
/// refusal cannot append it into the seen-set (red
/// attack5 S06-S08).
fn refuse_stdout_seen_conflict(guard: &SeenLockGuard) -> Result<(), String> {
    refuse_stream_seen_identity(opened_file_identity(&guard.file), &guard.seen_path)
}

/// The identity half of the alias refusal, shared by the
/// extension path (opened seen-set under the lock) and the
/// core battery path (blind D-REVIEW5: `battery --profile`
/// with a headline seen-set had no alias check at all, so
/// stdout appended onto the seen-set wrote the battery
/// JSON into it and corrupted it). `seen` is the seen-set
/// file's identity when the path currently names a file;
/// a path that does not exist yet cannot be the file a
/// stream is redirected onto (the redirect creates it
/// before the process starts), and the by-construction
/// spellings are refused separately.
fn refuse_stream_seen_identity(seen: Option<(u64, u64)>, seen_path: &str) -> Result<(), String> {
    // Stderr first: when both streams alias the seen-set,
    // stderr must be silenced before any refusal is printed.
    for (which, name) in [(2, "stderr"), (1, "stdout")] {
        let stream_identity = if which == 2 {
            stderr_identity()
        } else {
            std_stream_file_identity(which)
        };
        if let (Some(seen), Some(stream)) = (seen, stream_identity) {
            if seen != stream && which == 2 {
                // Proven different from the actual seen-set:
                // a held regular error file is released.
                apply_gate_event(StderrGateEvent::SeenDifferent);
            }
            if seen == stream {
                if which == 2 {
                    silence_stderr();
                }
                return Err(format!(
                    "seen-set file {seen_path:?} is the same file as {name}; refusing \
                     before burning any task -- redirect {name} to a \
                     different file; battery not emitted"
                ));
            }
        }
    }
    Ok(())
}

/// Identity of the file a path currently names, without
/// opening or creating it (core battery pre-check).
fn path_file_identity(path: &str) -> Option<(u64, u64)> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt as _;
        std::fs::metadata(path).ok().map(|m| (m.dev(), m.ino()))
    }
    #[cfg(windows)]
    {
        std::fs::File::open(path)
            .ok()
            .and_then(|file| opened_file_identity(&file))
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = path;
        None
    }
}

/// Pure half of the writability check, pinned by unit
/// tests: `fcntl(F_GETFL)` flags of a descriptor that
/// cannot accept delivery. Access mode 0 is O_RDONLY (a
/// read-only file, a pipe read end); Linux O_PATH
/// (010000000 octal) names a file without opening it for
/// I/O at all. Both made the std stdout layer report
/// success over an undelivered battery (red attack5
/// S10-S12).
fn fd_flags_unwritable(flags: i32) -> bool {
    flags & 0o3 == 0 || {
        #[cfg(target_os = "linux")]
        {
            flags & 0o10000000 != 0
        }
        #[cfg(not(target_os = "linux"))]
        {
            false
        }
    }
}

/// Pure half of the sink classification, pinned by unit
/// tests (blind review6 A6/R6, red attack6 A05): a
/// character device that is not a terminal is a sink by
/// construction (/dev/null, /dev/zero, /dev/urandom,
/// /dev/random, /dev/full, ... -- the class, not a name
/// list; a terminal is the one character device a person
/// actually reads), a block device is never a readable
/// delivery, and a regular file with zero hard links has
/// no path anyone can read the battery back from.
fn stdout_sink_reason(
    is_char_device: bool,
    is_block_device: bool,
    is_regular_file: bool,
    is_terminal: bool,
    hard_links: u64,
) -> Option<&'static str> {
    if is_char_device && !is_terminal {
        Some(
            "a character device that is not a terminal (a sink such as \
              /dev/null, /dev/zero, /dev/urandom, or a closed stdout, \
              which the runtime replaces with /dev/null)",
        )
    } else if is_block_device {
        Some("a block device")
    } else if is_regular_file && hard_links == 0 {
        Some(
            "a regular file with no name (unlinked; nothing can read \
              the delivery back from any path)",
        )
    } else {
        None
    }
}

/// Why fd 1 cannot be a readable delivery, if it cannot
/// (Unix fstat of a duplicate). Pipes, sockets, terminals,
/// and named regular files return `None`.
fn stdout_sink_or_unlinked() -> Option<&'static str> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::{FileTypeExt as _, MetadataExt as _};
        use std::os::unix::io::FromRawFd as _;
        extern "C" {
            fn dup(fd: i32) -> i32;
            fn isatty(fd: i32) -> i32;
        }
        let fd = unsafe { dup(1) };
        if fd < 0 {
            return Some("closed or invalid");
        }
        // SAFETY: fd is a fresh duplicate owned by us.
        let file = unsafe { std::fs::File::from_raw_fd(fd) };
        let Ok(metadata) = file.metadata() else {
            return Some("not stat-able");
        };
        let kind = metadata.file_type();
        stdout_sink_reason(
            kind.is_char_device(),
            kind.is_block_device(),
            kind.is_file(),
            unsafe { isatty(1) } == 1,
            metadata.nlink(),
        )
    }
    #[cfg(not(unix))]
    {
        None
    }
}

/// Why fd 1 cannot receive any command's output, if it
/// cannot: unwritable descriptor (closed, read-only, pipe
/// read end, O_PATH) or a sink/unlinked destination
/// (`stdout_sink_or_unlinked`). `None` on pipes, sockets,
/// terminals, and named regular files. Unix scope;
/// Windows returns `None` (not measured running).
fn stdout_delivery_refusal() -> Option<String> {
    #[cfg(unix)]
    {
        extern "C" {
            fn fcntl(fd: i32, cmd: i32, ...) -> i32;
        }
        // F_GETFL = 3 on Linux and macOS/BSD.
        let flags = unsafe { fcntl(1, 3) };
        if flags < 0 || fd_flags_unwritable(flags) {
            return Some("not writable (closed, read-only, pipe read end, or O_PATH)".to_string());
        }
        stdout_sink_or_unlinked().map(|reason| reason.to_string())
    }
    #[cfg(not(unix))]
    {
        None
    }
}

/// Validate, before any burn, that fd 1 can actually
/// receive the battery (red attack5 S09-S12, blind
/// review6 A6/R6, red attack6 A05): read-only,
/// pipe-read-end, and O_PATH descriptors refuse here, and
/// so does every sink stdout -- a non-terminal character
/// device (/dev/null, which is also what a closed fd 1
/// becomes when the Rust runtime sanitises it before
/// main, /dev/zero, /dev/urandom, /dev/random, ...), a
/// block device, and an unlinked regular file: a headline
/// battery is never burned into a delivery nobody can
/// read. The raw-fd writer in `main` is the second half:
/// a delivery error that still happens (e.g. /dev/full
/// reached some other way) surfaces, counts zero bytes,
/// and rolls the append back. Only in the real binary;
/// in-process delivery goes to a caller-supplied writer.
/// Unix scope; Windows is not measured running.
fn validate_stdout_writable(seen_path: &str) -> Result<(), String> {
    if !real_stdout_delivery() {
        return Ok(());
    }
    // Silencing first (red attack6 A11): this refusal must
    // never be printed into the seen-set via stderr.
    silence_stderr_if_seen_alias(seen_path);
    #[cfg(unix)]
    {
        extern "C" {
            fn fcntl(fd: i32, cmd: i32, ...) -> i32;
        }
        // F_GETFL = 3 on Linux and macOS/BSD.
        let flags = unsafe { fcntl(1, 3) };
        if flags < 0 || fd_flags_unwritable(flags) {
            return Err(format!(
                "stdout is not writable (closed, read-only, pipe read end, or \
                 O_PATH); refusing before burning any task in seen-set \
                 {seen_path:?} -- redirect stdout to a writable file or \
                 pipe; battery not emitted"
            ));
        }
        if let Some(reason) = stdout_sink_or_unlinked() {
            return Err(format!(
                "stdout is {reason}; refusing before burning any task in \
                 seen-set {seen_path:?} -- redirect stdout to a writable \
                 named file, pipe, or terminal; battery not emitted"
            ));
        }
    }
    let _ = seen_path;
    Ok(())
}

/// One non-blocking lock attempt: `Ok(true)` locked,
/// `Ok(false)` another holder has it, `Err` hard failure.
fn try_lock_seen_file(file: &std::fs::File) -> std::io::Result<bool> {
    #[cfg(unix)]
    {
        use std::os::unix::io::AsRawFd as _;
        extern "C" {
            fn flock(fd: i32, operation: i32) -> i32;
        }
        // LOCK_EX | LOCK_NB. flock locks are per open file
        // description and follow the inode, which is exactly
        // the alias-proof identity the protocol needs.
        loop {
            let rc = unsafe { flock(file.as_raw_fd(), 2 | 4) };
            if rc == 0 {
                return Ok(true);
            }
            let err = std::io::Error::last_os_error();
            match err.kind() {
                std::io::ErrorKind::Interrupted => continue,
                std::io::ErrorKind::WouldBlock => return Ok(false),
                _ => return Err(err),
            }
        }
    }
    #[cfg(windows)]
    {
        use std::os::windows::io::AsRawHandle as _;
        extern "system" {
            fn LockFileEx(
                handle: *mut std::ffi::c_void,
                flags: u32,
                reserved: u32,
                bytes_low: u32,
                bytes_high: u32,
                overlapped: *mut std::ffi::c_void,
            ) -> i32;
        }
        // LOCKFILE_EXCLUSIVE_LOCK | LOCKFILE_FAIL_IMMEDIATELY
        // over the whole file range, with a zeroed OVERLAPPED
        // (offset 0). Closing the handle releases it.
        let mut overlapped = [0usize; 4];
        let rc = unsafe {
            LockFileEx(
                file.as_raw_handle(),
                2 | 1,
                0,
                u32::MAX,
                u32::MAX,
                overlapped.as_mut_ptr().cast(),
            )
        };
        if rc != 0 {
            return Ok(true);
        }
        let err = std::io::Error::last_os_error();
        // ERROR_LOCK_VIOLATION: another holder has the range.
        if err.raw_os_error() == Some(33) {
            Ok(false)
        } else {
            Err(err)
        }
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = file;
        Err(std::io::Error::new(
            std::io::ErrorKind::Unsupported,
            "no OS file-lock mechanism on this platform",
        ))
    }
}

fn unlock_seen_file(file: &std::fs::File) {
    #[cfg(unix)]
    {
        use std::os::unix::io::AsRawFd as _;
        extern "C" {
            fn flock(fd: i32, operation: i32) -> i32;
        }
        // LOCK_UN; closing the handle would release it anyway.
        unsafe {
            flock(file.as_raw_fd(), 8);
        }
    }
    #[cfg(windows)]
    {
        use std::os::windows::io::AsRawHandle as _;
        extern "system" {
            fn UnlockFileEx(
                handle: *mut std::ffi::c_void,
                reserved: u32,
                bytes_low: u32,
                bytes_high: u32,
                overlapped: *mut std::ffi::c_void,
            ) -> i32;
        }
        let mut overlapped = [0usize; 4];
        unsafe {
            UnlockFileEx(
                file.as_raw_handle(),
                0,
                u32::MAX,
                u32::MAX,
                overlapped.as_mut_ptr().cast(),
            );
        }
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = file;
    }
}

/// Open (creating if absent, following symlinks -- a dangling
/// symlink's target is created) and lock the seen-set file.
/// Seen-set files must be regular files (red S34/S35): a
/// device or FIFO errors fast, never hangs. Metadata is
/// checked before opening, the open is non-blocking on Unix
/// so a swapped-in FIFO cannot block it, and the opened file
/// is re-checked. A content snapshot is taken before waiting
/// and compared after the lock is acquired (red attack6
/// B01/B12, blind review6 R1-R3): path identity must never
/// have been swapped during the wait (even if restored),
/// and the content may only have grown by a legitimate
/// holder append onto the exact snapshot prefix. Anything
/// else refuses loudly before any burn, instead of the
/// waiter silently emitting over a zeroed/replaced burn.
fn acquire_seen_lock(
    seen_path: &str,
    timeout: std::time::Duration,
) -> Result<SeenLockGuard, String> {
    let deadline = std::time::Instant::now() + timeout;
    match std::fs::metadata(seen_path) {
        Ok(m) if !m.is_file() => {
            return Err(format!(
                "seen-set file {seen_path:?} is not a regular file; battery not emitted"
            ));
        }
        Ok(_) => {}
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => {
            return Err(format!("seen-set file {seen_path:?} unreadable: {e}"));
        }
    }
    let mut options = std::fs::OpenOptions::new();
    options.read(true).write(true).create(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt as _;
        // O_NONBLOCK: Linux 0o4000, macOS/BSD 0x4.
        // Harmless on regular files; a FIFO swapped in
        // after the metadata check fails the is_file
        // re-check below instead of blocking the open.
        #[cfg(target_os = "linux")]
        options.custom_flags(0o4000);
        #[cfg(not(target_os = "linux"))]
        options.custom_flags(0x4);
    }
    let file = options.open(seen_path).map_err(|e| {
        format!("seen-set file {seen_path:?} cannot be opened: {e}; battery not emitted")
    })?;
    match file.metadata() {
        Ok(m) if m.is_file() => {}
        Ok(_) => {
            return Err(format!(
                "seen-set file {seen_path:?} is not a regular file; battery not emitted"
            ))
        }
        Err(e) => {
            return Err(format!("seen-set file {seen_path:?} unreadable: {e}"));
        }
    }
    // Pre-wait content snapshot (capped): the baseline the
    // post-lock content is compared against.
    let snapshot_before = read_seen_bytes_capped(&file, MAX_FILE_BYTES).ok();
    let oversized_before = snapshot_before
        .as_ref()
        .is_some_and(|bytes| bytes.len() as u64 > MAX_FILE_BYTES);
    let opened_identity = opened_file_identity(&file);
    let mut waited = false;
    let mut swapped_during_wait = false;
    loop {
        match try_lock_seen_file(&file) {
            Ok(true) => break,
            Ok(false) => {
                waited = true;
                if opened_identity.is_some() && path_file_identity(seen_path) != opened_identity {
                    swapped_during_wait = true;
                }
                if std::time::Instant::now() >= deadline {
                    return Err(format!(
                        "seen-set {seen_path:?} is locked by another process; \
                         battery not emitted"
                    ));
                }
                std::thread::sleep(std::time::Duration::from_millis(25));
            }
            Err(e) => {
                return Err(format!(
                    "seen-set {seen_path:?} cannot be locked: {e}; battery not emitted"
                ));
            }
        }
    }
    let current = read_seen_bytes_capped(&file, MAX_FILE_BYTES)
        .map_err(|e| format!("seen-set file {seen_path:?} unreadable: {e}; battery not emitted"))?;
    let mut guard = SeenLockGuard {
        file,
        seen_path: seen_path.to_string(),
        encoding: SeenEncoding::Utf8,
        snapshot: if current.len() as u64 <= MAX_FILE_BYTES {
            Some(current.clone())
        } else {
            None
        },
        monitor_stop: None,
        monitor_swapped: std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false)),
        monitor: None,
    };
    if swapped_during_wait || !guard.path_still_same_file() {
        // Identity recheck after the lock (red attack5
        // P04/P05, blind review6 R1): the path was swapped
        // while waiting, even if it was restored before the
        // lock was taken. Never silently continue; refuse
        // before any burn, in either file.
        drop(guard);
        return Err(format!(
            "seen-set {seen_path:?} was replaced while waiting for the lock; \
             refusing before burning any task -- restore the original \
             seen-set file at that path and retry; battery not emitted"
        ));
    }
    // Content comparison across the wait: exact snapshot
    // prefix plus at most a legitimate holder append.
    let content_ok = if oversized_before {
        // Was over the cap before the wait: still over the
        // cap means the read path refuses on size; shrunk
        // under the cap means it changed under us.
        current.len() as u64 > MAX_FILE_BYTES
    } else {
        match &snapshot_before {
            Some(before) => {
                current.starts_with(before)
                    && waiter_append_is_legit(before, &current[before.len()..])
            }
            None => !waited,
        }
    };
    if !content_ok {
        drop(guard);
        return Err(format!(
            "seen-set {seen_path:?} content changed while waiting for the \
             lock (not a pure append of burn lines onto the prior \
             content); refusing before burning any task -- restore the \
             original seen-set file, do not re-emit any battery burned \
             into it, and retry; battery not emitted"
        ));
    }
    spawn_seen_path_monitor(&mut guard);
    Ok(guard)
}

/// Which seen-set protocol a file belongs to. Extension
/// accepts fingerprint lines and core `v1` lines mixed;
/// core accepts `v1` lines only, because its burn happens
/// inside battery.rs, whose reader does not know the
/// extension line -- the wrapper refuses it here, before
/// generation, with the right name (yellow D-FINAL-LOCK).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SeenKind {
    Extension,
    Core,
}

/// Distinct canonical tokens (64-char lowercase hex) of a
/// prior seen-set: the exact `seen_prior` count. Open
/// addressing over token ranges in the owned text with a
/// fast chunk hash, so a near-cap file of a million
/// distinct lines stays linear with a small constant even
/// unoptimised (D12); no per-token allocation, no folding,
/// no stream search -- a token counts only as a whole
/// canonical line field, exactly once.
struct TokenSet {
    slots: Vec<Option<(u64, u32)>>,
    len: usize,
}

fn hash_token(bytes: &[u8]) -> u64 {
    // SplitMix-style mix over the token's eight u64 chunks.
    let mut h: u64 = 0x9e37_79b9_7f4a_7c15;
    for chunk in bytes.as_chunks::<8>().0 {
        let mut word = [0u8; 8];
        word.copy_from_slice(chunk);
        h ^= u64::from_le_bytes(word).wrapping_add(0x9e37_79b9_7f4a_7c15);
        h = (h ^ (h >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        h = (h ^ (h >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        h ^= h >> 31;
    }
    h
}

impl TokenSet {
    fn new(estimate: usize) -> Self {
        let mut capacity = 16usize;
        while capacity < estimate.saturating_mul(2) && capacity < (1 << 22) {
            capacity *= 2;
        }
        TokenSet {
            slots: vec![None; capacity],
            len: 0,
        }
    }

    fn insert(&mut self, text: &str, start: usize) {
        let token = &text.as_bytes()[start..start + 64];
        let hash = hash_token(token);
        let mask = self.slots.len() - 1;
        let mut slot = (hash as usize) & mask;
        loop {
            match self.slots[slot] {
                None => {
                    self.slots[slot] = Some((hash, start as u32));
                    self.len += 1;
                    return;
                }
                Some((other_hash, other_start)) => {
                    if other_hash == hash
                        && &text.as_bytes()[other_start as usize..other_start as usize + 64]
                            == token
                    {
                        return;
                    }
                    slot = (slot + 1) & mask;
                }
            }
        }
    }

    fn contains(&self, text: &str, token: &str) -> bool {
        if token.len() != 64 {
            return false;
        }
        let hash = hash_token(token.as_bytes());
        let mask = self.slots.len() - 1;
        let mut slot = (hash as usize) & mask;
        loop {
            match self.slots[slot] {
                None => return false,
                Some((other_hash, other_start)) => {
                    if other_hash == hash
                        && &text.as_bytes()[other_start as usize..other_start as usize + 64]
                            == token.as_bytes()
                    {
                        return true;
                    }
                    slot = (slot + 1) & mask;
                }
            }
        }
    }
}

/// A prior seen-set proven canonical: its declared
/// encoding (the append is written back in it), its text,
/// its distinct tokens, and whether an append needs a
/// separator newline after an unterminated last line.
impl std::fmt::Debug for CanonicalSeen {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("CanonicalSeen")
            .field("encoding", &self.encoding)
            .field("distinct_tokens", &self.tokens.len)
            .field("needs_separator", &self.needs_separator)
            .field("raw_len", &self.raw_len)
            .finish()
    }
}

struct CanonicalSeen {
    encoding: SeenEncoding,
    text: String,
    tokens: TokenSet,
    needs_separator: bool,
    raw_len: u64,
}

impl CanonicalSeen {
    fn distinct_tokens(&self) -> usize {
        self.tokens.len
    }
    fn contains(&self, token: &str) -> bool {
        self.tokens.contains(&self.text, token)
    }
}

fn canonical_seen_error(seen_path: &str, reason: &str) -> String {
    format!(
        "seen-set file {seen_path:?} is not in canonical seen-set form ({reason}); \
         refusing before burning any task -- restore the canonical form or rotate \
         the seen-set and do not re-emit; battery not emitted"
    )
}

/// Strict decode in one declared encoding. No tolerance
/// ratios, no guessing: truncated units, unpaired
/// surrogates, and out-of-range scalars are encoding
/// refusals.
fn decode_declared<'a>(
    bytes: &'a [u8],
    encoding: SeenEncoding,
) -> Result<std::borrow::Cow<'a, str>, String> {
    match encoding {
        SeenEncoding::Utf8 => std::str::from_utf8(bytes)
            .map(std::borrow::Cow::Borrowed)
            .map_err(|_| "encoding: not valid UTF-8 text".to_string()),
        SeenEncoding::Utf16Le | SeenEncoding::Utf16Be => {
            if !bytes.len().is_multiple_of(2) {
                return Err("encoding: truncated UTF-16 (odd byte count)".to_string());
            }
            let units: Vec<u16> = bytes
                .as_chunks::<2>()
                .0
                .iter()
                .map(|pair| match encoding {
                    SeenEncoding::Utf16Le => u16::from_le_bytes([pair[0], pair[1]]),
                    _ => u16::from_be_bytes([pair[0], pair[1]]),
                })
                .collect();
            String::from_utf16(&units)
                .map(std::borrow::Cow::Owned)
                .map_err(|_| "encoding: invalid UTF-16 (unpaired surrogate)".to_string())
        }
        SeenEncoding::Utf32Le | SeenEncoding::Utf32Be => {
            if !bytes.len().is_multiple_of(4) {
                return Err(
                    "encoding: truncated UTF-32 (byte count not a multiple of 4)".to_string(),
                );
            }
            let mut text = String::with_capacity(bytes.len() / 4);
            for quad in bytes.as_chunks::<4>().0 {
                let value = match encoding {
                    SeenEncoding::Utf32Le => {
                        u32::from_le_bytes([quad[0], quad[1], quad[2], quad[3]])
                    }
                    _ => u32::from_be_bytes([quad[0], quad[1], quad[2], quad[3]]),
                };
                let c = char::from_u32(value)
                    .ok_or_else(|| "encoding: invalid UTF-32 scalar".to_string())?;
                text.push(c);
            }
            Ok(std::borrow::Cow::Owned(text))
        }
    }
}

/// The closed canonical alphabet: lowercase hex, the `v`
/// of `v1`, single space, the `-` placeholder, CR, LF.
/// A wide encoding without BOM is recognised only when
/// every unit is exactly one of these ASCII codes -- the
/// decode then yields canonical text or the line check
/// refuses it; anything else is not a declared encoding
/// of a canonical file, never a tolerated decoration.
fn canonical_alphabet(byte: u8) -> bool {
    matches!(byte, b'0'..=b'9' | b'a'..=b'f' | b'v' | b' ' | b'-' | b'\r' | b'\n')
}

fn wide_canonical_shape(bytes: &[u8], encoding: SeenEncoding) -> bool {
    if bytes.is_empty() {
        return false;
    }
    match encoding {
        SeenEncoding::Utf16Le => {
            bytes.len().is_multiple_of(2)
                && bytes
                    .as_chunks::<2>()
                    .0
                    .iter()
                    .all(|pair| canonical_alphabet(pair[0]) && pair[1] == 0)
        }
        SeenEncoding::Utf16Be => {
            bytes.len().is_multiple_of(2)
                && bytes
                    .as_chunks::<2>()
                    .0
                    .iter()
                    .all(|pair| pair[0] == 0 && canonical_alphabet(pair[1]))
        }
        SeenEncoding::Utf32Le => {
            bytes.len().is_multiple_of(4)
                && bytes.as_chunks::<4>().0.iter().all(|quad| {
                    canonical_alphabet(quad[0]) && quad[1] == 0 && quad[2] == 0 && quad[3] == 0
                })
        }
        SeenEncoding::Utf32Be => {
            bytes.len().is_multiple_of(4)
                && bytes.as_chunks::<4>().0.iter().all(|quad| {
                    quad[0] == 0 && quad[1] == 0 && quad[2] == 0 && canonical_alphabet(quad[3])
                })
        }
        SeenEncoding::Utf8 => false,
    }
}

/// Decode prior seen-set bytes under the closed declared
/// encodings. Extension: UTF-8 with or without BOM,
/// UTF-16LE/BE and UTF-32LE/BE with or without BOM, each
/// only when the decode is exactly canonical text (the
/// line check decides). Core: UTF-8 without BOM only --
/// its append inside battery.rs would glue onto an
/// unterminated line and mix encodings, so the wrapper
/// refuses wide/BOM core files before generation.
fn decode_canonical<'a>(
    bytes: &'a [u8],
    kind: SeenKind,
) -> Result<(std::borrow::Cow<'a, str>, SeenEncoding), String> {
    if kind == SeenKind::Core {
        if bytes.starts_with(&[0xef, 0xbb, 0xbf])
            || bytes.starts_with(&[0xff, 0xfe])
            || bytes.starts_with(&[0xfe, 0xff])
            || bytes.starts_with(&[0x00, 0x00, 0xfe, 0xff])
        {
            return Err("encoding: core seen-set must be UTF-8 without a BOM".to_string());
        }
        return decode_declared(bytes, SeenEncoding::Utf8).map(|text| (text, SeenEncoding::Utf8));
    }
    // BOM forms first, longest first (UTF-32LE BOM starts
    // with the UTF-16LE BOM bytes).
    for (bom, encoding) in [
        (&[0xff, 0xfe, 0x00, 0x00][..], SeenEncoding::Utf32Le),
        (&[0x00, 0x00, 0xfe, 0xff][..], SeenEncoding::Utf32Be),
        (&[0xff, 0xfe][..], SeenEncoding::Utf16Le),
        (&[0xfe, 0xff][..], SeenEncoding::Utf16Be),
        (&[0xef, 0xbb, 0xbf][..], SeenEncoding::Utf8),
    ] {
        if let Some(rest) = bytes.strip_prefix(bom) {
            return decode_declared(rest, encoding).map(|text| (text, encoding));
        }
    }
    if bytes.is_empty() {
        return Ok((std::borrow::Cow::Borrowed(""), SeenEncoding::Utf8));
    }
    for encoding in [
        SeenEncoding::Utf32Le,
        SeenEncoding::Utf32Be,
        SeenEncoding::Utf16Le,
        SeenEncoding::Utf16Be,
    ] {
        if wide_canonical_shape(bytes, encoding) {
            return decode_declared(bytes, encoding).map(|text| (text, encoding));
        }
    }
    // Valid UTF-8 that is not wide-shaped canonical text:
    // the line check names the offending line. Invalid
    // UTF-8 in no declared wide shape is an encoding
    // refusal, never a guessed decode.
    decode_declared(bytes, SeenEncoding::Utf8)
        .map(|text| (text, SeenEncoding::Utf8))
        .map_err(|_| {
            "encoding: not canonical text in a declared encoding \
             (UTF-8, UTF-16LE/BE, UTF-32LE/BE, with or without BOM)"
                .to_string()
        })
}

fn is_lower_hex64(bytes: &[u8]) -> bool {
    bytes.len() == 64 && bytes.iter().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

/// Token start offsets of one canonical `v1` line, or
/// `None`: exactly `v1` + one space + hex64 + space +
/// hex64 + space + (`-` or hex64) + space + hex64, no
/// trimming, no extra spaces, lowercase only.
fn v1_line_tokens(line: &[u8]) -> Option<([usize; 4], usize)> {
    if !line.starts_with(b"v1 ") || line.get(67) != Some(&b' ') || line.get(132) != Some(&b' ') {
        return None;
    }
    if !is_lower_hex64(&line[3..67]) || !is_lower_hex64(&line[68..132]) {
        return None;
    }
    match line.len() {
        199 => {
            if line.get(133) != Some(&b'-')
                || line.get(134) != Some(&b' ')
                || !is_lower_hex64(&line[135..199])
            {
                return None;
            }
            Some(([3, 68, 135, 0], 3))
        }
        262 => {
            if line.get(197) != Some(&b' ')
                || !is_lower_hex64(&line[133..197])
                || !is_lower_hex64(&line[198..262])
            {
                return None;
            }
            Some(([3, 68, 133, 198], 4))
        }
        _ => None,
    }
}

/// Validate canonical line form exactly. Empty text is
/// legal; otherwise every line is one fingerprint line
/// (extension only) or one `v1` line, LF or CRLF ended,
/// no blank lines, no comments, no extra whitespace, no
/// uppercase, no trimming. The extension last line may be
/// unterminated; core and waiter-suffix lines must all be
/// terminated. Distinct tokens are collected when asked.
fn validate_canonical_text(
    text: &str,
    kind: SeenKind,
    collect: bool,
    require_terminated: bool,
) -> Result<TokenSet, String> {
    let bytes = text.as_bytes();
    let mut tokens = TokenSet::new(if collect { text.len() / 64 + 1 } else { 0 });
    let mut start = 0usize;
    let mut line_no = 1usize;
    while start < bytes.len() {
        let (line_end, next, terminated) = match bytes[start..].iter().position(|b| *b == b'\n') {
            Some(offset) => (start + offset, start + offset + 1, true),
            None => (bytes.len(), bytes.len(), false),
        };
        if !terminated && require_terminated {
            return Err(format!("line {line_no} is not terminated by a newline"));
        }
        let mut line = &bytes[start..line_end];
        if terminated && line.last() == Some(&b'\r') {
            line = &line[..line.len() - 1];
        }
        if line.is_empty() {
            return Err(format!("line {line_no} is blank"));
        }
        if kind == SeenKind::Extension && is_lower_hex64(line) {
            if collect {
                tokens.insert(text, start);
            }
        } else if let Some((starts, count)) = v1_line_tokens(line) {
            if collect {
                for token_start in &starts[..count] {
                    tokens.insert(text, start + token_start);
                }
            }
        } else {
            return Err(format!(
                "line {line_no} is not a canonical {} line",
                match kind {
                    SeenKind::Extension => "fingerprint or v1",
                    SeenKind::Core => "v1",
                }
            ));
        }
        start = next;
        line_no += 1;
    }
    Ok(tokens)
}

/// Parse a prior seen-set under the canonical principle:
/// decode in a declared encoding, then exact line form.
/// Any other content -- however a fingerprint might be
/// spelled inside it -- is an explicit refusal before
/// burning, for the same secret and any different one.
fn parse_canonical_seen(
    bytes: &[u8],
    kind: SeenKind,
    collect: bool,
) -> Result<CanonicalSeen, String> {
    let (text, encoding) = decode_canonical(bytes, kind)?;
    let require_terminated = kind == SeenKind::Core;
    if collect {
        let text = text.into_owned();
        let tokens = validate_canonical_text(&text, kind, true, require_terminated)?;
        Ok(CanonicalSeen {
            encoding,
            needs_separator: !text.is_empty() && !text.ends_with('\n'),
            text,
            tokens,
            raw_len: bytes.len() as u64,
        })
    } else {
        validate_canonical_text(&text, kind, false, require_terminated)?;
        Ok(CanonicalSeen {
            encoding,
            needs_separator: !text.is_empty() && !text.ends_with('\n'),
            text: String::new(),
            tokens: TokenSet::new(0),
            raw_len: bytes.len() as u64,
        })
    }
}

/// Is a suffix appended while a waiter waited exactly a
/// legitimate holder append onto this prior: complete
/// burn lines of either kind (fingerprint or `v1`, the
/// file is shared), LF-terminated only, lowercase, single
/// spaces, in the prior encoding, nothing else -- no blank
/// lines, no trimming, no uppercase, no foreign bytes.
/// No holder of either kind writes CR, so any CR in the
/// suffix refuses, even though CRLF stays legal in the
/// prior itself (yellow D-CLOSE-DECISION).
/// The one legitimate leading newline is the separator a
/// holder adds after an unterminated prior last line.
/// A non-canonical prior has no legitimate append.
fn waiter_append_is_legit(prior: &[u8], suffix: &[u8]) -> bool {
    if suffix.is_empty() {
        return true;
    }
    let Ok(prior_parsed) = parse_canonical_seen(prior, SeenKind::Extension, false) else {
        return false;
    };
    let encoding = prior_parsed.encoding;
    let mut rest = suffix;
    if prior_parsed.needs_separator {
        let separator = encoding.encode("\n");
        match rest.strip_prefix(separator.as_slice()) {
            Some(stripped) if !stripped.is_empty() => rest = stripped,
            _ => return false,
        }
    }
    let Ok(text) = decode_declared(rest, encoding) else {
        return false;
    };
    if text.contains('\r') {
        return false;
    }
    validate_canonical_text(&text, SeenKind::Extension, false, true).is_ok()
}

/// May core generation-failure handling treat the seen-set
/// as exactly the prior snapshot, with nothing to roll
/// back? `generate_battery` appends only at the very end
/// and an `Err` returns no battery, so main.rs cannot prove
/// any non-empty suffix is this battery's own exact append.
/// The waiter rule above accepts burn lines of either kind
/// because a waiter cannot tell which holder burned on the
/// shared file; rollback is the opposite position -- it
/// must never silently truncate a foreign holder's burn
/// (red attack10 R03/R04: fingerprint and `v1` LF suffixes
/// were erased). So only byte-equality with the prior
/// passes here; any other suffix, including a possible
/// partial own append, is an explicit may-be-burned refusal
/// and the suffix stands. Delivery rollback is separate:
/// there the exact expected content is known and checked.
fn core_gen_failure_unchanged(prior: &[u8], current: &[u8]) -> bool {
    current == prior
}

/// Read the prior extension seen-set through the locked
/// handle snapshot and prove it canonical before any
/// burn. The detected encoding is recorded on the guard
/// so the append is written back in the same encoding.
fn read_seen_set_locked(guard: &mut SeenLockGuard) -> Result<CanonicalSeen, String> {
    let seen_path = guard.seen_path.clone();
    let bytes = match &guard.snapshot {
        Some(bytes) => bytes.clone(),
        None => {
            return Err(format!(
                "seen-set file {seen_path:?} exceeds the {MAX_FILE_BYTES} byte limit; \
                 archive or rotate the seen-set and retry; battery not emitted"
            ));
        }
    };
    let parsed = parse_canonical_seen(&bytes, SeenKind::Extension, true)
        .map_err(|reason| canonical_seen_error(&seen_path, &reason))?;
    guard.encoding = parsed.encoding;
    Ok(parsed)
}

/// Core capacity, worst case, before generation: the
/// distinct `v1` lines a core battery appends never
/// exceed its task count, and the longest `v1` line is
/// 263 bytes, so prior + count x 263 over the cap refuses
/// here naming capacity -- never burn first and misname
/// the refusal. Equality at the cap passes. The exact
/// append count is unknowable before generation from
/// main.rs (the burn is inside battery.rs), so near the
/// cap a battery that would have fit can refuse
/// explicitly: rotate the file or reduce the count.
fn check_core_seen_capacity(prior_len: u64, count: usize, seen_path: &str) -> Result<(), String> {
    let worst = (count as u64).saturating_mul(263);
    let total = prior_len.saturating_add(worst);
    if total > MAX_FILE_BYTES {
        return Err(format!(
            "seen-set file {seen_path:?} capacity: prior {prior_len} bytes + \
             worst-case append {count} x 263 = {total} bytes exceeds the \
             {MAX_FILE_BYTES} byte limit; refusing before generation and \
             before burning any task -- archive or rotate the seen-set or \
             reduce the count; battery not emitted"
        ));
    }
    Ok(())
}

/// The extension append must fit under the size cap
/// exactly, before anything burns: a battery that succeeds
/// by pushing the seen-set over the cap locks the protocol
/// against itself, because every later run then refuses
/// on size.
fn check_seen_append_fits(orig_len: u64, append_len: usize, seen_path: &str) -> Result<(), String> {
    if orig_len + append_len as u64 > MAX_FILE_BYTES {
        return Err(format!(
            "seen-set file {seen_path:?} capacity: would exceed the {MAX_FILE_BYTES} byte \
             limit ({orig_len} + {append_len} bytes); refusing before burning any \
             task -- archive or rotate the seen-set and retry; battery not emitted"
        ));
    }
    Ok(())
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
            prove_no_seen_file();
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

/// Domain-separated, length-prefixed field hash, byte-for-
/// byte the core seen-set fingerprint hash in battery.rs
/// (`seen_field_hash`, private there). Replicated here so
/// the wrapper can compute the exact expected seen-set
/// content after generation; the cross-check against
/// `battery.cross_battery_appended` below turns any drift
/// between the two copies into a loud refusal, never a
/// silent success.
fn core_seen_field_hash(domain: &str, fields: &[&str]) -> String {
    let mut data = Vec::new();
    data.extend_from_slice(domain.as_bytes());
    for field in fields {
        data.push(0);
        data.extend_from_slice(&(field.len() as u64).to_be_bytes());
        data.extend_from_slice(field.as_bytes());
    }
    sha256_hex(&data)
}

/// The exact seen-set bytes after a core battery: the
/// prior snapshot plus this battery's distinct `v1 ...`
/// fingerprint lines in entry order, each newline-
/// terminated -- exactly what `generate_battery` appends
/// (battery.rs `append_seen_set`), nothing else. Returns
/// the expected bytes and the distinct line count.
fn core_expected_seen_content(
    prior_bytes: &[u8],
    battery: &engine::battery::Battery,
) -> (Vec<u8>, usize) {
    let mut lines: Vec<String> = Vec::new();
    for entry in &battery.entries {
        let ideal = entry.ideal_rows.join("\n");
        let combined = core_seen_field_hash(
            "mizan-seen-v1/task",
            &[&entry.prompt, &entry.prompt_symbol, &ideal],
        );
        let prompt = core_seen_field_hash("mizan-seen-v1/prompt", &[&entry.prompt]);
        let prompt_symbol = if entry.prompt_symbol.is_empty() {
            "-".to_string()
        } else {
            core_seen_field_hash("mizan-seen-v1/prompt-symbol", &[&entry.prompt_symbol])
        };
        let ideal_hash = core_seen_field_hash("mizan-seen-v1/ideal", &[&ideal]);
        let line = format!("v1 {combined} {prompt} {prompt_symbol} {ideal_hash}");
        if !lines.contains(&line) {
            lines.push(line);
        }
    }
    let mut expected = prior_bytes.to_vec();
    for line in &lines {
        expected.extend_from_slice(line.as_bytes());
        expected.push(b'\n');
    }
    (expected, lines.len())
}

fn cmd_battery(args: &[String]) -> Result<String, String> {
    // Peek at the profile's seen-set path only to silence
    // stderr on proven same identity; errors are ignored
    // here and reported by the real flow below. Release of
    // a held error file waits for post-parse proof.
    if let Some(path) = flag(args, "--profile") {
        if let Ok(text) = read_file_capped(&path) {
            if let Ok(profile) = BatteryProfile::from_json(&text) {
                if let Some(seen_path) = &profile.seen_set_file {
                    silence_stderr_if_seen_alias(seen_path);
                }
            }
        }
    }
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
    if flag(args, "--profile").is_none() {
        // A preset carries no seen-set; argv is parsed, so a
        // held regular error file is released now.
        prove_no_seen_file();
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
    // Post-parse identity proof for the held error gate.
    match &profile.seen_set_file {
        Some(seen_path) => prove_seen_relation(seen_path),
        None => prove_no_seen_file(),
    }
    // Core seen-set protocol (blind D-REVIEW5): a profile
    // `seen_set_file` (mandatory for headline) burns inside
    // `generate_battery`, which had none of the extension
    // path's protections -- stdout appended onto the
    // seen-set wrote the battery JSON into it, a path swap
    // during delivery succeeded silently, and a zero-byte
    // delivery failure left the burn standing. The wrapper
    // here, in main.rs only, applies the same protocol:
    // alias spellings and stream identity refused before
    // generation, stdout writability validated before any
    // burn, the identity lock held across
    // generate+append+deliver (the append inside
    // `generate_battery` is by path under our advisory
    // lock), and the append registered as pending so
    // delivery failure rolls it back and a path swap
    // during delivery errors instead of succeeding.
    let mut core_lock: Option<(SeenLockGuard, Vec<u8>)> = None;
    if let Some(seen_path) = profile.seen_set_file.clone() {
        silence_stderr_if_seen_alias(&seen_path);
        profile.validate()?;
        refuse_std_alias_path(&seen_path)?;
        validate_stdout_writable(&seen_path)?;
        refuse_stream_seen_identity(path_file_identity(&seen_path), &seen_path)?;
        if std::fs::metadata(&seen_path).is_ok_and(|m| !m.is_file()) {
            return Err(format!(
                "seen-set file {seen_path:?} is not a regular file; battery not emitted"
            ));
        }
        let lock = acquire_seen_lock(&seen_path, std::time::Duration::from_secs(50))?;
        // Re-check identity under the lock: the file the
        // lock covers is the file the path names (acquire
        // rechecked that), and it must not be a stream.
        refuse_stdout_seen_conflict(&lock)?;
        validate_stdout_writable(&seen_path)?;
        let prior_bytes = match &lock.snapshot {
            Some(bytes) => bytes.clone(),
            None => {
                return Err(format!(
                    "seen-set file {seen_path:?} exceeds the {MAX_FILE_BYTES} byte \
                     limit; archive or rotate the seen-set and retry; battery \
                     not emitted"
                ));
            }
        };
        // Capacity worst-case first (naming capacity even
        // when the prior is also non-canonical), then exact
        // canonical form: both refuse before generation and
        // before any burn, file byte-identical.
        check_core_seen_capacity(prior_bytes.len() as u64, profile.count, &seen_path)?;
        parse_canonical_seen(&prior_bytes, SeenKind::Core, false)
            .map_err(|reason| canonical_seen_error(&seen_path, &reason))?;
        core_lock = Some((lock, prior_bytes));
    }
    let battery = match generate_battery(&profile) {
        Ok(battery) => battery,
        Err(e) => {
            // Generation appends only at the end and an
            // error returns no battery, so no non-empty
            // suffix can be proven to be this battery's own
            // exact append. Only an unchanged file passes;
            // any suffix or path swap during generation is
            // an explicit may-be-burned refusal and the
            // suffix stands, never silently truncated
            // (red attack10 R03/R04).
            if let Some((lock, prior_bytes)) = core_lock.take() {
                let seen_path = lock.seen_path.clone();
                let current =
                    read_seen_bytes_capped(&lock.file, MAX_FILE_BYTES).unwrap_or_default();
                if lock.path_swapped_during_lock()
                    || !lock.path_still_same_file()
                    || !core_gen_failure_unchanged(&prior_bytes, &current)
                {
                    return Err(format!(
                        "{e}; seen-set {seen_path:?} was replaced or its content \
                         changed during generation; seen-set may be burned -- \
                         restore the original seen-set file and do not re-emit"
                    ));
                }
            }
            return Err(e);
        }
    };
    if let Some((lock, prior_bytes)) = core_lock.take() {
        let seen_path = lock.seen_path.clone();
        let current = read_seen_bytes_capped(&lock.file, MAX_FILE_BYTES)
            .map_err(|e| format!("seen-set file {seen_path:?} unreadable: {e}"))?;
        // Full-content EXACT check (red attack6 B01/B12,
        // red attack7 D03): the file must now be byte-for-
        // byte the prior snapshot taken under the lock plus
        // exactly this battery's distinct `v1 ...` burn
        // lines -- the same exact-content rule the
        // extension path applies, not a prefix check. A
        // foreign append during generation (garbage or
        // legit-shaped), an in-place zero/replace, or a
        // path swap is an explicit do-not-re-emit refusal,
        // never a silent success over a polluted seen-set.
        // The distinct-line count is cross-checked against
        // the battery's own appended count, so drift
        // between the replicated fingerprint hash here and
        // battery.rs refuses loudly instead of passing.
        let (expected, distinct_lines) = core_expected_seen_content(&prior_bytes, &battery);
        if lock.path_swapped_during_lock()
            || !lock.path_still_same_file()
            || current != expected
            || distinct_lines != battery.cross_battery_appended
        {
            return Err(format!(
                "seen-set {seen_path:?} was replaced or its content changed \
                 during generation; refusing to emit over an unreachable \
                 burn -- restore the original seen-set file, do not \
                 re-emit this battery, and advance the secret slot; \
                 battery not emitted"
            ));
        }
        set_pending_seen_rollback(SeenRollback {
            lock,
            orig_len: prior_bytes.len() as u64,
            expected,
        });
    }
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
    // Peek at the seen-set flag only to silence stderr on
    // proven same identity, before validation. Release of
    // a held error file waits for post-parse proof inside
    // the battery arm (a duplicated flag must not release
    // on its first, decoy value).
    if let Some(seen_path) = flag(args, "--seen-set-file") {
        silence_stderr_if_seen_alias(&seen_path);
    }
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
            // Data file (if any) parsed; no seen-set here.
            prove_no_seen_file();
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
            prove_no_seen_file();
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
            validate_args(
                "extension validate",
                rest,
                &["--name", "--seed-start"],
                &[],
                &[],
            )?;
            let name = flag(rest, "--name").ok_or("--name required")?;
            let seed_start: u64 = flag(rest, "--seed-start")
                .unwrap_or_else(|| "1000".to_string())
                .parse()
                .map_err(|_| "bad --seed-start".to_string())?;
            prove_no_seen_file();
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
            prove_no_seen_file();
            match view.as_str() {
                "legacy" => Ok(task.to_json()),
                _ => {
                    let views = extension_battery_views(&[task], seed, false, false, &[], &[]);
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
                &[
                    "--name",
                    "--count",
                    "--seed-start",
                    "--seen-set-file",
                    "--view",
                ],
                &["--headline"],
                &["--param"],
            )?;
            // Post-parse identity proof for the held error
            // gate: unique seen flag (validate_args refused
            // duplicates) or provably no seen-set.
            match flag(rest, "--seen-set-file") {
                Some(seen_path) => prove_seen_relation(&seen_path),
                None => prove_no_seen_file(),
            }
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
            // Validate --view before anything can burn tasks
            // (red F13, 2026-12-28): a bad view used to error
            // after the seen-set append, so tasks were burned
            // without ever being emitted and the same secret
            // slot then refused as already-seen.
            let view = view_flag(rest)?;
            // Gap-3 headline protocol for extension batteries:
            // --headline requires an explicit secret large
            // --seed-start (>= 2^63), a gated branch, and a
            // mandatory --seen-set-file; slot seeds derive
            // from the secret and the output carries the hash
            // commitment + manifest canary. Without --headline
            // the historical diagnostic stream is labelled
            // headline:false in the wrapper. With --headline the
            // wrapper value is still derived (HOLE-B2): true
            // only if every task is labelled headline=true and
            // the gate allows it, else headline:false plus
            // headline_protocol:true.
            // `validate_args` rejects flag-like values, so a
            // `--headline` token here is the boolean flag
            // itself, never another flag's swallowed value
            // (red S40/S41).
            let headline = rest.iter().any(|a| a == "--headline");
            if !headline && flag(rest, "--seen-set-file").is_some() {
                // Red S42: protection the user asked for must
                // never be silently absent.
                return Err(
                    "--seen-set-file requires --headline; without --headline no \
                     seen-set protection is applied, refusing to emit unprotected"
                        .into(),
                );
            }
            if headline {
                let secret: u64 = flag(rest, "--seed-start")
                    .ok_or("headline battery requires explicit secret --seed-start")?
                    .parse()
                    .map_err(|_| "bad --seed-start".to_string())?;
                if secret < (1u64 << 63) {
                    return Err("headline battery requires secret --seed-start >= 2^63; \
                         the public default stream is diagnostic-only"
                        .into());
                }
                if !engine_extensions::extension_gate::is_gated(&name) {
                    return Err(format!(
                        "headline battery excludes ungated branch {name:?} \
                         (headline=false by construction)"
                    ));
                }
                let seen_path = flag(rest, "--seen-set-file")
                    .ok_or("headline battery requires --seen-set-file")?;
                if seen_path.is_empty() {
                    return Err("--seen-set-file path must not be empty".into());
                }
                // `/dev/stdout` and friends name the delivery
                // target itself (red attack4 partial): the
                // battery JSON would land in the seen-set and
                // can overwrite the burn. Refuse the spelling
                // before generating; the device+inode check
                // under the lock catches every other alias
                // (same path, hardlink, symlink) of a stdout
                // redirected onto the seen-set file.
                refuse_std_alias_path(&seen_path)?;
                // A stdout that cannot receive the battery
                // (closed/read-only/pipe-read/O_PATH//dev/null,
                // red attack5 S09-S12) refuses before
                // generation, and again under the lock below,
                // so no burn ever stands over an undelivered
                // battery.
                validate_stdout_writable(&seen_path)?;
                // Fail fast on a special file before generating
                // or locking (red S34/S35); the authoritative
                // capped regular-file read happens under the
                // lock below.
                if std::fs::metadata(&seen_path).is_ok_and(|m| !m.is_file()) {
                    return Err(format!(
                        "seen-set file {seen_path:?} is not a regular file; battery not emitted"
                    ));
                }
                // Generate before locking: generation is
                // deterministic and side-effect free, so
                // concurrent processes generate in parallel and
                // only the read-check-append-deliver sequence
                // serialises under the lock (red S37). Every
                // generation/param error also lands before any
                // lock or append, so nothing burns.
                let params = extension_params(rest)?;
                let start = derive_secret_seed(secret, 0);
                let battery = registry.generate_battery(&name, start, count, &params, 4096)?;
                let fingerprints: Vec<String> = battery
                    .tasks
                    .iter()
                    .map(|t| task_fingerprint(&t.prompt, &t.ideal))
                    .collect();
                // Exactly one concurrent emission wins: the OS
                // lock is on the opened seen-set file itself,
                // so hardlink/symlink aliases serialise too;
                // losers wait, then re-read through their own
                // locked handle and refuse as already-seen.
                // The guard is held through delivery via the
                // pending rollback, so a zero-byte delivery
                // failure truncates the same file under the
                // same lock (red S38/S39, attack3 A01).
                let mut lock = acquire_seen_lock(&seen_path, std::time::Duration::from_secs(50))?;
                // Stdout redirected onto the seen-set file
                // itself (any alias spelling) refuses here,
                // under the lock and before any burn, by
                // device+inode identity against fstat(stdout).
                refuse_stdout_seen_conflict(&lock)?;
                validate_stdout_writable(&seen_path)?;
                let prior = read_seen_set_locked(&mut lock)?;
                if let Some(dup) = fingerprints.iter().find(|f| prior.contains(f)) {
                    return Err(format!(
                        "headline battery refused: task fingerprint {dup} already \
                         in seen-set {seen_path:?}; advance the secret slot, \
                         never re-emit a seen task"
                    ));
                }
                let mut append = String::new();
                // A canonical extension prior may end in an
                // unterminated last line; the append starts
                // with one separator newline so the first
                // fingerprint never glues onto it. Prior
                // bytes stay an exact prefix.
                if prior.needs_separator {
                    append.push('\n');
                }
                for f in &fingerprints {
                    append.push_str(f);
                    append.push('\n');
                }
                let orig_len = prior.raw_len;
                // Full-content recheck before the append (red
                // attack6 B01/B12): length alone cannot see a
                // same-length replacement or zero-and-restore
                // of the prior bytes while parsing; the file
                // must still be byte-for-byte the snapshot
                // taken at lock acquisition, and the path
                // must never have been swapped under the lock.
                let prior_bytes = lock.snapshot.clone().unwrap_or_default();
                let current = read_seen_bytes_capped(&lock.file, MAX_FILE_BYTES)
                    .map_err(|e| format!("seen-set file {seen_path:?} unreadable: {e}"))?;
                if current != prior_bytes
                    || lock.path_swapped_during_lock()
                    || !lock.path_still_same_file()
                {
                    return Err(format!(
                        "seen-set file {seen_path:?} changed under the lock; \
                         refusing before burning any task -- restore the \
                         original seen-set file and do not re-emit; battery \
                         not emitted"
                    ));
                }
                // Write the append back in the declared
                // encoding the canonical prior was read in,
                // so the whole file stays canonical.
                let append = lock.encoding.encode(&append);
                check_seen_append_fits(orig_len, append.len(), &seen_path)?;
                let mut expected = prior_bytes;
                expected.extend_from_slice(&append);
                let appended = (|| {
                    use std::io::{Seek as _, Write as _};
                    lock.file.seek(std::io::SeekFrom::Start(orig_len))?;
                    lock.file.write_all(&append)?;
                    // Durable before delivery: a crash after
                    // the battery is out must not lose the
                    // burn and allow a re-emission.
                    lock.file.sync_all()
                })();
                if let Err(e) = appended {
                    // A partial append must not leave glued or
                    // half-burned fingerprints behind: truncate
                    // the same opened file back under the lock.
                    let rollback = SeenRollback {
                        lock,
                        orig_len,
                        expected,
                    };
                    let note = match rollback.rollback_partial_append() {
                        Ok(()) => "append rolled back",
                        Err(re) => {
                            return Err(format!(
                                "seen-set append failed: {e}; {re}; battery not emitted"
                            ))
                        }
                    };
                    return Err(format!(
                        "seen-set append failed: {e}; {note}; battery not emitted"
                    ));
                }
                set_pending_seen_rollback(SeenRollback {
                    lock,
                    orig_len,
                    expected,
                });
                // HOLE-B2: wrapper headline is derived from the
                // emitted tasks' labels and the live gate, never
                // the constant true this protocol flag used to
                // print; headline_protocol preserves the
                // secret-seed/seen-set information honestly.
                let wrapper_headline = derived_wrapper_headline(
                    &battery.tasks,
                    engine::leaderboard::headline_status().allowed(),
                );
                return Ok(match view.as_str() {
                    "legacy" => format!(
                        "{{\"headline\": {}, \"headline_protocol\": true, \"seed_commitment\": {}, \"canary\": {}, \"seen_set_file\": {}, \"seen_prior\": {}, \"battery\": {}}}",
                        wrapper_headline,
                        json_str(&seed_commitment(secret, count)),
                        json_str(&battery_canary(secret, count)),
                        json_str(&seen_path),
                        prior.distinct_tokens(),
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
                            wrapper_headline,
                            &[
                                ("headline_protocol", "true".to_string()),
                                (
                                    "seed_commitment",
                                    json_str(&seed_commitment(secret, count)),
                                ),
                            ],
                            &[
                                ("headline_protocol", "true".to_string()),
                                (
                                    "seed_commitment",
                                    json_str(&seed_commitment(secret, count)),
                                ),
                                ("canary", json_str(&battery_canary(secret, count))),
                                ("seen_set_file", json_str(&seen_path)),
                                ("seen_prior", prior.distinct_tokens().to_string()),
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
            let params = extension_params(rest)?;
            // Cross-lingual batteries never use the
            // consecutive-seed stream: its 4680 period and
            // ideal-triple adjacency are measured leaks
            // (red/blue 2026-12-26). Mapped seeds + shuffled
            // presentation in every view; secrecy only when
            // seed_start is a secret large value, labelled
            // secret_seed accordingly.
            if name == CROSSLINGUAL_EXTENSION {
                let battery = generate_crosslingual_battery(&registry, seed_start, count, &params)?;
                prove_no_seen_file();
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
            prove_no_seen_file();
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
            validate_args(
                "extension score",
                rest,
                &["--name", "--seed"],
                &[],
                &["--param"],
            )?;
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
            prove_no_seen_file();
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
            prove_no_seen_file();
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
                prove_no_seen_file();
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
                prove_no_seen_file();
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
        other => Err(format!(
            "unknown extension subcommand {}; run: symbol-engine extension --help",
            quoted_capped(other)
        )),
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
    prove_no_seen_file();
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
    prove_no_seen_file();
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
    prove_no_seen_file();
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
    prove_no_seen_file();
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
            "noise-channel-v4",
            "--seed",
            "7",
        ]))
        .expect("certified gen succeeds");
        assert!(out.contains("\"extension\": \"noise-channel-v4\""), "{out}");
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
            .generate_task("noise-channel-v4", 7, &Vec::new())
            .expect("certified task");
        let ideal = task.ideal.clone();
        let out = score_certified_extension_task(&registry, "noise-channel-v4", &task, &ideal)
            .expect("certified score succeeds");
        assert!(out.contains("\"verdict\": 1"), "{out}");

        // A tampered ideal must never reach a verdict: the
        // registry certifies (and refuses) before scoring.
        let mut tampered = task;
        tampered.ideal = format!("{ideal} tampered");
        let err = score_certified_extension_task(
            &registry,
            "noise-channel-v4",
            &tampered,
            &tampered.ideal,
        )
        .expect_err("tampered task must be refused, not scored");
        assert!(err.contains("refused admission"), "{err}");
    }

    #[test]
    fn extension_battery_hunt_and_break_emit_certified_tasks() {
        let battery = run(&args(&[
            "extension",
            "battery",
            "--name",
            "noise-channel-v4",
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
                "noise-channel-v4",
                "--seed",
                "7",
                "--bogus",
            ],
            vec![
                "extension",
                "gen",
                "--name",
                "noise-channel-v4",
                "--seed",
                "7",
                "--param",
                "=v",
            ],
            vec![
                "extension",
                "gen",
                "--name",
                "noise-channel-v4",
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
                "noise-channel-v4",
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
            "crosslingual-invariance-v2",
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
            "crosslingual-invariance-v2",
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
            "crosslingual-invariance-v2",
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
            "crosslingual-invariance-v2",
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
            "crosslingual-invariance-v2",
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
    #[test]
    fn help_version_unknown_dispatch_all_20_commands() {
        // D1-D8 + D11 (2026-12-28): help/version surface that
        // did not exist before (`--help` was a usage error).
        let top = run(&args(&["--help"])).unwrap();
        assert_eq!(run(&args(&["-h"])).unwrap(), top);
        assert_eq!(run(&args(&["help"])).unwrap(), top);
        // Repair D: top-level junk is rejected, not ignored.
        assert!(run(&args(&["--help", "junk"])).is_err());
        assert!(run(&args(&["--version", "junk"])).is_err());
        let version = run(&args(&["--version"])).unwrap();
        assert_eq!(
            version.lines().next().unwrap(),
            format!("symbol-engine {}", env!("CARGO_PKG_VERSION"))
        );
        assert!(version.contains("headline"), "{version}");
        // Table is exactly the 19 dispatched commands, unique,
        // and every one routes help both ways without dispatch.
        assert_eq!(COMMAND_HELP.len(), 20);
        let mut names: Vec<&str> = COMMAND_HELP.iter().map(|row| row.0).collect();
        names.sort_unstable();
        names.dedup();
        assert_eq!(names.len(), 20);
        for row in COMMAND_HELP {
            let via_help = run(&args(&["help", row.0])).unwrap();
            let via_flag = run(&args(&[row.0, "--help"])).unwrap();
            assert_eq!(via_help, via_flag, "{}", row.0);
            assert!(via_help.contains(row.1), "{}: {via_help}", row.0);
            assert!(via_help.contains("Usage:"), "{}", row.0);
            assert_eq!(route(&args(&[row.0])), Route::Dispatch, "{}", row.0);
            assert!(top.contains(row.0), "top help missing {}", row.0);
        }
        // Help wins anywhere in a known command's arguments:
        // no generation, no stdin read, no UI launch.
        assert_eq!(
            run(&args(&["gen", "--seed", "--help"])).unwrap(),
            run(&args(&["help", "gen"])).unwrap()
        );
        assert_eq!(
            run(&args(&["score", "--help"])).unwrap(),
            run(&args(&["help", "score"])).unwrap()
        );
        assert_eq!(
            run(&args(&["ui", "--help"])).unwrap(),
            run(&args(&["help", "ui"])).unwrap()
        );
        // Unknown command/topic: short error + pointer, no
        // giant usage line; empty and unicode names included.
        for bad in ["no-such-command", "", "أمر-مجهول"] {
            let err = run(&args(&[bad])).unwrap_err();
            assert!(err.contains("unknown command"), "{err}");
            assert!(err.contains("symbol-engine --help"), "{err}");
            assert!(err.len() <= 200, "{err}");
            assert!(!err.contains("usage: symbol-engine gen"), "{err}");
        }
        let err = run(&args(&["help", "no-such-command"])).unwrap_err();
        assert!(err.contains("unknown help topic"), "{err}");
        assert!(run(&args(&["help", "gen", "extra"])).is_err());
        // Unknown flag points at that command's help (D8).
        let err = run(&args(&["gen", "--bogus-flag"])).unwrap_err();
        assert!(err.contains("symbol-engine gen --help"), "{err}");
        let err = run(&args(&["extension", "bogus"])).unwrap_err();
        assert!(err.contains("symbol-engine extension --help"), "{err}");
        // D11: no arguments still routes to the easy UI
        // (dispatch decision only; the UI is not launched).
        assert_eq!(route(&[]), Route::Ui);
    }

    #[test]
    fn coupled_issuance_wired_executor_no_leak_scorer_cert() {
        // Flip test (root14 wiring): coupled was unknown /
        // cli_caller none; now issuance is wired, executor
        // view leaks no seed/answer/cert, scorer certifies.
        std::env::remove_var("MIZAN_COUPLED_KEY");
        assert!(run(&args(&["coupled", "--seed", "1"])).is_err());
        std::env::set_var("MIZAN_COUPLED_KEY", "coupled-wiring-test-key-0123456789");
        let exec = run(&args(&[
            "coupled", "--seed", "424242", "--size", "small", "--view", "executor",
        ]))
        .unwrap();
        assert!(exec.contains("\"headline\":false"), "{exec}");
        assert!(!exec.contains("424242"), "seed leaked: {exec}");
        assert!(!exec.contains("\"answer\""), "{exec}");
        assert!(!exec.contains("hash_hex"), "{exec}");
        let scorer = run(&args(&[
            "coupled", "--seed", "424242", "--size", "small", "--view", "scorer",
        ]))
        .unwrap();
        assert!(scorer.contains("\"cert_valid\":true"), "{scorer}");
        assert!(scorer.contains("\"fitting_pairs\":1"), "{scorer}");
        // Extract answer and score it back through the CLI.
        let marker = "\"answer\":\"";
        let start = scorer.find(marker).unwrap() + marker.len();
        let end = scorer[start..].find('"').unwrap() + start;
        let answer = &scorer[start..end];
        let scored = run(&args(&[
            "coupled", "--seed", "424242", "--size", "small", "--view", "scorer", "--answer",
            answer,
        ]))
        .unwrap();
        assert!(scored.contains("\"score\":true"), "{scored}");
        let wrong = run(&args(&[
            "coupled",
            "--seed",
            "424242",
            "--size",
            "small",
            "--view",
            "scorer",
            "--answer",
            "branch=0000 main=AAAA twin=****",
        ]))
        .unwrap();
        assert!(wrong.contains("\"score\":false"), "{wrong}");
        std::env::remove_var("MIZAN_COUPLED_KEY");
    }

    #[test]
    fn help_status_block_is_derived_and_honest() {
        // D9: counts in help must equal the live gate status,
        // recomputed here -- a hardcoded 0/11 would fail this
        // the day the registry changes.
        let status = engine::leaderboard::headline_status();
        let top = run(&args(&["--help"])).unwrap();
        assert!(
            top.contains(&format!(
                "pass {}/{}, fail {}/{}",
                status.passing(),
                status.required(),
                status.failing(),
                status.required()
            )),
            "{top}"
        );
        if status.allowed() {
            assert!(top.contains("headline ALLOWED"), "{top}");
        } else {
            assert!(top.contains("DIAGNOSTIC ONLY"), "{top}");
            assert!(top.contains("headline REFUSED"), "{top}");
            assert!(top.contains("Do not quote"), "{top}");
        }
        assert!(top.contains("Next step:"), "{top}");
        assert!(
            top.contains("anticheat/memorization gate and branch-validity"),
            "{top}"
        );
        // C02 refutation: the diagnostic sentence is chosen
        // by allowed(), so an allowed gate can never print
        // ALLOWED and diagnostic on the same screen.
        assert!(next_step_sentence(false).contains("is diagnostic"));
        assert!(!next_step_sentence(true).contains("diagnostic"));
        assert!(!next_step_sentence(true).contains("until then"));
        assert!(top.contains(next_step_sentence(status.allowed())), "{top}");
        // Seed/ideal warning + executor pointer, examples first.
        assert!(top.contains("seed and the ideal answer"), "{top}");
        assert!(top.contains("--view executor"), "{top}");
        assert!(top.contains("symbol-engine extension list"), "{top}");
        assert!(
            top.contains("symbol-engine gen --seed 1 --family symmetry --size 5x5"),
            "{top}"
        );
        // No absolute claim words on the help surface.
        for banned in [
            concat!("contamination", "-proof"),
            "proven complete",
            "headline score is",
        ] {
            assert!(!top.contains(banned), "banned {banned:?} in help");
        }
    }

    #[test]
    fn hole_b2_v4_wrapper_headline_is_derived_not_constant() {
        // Derived-rule unit checks, including forged labels:
        // gate refusal or any non-true/duplicate label or an
        // empty battery can never wrap as headline:true.
        let task = |labels: &[&str]| engine::extension::ExtensionTask {
            extension: "noise-distort-letter-v4".into(),
            seed: 1,
            params: Vec::new(),
            prompt: "p".into(),
            ideal: "i".into(),
            unique: true,
            metadata: labels
                .iter()
                .map(|v| ("headline".to_string(), v.to_string()))
                .collect(),
        };
        assert!(derived_wrapper_headline(&[task(&["true"])], true));
        assert!(!derived_wrapper_headline(&[task(&["true"])], false));
        assert!(!derived_wrapper_headline(&[task(&["false"])], true));
        assert!(!derived_wrapper_headline(&[task(&[])], true));
        assert!(!derived_wrapper_headline(&[task(&["false", "true"])], true));
        assert!(!derived_wrapper_headline(&[], true));

        // End to end on the v4 branch that carried the hole:
        // --headline protocol, secret seed, temp seen-set, all
        // three views. Before the fix every wrapper said
        // "headline": true while the tasks said "false".
        let dir = std::env::temp_dir().join(format!("mizan-hole-b2-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        for view in ["legacy", "executor", "scorer"] {
            let seen = dir.join(format!("seen-{view}.txt"));
            let _ = std::fs::remove_file(&seen);
            let out = run(&args(&[
                "extension",
                "battery",
                "--name",
                "noise-distort-letter-v4",
                "--count",
                "2",
                "--seed-start",
                "9223372036854775808",
                "--seen-set-file",
                seen.to_str().unwrap(),
                "--view",
                view,
                "--headline",
            ]))
            .unwrap();
            assert!(
                !out.contains("\"headline\": true"),
                "{view} wrapper still claims headline: {out}"
            );
            assert!(out.contains("\"headline\": false"), "{view}: {out}");
            assert!(out.contains("\"headline_protocol\": true"), "{view}: {out}");
            assert!(out.contains("seed_commitment"), "{view}: {out}");
            if view == "legacy" {
                assert!(out.contains("\"canary\""), "{view}: {out}");
                assert_eq!(out.matches("\"headline\": \"false\"").count(), 2, "{out}");
            }
            if view == "executor" {
                assert!(!out.contains("\"canary\""), "{view}: {out}");
            }
            if view == "scorer" {
                assert!(out.contains("\"canary\""), "{view}: {out}");
            }
            // Wrapper JSON still parses.
            assert!(Json::parse(&out).is_ok(), "{view}: {out}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn repair_d_red_blind_holes_closed() {
        // Red D-ATTACK F13/C05/C06/C02/A03/A04/A27 + blind
        // D-REVIEW junk/ui residuals (2026-12-28). Every
        // assertion below failed on the pre-repair code except
        // the latent C02 branch, which is pinned by the pure
        // next-step sentence test in help_status_block below.
        let top = run(&args(&["--help"])).unwrap();
        // A03/A04: git-style help topics newcomers try first.
        assert_eq!(run(&args(&["help", "help"])).unwrap(), top);
        assert_eq!(
            run(&args(&["extension", "help"])).unwrap(),
            run(&args(&["help", "extension"])).unwrap()
        );
        let err = run(&args(&["extension", "help", "extra"])).unwrap_err();
        assert!(err.contains("symbol-engine extension --help"), "{err}");
        // Blind residual: top-level help/version junk is a
        // loud error, never silently ignored.
        for bad in [
            vec!["--help", "junk"],
            vec!["-h", "junk"],
            vec!["--version", "junk"],
            vec!["-V", "junk"],
        ] {
            let err = run(&args(&bad)).unwrap_err();
            assert!(err.contains("takes no arguments"), "{bad:?}: {err}");
            assert!(err.contains("symbol-engine --help"), "{bad:?}: {err}");
        }
        // C05/C06: usage lines name every real protocol flag.
        let ext = command_help_row("extension").unwrap();
        assert!(ext.1.contains("--headline"), "{}", ext.1);
        assert!(ext.1.contains("--seen-set-file"), "{}", ext.1);
        let lb = command_help_row("leaderboard").unwrap();
        assert!(lb.1.contains("--official-executor"), "{}", lb.1);
        assert!(lb.1.contains("--max-provider-error-fraction"), "{}", lb.1);
        // A27: examples that need a user file (or open a
        // server) say so; copy-paste must not look runnable
        // in an empty directory when it is not.
        for name in [
            "score",
            "custom",
            "leaderboard",
            "analyze",
            "manual",
            "trace",
            "space",
        ] {
            let row = command_help_row(name).unwrap();
            assert!(
                row.3.contains("needs your"),
                "{name} example unlabelled: {}",
                row.3
            );
        }
        let ui = command_help_row("ui").unwrap();
        assert!(ui.3.contains("Ctrl-C"), "ui example: {}", ui.3);
        // Blind residual: ui flag errors point at ui help,
        // like every other command (wrapped in main only;
        // ui.rs is outside this reservation).
        for bad in [vec!["ui", "--bogusflagxyz"], vec!["ui", "--port", "junk"]] {
            let err = run(&args(&bad)).unwrap_err();
            assert!(err.contains("symbol-engine ui --help"), "{bad:?}: {err}");
        }
        // F13: a bad --view must not burn seen-set tasks.
        // The error comes before any seen-set append, so the
        // same secret slot still emits after fixing the view.
        let dir = std::env::temp_dir().join(format!("mizan-repair-d-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let seen = dir.join("seen.txt");
        let _ = std::fs::remove_file(&seen);
        let battery = |view: &str| {
            run(&args(&[
                "extension",
                "battery",
                "--name",
                "noise-channel-v4",
                "--count",
                "2",
                "--headline",
                "--seed-start",
                "9223372036854775808",
                "--seen-set-file",
                seen.to_str().unwrap(),
                "--view",
                view,
            ]))
        };
        let err = battery("bogus").unwrap_err();
        assert!(err.contains("bad --view"), "{err}");
        let burned = std::fs::read_to_string(&seen).unwrap_or_default();
        assert!(
            burned.trim().is_empty(),
            "bad --view burned seen-set tasks: {burned:?}"
        );
        let out = battery("legacy").unwrap();
        assert!(out.contains("\"headline\": false"), "{out}");
        assert_eq!(
            std::fs::read_to_string(&seen).unwrap().lines().count(),
            2,
            "honest retry must append exactly its 2 tasks"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn repair2_d_seen_set_protocol_holes_closed() {
        // Red D-ATTACK2 S34-S42 + U01-U04 + H10-H12
        // (2026-12-28). The 6-process concurrency case and
        // the FIFO case are pinned black-box in
        // d/repair2_measure.py; here the lock contention,
        // stale lock, delivery rollback and every in-process
        // case are pinned.
        struct FailWriter(std::io::ErrorKind);
        impl std::io::Write for FailWriter {
            fn write(&mut self, _buf: &[u8]) -> std::io::Result<usize> {
                Err(std::io::Error::from(self.0))
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Err(std::io::Error::from(self.0))
            }
        }
        let dir = std::env::temp_dir().join(format!("mizan-repair2-d-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let secret = "9223372036854775808";
        let battery = |seen: &std::path::Path, count: &str| {
            args(&[
                "extension",
                "battery",
                "--name",
                "noise-channel-v4",
                "--count",
                count,
                "--headline",
                "--seed-start",
                secret,
                "--seen-set-file",
                seen.to_str().unwrap(),
            ])
        };

        // H10-H12: junk beside a known command's help.
        for bad in [
            vec!["gen", "--help", "junk"],
            vec!["extension", "help", "junk", "--help"],
            vec!["ui", "--help", "junk"],
            vec!["gen", "junk", "--help"],
        ] {
            let err = run(&args(&bad)).unwrap_err();
            assert!(err.contains("--help"), "{bad:?}: {err}");
        }
        // Help on an otherwise valid command still wins.
        assert!(run(&args(&["gen", "--seed", "--help"])).is_ok());

        // U01-U04: usage lines name the real flags.
        let batt = command_help_row("battery").unwrap();
        assert!(batt.1.contains("--seed-encoding"), "{}", batt.1);
        assert!(batt.1.contains("--max-attempts-per-slot"), "{}", batt.1);
        let ext = command_help_row("extension").unwrap();
        for flag in [
            "--data-file",
            "--budget",
            "--flaw",
            "--level-lo",
            "--level-hi",
            "--outcomes",
        ] {
            assert!(
                ext.1.contains(flag),
                "extension usage missing {flag}: {}",
                ext.1
            );
        }

        // S40/S41: flag-like values are missing values.
        let err = run(&args(&[
            "extension",
            "battery",
            "--name",
            "noise-channel-v4",
            "--count",
            "1",
            "--seed-start",
            secret,
            "--seen-set-file",
            "--headline",
        ]))
        .unwrap_err();
        assert!(err.contains("--seen-set-file needs a value"), "{err}");
        let err = run(&args(&[
            "extension",
            "battery",
            "--name",
            "noise-channel-v4",
            "--count",
            "1",
            "--seed-start",
            "5",
            "--param",
            "--headline",
        ]))
        .unwrap_err();
        assert!(err.contains("--param needs a value"), "{err}");

        // S42: seen-set without --headline is explicit.
        let seen42 = dir.join("s42.txt");
        let err = run(&args(&[
            "extension",
            "battery",
            "--name",
            "noise-channel-v4",
            "--count",
            "1",
            "--seed-start",
            "5",
            "--seen-set-file",
            seen42.to_str().unwrap(),
        ]))
        .unwrap_err();
        assert!(err.contains("--seen-set-file requires --headline"), "{err}");
        assert!(!seen42.exists(), "S42 must not create the seen-set");

        // S34: a character device is not a regular file.
        #[cfg(unix)]
        {
            let err = run(&battery(std::path::Path::new("/dev/zero"), "1")).unwrap_err();
            assert!(err.contains("not a regular file"), "{err}");
            let err = run(&battery(std::path::Path::new("/dev/null"), "1")).unwrap_err();
            assert!(err.contains("not a regular file"), "{err}");
        }

        // S36: canonical unterminated last line -> separator
        // append, replay refused (repair8: non-canonical
        // priors refuse instead of being glued onto).
        let seen36 = dir.join("s36.txt");
        std::fs::write(&seen36, "a".repeat(64)).unwrap();
        assert!(run(&battery(&seen36, "1")).is_ok());
        let text = std::fs::read_to_string(&seen36).unwrap();
        assert!(
            text.starts_with(&format!("{}\n", "a".repeat(64))),
            "glued append: {text:?}"
        );
        assert_eq!(text.lines().count(), 2, "{text:?}");
        let err = run(&battery(&seen36, "1")).unwrap_err();
        assert!(err.contains("already in seen-set"), "{err}");

        // S37 lock (repair3 identity form): the OS lock is on
        // the opened seen-set file itself, so a second
        // acquisition while held times out loudly, no
        // lockfile is ever created, and release frees it.
        let seen37 = dir.join("s37.txt");
        let guard =
            acquire_seen_lock(seen37.to_str().unwrap(), std::time::Duration::from_secs(5)).unwrap();
        let err = acquire_seen_lock(
            seen37.to_str().unwrap(),
            std::time::Duration::from_millis(200),
        )
        .unwrap_err();
        assert!(err.contains("is locked by"), "{err}");
        drop(guard);
        assert!(
            !dir.join("s37.txt.lock").exists(),
            "identity lock must not create a lockfile"
        );
        drop(
            acquire_seen_lock(seen37.to_str().unwrap(), std::time::Duration::from_secs(5)).unwrap(),
        );

        // A planted stale lockfile from the old protocol is
        // ignored and left untouched: there is no lockfile
        // to go stale any more (attack3 L11/L12/R07).
        {
            let seen_stale = dir.join("stale.txt");
            std::fs::write(&seen_stale, format!("{}\n", "a".repeat(64))).unwrap();
            std::fs::write(dir.join("stale.txt.lock"), "pid=999999999\n").unwrap();
            assert!(run(&battery(&seen_stale, "1")).is_ok());
            assert_eq!(
                std::fs::read(dir.join("stale.txt.lock")).unwrap(),
                b"pid=999999999\n",
                "planted lockfile must be untouched"
            );
            assert_eq!(
                std::fs::read_to_string(&seen_stale)
                    .unwrap()
                    .lines()
                    .count(),
                2
            );
        }

        // S38/S39: delivery failure (write error and broken
        // pipe) rolls the append back; retry emits.
        for (label, kind) in [
            ("full", std::io::ErrorKind::StorageFull),
            ("pipe", std::io::ErrorKind::BrokenPipe),
        ] {
            let seen = dir.join(format!("s38-{label}.txt"));
            let mut writer = FailWriter(kind);
            let err = run_to_writer(&battery(&seen, "2"), &mut writer).unwrap_err();
            assert!(err.contains("writing stdout"), "{label}: {err}");
            assert!(err.contains("rolled back"), "{label}: {err}");
            assert!(
                !seen.exists() || std::fs::read_to_string(&seen).unwrap().is_empty(),
                "{label}: undelivered battery burned the seen-set"
            );
            assert!(
                !dir.join(format!("s38-{label}.txt.lock")).exists(),
                "{label}: lockfile created by identity lock"
            );
            let mut sink: Vec<u8> = Vec::new();
            run_to_writer(&battery(&seen, "2"), &mut sink).unwrap();
            assert_eq!(
                std::fs::read_to_string(&seen).unwrap().lines().count(),
                2,
                "{label}: retry after rollback must emit and burn exactly 2"
            );
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn repair3_d_seen_set_identity_holes_closed() {
        // Red D-ATTACK3 + blind D-REVIEW3 (2026-12-28):
        // hardlink alias, dangling symlink, BOM/CR/uppercase
        // fingerprints, partial delivery, rollback identity,
        // cap self-lock, lock-suffix collision. The process
        // concurrency and partial-reader cases are pinned
        // black-box in d/repair3_measure.py; here every
        // in-process case is pinned.
        struct PartialWriter {
            budget: usize,
            delivered: usize,
        }
        impl std::io::Write for PartialWriter {
            fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
                if self.budget == 0 {
                    return Err(std::io::Error::from(std::io::ErrorKind::BrokenPipe));
                }
                let n = buf.len().min(self.budget);
                self.budget -= n;
                self.delivered += n;
                Ok(n)
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }
        let dir = std::env::temp_dir().join(format!("mizan-repair3-d-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let secret = "9223372036854775808";
        let battery = |seen: &std::path::Path, count: &str| {
            args(&[
                "extension",
                "battery",
                "--name",
                "noise-channel-v4",
                "--count",
                count,
                "--headline",
                "--seed-start",
                secret,
                "--seen-set-file",
                seen.to_str().unwrap(),
            ])
        };

        // A01 hardlink alias: one file, two names, one lock.
        #[cfg(unix)]
        {
            let seen = dir.join("hl.txt");
            let alias = dir.join("hl-alias.txt");
            std::fs::write(&seen, format!("{}\n", "a".repeat(64))).unwrap();
            std::fs::hard_link(&seen, &alias).unwrap();
            let guard =
                acquire_seen_lock(seen.to_str().unwrap(), std::time::Duration::from_secs(5))
                    .unwrap();
            let err = acquire_seen_lock(
                alias.to_str().unwrap(),
                std::time::Duration::from_millis(200),
            )
            .unwrap_err();
            assert!(err.contains("is locked by"), "hardlink alias: {err}");
            drop(guard);
            drop(
                acquire_seen_lock(alias.to_str().unwrap(), std::time::Duration::from_secs(5))
                    .unwrap(),
            );
            assert!(!dir.join("hl.txt.lock").exists());
            assert!(!dir.join("hl-alias.txt.lock").exists());
        }

        // A02 dangling symlink: target is created, the link
        // survives, replay via the target name is refused,
        // and a zero-byte delivery failure rolls the target
        // back without deleting the link.
        #[cfg(unix)]
        {
            let target = dir.join("dangle-target.txt");
            let link = dir.join("dangle-link.txt");
            std::os::unix::fs::symlink(&target, &link).unwrap();
            assert!(run(&battery(&link, "2")).is_ok());
            assert!(link.symlink_metadata().unwrap().file_type().is_symlink());
            assert_eq!(std::fs::read_to_string(&target).unwrap().lines().count(), 2);
            let err = run(&battery(&target, "2")).unwrap_err();
            assert!(err.contains("already in seen-set"), "{err}");

            let target2 = dir.join("dangle2-target.txt");
            let link2 = dir.join("dangle2-link.txt");
            std::os::unix::fs::symlink(&target2, &link2).unwrap();
            let mut writer = PartialWriter {
                budget: 0,
                delivered: 0,
            };
            let err = run_to_writer(&battery(&link2, "2"), &mut writer).unwrap_err();
            assert!(err.contains("rolled back"), "{err}");
            assert!(link2.symlink_metadata().unwrap().file_type().is_symlink());
            assert!(std::fs::read(&target2).unwrap().is_empty());
            let mut sink: Vec<u8> = Vec::new();
            run_to_writer(&battery(&link2, "2"), &mut sink).unwrap();
            assert_eq!(
                std::fs::read_to_string(&target2).unwrap().lines().count(),
                2
            );
        }

        // K05-K07 fingerprint forms under the canonical
        // principle (repair8): UTF-8 BOM canonical line is a
        // duplicate; CR-only, uppercase, and BOM+uppercase
        // are non-canonical refusals, file unchanged.
        {
            let orig = dir.join("fp-orig.txt");
            assert!(run(&battery(&orig, "1")).is_ok());
            let fp = std::fs::read_to_string(&orig).unwrap().trim().to_string();
            let seen = dir.join("fp-bom.txt");
            std::fs::write(&seen, format!("\u{feff}{fp}\n")).unwrap();
            let err = run(&battery(&seen, "1")).unwrap_err();
            assert!(err.contains("already in seen-set"), "bom: {err}");
            for (label, content) in [
                ("cr", format!("sentinel\r{fp}\r")),
                ("upper", format!("{}\n", fp.to_ascii_uppercase())),
                ("crlf", format!("\u{feff}{}\r\n", fp.to_ascii_uppercase())),
            ] {
                let seen = dir.join(format!("fp-{label}.txt"));
                std::fs::write(&seen, &content).unwrap();
                let err = run(&battery(&seen, "1")).unwrap_err();
                assert!(
                    err.contains("canonical"),
                    "{label}: non-canonical form not refused: {err}"
                );
                assert_eq!(std::fs::read(&seen).unwrap(), content.as_bytes());
            }
        }

        // R01 partial delivery: bytes accepted, then failure;
        // the burn stands and retry is refused as seen.
        {
            let seen = dir.join("partial.txt");
            let mut writer = PartialWriter {
                budget: 1000,
                delivered: 0,
            };
            let err = run_to_writer(&battery(&seen, "2"), &mut writer).unwrap_err();
            assert_eq!(writer.delivered, 1000);
            assert!(err.contains("burn stands"), "{err}");
            assert!(!err.contains("not burned"), "{err}");
            assert_eq!(std::fs::read_to_string(&seen).unwrap().lines().count(), 2);
            let err = run(&battery(&seen, "2")).unwrap_err();
            assert!(err.contains("already in seen-set"), "{err}");
        }

        // R04/R05 rollback identity: the path is swapped for a
        // victim file during a zero-byte delivery failure;
        // the victim is never deleted or truncated, and the
        // original file is rolled back through its handle.
        #[cfg(unix)]
        {
            struct SwapWriter {
                seen: std::path::PathBuf,
                moved: std::path::PathBuf,
            }
            impl std::io::Write for SwapWriter {
                fn write(&mut self, _buf: &[u8]) -> std::io::Result<usize> {
                    std::fs::rename(&self.seen, &self.moved).unwrap();
                    std::fs::write(&self.seen, b"victim-content\n").unwrap();
                    Err(std::io::Error::from(std::io::ErrorKind::BrokenPipe))
                }
                fn flush(&mut self) -> std::io::Result<()> {
                    Ok(())
                }
            }
            let seen = dir.join("victim.txt");
            let moved = dir.join("victim-moved.txt");
            let mut writer = SwapWriter {
                seen: seen.clone(),
                moved: moved.clone(),
            };
            let err = run_to_writer(&battery(&seen, "2"), &mut writer).unwrap_err();
            assert!(err.contains("may be burned"), "{err}");
            assert_eq!(std::fs::read(&seen).unwrap(), b"victim-content\n");
            assert!(
                std::fs::read(&moved).unwrap().is_empty(),
                "original file must be rolled back through its handle"
            );
        }

        // R12 foreign append during delivery is preserved:
        // rollback refuses to truncate over it.
        {
            struct ForeignWriter {
                seen: std::path::PathBuf,
            }
            impl std::io::Write for ForeignWriter {
                fn write(&mut self, _buf: &[u8]) -> std::io::Result<usize> {
                    let mut f = std::fs::OpenOptions::new()
                        .append(true)
                        .open(&self.seen)
                        .unwrap();
                    writeln!(f, "foreign-line").unwrap();
                    Err(std::io::Error::from(std::io::ErrorKind::BrokenPipe))
                }
                fn flush(&mut self) -> std::io::Result<()> {
                    Ok(())
                }
            }
            let seen = dir.join("foreign.txt");
            let mut writer = ForeignWriter { seen: seen.clone() };
            let err = run_to_writer(&battery(&seen, "2"), &mut writer).unwrap_err();
            assert!(err.contains("may be burned"), "{err}");
            let text = std::fs::read_to_string(&seen).unwrap();
            assert!(text.contains("foreign-line"), "{text:?}");
            assert_eq!(text.lines().count(), 3, "{text:?}");
            // The foreign line makes the file non-canonical:
            // retry refuses explicitly, never re-emits.
            let err = run(&battery(&seen, "2")).unwrap_err();
            assert!(err.contains("canonical"), "{err}");
        }

        // K02/K03 cap: the append must fit before burning.
        assert!(check_seen_append_fits(MAX_FILE_BYTES - 65, 65, "x").is_ok());
        let err = check_seen_append_fits(MAX_FILE_BYTES - 64, 65, "x").unwrap_err();
        assert!(err.contains("would exceed"), "{err}");
        assert!(err.contains("before burning"), "{err}");

        // A08/A12 lock-suffix collision: `X.lock` is an
        // ordinary seen-set; holding X does not block it and
        // using it does not poison X.
        {
            let x = dir.join("suffix.txt");
            let x_lock = dir.join("suffix.txt.lock");
            let guard =
                acquire_seen_lock(x.to_str().unwrap(), std::time::Duration::from_secs(5)).unwrap();
            assert!(run(&battery(&x_lock, "1")).is_ok());
            drop(guard);
            // Different secret for X itself via a fresh path
            // spelling is covered black-box; here the same
            // secret on X must still emit (its burn went to
            // X.lock, a different file) without hanging.
            assert!(run(&battery(&x, "1")).is_ok());
            assert_eq!(std::fs::read_to_string(&x).unwrap().lines().count(), 1);
            assert_eq!(std::fs::read_to_string(&x_lock).unwrap().lines().count(), 1);
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn repair4_d_stdout_identity_and_seen_prior_holes_closed() {
        // Red D-ATTACK4 partial + blind D-REVIEW4
        // (2026-12-28): stdout redirected onto the seen-set
        // file itself, path swapped during a successful
        // delivery, seen_prior counting junk lines. The
        // redirect cases are pinned black-box in
        // d/repair4_measure.py (a unit test cannot redirect
        // its own fd 1); here the identity comparison, the
        // alias spellings, the swap recheck, and the count
        // are pinned.
        let dir = std::env::temp_dir().join(format!("mizan-repair4-d-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let secret = "9223372036854775808";
        let battery = |seen: &std::path::Path, count: &str| {
            args(&[
                "extension",
                "battery",
                "--name",
                "noise-channel-v4",
                "--count",
                count,
                "--headline",
                "--seed-start",
                secret,
                "--seen-set-file",
                seen.to_str().unwrap(),
            ])
        };

        // Stdout alias spellings refuse before any burn.
        for alias in ["/dev/stdout", "/dev/fd/1", "/proc/self/fd/1"] {
            let err = run(&battery(std::path::Path::new(alias), "1")).unwrap_err();
            assert!(err.contains("stdout"), "{alias}: {err}");
            assert!(err.contains("before burning"), "{alias}: {err}");
        }
        assert!(is_stdout_alias_path("/dev/stdout"));
        assert!(!is_stdout_alias_path("/dev/stdout.txt"));

        // Identity comparison: a hardlink alias is the same
        // file, a different file is not, and the test
        // process's own stdout is not a temp seen-set.
        #[cfg(unix)]
        {
            let seen = dir.join("id.txt");
            let alias = dir.join("id-alias.txt");
            let other = dir.join("id-other.txt");
            std::fs::write(&seen, format!("{}\n", "a".repeat(64))).unwrap();
            std::fs::hard_link(&seen, &alias).unwrap();
            std::fs::write(&other, format!("{}\n", "a".repeat(64))).unwrap();
            let id = |p: &std::path::Path| {
                opened_file_identity(&std::fs::File::open(p).unwrap()).unwrap()
            };
            assert_eq!(id(&seen), id(&alias), "hardlink must share identity");
            assert_ne!(id(&seen), id(&other), "different files must differ");
            let guard =
                acquire_seen_lock(seen.to_str().unwrap(), std::time::Duration::from_secs(5))
                    .unwrap();
            assert!(
                refuse_stdout_seen_conflict(&guard).is_ok(),
                "honest stdout must not be refused"
            );
            drop(guard);
        }

        // Path swapped during a fully successful delivery:
        // error, not silent success; burn stands in the
        // moved original; delivered bytes are complete.
        #[cfg(unix)]
        {
            struct SwapOkWriter {
                seen: std::path::PathBuf,
                moved: std::path::PathBuf,
                sink: Vec<u8>,
                swapped: bool,
            }
            impl std::io::Write for SwapOkWriter {
                fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
                    if !self.swapped {
                        std::fs::rename(&self.seen, &self.moved).unwrap();
                        std::fs::write(&self.seen, b"").unwrap();
                        self.swapped = true;
                    }
                    self.sink.extend_from_slice(buf);
                    Ok(buf.len())
                }
                fn flush(&mut self) -> std::io::Result<()> {
                    Ok(())
                }
            }
            let seen = dir.join("swap.txt");
            let moved = dir.join("swap-moved.txt");
            let mut writer = SwapOkWriter {
                seen: seen.clone(),
                moved: moved.clone(),
                sink: Vec::new(),
                swapped: false,
            };
            let err = run_to_writer(&battery(&seen, "2"), &mut writer).unwrap_err();
            assert!(err.contains("battery delivered"), "{err}");
            assert!(err.contains("was replaced during delivery"), "{err}");
            assert!(err.contains("may not be reachable"), "{err}");
            assert!(err.contains("do not re-emit"), "{err}");
            assert!(writer.sink.len() > 1000, "delivery must be complete");
            assert_eq!(
                std::fs::read_to_string(&moved).unwrap().lines().count(),
                2,
                "burn must stand in the original file"
            );
            assert!(std::fs::read(&seen).unwrap().is_empty());
        }

        // seen_prior counts distinct canonical tokens only
        // (repair8): duplicates count once; junk, uppercase,
        // wrong lengths, and non-hex make the whole file
        // non-canonical and refuse before burning.
        {
            let junk = dir.join("junk.txt");
            std::fs::write(&junk, "junk\njunk\n\nnotafingerprint\n").unwrap();
            let err = run(&battery(&junk, "1")).unwrap_err();
            assert!(err.contains("canonical"), "{err}");
            let valid = dir.join("valid.txt");
            std::fs::write(
                &valid,
                format!(
                    "{}\n{}\n{}\n",
                    "a".repeat(64),
                    "a".repeat(64),
                    "b".repeat(64)
                ),
            )
            .unwrap();
            let out = run(&battery(&valid, "1")).unwrap();
            assert!(out.contains("\"seen_prior\": 2"), "{out:.200}");
            for bad in [
                "B".repeat(64),
                "c".repeat(63),
                "d".repeat(65),
                "g".repeat(64),
            ] {
                let seen = dir.join("bad-form.txt");
                std::fs::write(&seen, format!("{bad}\n")).unwrap();
                let err = run(&battery(&seen, "1")).unwrap_err();
                assert!(err.contains("canonical"), "{bad}: {err}");
            }
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn repair5_d_unwritable_stdout_core_alias_parse_waiter_holes_closed() {
        // Red D-ATTACK5 + blind D-REVIEW5 (2026-12-28):
        // unwritable-stdout false success, core battery
        // alias, fingerprint parse variants, stderr-alias
        // refusal pollution, waiter path swap. The fd
        // redirects themselves are pinned black-box in
        // d/repair5_measure.py (20/20 after 3/20); here the
        // pure checks, the parse/decode, the waiter
        // identity recheck, and the core pending rollback
        // are pinned in-process.
        let dir = std::env::temp_dir().join(format!("mizan-repair5-d-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        // Writability flags: O_RDONLY unwritable, O_WRONLY
        // and O_RDWR writable, Linux O_PATH unwritable.
        assert!(fd_flags_unwritable(0));
        assert!(!fd_flags_unwritable(1));
        assert!(!fd_flags_unwritable(2));
        #[cfg(target_os = "linux")]
        assert!(fd_flags_unwritable(0o10000000 | 2));

        // Alias spellings classify by stream.
        assert_eq!(std_alias_path("/dev/stdout"), Some(1));
        assert_eq!(std_alias_path("/dev/fd/2"), Some(2));
        assert_eq!(std_alias_path("/dev/stderr"), Some(2));
        assert_eq!(std_alias_path("/dev/stdout.txt"), None);

        // Parse variants under the canonical principle
        // (repair8): decorated forms refuse explicitly;
        // only the exact canonical line counts.
        let fp = "0123456789abcdef".repeat(4);
        for text in [
            format!("{fp}\u{feff}\n"),
            format!("{fp} {}\n", "a".repeat(64)),
            format!("{fp} # burned\n"),
            format!("\u{200b}{fp}\u{200b}\n"),
            format!("junk\u{2028}{fp}\u{2028}"),
            format!("junk\u{c}{fp}\u{c}"),
            "a".repeat(128),
            "junk\nnotafingerprint\n".to_string(),
        ] {
            assert!(
                parse_canonical_seen(text.as_bytes(), SeenKind::Extension, true).is_err(),
                "non-canonical variant accepted: {text:?}"
            );
        }
        assert!(
            parse_canonical_seen(format!("{fp}\n").as_bytes(), SeenKind::Extension, true)
                .unwrap()
                .contains(&fp)
        );

        // Declared encodings: UTF-16LE/BE with and without
        // BOM, UTF-8 BOM; junk and invalid bytes refuse.
        let le: Vec<u8> = format!("{fp}\n")
            .encode_utf16()
            .flat_map(|u| u.to_le_bytes())
            .collect();
        let parsed = parse_canonical_seen(&le, SeenKind::Extension, true).unwrap();
        assert_eq!(parsed.encoding, SeenEncoding::Utf16Le);
        assert!(parsed.contains(&fp));
        let mut le_bom = vec![0xff, 0xfe];
        le_bom.extend_from_slice(&le);
        assert_eq!(
            parse_canonical_seen(&le_bom, SeenKind::Extension, true)
                .unwrap()
                .encoding,
            SeenEncoding::Utf16Le
        );
        let be: Vec<u8> = format!("{fp}\n")
            .encode_utf16()
            .flat_map(|u| u.to_be_bytes())
            .collect();
        assert_eq!(
            parse_canonical_seen(&be, SeenKind::Extension, true)
                .unwrap()
                .encoding,
            SeenEncoding::Utf16Be
        );
        assert!(parse_canonical_seen(b"\xef\xbb\xbfjunk\n", SeenKind::Extension, true).is_err());
        assert!(parse_canonical_seen(&[0xff, 0x00, 0xfe], SeenKind::Extension, true).is_err());
        // Append encoding round-trips in UTF-16LE.
        let appended = SeenEncoding::Utf16Le.encode(&format!("{fp}\n"));
        assert_eq!(appended, le);

        // Waiter path swap (attack5 P04/P05): a waiter that
        // opened the original and blocked on its lock must
        // refuse when the path was swapped meanwhile, not
        // silently continue on the swapped-in file.
        #[cfg(unix)]
        {
            let seen = dir.join("waiter.txt");
            let moved = dir.join("waiter-moved.txt");
            std::fs::write(&seen, format!("{fp}\n")).unwrap();
            let holder =
                acquire_seen_lock(seen.to_str().unwrap(), std::time::Duration::from_secs(5))
                    .unwrap();
            let waiter_path = seen.to_str().unwrap().to_string();
            let waiter = std::thread::spawn(move || {
                acquire_seen_lock(&waiter_path, std::time::Duration::from_secs(10))
            });
            std::thread::sleep(std::time::Duration::from_millis(400));
            std::fs::rename(&seen, &moved).unwrap();
            std::fs::write(&seen, b"").unwrap();
            drop(holder);
            let err = waiter.join().unwrap().unwrap_err();
            assert!(err.contains("replaced while waiting"), "{err}");
            assert!(err.contains("battery not emitted"), "{err}");
            assert_eq!(std::fs::read(&seen).unwrap(), b"");
            assert_eq!(std::fs::read(&moved).unwrap(), format!("{fp}\n").as_bytes());
        }

        // Core battery pending rollback: a zero-byte
        // delivery failure on the profile seen-set path
        // rolls the core append back; retry emits and
        // burns exactly the battery's lines.
        {
            struct FailWriter;
            impl std::io::Write for FailWriter {
                fn write(&mut self, _buf: &[u8]) -> std::io::Result<usize> {
                    Err(std::io::Error::from(std::io::ErrorKind::BrokenPipe))
                }
                fn flush(&mut self) -> std::io::Result<()> {
                    Err(std::io::Error::from(std::io::ErrorKind::BrokenPipe))
                }
            }
            let seen = dir.join("core-seen.txt");
            let profile = dir.join("core-profile.json");
            std::fs::write(
                &profile,
                format!(
                    "{{\"families\":[\"symmetry\"],\"sizes\":[5],\"contents\":[\"single\"],\
                     \"symbols\":[\"+\"],\"seed_start\":9223372036854775808,\"count\":2,\
                     \"strict_distinct\":true,\"seen_set_file\":{:?},\"headline\":true}}",
                    seen.to_str().unwrap()
                ),
            )
            .unwrap();
            let core_args = args(&["battery", "--profile", profile.to_str().unwrap()]);
            let mut writer = FailWriter;
            let err = run_to_writer(&core_args, &mut writer).unwrap_err();
            assert!(err.contains("rolled back"), "{err}");
            assert!(
                !seen.exists() || std::fs::read(&seen).unwrap().is_empty(),
                "undelivered core battery burned the seen-set"
            );
            let mut sink: Vec<u8> = Vec::new();
            run_to_writer(&core_args, &mut sink).unwrap();
            assert!(sink.len() > 1000, "core delivery must be complete");
            assert_eq!(std::fs::read_to_string(&seen).unwrap().lines().count(), 2);
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn repair6_d_sink_content_alias_normalize_help_holes_closed() {
        // Red D-ATTACK6 + blind D-REVIEW6 (2026-12-28):
        // sink-device stdout, in-place content change under
        // the lock, stderr-alias refusal pollution,
        // fingerprint normalisation, help/version closed
        // stdout, duplicate-line performance. The fd
        // redirects themselves are pinned black-box in
        // d/repair6_measure.py; here the pure classification,
        // decode/parse/stream search, waiter append shape,
        // and content-commit are pinned in-process. This
        // test fails on the repair5 code (the helpers and
        // behaviours it pins did not exist there).
        let dir = std::env::temp_dir().join(format!("mizan-repair6-d-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        // Sink classification by class, not by name:
        // non-terminal char device and block device and
        // unlinked regular file refuse; terminal, named
        // regular file, pipe/socket (none of the flags)
        // pass.
        assert!(stdout_sink_reason(true, false, false, false, 1).is_some());
        assert!(stdout_sink_reason(true, false, false, true, 1).is_none());
        assert!(stdout_sink_reason(false, true, false, false, 1).is_some());
        assert!(stdout_sink_reason(false, false, true, false, 0).is_some());
        assert!(stdout_sink_reason(false, false, true, false, 1).is_none());
        assert!(stdout_sink_reason(false, false, false, false, 1).is_none());

        // Declared UTF-32LE/BE with and without BOM decode
        // exactly; append encoding round-trips.
        let fp = "0123456789abcdef".repeat(4);
        for (encoding, bom) in [
            (SeenEncoding::Utf32Le, vec![0xff, 0xfe, 0x00, 0x00]),
            (SeenEncoding::Utf32Be, vec![0x00, 0x00, 0xfe, 0xff]),
        ] {
            let body = encoding.encode(&format!("{fp}\n"));
            let parsed = parse_canonical_seen(&body, SeenKind::Extension, true).unwrap();
            assert_eq!(parsed.encoding, encoding);
            assert!(parsed.contains(&fp));
            let mut with_bom = bom;
            with_bom.extend_from_slice(&body);
            assert_eq!(
                parse_canonical_seen(&with_bom, SeenKind::Extension, true)
                    .unwrap()
                    .encoding,
                encoding
            );
        }

        // Former normalisation forms are non-canonical now
        // (repair8): dashed, fullwidth, split, glued,
        // colon-grouped, and garbage-prefixed all refuse
        // explicitly instead of folding or stream-searching.
        let dashed = (0..8)
            .map(|i| &fp[i * 8..(i + 1) * 8])
            .collect::<Vec<_>>()
            .join("-");
        let fullwidth: String = fp
            .chars()
            .map(|c| {
                if c.is_ascii_digit() {
                    char::from_u32(0xff10 + c.to_digit(10).unwrap()).unwrap()
                } else {
                    char::from_u32(0xff41 + (c as u32 - 'a' as u32)).unwrap()
                }
            })
            .collect();
        for text in [
            format!("{dashed}\n"),
            format!("{fullwidth}\n"),
            format!("{}\n{}\n", &fp[..32], &fp[32..]),
            format!("{fp}{}\n", "a".repeat(64)),
            format!("{}:{}\n", &fp[..32], &fp[32..]),
            format!("garbage\n{}\n", "a".repeat(64)),
        ] {
            assert!(
                parse_canonical_seen(text.as_bytes(), SeenKind::Extension, true).is_err(),
                "non-canonical form accepted: {text:?}"
            );
        }

        // Waiter append shape: only complete canonical burn
        // lines in the prior encoding are legitimate across
        // a wait; blank/uppercase/foreign refuse.
        assert!(waiter_append_is_legit(b"", b""));
        assert!(waiter_append_is_legit(b"", format!("{fp}\n").as_bytes()));
        assert!(waiter_append_is_legit(
            fp.as_bytes(),
            format!("\nv1 {fp} {fp} - {fp}\n").as_bytes()
        ));
        assert!(!waiter_append_is_legit(b"", b"foreign\n"));
        assert!(!waiter_append_is_legit(b"", b"error: refusal\n"));
        assert!(!waiter_append_is_legit(b"", b"\n\n"));
        assert!(!waiter_append_is_legit(
            b"",
            format!("{}\n", fp.to_ascii_uppercase()).as_bytes()
        ));

        // Content commit: a writer that zeroes the seen-set
        // in place during delivery turns success into an
        // explicit do-not-re-emit error.
        {
            struct ZeroingWriter {
                seen: std::path::PathBuf,
                sink: Vec<u8>,
                done: bool,
            }
            impl std::io::Write for ZeroingWriter {
                fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
                    if !self.done {
                        self.done = true;
                        std::fs::write(&self.seen, b"").unwrap();
                    }
                    self.sink.extend_from_slice(buf);
                    Ok(buf.len())
                }
                fn flush(&mut self) -> std::io::Result<()> {
                    Ok(())
                }
            }
            let seen = dir.join("zeroed.txt");
            std::fs::write(&seen, format!("{fp}\n")).unwrap();
            let battery = args(&[
                "extension",
                "battery",
                "--name",
                "noise-channel-v4",
                "--count",
                "2",
                "--headline",
                "--seed-start",
                "9223372036854775808",
                "--seen-set-file",
                seen.to_str().unwrap(),
            ]);
            let mut writer = ZeroingWriter {
                seen: seen.clone(),
                sink: Vec::new(),
                done: false,
            };
            let err = run_to_writer(&battery, &mut writer).unwrap_err();
            assert!(err.contains("content changed"), "{err}");
            assert!(err.contains("do not re-emit"), "{err}");
        }

        // Waiter content change: zeroing in place while a
        // waiter blocks on the lock refuses the waiter
        // explicitly instead of emitting over the lost burn.
        #[cfg(unix)]
        {
            let seen = dir.join("waiter-zero.txt");
            std::fs::write(&seen, format!("{fp}\n")).unwrap();
            let holder =
                acquire_seen_lock(seen.to_str().unwrap(), std::time::Duration::from_secs(5))
                    .unwrap();
            let waiter_path = seen.to_str().unwrap().to_string();
            let waiter = std::thread::spawn(move || {
                acquire_seen_lock(&waiter_path, std::time::Duration::from_secs(10))
            });
            std::thread::sleep(std::time::Duration::from_millis(400));
            std::fs::write(&seen, b"").unwrap();
            drop(holder);
            let err = waiter.join().unwrap().unwrap_err();
            assert!(err.contains("content changed while waiting"), "{err}");
            assert!(err.contains("battery not emitted"), "{err}");
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn repair7_d_core_exact_prescan_sink_normalize_holes_closed() {
        // Red D-ATTACK7 + blind D-REVIEW7 (2026-12-28):
        // core prefix-only content check, stderr silencing
        // not before every refusal, sink false-success on
        // non-burning commands, fingerprint forms that
        // re-emitted or blocked honest batteries. Repair8
        // supersedes its fold/prescan parts with the
        // canonical-form and held-error principles; the
        // assertions below pin that supersession. The fd
        // redirects are pinned black-box in
        // d/repair7_measure.py; here the pure helpers are
        // pinned in-process. This test fails on the repair6
        // code (the helpers/behaviours did not exist there).
        let fp = "0123456789abcdef".repeat(4);

        // Former fold/escape forms are non-canonical now
        // (repair8): mathematical, Arabic-Indic, circled,
        // literal escapes, fullwidth dash, emoji comments,
        // and split-by-garbage all refuse explicitly for
        // every secret instead of folding or re-emitting.
        let math_bold: String = fp
            .chars()
            .map(|c| {
                if c.is_ascii_digit() {
                    char::from_u32(0x1d7ce + c.to_digit(10).unwrap()).unwrap()
                } else {
                    char::from_u32(0x1d41a + (c as u32 - 'a' as u32)).unwrap()
                }
            })
            .collect();
        let mut illegal_texts = vec![format!("{math_bold}\n")];
        for digit_base in [0x0660u32, 0x06f0, 0x0966, 0x0e50] {
            illegal_texts.push(format!(
                "{}\n",
                fp.chars()
                    .map(|c| {
                        if c.is_ascii_digit() {
                            char::from_u32(digit_base + c.to_digit(10).unwrap()).unwrap()
                        } else {
                            c
                        }
                    })
                    .collect::<String>()
            ));
        }
        illegal_texts.push(format!(
            "{}\n",
            fp.chars()
                .map(|c| format!("\\u{:04x}", c as u32))
                .collect::<String>()
        ));
        illegal_texts.push(format!(
            "{}\n",
            fp.chars()
                .map(|c| format!("\\U{:08x}", c as u32))
                .collect::<String>()
        ));
        illegal_texts.push(format!(
            "{}\n",
            (0..8)
                .map(|i| &fp[i * 8..(i + 1) * 8])
                .collect::<Vec<_>>()
                .join("\u{ff0d}")
        ));
        illegal_texts.push(format!("{}\nabcd\n{}\n", &fp[..32], &fp[32..]));
        for text in &illegal_texts {
            assert!(
                parse_canonical_seen(text.as_bytes(), SeenKind::Extension, true).is_err(),
                "non-canonical form accepted: {text:?}"
            );
        }
        for encoding in [SeenEncoding::Utf16Le, SeenEncoding::Utf32Le] {
            let body = encoding.encode(&format!("\u{1f600} comment\n{fp}\n"));
            assert!(
                parse_canonical_seen(&body, SeenKind::Extension, true).is_err(),
                "emoji comment accepted in {encoding:?}"
            );
        }

        // Core expected content is exact: prior plus the
        // battery's distinct v1 lines, cross-counted.
        let dir = std::env::temp_dir().join(format!("mizan-repair7-d-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let seen = dir.join("core-seen.txt");
        let prior = format!(
            "v1 {} {} - {}\n",
            "a".repeat(64),
            "b".repeat(64),
            "c".repeat(64)
        );
        std::fs::write(&seen, &prior).unwrap();
        let profile_path = dir.join("prof.json");
        std::fs::write(
            &profile_path,
            format!(
                "{{\"preset\":\"easy\",\"headline\":true,\"seen_set_file\":{},\"seed_start\":9223372036854775808,\"count\":2}}",
                json_str(seen.to_str().unwrap())
            ),
        )
        .unwrap();
        let out = run(&args(&[
            "battery",
            "--profile",
            profile_path.to_str().unwrap(),
        ]))
        .unwrap();
        assert!(out.contains("\"cross_battery_appended\": 2"), "{out:.200}");
        let content = std::fs::read(&seen).unwrap();
        let lines: Vec<&str> = std::str::from_utf8(&content).unwrap().lines().collect();
        assert_eq!(lines.len(), 3);
        assert_eq!(lines[0], prior.trim_end());
        assert!(lines[1..].iter().all(|l| l.starts_with("v1 ")));
        let _ = std::fs::remove_dir_all(&dir);
    }
    #[test]
    fn repair8_d_canonical_held_error_capacity_holes_closed() {
        // Yellow D-FINAL-LOCK (2026-12-28): canonical seen-set
        // form or explicit refusal before burning, early error
        // held until identity/no-seen proof, core capacity
        // worst-case before generation, waiter suffix exact.
        // Fails on repair7 code (helpers/behaviour absent);
        // black-box denominator in d/repair8_measure.py.
        let fp = "0123456789abcdef".repeat(4);
        let t = |c: char| c.to_string().repeat(64);

        // Canonical extension: empty, fp lines, duplicates,
        // v1 lines, mixed, CRLF, unterminated last line.
        let empty = parse_canonical_seen(b"", SeenKind::Extension, true).unwrap();
        assert_eq!(empty.distinct_tokens(), 0);
        assert!(!empty.needs_separator);
        let mixed = format!(
            "{}\r\nv1 {} {} - {}\n{}",
            t('a'),
            t('a'),
            t('b'),
            t('c'),
            t('a')
        );
        let parsed = parse_canonical_seen(mixed.as_bytes(), SeenKind::Extension, true).unwrap();
        assert_eq!(parsed.distinct_tokens(), 3);
        assert!(parsed.contains(&t('b')));
        assert!(!parsed.contains(&fp));
        assert!(parsed.needs_separator);

        // Non-canonical extension forms refuse, naming a line
        // or the encoding: blank, uppercase, junk, grouped,
        // split, comment, extra spaces, tab, glued pair.
        for bad in [
            format!("\n{fp}\n"),
            format!("{}\n", fp.to_ascii_uppercase()),
            format!("junk\n{fp}\n"),
            format!("{} {}\n", &fp[..32], &fp[32..]),
            format!("{}\nabcd\n{}\n", &fp[..32], &fp[32..]),
            format!("{fp} # burned\n"),
            format!(" {fp}\n"),
            format!("{fp} \n"),
            format!("\t{fp}\n"),
            format!("{fp}{fp}\n"),
            format!("v1  {} {} - {}\n", t('a'), t('b'), t('c')),
            format!("v2 {} {} - {}\n", t('a'), t('b'), t('c')),
        ] {
            let err = parse_canonical_seen(bad.as_bytes(), SeenKind::Extension, true).unwrap_err();
            assert!(
                err.contains("line") || err.contains("encoding"),
                "{bad:?}: {err}"
            );
        }

        // Declared encodings only, exact canonical decode:
        // UTF-8 BOM, UTF-16/32 LE/BE with and without BOM.
        for encoding in [
            SeenEncoding::Utf16Le,
            SeenEncoding::Utf16Be,
            SeenEncoding::Utf32Le,
            SeenEncoding::Utf32Be,
        ] {
            let body = encoding.encode(&format!("{fp}\n"));
            let parsed = parse_canonical_seen(&body, SeenKind::Extension, true).unwrap();
            assert_eq!(parsed.encoding, encoding);
            assert_eq!(parsed.distinct_tokens(), 1);
            assert!(parsed.contains(&fp));
        }
        let mut bom16 = vec![0xff, 0xfe];
        bom16.extend_from_slice(&SeenEncoding::Utf16Le.encode(&format!("{fp}\n")));
        assert_eq!(
            parse_canonical_seen(&bom16, SeenKind::Extension, true)
                .unwrap()
                .encoding,
            SeenEncoding::Utf16Le
        );
        let mut bom8 = vec![0xef, 0xbb, 0xbf];
        bom8.extend_from_slice(format!("{fp}\n").as_bytes());
        assert_eq!(
            parse_canonical_seen(&bom8, SeenKind::Extension, true)
                .unwrap()
                .encoding,
            SeenEncoding::Utf8
        );
        // Emoji comment in UTF-16LE is non-canonical, not a
        // tolerated decoration.
        let emoji = SeenEncoding::Utf16Le.encode(&format!("\u{1f600} note\n{fp}\n"));
        assert!(parse_canonical_seen(&emoji, SeenKind::Extension, true).is_err());

        // Core: v1 lines only, UTF-8 without BOM, every line
        // terminated. Extension lines, wide encodings, BOM,
        // and an unterminated last line all refuse.
        let v1 = format!("v1 {} {} - {}\n", t('a'), t('b'), t('c'));
        assert!(parse_canonical_seen(v1.as_bytes(), SeenKind::Core, false).is_ok());
        assert!(parse_canonical_seen(b"", SeenKind::Core, false).is_ok());
        assert!(parse_canonical_seen(format!("{fp}\n").as_bytes(), SeenKind::Core, false).is_err());
        assert!(parse_canonical_seen(v1.trim_end().as_bytes(), SeenKind::Core, false).is_err());
        assert!(
            parse_canonical_seen(&SeenEncoding::Utf16Le.encode(&v1), SeenKind::Core, false)
                .is_err()
        );
        let mut bom_core = vec![0xef, 0xbb, 0xbf];
        bom_core.extend_from_slice(v1.as_bytes());
        assert!(parse_canonical_seen(&bom_core, SeenKind::Core, false).is_err());

        // Waiter suffix: exactly complete canonical burn
        // lines in the prior encoding; blank lines, uppercase,
        // trimming, foreign text, and a wrong encoding refuse.
        assert!(waiter_append_is_legit(b"", b""));
        assert!(waiter_append_is_legit(b"", format!("{fp}\n").as_bytes()));
        assert!(waiter_append_is_legit(
            format!("{fp}\n").as_bytes(),
            format!("v1 {} {} - {}\n", t('a'), t('b'), t('c')).as_bytes()
        ));
        assert!(!waiter_append_is_legit(b"", b"\n\n\n"));
        assert!(!waiter_append_is_legit(
            b"",
            format!("{}\n", fp.to_ascii_uppercase()).as_bytes()
        ));
        assert!(!waiter_append_is_legit(b"", format!(" {fp}\n").as_bytes()));
        assert!(!waiter_append_is_legit(b"", b"foreign\n"));
        assert!(!waiter_append_is_legit(b"", fp.as_bytes()));
        // Separator after an unterminated prior line is the
        // one legitimate leading newline.
        assert!(waiter_append_is_legit(
            fp.as_bytes(),
            format!("\n{}\n", t('a')).as_bytes()
        ));
        assert!(!waiter_append_is_legit(
            format!("{fp}\n").as_bytes(),
            format!("\n{}\n", t('a')).as_bytes()
        ));
        let prior16 = SeenEncoding::Utf16Le.encode(&format!("{fp}\n"));
        assert!(waiter_append_is_legit(
            &prior16,
            &SeenEncoding::Utf16Le.encode(&format!("{}\n", t('a')))
        ));
        assert!(!waiter_append_is_legit(
            &prior16,
            format!("{}\n", t('a')).as_bytes()
        ));
        // Waiter suffix is LF burn lines only, both kinds, in
        // the prior encoding (yellow D-CLOSE-DECISION): any CR
        // in the suffix refuses, while CRLF in the prior stays
        // legal and a v1 LF suffix on the shared file passes.
        assert!(!waiter_append_is_legit(
            b"",
            format!("{}\r\n", t('a')).as_bytes()
        ));
        assert!(!waiter_append_is_legit(
            b"",
            format!("v1 {} {} - {}\r\n", t('a'), t('b'), t('c')).as_bytes()
        ));
        assert!(!waiter_append_is_legit(
            b"",
            format!("{}\n{}\r\n", t('a'), t('b')).as_bytes()
        ));
        assert!(!waiter_append_is_legit(
            &prior16,
            &SeenEncoding::Utf16Le.encode(&format!("{}\r\n", t('a')))
        ));
        assert!(waiter_append_is_legit(
            format!("{}\r\n", t('a')).as_bytes(),
            format!("{}\n", t('b')).as_bytes()
        ));
        // Generation-failure rollback is not the waiter
        // rule (red attack10 R03/R04): a foreign fingerprint
        // or `v1` LF suffix during a failed core generation
        // must not be silently truncated, even though the
        // waiter accepts both on the shared file. Only an
        // unchanged file passes; every other suffix is an
        // explicit may-be-burned refusal and stands.
        let core_prior = format!("v1 {} {} - {}\n", t('a'), t('b'), t('c'));
        assert!(core_gen_failure_unchanged(
            core_prior.as_bytes(),
            core_prior.as_bytes()
        ));
        assert!(!core_gen_failure_unchanged(
            core_prior.as_bytes(),
            format!("{core_prior}{}\n", t('f')).as_bytes()
        ));
        assert!(!core_gen_failure_unchanged(
            core_prior.as_bytes(),
            format!("{core_prior}v1 {} {} - {}\n", t('e'), t('e'), t('e')).as_bytes()
        ));
        assert!(!core_gen_failure_unchanged(
            core_prior.as_bytes(),
            format!("{core_prior}v1 {} {} - {}\r\n", t('e'), t('e'), t('e')).as_bytes()
        ));
        assert!(!core_gen_failure_unchanged(
            core_prior.as_bytes(),
            format!("{core_prior}foreign\n").as_bytes()
        ));
        assert!(!core_gen_failure_unchanged(
            core_prior.as_bytes(),
            &core_prior.as_bytes()[..core_prior.len() - 1]
        ));
        assert!(waiter_append_is_legit(
            core_prior.as_bytes(),
            format!("v1 {} {} - {}\n", t('e'), t('e'), t('e')).as_bytes()
        ));

        // Core capacity worst case: equality passes, one byte
        // over refuses naming capacity, before generation.
        assert!(check_core_seen_capacity(MAX_FILE_BYTES - 2 * 263, 2, "x").is_ok());
        let err = check_core_seen_capacity(MAX_FILE_BYTES - 2 * 263 + 1, 2, "x").unwrap_err();
        assert!(err.contains("capacity"), "{err}");
        assert!(err.contains("before"), "{err}");

        // Held-error gate transitions: held releases only on
        // no-seen or different-identity proof; same identity
        // silences; silenced is terminal.
        assert_eq!(
            gate_transition(StderrGateState::Held, StderrGateEvent::NoSeenFile),
            StderrGateState::Released
        );
        assert_eq!(
            gate_transition(StderrGateState::Held, StderrGateEvent::SeenDifferent),
            StderrGateState::Released
        );
        assert_eq!(
            gate_transition(StderrGateState::Held, StderrGateEvent::SeenSame),
            StderrGateState::Silenced
        );
        assert_eq!(
            gate_transition(StderrGateState::Silenced, StderrGateEvent::NoSeenFile),
            StderrGateState::Silenced
        );
        assert_eq!(
            gate_transition(StderrGateState::Released, StderrGateEvent::SeenSame),
            StderrGateState::Silenced
        );

        // Help declares the canonical form and the held-error
        // effect on an honest regular error file.
        let help = help_text();
        assert!(help.contains("canonical"), "{help}");
        assert!(help.contains("error file empty"), "{help}");

        // In-process: an illegal prior refuses before burning
        // and stays byte-identical; a legal mixed prior counts
        // distinct tokens exactly.
        let dir = std::env::temp_dir().join(format!("mizan-repair8-d-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let battery = |seen: &std::path::Path| {
            args(&[
                "extension",
                "battery",
                "--name",
                "noise-channel-v4",
                "--count",
                "1",
                "--headline",
                "--seed-start",
                "9223372036854775808",
                "--seen-set-file",
                seen.to_str().unwrap(),
            ])
        };
        let illegal = dir.join("illegal.txt");
        std::fs::write(&illegal, format!("junk\n{fp}\n")).unwrap();
        let err = run(&battery(&illegal)).unwrap_err();
        assert!(err.contains("canonical"), "{err}");
        assert_eq!(
            std::fs::read(&illegal).unwrap(),
            format!("junk\n{fp}\n").as_bytes()
        );
        let legal = dir.join("legal.txt");
        std::fs::write(&legal, &mixed).unwrap();
        let out = run(&battery(&legal)).unwrap();
        assert!(out.contains("\"seen_prior\": 3"), "{out:.200}");
        let _ = std::fs::remove_dir_all(&dir);
    }
}
