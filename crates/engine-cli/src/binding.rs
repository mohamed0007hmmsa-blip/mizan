//! Executor/scorer battery views, cross-lingual presentation
//! shuffle with secret-seed mapping, and the scorer-file
//! registry the official leaderboard binds to (red/blue
//! 2026-12-26: battery files carried ideal+seed+plain_answer
//! to the executor 200/200; cross-lingual prompts were
//! periodic with period 4680 in seed order and consecutive
//! tasks shared one ideal in triples, so a previous-ideal
//! attacker scored 666/999; self-reported leaderboard rows
//! forged 200/200 even with provenance required).
//!
//! Views (schema_version 3). One generated battery, two
//! files:
//!
//! * **executor view** — what the tested model / runner may
//!   see: `task_ref` (opaque), `family`, `prompt` (and
//!   `prompt_symbol` for core drawing tasks), in presentation
//!   order. No seed, no ideal, no plain answer/question, no
//!   metadata, no params, no slot/order indices, no
//!   description (the canonical description carries TASK/SEED
//!   bookkeeping and ROW lines that *are* the ideal).
//!   [`validate_executor_json`] rejects any file carrying a
//!   forbidden key at any depth, and refuses legacy
//!   schema-2 batteries with an explicit versioned error.
//! * **scorer view** — operator-side: the same `task_ref`s
//!   bound to seed, params, prompt, ideal/ideal_rows and
//!   provenance. Both views carry one `binding_hash` over
//!   the bound fields; editing an ideal in the scorer file
//!   breaks the hash, and the official leaderboard can
//!   cross-check the executor file's hash/refs/prompts
//!   against the scorer file. The hash is tamper-evidence
//!   between the two views, not a signature: an attacker who
//!   can rewrite *both* files (and recompute the hash) is
//!   outside this layer — scorer-file custody stays an
//!   operator duty, stated here rather than implied away.
//!
//! `task_ref` and mapped seeds derive by SHA-256 from the
//! battery secret. Under a headline secret (>= 2^63,
//! supplied out-of-band) neither the seed stream nor the
//! refs are reproducible from the executor file. Under the
//! public diagnostic seed stream they are deterministic and
//! labelled `secret_seed:false` / `headline:false` in both
//! views — the executor file still carries no answer, but
//! secrecy is not claimed for a public stream.
//!
//! Cross-lingual period break. The base
//! `crosslingual-invariance` generator (engine-extensions,
//! outside this module) selects entry `(seed/3) % 1560` and
//! variant `seed % 3`, so `prompt(seed) == prompt(seed+4680)`
//! exactly and consecutive seeds walk ideal-sharing triples.
//! [`generate_crosslingual_battery`] therefore never feeds
//! it consecutive seeds: slot seeds are SHA-256-mapped from
//! the battery secret (slot order carries no seed adjacency
//! and no 4680 period), and presentation order is a
//! deterministic secret-seeded shuffle with a hard
//! no-adjacent-equal-ideal constraint whenever the ideal
//! frequencies allow it (previous-ideal attacker: 0 by
//! construction in that regime). Honest limit: the prompt
//! *space* stays finite (1560 entries x 3 variants = 4680
//! prompts) until the dataset/generator itself grows a
//! generated lexicon; this layer breaks the seed-keyed
//! dictionary and the order leak, not a prompt-keyed
//! memorized table of all 4680 prompts. The branch remains
//! ungated / headline=false for that reason.
//!
//! Backward compatibility. Legacy schema-2 battery files
//! (core, extension wrapper or bare, single-task gen
//! output) remain *scorable*: [`parse_scorer_json`] reads
//! them as scorer registries with synthesized `legacy-…`
//! refs plus unambiguous `<family>:<seed>` aliases. They
//! are refused as executor files (versioned refusal above).
//! Cross-lingual generation for a given seed-start changes
//! task selection versus the pre-2026-12-26 consecutive
//! stream — that is the period break itself; old files stay
//! scorable through the legacy parser, and old vs new
//! cross-lingual batteries are not the same ruler.

use crate::battery::{Battery, EXTRA_FAMILIES};
use crate::leaderboard::{OfficialEntry, OfficialRegistry};
use engine_core::{json_str, sha256_hex};
use engine_extensions::extension::{ExtensionParams, ExtensionTask, Registry};
use engine_text::custom::JsonValue;
use std::collections::{BTreeMap, HashMap, HashSet};

/// Extension whose seed semantics are periodic (see module
/// docs); its batteries are generated through the mapped,
/// shuffled path instead of the consecutive-seed registry
/// battery.
pub const CROSSLINGUAL_EXTENSION: &str = "crosslingual-invariance";

fn hash_fields(domain: &str, fields: &[&[u8]]) -> String {
    let mut data = Vec::new();
    data.extend_from_slice(domain.as_bytes());
    for field in fields {
        data.push(0);
        data.extend_from_slice(&(field.len() as u64).to_be_bytes());
        data.extend_from_slice(field);
    }
    sha256_hex(&data)
}

/// Map one battery slot to a generator seed by SHA-256 over
/// the battery secret. Consecutive slots get unrelated
/// seeds: no seed adjacency, no generator period in slot
/// order. Deterministic in (secret, domain, slot, attempt)
/// so a revealed secret reproduces the stream exactly.
pub fn derive_mapped_seed(secret: u64, domain: &str, slot: u64, attempt: u64) -> u64 {
    let hex = hash_fields(
        "mizan-mapped-seed-v1",
        &[
            domain.as_bytes(),
            &secret.to_be_bytes(),
            &slot.to_be_bytes(),
            &attempt.to_be_bytes(),
        ],
    );
    u64::from_str_radix(&hex[..16], 16).unwrap_or(0)
}

/// Opaque executor-facing task reference. Reveals neither
/// seed nor slot; reproducible only with the secret.
pub fn derive_task_ref(secret: u64, domain: &str, index: u64, prompt: &str) -> String {
    let hex = hash_fields(
        "mizan-task-ref-v1",
        &[
            domain.as_bytes(),
            &secret.to_be_bytes(),
            &index.to_be_bytes(),
            prompt.as_bytes(),
        ],
    );
    format!("t-{}", &hex[..32])
}

/// Deterministic secret-seeded presentation shuffle with a
/// hard no-adjacent-equal-ideal constraint whenever the
/// ideal frequencies permit an arrangement (largest ideal
/// frequency <= (n+1)/2; the classic rearrangement greedy
/// below attains zero adjacency exactly in that regime and
/// minimises adjacency otherwise). Ties break by a
/// secret-derived hash of the item's stable key, then by
/// preferring a different group (e.g. language) than the
/// previous item, so partial prefixes stay mixed. Same
/// secret + same items = same order, byte for byte.
pub fn shuffle_presentation<T>(
    items: Vec<T>,
    secret: u64,
    domain: &str,
    ideal_of: impl Fn(&T) -> &str,
    group_of: impl Fn(&T) -> &str,
    key_of: impl Fn(&T) -> String,
) -> Vec<T> {
    let n = items.len();
    let mut remaining: Vec<usize> = (0..n).collect();
    let hashes: Vec<String> = items
        .iter()
        .map(|item| {
            hash_fields(
                "mizan-presentation-shuffle-v1",
                &[
                    domain.as_bytes(),
                    &secret.to_be_bytes(),
                    key_of(item).as_bytes(),
                ],
            )
        })
        .collect();
    let mut out: Vec<T> = Vec::with_capacity(n);
    // Items are moved out by index; wrap in Option for that.
    let mut slots: Vec<Option<T>> = items.into_iter().map(Some).collect();
    let mut prev_ideal: Option<String> = None;
    let mut prev_group: Option<String> = None;
    while !remaining.is_empty() {
        // Remaining frequency per ideal, for the rearrangement
        // greedy (largest remaining frequency first is what
        // makes zero adjacency attainable whenever feasible).
        let mut freq: HashMap<&str, usize> = HashMap::new();
        for &i in &remaining {
            *freq
                .entry(ideal_of(slots[i].as_ref().expect("remaining slot")))
                .or_insert(0) += 1;
        }
        let eligible: Vec<usize> = remaining
            .iter()
            .copied()
            .filter(|&i| {
                prev_ideal.as_deref() != Some(ideal_of(slots[i].as_ref().expect("remaining slot")))
            })
            .collect();
        let pool = if eligible.is_empty() {
            &remaining
        } else {
            &eligible
        };
        let pick = *pool
            .iter()
            .max_by(|&&a, &&b| {
                let item_a = slots[a].as_ref().expect("remaining slot");
                let item_b = slots[b].as_ref().expect("remaining slot");
                let fa = freq[ideal_of(item_a)];
                let fb = freq[ideal_of(item_b)];
                fa.cmp(&fb)
                    .then_with(|| {
                        let ga = prev_group.as_deref() != Some(group_of(item_a));
                        let gb = prev_group.as_deref() != Some(group_of(item_b));
                        ga.cmp(&gb)
                    })
                    // Smaller hash wins the tie: invert for max_by.
                    .then_with(|| hashes[b].cmp(&hashes[a]))
            })
            .expect("pool non-empty while remaining non-empty");
        remaining.retain(|&i| i != pick);
        let item = slots[pick].take().expect("picked slot present");
        prev_ideal = Some(ideal_of(&item).to_string());
        prev_group = Some(group_of(&item).to_string());
        out.push(item);
    }
    out
}

/// One scorer-side bound task: everything the official
/// leaderboard needs to re-score a reply without trusting
/// any claimed score field.
#[derive(Clone, Debug)]
pub struct ScorerTask {
    /// Opaque reference shared with the executor view.
    pub task_ref: String,
    /// Additional accepted row ids (legacy `<family>:<seed>`).
    pub aliases: Vec<String>,
    /// Family / extension name the row must claim.
    pub family: String,
    /// Extension name when re-scoring regenerates the task.
    pub extension: Option<String>,
    /// Generator seed (scorer-side only).
    pub seed: Option<u64>,
    /// Generator params (scorer-side only).
    pub params: ExtensionParams,
    /// Exact prompt the executor was shown.
    pub prompt: String,
    /// Symbol-format prompt for core drawing tasks.
    pub prompt_symbol: Option<String>,
    /// Text ideal (extension tasks).
    pub ideal: Option<String>,
    /// Grid ideal rows (core drawing tasks).
    pub ideal_rows: Option<Vec<String>>,
    /// Proven-unique flag; official admission requires true.
    pub unique: bool,
    /// Certificate method bound to this task.
    pub certificate_method: String,
    /// Checker id bound to this task.
    pub checker_id: String,
    /// Answer domain bound to this task.
    pub answer_domain: String,
    /// Equivalence bound to this task.
    pub equivalence: String,
}

/// A parsed scorer battery (schema-3 scorer view or legacy
/// schema-2 file read as a scorer registry).
#[derive(Clone, Debug)]
pub struct ScorerBattery {
    /// Headline flag as declared by the file.
    pub headline: bool,
    /// Whether the seed stream was secret-derived.
    pub secret_seed: bool,
    /// Binding hash over the bound fields (schema 3), or a
    /// hash computed over the legacy entries on parse.
    pub binding_hash: String,
    /// Bound tasks in file order.
    pub tasks: Vec<ScorerTask>,
}

fn binding_hash(tasks: &[ScorerTask]) -> String {
    let mut fields: Vec<Vec<u8>> = Vec::new();
    for t in tasks {
        let seed = t.seed.map(|s| s.to_string()).unwrap_or_default();
        let ideal = t
            .ideal
            .clone()
            .unwrap_or_else(|| t.ideal_rows.clone().unwrap_or_default().join("\n"));
        let params = t
            .params
            .iter()
            .map(|(k, v)| format!("{k}={v}"))
            .collect::<Vec<_>>()
            .join("\u{1}");
        for f in [
            t.task_ref.as_str(),
            t.family.as_str(),
            t.extension.as_deref().unwrap_or(""),
            seed.as_str(),
            params.as_str(),
            t.prompt.as_str(),
            ideal.as_str(),
            t.certificate_method.as_str(),
            t.checker_id.as_str(),
            t.answer_domain.as_str(),
            t.equivalence.as_str(),
        ] {
            fields.push(f.as_bytes().to_vec());
        }
    }
    let refs: Vec<&[u8]> = fields.iter().map(|f| f.as_slice()).collect();
    hash_fields("mizan-battery-binding-v1", &refs)
}

/// The two views of one battery, ready to write to two
/// files with different custody.
#[derive(Clone, Debug)]
pub struct BatteryViews {
    /// Executor JSON (schema 3, no seed/ideal/answer).
    pub executor_json: String,
    /// Scorer JSON (schema 3, bound seed/ideal/provenance).
    pub scorer_json: String,
    /// Binding hash carried by both views.
    pub binding_hash: String,
    /// Task refs in presentation order.
    pub task_refs: Vec<String>,
}

fn views_from_tasks(
    tasks: Vec<ScorerTask>,
    headline: bool,
    secret_seed: bool,
    extra_executor: &[(&str, String)],
    extra_scorer: &[(&str, String)],
) -> BatteryViews {
    let hash = binding_hash(&tasks);
    let task_refs: Vec<String> = tasks.iter().map(|t| t.task_ref.clone()).collect();
    let executor_tasks: Vec<String> = tasks
        .iter()
        .map(|t| {
            let symbol = match &t.prompt_symbol {
                Some(s) if !s.is_empty() => format!(", \"prompt_symbol\": {}", json_str(s)),
                _ => String::new(),
            };
            format!(
                "{{\"task_ref\": {}, \"family\": {}, \"prompt\": {}{}}}",
                json_str(&t.task_ref),
                json_str(&t.family),
                json_str(&t.prompt),
                symbol
            )
        })
        .collect();
    let extra: Vec<String> = extra_executor
        .iter()
        .map(|(k, v)| format!(", {}: {}", json_str(k), v))
        .collect();
    let executor_json = format!(
        "{{\"schema_version\": 3, \"view\": \"executor\", \"headline\": {}, \"secret_seed\": {}, \"count\": {}, \"binding_hash\": {}{}, \"tasks\": [{}]}}",
        headline,
        secret_seed,
        tasks.len(),
        json_str(&hash),
        extra.join(""),
        executor_tasks.join(", ")
    );
    let scorer_tasks: Vec<String> = tasks
        .iter()
        .map(|t| {
            let params: Vec<String> = t
                .params
                .iter()
                .map(|(k, v)| format!("{}: {}", json_str(k), json_str(v)))
                .collect();
            let ideal = t.ideal.as_deref().map(json_str).unwrap_or_else(|| "null".into());
            let rows = match &t.ideal_rows {
                Some(rows) => format!(
                    "[{}]",
                    rows.iter().map(|r| json_str(r)).collect::<Vec<_>>().join(", ")
                ),
                None => "null".into(),
            };
            format!(
                "{{\"task_ref\": {}, \"family\": {}, \"extension\": {}, \"seed\": {}, \"params\": {{{}}}, \"prompt\": {}, \"prompt_symbol\": {}, \"ideal\": {}, \"ideal_rows\": {}, \"unique\": {}, \"certificate_method\": {}, \"checker_id\": {}, \"answer_domain\": {}, \"equivalence\": {}}}",
                json_str(&t.task_ref),
                json_str(&t.family),
                t.extension.as_deref().map(json_str).unwrap_or_else(|| "null".into()),
                t.seed.map(|s| s.to_string()).unwrap_or_else(|| "null".into()),
                params.join(", "),
                json_str(&t.prompt),
                t.prompt_symbol.as_deref().map(json_str).unwrap_or_else(|| "null".into()),
                ideal,
                rows,
                t.unique,
                json_str(&t.certificate_method),
                json_str(&t.checker_id),
                json_str(&t.answer_domain),
                json_str(&t.equivalence),
            )
        })
        .collect();
    let extra_scorer_json: Vec<String> = extra_scorer
        .iter()
        .map(|(k, v)| format!(", {}: {}", json_str(k), v))
        .collect();
    let scorer_json = format!(
        "{{\"schema_version\": 3, \"view\": \"scorer\", \"headline\": {}, \"secret_seed\": {}, \"count\": {}, \"binding_hash\": {}{}, \"tasks\": [{}]}}",
        headline,
        secret_seed,
        tasks.len(),
        json_str(&hash),
        extra_scorer_json.join(""),
        scorer_tasks.join(", ")
    );
    BatteryViews {
        executor_json,
        scorer_json,
        binding_hash: hash,
        task_refs,
    }
}

/// Executor + scorer views of a core drawing battery.
/// `secret` is the profile seed-start; `secret_seed` is
/// true only under the headline protocol.
pub fn core_battery_views(battery: &Battery, secret: u64, secret_seed: bool) -> BatteryViews {
    let tasks: Vec<ScorerTask> = battery
        .entries
        .iter()
        .enumerate()
        .map(|(i, e)| ScorerTask {
            task_ref: derive_task_ref(secret, "core-battery", i as u64, &e.prompt),
            aliases: Vec::new(),
            family: e.combo.family.clone(),
            extension: None,
            seed: Some(e.seed),
            params: Vec::new(),
            prompt: e.prompt.clone(),
            prompt_symbol: (!e.prompt_symbol.is_empty()).then(|| e.prompt_symbol.clone()),
            ideal: None,
            ideal_rows: Some(e.ideal_rows.clone()),
            unique: e.unique,
            certificate_method: e.certificate_method.clone(),
            checker_id: "engine-uniqueness-v1".into(),
            answer_domain: "grid-rows".into(),
            equivalence: "exact-ideal".into(),
        })
        .collect();
    views_from_tasks(tasks, battery.headline, secret_seed, &[], &[])
}

/// Executor + scorer views of extension tasks (already in
/// presentation order). Provenance fields mirror
/// `ExtensionTask::to_json` so scorer rows bind to the same
/// certificate route the legacy file would have carried.
pub fn extension_battery_views(
    tasks: &[ExtensionTask],
    secret: u64,
    secret_seed: bool,
    headline: bool,
    extra_executor: &[(&str, String)],
    extra_scorer: &[(&str, String)],
) -> BatteryViews {
    let scorer_tasks: Vec<ScorerTask> = tasks
        .iter()
        .enumerate()
        .map(|(i, t)| {
            let (certificate_method, equivalence) = extension_provenance(t);
            ScorerTask {
                task_ref: derive_task_ref(secret, &t.extension, i as u64, &t.prompt),
                aliases: Vec::new(),
                family: t.extension.clone(),
                extension: Some(t.extension.clone()),
                seed: Some(t.seed),
                params: t.params.clone(),
                prompt: t.prompt.clone(),
                prompt_symbol: None,
                ideal: Some(t.ideal.clone()),
                ideal_rows: None,
                unique: t.unique,
                certificate_method: certificate_method.into(),
                checker_id: if t.unique {
                    "extension-registry-v1".into()
                } else {
                    "none".into()
                },
                answer_domain: "text".into(),
                equivalence: equivalence.into(),
            }
        })
        .collect();
    views_from_tasks(
        scorer_tasks,
        headline,
        secret_seed,
        extra_executor,
        extra_scorer,
    )
}

/// Certificate route / equivalence for an extension task,
/// mirroring `ExtensionTask::to_json` (engine-extensions).
/// Kept beside the scorer view so a bound row claims exactly
/// the route the task was issued under; if the extension
/// layer changes its routes, this mirror must change with
/// it (the official rescore regenerates the task and
/// compares prompt/ideal, so a stale route string fails
/// closed at row-binding time, never silently passes).
fn extension_provenance(task: &ExtensionTask) -> (&'static str, &'static str) {
    if !task.unique {
        ("none", "none")
    } else if task.extension == "noise-distort-letter" {
        (
            "equivalence-class",
            "any-valid-distortion-position-modulo-line-whitespace",
        )
    } else if task.extension == "relational-rules" {
        (
            "relational-certificate",
            "exact-ideal-modulo-line-whitespace",
        )
    } else if task.extension == "mosaic" {
        ("mosaic-certificate", "exact-ideal-modulo-line-whitespace")
    } else if matches!(task.extension.as_str(), "noise-channel" | "mixed-language") {
        ("injective-encoding", "exact-ideal-modulo-line-whitespace")
    } else {
        (
            "extension-certificate",
            "exact-ideal-modulo-line-whitespace",
        )
    }
}

/// A generated cross-lingual battery: tasks in presentation
/// order plus candidate accounting.
#[derive(Clone, Debug)]
pub struct CrosslingualBattery {
    /// Tasks in shuffled presentation order.
    pub tasks: Vec<ExtensionTask>,
    /// Candidate mapped seeds examined (accepted + skipped).
    pub seeds_consumed: usize,
    /// Candidates skipped as duplicate prompts.
    pub seeds_skipped: usize,
}

/// Generate a cross-lingual battery through mapped seeds +
/// presentation shuffle (module docs). Every task still
/// passes the registry's certified generation; distinctness
/// is prompt-distinct (paired variants share one ideal by
/// design). Exhaustion is a loud shortfall, never filling
/// with duplicates. `secret` is the operator seed-start:
/// secrecy holds only when it is a secret large value; the
/// shuffle/period break holds either way, predictability
/// under a public seed-start is labelled by the caller.
pub fn generate_crosslingual_battery(
    registry: &Registry,
    secret: u64,
    count: usize,
    params: &ExtensionParams,
) -> Result<CrosslingualBattery, String> {
    if count == 0 {
        return Err("battery count is zero: an empty battery measures nothing".into());
    }
    if count > 1_000_000 {
        return Err(format!(
            "battery count {count} exceeds the 1000000-task bound; refusing an allocation-sized request"
        ));
    }
    let probe_start = derive_mapped_seed(secret, "crosslingual-validate", 0, 0);
    let report = registry.validate_with_params(CROSSLINGUAL_EXTENSION, probe_start, 8, params)?;
    if !report.valid {
        return Err(format!(
            "extension {CROSSLINGUAL_EXTENSION:?} failed contract validation and cannot enter a battery: {}",
            report.violations.join("; ")
        ));
    }
    let mut tasks: Vec<ExtensionTask> = Vec::with_capacity(count);
    let mut seen_prompts: HashSet<String> = HashSet::new();
    let mut seen_seeds: HashSet<u64> = HashSet::new();
    let (mut seeds_consumed, mut seeds_skipped) = (0usize, 0usize);
    for slot in 0..count {
        let mut accepted = None;
        for attempt in 0..4096u64 {
            let seed = derive_mapped_seed(secret, CROSSLINGUAL_EXTENSION, slot as u64, attempt);
            seeds_consumed += 1;
            if seen_seeds.contains(&seed) {
                seeds_skipped += 1;
                continue;
            }
            let task = registry.generate_task(CROSSLINGUAL_EXTENSION, seed, params)?;
            if seen_prompts.contains(&task.prompt) {
                seeds_skipped += 1;
                continue;
            }
            seen_prompts.insert(task.prompt.clone());
            seen_seeds.insert(seed);
            accepted = Some(task);
            break;
        }
        match accepted {
            Some(task) => tasks.push(task),
            None => {
                return Err(format!(
                    "battery shortfall at slot {slot}: 4096 mapped candidate seeds examined, all duplicate prompts; the cross-lingual task space under these parameters cannot supply {count} pairwise-distinct tasks — vary parameters or reduce count"
                ));
            }
        }
    }
    let tasks = shuffle_presentation(
        tasks,
        secret,
        CROSSLINGUAL_EXTENSION,
        |t| t.ideal.as_str(),
        |t| t.meta("language").unwrap_or(""),
        |t| format!("{}:{}", t.seed, t.prompt),
    );
    Ok(CrosslingualBattery {
        tasks,
        seeds_consumed,
        seeds_skipped,
    })
}

/// Keys that must never appear in an executor file, at any
/// depth. `slot`/`order`/`combo_index` are included: they
/// reveal generation position, which under a known seed
/// stream is seed adjacency by another name.
const FORBIDDEN_EXECUTOR_KEYS: [&str; 24] = [
    "seed",
    "requested_seed",
    "pair_seed",
    "ideal",
    "ideal_rows",
    "plain_answer",
    "plain_question",
    "answer",
    "answer_text",
    "metadata",
    "params",
    "description",
    "pair_id",
    "entry_index",
    "canonical_question",
    "question_ar",
    "question_en",
    "question_de",
    "task_id",
    "slot",
    "order",
    "combo_index",
    "rules",
    "certificate_task",
];

fn reject_forbidden_keys(v: &JsonValue, path: &str) -> Result<(), String> {
    match v {
        JsonValue::Obj(pairs) => {
            let mut seen: Vec<&str> = Vec::new();
            for (k, val) in pairs {
                if seen.contains(&k.as_str()) {
                    return Err(format!("executor view: duplicate JSON key {k:?} at {path}"));
                }
                seen.push(k.as_str());
                if FORBIDDEN_EXECUTOR_KEYS.contains(&k.as_str()) {
                    return Err(format!(
                        "executor view: forbidden key {k:?} at {path}; an executor file must carry no seed, ideal, answer or generation position"
                    ));
                }
                reject_forbidden_keys(val, &format!("{path}.{k}"))?;
            }
            Ok(())
        }
        JsonValue::Arr(items) => {
            for (i, item) in items.iter().enumerate() {
                reject_forbidden_keys(item, &format!("{path}[{i}]"))?;
            }
            Ok(())
        }
        JsonValue::Str(s) => {
            // Canonical-description bookkeeping lines are the
            // ideal in text form; a prompt must never carry
            // them (prompt() never emits them by construction).
            for line in s.lines() {
                let line = line.trim_start();
                if line.starts_with("SEED ") || line.starts_with("TASK ") {
                    return Err(format!(
                        "executor view: string at {path} carries TASK/SEED bookkeeping; refusing"
                    ));
                }
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

/// A validated executor view: refs and prompts in
/// presentation order, for cross-checking against a scorer
/// file before official admission.
#[derive(Clone, Debug)]
pub struct ExecutorView {
    /// Headline flag as declared.
    pub headline: bool,
    /// Whether the seed stream was secret-derived.
    pub secret_seed: bool,
    /// Binding hash declared by the executor file.
    pub binding_hash: String,
    /// (task_ref, family, prompt) in presentation order.
    pub tasks: Vec<(String, String, String)>,
}

/// Validate an executor battery file. Legacy schema-2
/// batteries (which carry seed+ideal by design) are refused
/// with an explicit versioned error: they remain scorable
/// scorer-side, never executor files.
pub fn validate_executor_json(text: &str) -> Result<ExecutorView, String> {
    let v = JsonValue::parse(text).map_err(|e| format!("executor view: bad JSON: {e}"))?;
    let schema = v.get("schema_version").and_then(|x| x.as_i64());
    if schema != Some(3) || v.get("view").and_then(|x| x.as_str()) != Some("executor") {
        return Err(format!(
            "executor view: schema_version {:?} is not a schema-3 executor view; legacy schema-2 battery files carry seed+ideal and are scorer-side only — regenerate with --view executor (schema 3) for the executor, keep the schema-2 file for scoring",
            schema.map(|s| s.to_string()).unwrap_or_else(|| "absent".into())
        ));
    }
    reject_forbidden_keys(&v, "$")?;
    let binding_hash = v
        .get("binding_hash")
        .and_then(|x| x.as_str())
        .filter(|s| !s.is_empty())
        .ok_or("executor view: missing binding_hash")?
        .to_string();
    let tasks_json = match v.get("tasks") {
        Some(JsonValue::Arr(items)) => items.clone(),
        _ => return Err("executor view: tasks must be an array".into()),
    };
    let count = v.get("count").and_then(|x| x.as_i64());
    if count != Some(tasks_json.len() as i64) {
        return Err(format!(
            "executor view: count {count:?} does not match {} tasks",
            tasks_json.len()
        ));
    }
    let mut tasks = Vec::new();
    let mut seen_refs: HashSet<String> = HashSet::new();
    for (i, t) in tasks_json.iter().enumerate() {
        let task_ref = t
            .get("task_ref")
            .and_then(|x| x.as_str())
            .filter(|s| !s.is_empty())
            .ok_or_else(|| format!("executor view: task {i} missing task_ref"))?
            .to_string();
        if !seen_refs.insert(task_ref.clone()) {
            return Err(format!("executor view: duplicate task_ref {task_ref:?}"));
        }
        let family = t
            .get("family")
            .and_then(|x| x.as_str())
            .unwrap_or("")
            .to_string();
        let prompt = t
            .get("prompt")
            .and_then(|x| x.as_str())
            .filter(|s| !s.is_empty())
            .ok_or_else(|| format!("executor view: task {i} missing prompt"))?
            .to_string();
        tasks.push((task_ref, family, prompt));
    }
    Ok(ExecutorView {
        headline: matches!(v.get("headline"), Some(JsonValue::Bool(true))),
        secret_seed: matches!(v.get("secret_seed"), Some(JsonValue::Bool(true))),
        binding_hash,
        tasks,
    })
}

fn str_field(v: &JsonValue, key: &str) -> Option<String> {
    v.get(key).and_then(|x| x.as_str()).map(|s| s.to_string())
}

fn u64_field(v: &JsonValue, key: &str) -> Option<u64> {
    match v.get(key) {
        Some(JsonValue::Int(s)) => s.parse::<u64>().ok(),
        _ => None,
    }
}

fn params_field(v: &JsonValue) -> ExtensionParams {
    match v.get("params") {
        Some(JsonValue::Obj(pairs)) => pairs
            .iter()
            .filter_map(|(k, val)| val.as_str().map(|s| (k.clone(), s.to_string())))
            .collect(),
        _ => Vec::new(),
    }
}

fn legacy_ref(family: &str, seed: Option<u64>, prompt: &str, ideal: &str) -> String {
    let seed = seed.map(|s| s.to_string()).unwrap_or_default();
    let hex = hash_fields(
        "mizan-legacy-task-ref-v1",
        &[
            family.as_bytes(),
            seed.as_bytes(),
            prompt.as_bytes(),
            ideal.as_bytes(),
        ],
    );
    format!("legacy-{}", &hex[..24])
}

fn legacy_aliases(family: &str, seed: Option<u64>) -> Vec<String> {
    match seed {
        Some(seed) => vec![format!("{family}:{seed}")],
        None => Vec::new(),
    }
}

/// Parse a scorer battery file: schema-3 scorer view
/// (binding hash re-verified), or a legacy schema-2 core /
/// extension battery, or a single-task gen object — all
/// read as scorer registries so old files remain scorable.
/// An executor view is refused here (it has no ideals to
/// score against; accepting it would silently score
/// against nothing).
pub fn parse_scorer_json(text: &str) -> Result<ScorerBattery, String> {
    let v = JsonValue::parse(text).map_err(|e| format!("scorer file: bad JSON: {e}"))?;
    if v.get("view").and_then(|x| x.as_str()) == Some("executor") {
        return Err(
            "scorer file: this is a schema-3 executor view (no seed/ideal by design); official scoring needs the scorer view or a legacy schema-2 battery file"
                .into(),
        );
    }
    if v.get("schema_version").and_then(|x| x.as_i64()) == Some(3)
        && v.get("view").and_then(|x| x.as_str()) == Some("scorer")
    {
        return parse_scorer_v3(&v);
    }
    // Legacy extension wrapper: {headline, battery: {...}}.
    if let Some(battery) = v.get("battery") {
        let headline = matches!(v.get("headline"), Some(JsonValue::Bool(true)));
        return parse_legacy_entries(battery, headline);
    }
    parse_legacy_entries(&v, false)
}

fn parse_scorer_v3(v: &JsonValue) -> Result<ScorerBattery, String> {
    let declared_hash = str_field(v, "binding_hash")
        .filter(|s| !s.is_empty())
        .ok_or("scorer file: schema-3 scorer view missing binding_hash")?;
    let tasks_json = match v.get("tasks") {
        Some(JsonValue::Arr(items)) => items.clone(),
        _ => return Err("scorer file: schema-3 scorer view tasks must be an array".into()),
    };
    if v.get("count").and_then(|x| x.as_i64()) != Some(tasks_json.len() as i64) {
        return Err("scorer file: schema-3 count does not match tasks length".into());
    }
    let mut tasks = Vec::new();
    let mut seen_refs: HashSet<String> = HashSet::new();
    for (i, t) in tasks_json.iter().enumerate() {
        let task_ref = str_field(t, "task_ref")
            .filter(|s| !s.is_empty())
            .ok_or_else(|| format!("scorer file: task {i} missing task_ref"))?;
        if !seen_refs.insert(task_ref.clone()) {
            return Err(format!("scorer file: duplicate task_ref {task_ref:?}"));
        }
        let ideal_rows = match t.get("ideal_rows") {
            Some(JsonValue::Arr(rows)) => Some(
                rows.iter()
                    .map(|r| r.as_str().map(|s| s.to_string()))
                    .collect::<Option<Vec<String>>>()
                    .ok_or_else(|| format!("scorer file: task {i} ideal_rows must be strings"))?,
            ),
            _ => None,
        };
        tasks.push(ScorerTask {
            task_ref,
            aliases: Vec::new(),
            family: str_field(t, "family").unwrap_or_default(),
            extension: str_field(t, "extension"),
            seed: u64_field(t, "seed"),
            params: params_field(t),
            prompt: str_field(t, "prompt").unwrap_or_default(),
            prompt_symbol: str_field(t, "prompt_symbol"),
            ideal: str_field(t, "ideal"),
            ideal_rows,
            unique: matches!(t.get("unique"), Some(JsonValue::Bool(true))),
            certificate_method: str_field(t, "certificate_method").unwrap_or_default(),
            checker_id: str_field(t, "checker_id").unwrap_or_default(),
            answer_domain: str_field(t, "answer_domain").unwrap_or_default(),
            equivalence: str_field(t, "equivalence").unwrap_or_default(),
        });
    }
    let computed = binding_hash(&tasks);
    if computed != declared_hash {
        return Err(format!(
            "scorer file: binding_hash mismatch (declared {declared_hash}, recomputed {computed}); the scorer file was edited after issuance — refusing official admission"
        ));
    }
    Ok(ScorerBattery {
        headline: matches!(v.get("headline"), Some(JsonValue::Bool(true))),
        secret_seed: matches!(v.get("secret_seed"), Some(JsonValue::Bool(true))),
        binding_hash: declared_hash,
        tasks,
    })
}

fn parse_legacy_entries(v: &JsonValue, headline: bool) -> Result<ScorerBattery, String> {
    // Single-task objects (extension gen / core gen output).
    let entries: Vec<JsonValue> = match v.get("entries") {
        Some(JsonValue::Arr(items)) => items.clone(),
        _ => vec![v.clone()],
    };
    let battery_extension = str_field(v, "extension");
    let mut tasks = Vec::new();
    for (i, e) in entries.iter().enumerate() {
        let prompt = str_field(e, "prompt").unwrap_or_default();
        if prompt.is_empty() {
            return Err(format!(
                "scorer file: legacy entry {i} has no prompt; not a scorable battery file (schema-3 scorer view or legacy schema-2 battery expected)"
            ));
        }
        let seed = u64_field(e, "seed");
        let ideal_rows = match e.get("ideal_rows") {
            Some(JsonValue::Arr(rows)) => Some(
                rows.iter()
                    .map(|r| r.as_str().map(|s| s.to_string()))
                    .collect::<Option<Vec<String>>>()
                    .ok_or_else(|| {
                        format!("scorer file: legacy entry {i} ideal_rows must be strings")
                    })?,
            ),
            _ => None,
        };
        let ideal = str_field(e, "ideal");
        if ideal.is_none() && ideal_rows.is_none() {
            return Err(format!(
                "scorer file: legacy entry {i} carries neither ideal nor ideal_rows; refusing to build a scorer registry without answers"
            ));
        }
        let extension = str_field(e, "extension").or_else(|| battery_extension.clone());
        let family = str_field(e, "family")
            .or_else(|| extension.clone())
            .unwrap_or_default();
        let ideal_text = ideal
            .clone()
            .unwrap_or_else(|| ideal_rows.clone().unwrap_or_default().join("\n"));
        let extra_family = EXTRA_FAMILIES.contains(&family.as_str());
        let has_rows = ideal_rows.is_some();
        tasks.push(ScorerTask {
            task_ref: legacy_ref(&family, seed, &prompt, &ideal_text),
            aliases: legacy_aliases(&family, seed),
            family,
            extension,
            seed,
            params: params_field(e),
            prompt,
            prompt_symbol: str_field(e, "prompt_symbol").filter(|s| !s.is_empty()),
            ideal,
            ideal_rows,
            unique: matches!(e.get("unique"), Some(JsonValue::Bool(true))),
            certificate_method: str_field(e, "certificate_method").unwrap_or_else(|| {
                if extra_family {
                    "propagation(private-constraints)".into()
                } else {
                    "extension-certificate".into()
                }
            }),
            checker_id: str_field(e, "checker_id").unwrap_or_else(|| {
                if has_rows {
                    "engine-uniqueness-v1".into()
                } else {
                    "extension-registry-v1".into()
                }
            }),
            answer_domain: str_field(e, "answer_domain").unwrap_or_else(|| {
                if has_rows {
                    "grid-rows".into()
                } else {
                    "text".into()
                }
            }),
            equivalence: str_field(e, "equivalence").unwrap_or_else(|| {
                if has_rows {
                    "exact-ideal".into()
                } else {
                    "exact-ideal-modulo-line-whitespace".into()
                }
            }),
        });
    }
    if tasks.is_empty() {
        return Err("scorer file: no tasks; an empty registry admits nothing".into());
    }
    // Duplicate canonical refs (identical family+seed+prompt
    // +ideal twice) make exact-once admission ambiguous.
    let mut seen: HashSet<&str> = HashSet::new();
    for t in &tasks {
        if !seen.insert(t.task_ref.as_str()) {
            return Err(format!(
                "scorer file: duplicate legacy task {} (family {:?} seed {:?}); exact-once admission would be ambiguous — refusing",
                t.task_ref, t.family, t.seed
            ));
        }
    }
    let hash = binding_hash(&tasks);
    Ok(ScorerBattery {
        headline,
        secret_seed: false,
        binding_hash: hash,
        tasks,
    })
}

/// Build the official leaderboard registry from a scorer
/// battery. Every task must be proven-unique and carry a
/// re-score route (extension+seed regeneration, or grid
/// ideal_rows); anything else is a loud refusal, never a
/// silently weaker admission. Aliases resolve only when
/// unambiguous.
pub fn official_registry(scorer: &ScorerBattery) -> Result<OfficialRegistry, String> {
    let mut entries: BTreeMap<String, OfficialEntry> = BTreeMap::new();
    for t in &scorer.tasks {
        if !t.unique {
            return Err(format!(
                "official registry: task {} (family {:?}) is not proven unique; refusing official admission",
                t.task_ref, t.family
            ));
        }
        let has_route = (t.extension.is_some() && t.seed.is_some()) || t.ideal_rows.is_some();
        if !has_route {
            return Err(format!(
                "official registry: task {} (family {:?}) has no re-score route (needs extension+seed or ideal_rows); refusing to admit rows on claimed scores alone",
                t.task_ref, t.family
            ));
        }
        entries.insert(
            t.task_ref.clone(),
            OfficialEntry {
                family: t.family.clone(),
                extension: t.extension.clone(),
                seed: t.seed,
                params: t.params.clone(),
                prompt: t.prompt.clone(),
                ideal: t.ideal.clone(),
                ideal_rows: t.ideal_rows.clone(),
                certificate_method: t.certificate_method.clone(),
                checker_id: t.checker_id.clone(),
                answer_domain: t.answer_domain.clone(),
                equivalence: t.equivalence.clone(),
            },
        );
    }
    if entries.is_empty() {
        return Err("official registry: empty scorer battery admits nothing".into());
    }
    // Aliases: keep only those naming exactly one task and
    // not shadowing a canonical ref.
    let mut alias_counts: HashMap<&str, usize> = HashMap::new();
    for t in &scorer.tasks {
        for a in &t.aliases {
            *alias_counts.entry(a.as_str()).or_insert(0) += 1;
        }
    }
    let mut aliases: BTreeMap<String, String> = BTreeMap::new();
    for t in &scorer.tasks {
        for a in &t.aliases {
            if alias_counts[a.as_str()] == 1 && !entries.contains_key(a) {
                aliases.insert(a.clone(), t.task_ref.clone());
            }
        }
    }
    Ok(OfficialRegistry { entries, aliases })
}

/// Cross-check an executor view against the scorer battery
/// it claims to belong to: same binding hash, same refs,
/// families and prompts in the same presentation order.
/// Any mismatch refuses official admission.
pub fn cross_check_views(executor: &ExecutorView, scorer: &ScorerBattery) -> Result<(), String> {
    if executor.binding_hash != scorer.binding_hash {
        return Err(format!(
            "view cross-check: executor binding_hash {} != scorer binding_hash {}; the executor file and scorer file are not two views of one battery — refusing",
            executor.binding_hash, scorer.binding_hash
        ));
    }
    if executor.tasks.len() != scorer.tasks.len() {
        return Err(format!(
            "view cross-check: executor has {} tasks, scorer has {}; refusing",
            executor.tasks.len(),
            scorer.tasks.len()
        ));
    }
    for (i, ((task_ref, family, prompt), bound)) in
        executor.tasks.iter().zip(&scorer.tasks).enumerate()
    {
        if task_ref != &bound.task_ref || family != &bound.family || prompt != &bound.prompt {
            return Err(format!(
                "view cross-check: task {i} differs between executor and scorer views (ref/family/prompt); refusing"
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const SECRET: u64 = 0x9e37_79b9_7f4a_7c15;

    #[test]
    fn mapped_seeds_deterministic_not_adjacent() {
        let a: Vec<u64> = (0..100)
            .map(|s| derive_mapped_seed(SECRET, CROSSLINGUAL_EXTENSION, s, 0))
            .collect();
        let b: Vec<u64> = (0..100)
            .map(|s| derive_mapped_seed(SECRET, CROSSLINGUAL_EXTENSION, s, 0))
            .collect();
        assert_eq!(a, b, "same secret must reproduce the stream");
        let distinct: HashSet<u64> = a.iter().copied().collect();
        assert_eq!(distinct.len(), 100);
        let adjacent = a.windows(2).filter(|w| w[0].abs_diff(w[1]) <= 1).count();
        println!("mapped-seed adjacent pairs: {adjacent}/99");
        assert_eq!(adjacent, 0, "presentation slots must not be seed-adjacent");
        let other: Vec<u64> = (0..100)
            .map(|s| derive_mapped_seed(SECRET + 1, CROSSLINGUAL_EXTENSION, s, 0))
            .collect();
        assert_ne!(a, other, "different secret, different stream");
    }

    #[test]
    fn crosslingual_period_4680_broken_by_mapping() {
        let registry = Registry::with_builtins();
        // Before: consecutive-seed semantics are exactly
        // periodic with period 4680 (1560 entries x 3).
        let mut before_equal = 0;
        for seed in 0..20u64 {
            let p = registry
                .generate_task(CROSSLINGUAL_EXTENSION, seed, &Vec::new())
                .unwrap()
                .prompt;
            let q = registry
                .generate_task(CROSSLINGUAL_EXTENSION, seed + 4680, &Vec::new())
                .unwrap()
                .prompt;
            if p == q {
                before_equal += 1;
            }
        }
        // After: mapped slot seeds have no 4680 period.
        let mut after_equal = 0;
        for slot in 0..20u64 {
            let s1 = derive_mapped_seed(SECRET, CROSSLINGUAL_EXTENSION, slot, 0);
            let s2 = derive_mapped_seed(SECRET, CROSSLINGUAL_EXTENSION, slot + 4680, 0);
            let p = registry
                .generate_task(CROSSLINGUAL_EXTENSION, s1, &Vec::new())
                .unwrap()
                .prompt;
            let q = registry
                .generate_task(CROSSLINGUAL_EXTENSION, s2, &Vec::new())
                .unwrap()
                .prompt;
            if p == q {
                after_equal += 1;
            }
        }
        println!("period-4680 prompt equality: before {before_equal}/20, after {after_equal}/20");
        assert_eq!(
            before_equal, 20,
            "precondition: old stream is 4680-periodic"
        );
        assert_eq!(after_equal, 0, "mapped stream must break the period");
    }

    #[test]
    fn crosslingual_shuffle_kills_previous_ideal_attack() {
        let registry = Registry::with_builtins();
        // Before: consecutive seeds walk ideal triples.
        let old = registry
            .generate_battery(CROSSLINGUAL_EXTENSION, 1, 99, &Vec::new(), 4096)
            .unwrap();
        let old_hits = old
            .tasks
            .windows(2)
            .filter(|w| w[0].ideal == w[1].ideal)
            .count();
        // After: mapped seeds + shuffled presentation.
        let new = generate_crosslingual_battery(&registry, SECRET, 99, &Vec::new()).unwrap();
        let new_hits = new
            .tasks
            .windows(2)
            .filter(|w| w[0].ideal == w[1].ideal)
            .count();
        println!(
            "previous-ideal attacker: before {old_hits}/98, after {new_hits}/98 \
             (consumed {}, skipped {})",
            new.seeds_consumed, new.seeds_skipped
        );
        assert!(
            old_hits >= 60,
            "precondition: triple leak present, got {old_hits}"
        );
        assert_eq!(new_hits, 0, "no adjacent equal ideal after shuffle");
        // Deterministic under the secret; order is not
        // seed-adjacent.
        let again = generate_crosslingual_battery(&registry, SECRET, 99, &Vec::new()).unwrap();
        assert_eq!(
            new.tasks.iter().map(|t| t.seed).collect::<Vec<_>>(),
            again.tasks.iter().map(|t| t.seed).collect::<Vec<_>>()
        );
        let seed_adjacent = new
            .tasks
            .windows(2)
            .filter(|w| w[0].seed.abs_diff(w[1].seed) <= 1)
            .count();
        assert_eq!(seed_adjacent, 0);
        // Distinct prompts, all certified unique.
        let prompts: HashSet<&str> = new.tasks.iter().map(|t| t.prompt.as_str()).collect();
        assert_eq!(prompts.len(), 99);
        assert!(new.tasks.iter().all(|t| t.unique));
    }

    #[test]
    fn executor_view_carries_no_answer_and_legacy_is_refused() {
        let registry = Registry::with_builtins();
        let battery = generate_crosslingual_battery(&registry, SECRET, 12, &Vec::new()).unwrap();
        let views = extension_battery_views(&battery.tasks, SECRET, true, false, &[], &[]);
        let executor = validate_executor_json(&views.executor_json).unwrap();
        assert_eq!(executor.tasks.len(), 12);
        for forbidden in [
            "\"seed\"",
            "\"ideal\"",
            "plain_answer",
            "plain_question",
            "\"metadata\"",
            "\"params\"",
            "pair_id",
        ] {
            assert!(
                !views.executor_json.contains(forbidden),
                "executor view leaks {forbidden}: {}",
                views.executor_json
            );
        }
        for task in &battery.tasks {
            assert!(
                !views.executor_json.contains(&task.seed.to_string()),
                "executor view leaks a seed value"
            );
        }
        // Scorer view round-trips and cross-checks.
        let scorer = parse_scorer_json(&views.scorer_json).unwrap();
        cross_check_views(&executor, &scorer).unwrap();
        assert_eq!(scorer.tasks.len(), 12);
        assert!(scorer
            .tasks
            .iter()
            .all(|t| t.ideal.is_some() && t.seed.is_some()));
        // Tampered ideal breaks the binding hash.
        let tampered = views.scorer_json.replacen(
            &format!("\"ideal\": {}", json_str(&battery.tasks[0].ideal)),
            "\"ideal\": \"forged\"",
            1,
        );
        assert!(
            parse_scorer_json(&tampered).is_err(),
            "tampered scorer must refuse"
        );
        // Planted answer in an executor file is rejected.
        let planted = views.executor_json.replacen(
            "\"tasks\": [",
            "\"tasks\": [{\"plain_answer\": \"x\"},",
            1,
        );
        assert!(validate_executor_json(&planted).is_err());
        // Legacy schema-2 battery: refused as executor,
        // accepted as scorer (old files remain scorable).
        let legacy = registry
            .generate_battery(CROSSLINGUAL_EXTENSION, 1, 6, &Vec::new(), 4096)
            .unwrap();
        let legacy_json = format!("{{\"headline\": false, \"battery\": {}}}", legacy.to_json());
        let refusal = validate_executor_json(&legacy_json).unwrap_err();
        assert!(refusal.contains("schema-2"), "{refusal}");
        let legacy_scorer = parse_scorer_json(&legacy_json).unwrap();
        assert_eq!(legacy_scorer.tasks.len(), 6);
        assert!(legacy_scorer
            .tasks
            .iter()
            .all(|t| t.aliases.len() == 1 && t.ideal.is_some()));
        let registry_official = official_registry(&legacy_scorer).unwrap();
        assert_eq!(registry_official.entries.len(), 6);
        assert_eq!(registry_official.aliases.len(), 6);
        // Executor view refused as scorer file.
        assert!(parse_scorer_json(&views.executor_json).is_err());
    }

    #[test]
    fn shuffle_adjacency_and_determinism_pure() {
        // Ideal frequencies 3,3,3: zero adjacency feasible.
        let items: Vec<(String, String)> = (0..9)
            .map(|i| (format!("ideal{}", i / 3), format!("item{i}")))
            .collect();
        let shuffled = shuffle_presentation(
            items.clone(),
            SECRET,
            "test",
            |t| t.0.as_str(),
            |_| "",
            |t| t.1.clone(),
        );
        assert_eq!(shuffled.windows(2).filter(|w| w[0].0 == w[1].0).count(), 0);
        let again = shuffle_presentation(
            items,
            SECRET,
            "test",
            |t| t.0.as_str(),
            |_| "",
            |t| t.1.clone(),
        );
        assert_eq!(shuffled, again);
        // Infeasible regime (one ideal dominates): adjacency
        // is minimised, not hidden — 8 of one ideal + 1 other
        // forces at least 6 adjacencies; greedy attains 6.
        let mut skewed: Vec<(String, String)> = (0..8)
            .map(|i| ("same".to_string(), format!("s{i}")))
            .collect();
        skewed.push(("other".to_string(), "o".to_string()));
        let shuffled = shuffle_presentation(
            skewed,
            SECRET,
            "test",
            |t| t.0.as_str(),
            |_| "",
            |t| t.1.clone(),
        );
        assert_eq!(shuffled.windows(2).filter(|w| w[0].0 == w[1].0).count(), 6);
    }
}
