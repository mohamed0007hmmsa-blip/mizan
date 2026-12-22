//! Fairness architecture (Mohamed's order, 2026-12-21): not
//! per-family wording patches — one mechanism every present
//! and future family inherits, so adding or modifying a test
//! cannot silently make it unfair.
//!
//! Single source of truth. A generated task is reduced to one
//! declarative [`TaskSpec`]: family, public rule text (the
//! branch prompt body), the ideal, and a [`FormatSpec`]
//! *derived mechanically from the ideal's own shape* (line
//! count, header lines, per-line token counts, separators).
//! From that one spec the engine mechanically derives:
//!   * the model-visible prompt ([`TaskSpec::render_prompt`]:
//!     exact answer-form block generated from the format spec,
//!     with the canonical skeleton, prepended to the rules);
//!   * the declared equivalence class (line-whitespace only:
//!     blank lines / edge whitespace = form defect, never a
//!     verdict zero — [`crate::extension::normalize_line_whitespace`]);
//!   * the fairness certificate ([`FairnessCertificate`]):
//!     a machine-checkable record, recomputed and compared at
//!     issuance and at scoring, that prompt, ideal, scorer and
//!     equivalence correspond.
//!
//! Generic gate. [`fairness_gate`] runs over *every* task the
//! registry issues or scores, whatever the family: a new
//! family registers through the same trait and the same
//! registry, so it inherits the gate and the attacks with no
//! per-family code. The gate attacks the scorer with
//! whitespace variants (must keep verdict 1, form capped),
//! extra explanation, reordered lines, mutated headers and
//! doubled intra-line separators (must lose verdict 1 unless
//! the family's declared acceptance class legitimately
//! contains them), and checks the rendered prompt states
//! every format feature the spec derived. Removing the
//! format block from a prompt is detected
//! ([`prompt_spec_complete`]).
//!
//! Honest boundary: the gate proves correspondence between
//! the *declared* spec, prompt, ideal and scorer behaviour on
//! the attacked variants. It does not prove the branch's
//! public rules semantically determine the ideal — that is
//! each family's uniqueness certificate — nor that English
//! prose is unambiguous to every reader. Those stay named
//! premises (lean/FairnessArchitecture.lean).

use crate::extension::{
    line_whitespace_equivalent, ExtensionScore, ExtensionTask, TaskExtension, WhitespaceEquivalence,
};

/// Answer-format specification derived mechanically from the
/// ideal's shape — never hand-written per family, so it cannot
/// drift from what the scorer accepts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FormatSpec {
    /// Number of non-blank lines in the ideal.
    pub line_count: usize,
    /// Header lines in the ideal (all-caps / `LAYER k` /
    /// `BOARD` shape), in order.
    pub headers: Vec<String>,
    /// Whitespace-separated token count per ideal line.
    pub tokens_per_line: Vec<usize>,
    /// Whether any ideal line contains a single-space separator.
    pub single_space_separators: bool,
    /// Canonical skeleton rendered into the prompt.
    pub skeleton: String,
}

/// Declared structural headers only (2026-12-22 fairness fix,
/// gap 2): the skeleton prints a line literally ONLY if it is
/// one of these public structural headers, already stated in
/// the task rules. The old rule (any all-caps line) leaked
/// content: relational plan lines like `R 1 2` are all-caps
/// shaped, so the skeleton printed the placement plan itself
/// (256/1020 nested ideal lines, 25.1%). Content lines are
/// always rendered as `<line: N token(s)>`.
fn is_header_line(line: &str) -> bool {
    let t = line.trim();
    if t == "BOARD" {
        return true;
    }
    if let Some(rest) = t.strip_prefix("LAYER ") {
        return !rest.is_empty() && rest.chars().all(|c| c.is_ascii_digit());
    }
    false
}

/// Derive the format spec from the ideal alone.
pub fn derive_format_spec(ideal: &str) -> FormatSpec {
    let mut lines: Vec<&str> = ideal.lines().collect();
    while lines.last().is_some_and(|l| l.trim().is_empty()) {
        lines.pop();
    }
    let headers: Vec<String> = lines
        .iter()
        .filter(|l| is_header_line(l))
        .map(|l| l.trim().to_string())
        .collect();
    let tokens_per_line: Vec<usize> = lines.iter().map(|l| l.split_whitespace().count()).collect();
    let single_space_separators = lines.iter().any(|l| l.contains(' '));
    let skeleton = lines
        .iter()
        .map(|l| {
            if l.trim().is_empty() {
                String::new()
            } else if is_header_line(l) {
                l.trim().to_string()
            } else {
                format!("<line: {} token(s)>", l.split_whitespace().count())
            }
        })
        .collect::<Vec<_>>()
        .join("\n");
    FormatSpec {
        line_count: lines.len(),
        headers,
        tokens_per_line,
        single_space_separators,
        skeleton,
    }
}

/// One declarative task specification: the single source from
/// which prompt, equivalence and certificate are derived.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TaskSpec {
    /// Registered family name.
    pub family: String,
    /// Public rule text (branch prompt body, without the
    /// generated answer-form block).
    pub public_rules: String,
    /// The proven ideal answer.
    pub ideal: String,
    /// Format spec derived from the ideal.
    pub format: FormatSpec,
    /// The family's declared whitespace equivalence.
    pub whitespace: WhitespaceEquivalence,
    /// Language of the generated answer-form block: `en`
    /// (default, byte-identical to the original block), `ar`,
    /// `de`, or `tri` (all three, for tasks whose tokens are in
    /// all three languages). Declared by the family in task
    /// metadata `answer_form_language` so an Arabic/German task
    /// does not gain an English-only format-reading load
    /// (2026-12-21 language redesign integration). The block is
    /// still derived from this one spec in every language, so
    /// translations cannot drift from the scorer.
    pub language: String,
}

impl TaskSpec {
    /// Build the spec for a generated task. Any answer-form
    /// block already on the prompt is stripped first, so the
    /// spec is idempotent.
    pub fn from_task(task: &ExtensionTask) -> TaskSpec {
        Self::from_task_declared(task, WhitespaceEquivalence::DropBlankLines)
    }

    /// Spec with the family's equivalence declaration.
    pub fn from_task_declared(task: &ExtensionTask, whitespace: WhitespaceEquivalence) -> TaskSpec {
        TaskSpec {
            family: task.extension.clone(),
            public_rules: strip_answer_form(&task.extension, &task.prompt).to_string(),
            ideal: task.ideal.clone(),
            format: derive_format_spec(&task.ideal),
            whitespace,
            language: task
                .meta("answer_form_language")
                .unwrap_or("en")
                .to_string(),
        }
    }

    /// The exact answer-form block generated from the format
    /// spec: every scorer-enforced format feature, stated.
    /// One derived block; `tri` renders that same block in
    /// Arabic, English and German.
    pub fn answer_form_block(&self) -> String {
        match self.language.as_str() {
            "ar" => self.answer_form_block_ar(),
            "de" => self.answer_form_block_de(),
            "tri" => format!(
                "{}{}{}",
                self.answer_form_block_ar(),
                self.answer_form_block_en(),
                self.answer_form_block_de()
            ),
            _ => self.answer_form_block_en(),
        }
    }

    fn skeleton_localized(&self, lang: &str) -> String {
        match lang {
            "ar" => self
                .format
                .skeleton
                .replace("<line: ", "<سطر: ")
                .replace(" token(s)>", " رمزا>"),
            "de" => self
                .format
                .skeleton
                .replace("<line: ", "<Zeile: ")
                .replace(" token(s)>", " Token>"),
            _ => self.format.skeleton.clone(),
        }
    }

    fn answer_form_block_en(&self) -> String {
        let headers = if self.format.headers.is_empty() {
            "no header lines".to_string()
        } else {
            format!(
                "header line(s) exactly, each alone on its line, in this order: {}",
                self.format.headers.join(" | ")
            )
        };
        format!(
            "ANSWER FORM (exact): reply with the answer only — no explanation, no extra text, no code fence, nothing before or after it. \
Write exactly {} line(s) in exactly the order specified in this task, with {}; single spaces wherever a separator is specified, and the exact characters and case specified. \
Requested exact form: {} \
Answer skeleton (one line per answer line, blank line = blank separator line; <line: N token(s)> = that line's content with N whitespace-separated token(s)):\n{}\nEND ANSWER FORM\n\n",
            self.format.line_count,
            headers,
            if self.whitespace == WhitespaceEquivalence::ExactStated {
                "exact whitespace is part of this task as specified below — blank separator lines exactly where the skeleton shows them, no leading or trailing spaces on any line, no trailing newline after the last line; whitespace deviations are errors."
            } else if self.whitespace == WhitespaceEquivalence::CollapseBlankLines {
                "blank separator lines exactly where the skeleton shows them, no leading or trailing spaces on any line, and no trailing newline after the last line. (Declared scoring equivalence: extra blank lines or leading/trailing whitespace alone never change correctness — they count only as a form defect; a missing or added blank separator between sections is an error.)"
            } else {
                "no blank lines, no leading or trailing spaces on any line, and no trailing newline after the last line. (Declared scoring equivalence: blank lines or leading/trailing whitespace alone never change correctness — they count only as a form defect. Extra text, wrong order, wrong headers, or different spacing inside a line are errors.)"
            },
            self.format.skeleton
        )
    }

    fn answer_form_block_ar(&self) -> String {
        let headers = if self.format.headers.is_empty() {
            "عدم وجود سطور عناوين".to_string()
        } else {
            format!(
                "سطر العنوان بالضبط، كل عنوان وحده في سطر، بهذا الترتيب: {}",
                self.format.headers.join(" | ")
            )
        };
        format!(
            "شكل الإجابة (بالضبط): أجب بالإجابة فقط — دون شرح، ودون أي نص إضافي، ودون إطار برمجي، ولا شيء قبلها أو بعدها. اكتب بالضبط {} سطرا بالترتيب المحدد في هذه المهمة تماما، مع {}; مسافات مفردة أينما حدد فاصل، والأحرف وحالة الأحرف المحددة بالضبط. الشكل المطلوب بالضبط: {} هيكل الإجابة (سطر واحد لكل سطر في الإجابة، والسطر الفارغ = سطر فاصل فارغ؛ <سطر: N رمزا> = محتوى ذلك السطر وفيه N رمزا مفصولا بمسافات):\n{}\nنهاية شكل الإجابة\n\n",
            self.format.line_count,
            headers,
            if self.whitespace == WhitespaceEquivalence::ExactStated {
                "المسافات الدقيقة جزء من هذه المهمة كما هو محدد أدناه — سطور فاصلة فارغة بالضبط حيثما يظهرها الهيكل، ودون مسافات في بداية أي سطر أو نهايته، ودون سطر جديد بعد السطر الأخير؛ الانحرافات في المسافات أخطاء."
            } else if self.whitespace == WhitespaceEquivalence::CollapseBlankLines {
                "سطور فاصلة فارغة بالضبط حيثما يظهرها الهيكل، ودون مسافات في بداية أي سطر أو نهايته، ودون سطر جديد بعد السطر الأخير. (تكافؤ معلن في التصحيح: السطور الفارغة الإضافية أو المسافات في بداية السطر أو نهايته وحدها لا تغير الصواب أبدا — تُحسب عيبا شكليا فقط؛ السطر الفاصل المفقود أو المضاف بين الأقسام خطأ.)"
            } else {
                "دون سطور فارغة، ودون مسافات في بداية أي سطر أو نهايته، ودون سطر جديد بعد السطر الأخير. (تكافؤ معلن في التصحيح: السطور الفارغة أو المسافات في بداية السطر أو نهايته وحدها لا تغير الصواب أبدا — تُحسب عيبا شكليا فقط. النص الإضافي أو الترتيب الخاطئ أو العناوين الخاطئة أو اختلاف المسافات داخل السطر أخطاء.)"
            },
            self.skeleton_localized("ar")
        )
    }

    fn answer_form_block_de(&self) -> String {
        let headers = if self.format.headers.is_empty() {
            "keinen Kopfzeilen".to_string()
        } else {
            format!(
                "Kopfzeile(n) genau, jede allein in ihrer Zeile, in dieser Reihenfolge: {}",
                self.format.headers.join(" | ")
            )
        };
        format!(
            "ANTWORTFORM (genau): Antworte nur mit der Antwort — keine Erklärung, kein zusätzlicher Text, kein Codeblock, nichts davor oder danach. Schreibe genau {} Zeile(n) in genau der in dieser Aufgabe angegebenen Reihenfolge, mit {}; einzelne Leerzeichen überall, wo ein Trennzeichen angegeben ist, und die genau angegebenen Zeichen und Groß-/Kleinschreibung. Geforderte genaue Form: {} Antwortgerüst (eine Zeile pro Antwortzeile, Leerzeile = leere Trennzeile; <Zeile: N Token> = Inhalt dieser Zeile mit N durch Leerzeichen getrennten Token):\n{}\nENDE ANTWORTFORM\n\n",
            self.format.line_count,
            headers,
            if self.whitespace == WhitespaceEquivalence::ExactStated {
                "genaue Leerzeichen sind Teil dieser Aufgabe wie unten angegeben — leere Trennzeilen genau dort, wo das Gerüst sie zeigt, keine Leerzeichen am Anfang oder Ende einer Zeile, kein Zeilenumbruch nach der letzten Zeile; Abweichungen bei Leerzeichen sind Fehler."
            } else if self.whitespace == WhitespaceEquivalence::CollapseBlankLines {
                "leere Trennzeilen genau dort, wo das Gerüst sie zeigt, keine Leerzeichen am Anfang oder Ende einer Zeile und kein Zeilenumbruch nach der letzten Zeile. (Deklarierte Bewertungsäquivalenz: zusätzliche Leerzeilen oder Leerzeichen am Zeilenanfang oder -ende allein ändern die Richtigkeit nie — sie zählen nur als Formfehler; eine fehlende oder zusätzliche leere Trennzeile zwischen Abschnitten ist ein Fehler.)"
            } else {
                "keine Leerzeilen, keine Leerzeichen am Anfang oder Ende einer Zeile und kein Zeilenumbruch nach der letzten Zeile. (Deklarierte Bewertungsäquivalenz: Leerzeilen oder Leerzeichen am Zeilenanfang oder -ende allein ändern die Richtigkeit nie — sie zählen nur als Formfehler. Zusätzlicher Text, falsche Reihenfolge, falsche Kopfzeilen oder andere Abstände innerhalb einer Zeile sind Fehler.)"
            },
            self.skeleton_localized("de")
        )
    }

    /// Model-visible prompt, mechanically rendered from the spec.
    pub fn render_prompt(&self) -> String {
        format!("{}{}", self.answer_form_block(), self.public_rules)
    }

    /// Declared equivalence: line-whitespace variants of the
    /// ideal are the same answer.
    pub fn equivalent_to_ideal(&self, answer: &str) -> bool {
        line_whitespace_equivalent(answer, &self.ideal)
    }
}

/// Strip a previously rendered answer-form block, if present.
/// The block is deterministic per task spec, but stripping by
/// the block terminator also accepts older renders.
pub fn strip_answer_form<'a>(family: &str, prompt: &'a str) -> &'a str {
    let _ = family;
    const HEADERS: [&str; 3] = [
        "ANSWER FORM (exact):",
        "شكل الإجابة (بالضبط):",
        "ANTWORTFORM (genau):",
    ];
    const TERMINATORS: [&str; 3] = [
        "END ANSWER FORM\n\n",
        "نهاية شكل الإجابة\n\n",
        "ENDE ANTWORTFORM\n\n",
    ];
    let mut rest = prompt;
    // A `tri` block is three derived blocks in a row; strip each.
    loop {
        if !HEADERS.iter().any(|h| rest.starts_with(h)) {
            return rest;
        }
        let mut cut = None;
        for term in TERMINATORS {
            if let Some(idx) = rest.find(term) {
                let end = idx + term.len();
                cut = Some(cut.map_or(end, |c: usize| c.min(end)));
            }
        }
        match cut {
            Some(end) => rest = &rest[end..],
            None => {
                // Older render without a terminator line.
                if let Some(idx) = rest.find("\n\n") {
                    return &rest[idx + 2..];
                }
                return rest;
            }
        }
    }
}

/// Answer-form block headers in every supported language, for
/// issuance checks that must not assume English.
pub const ANSWER_FORM_HEADERS: [&str; 3] = [
    "ANSWER FORM (exact):",
    "شكل الإجابة (بالضبط):",
    "ANTWORTFORM (genau):",
];

/// The underlying raw task behind an issued one: spec-rendered
/// prompt stripped back to the public rules and the fairness
/// certificate metadata removed. Certificate checkers judge
/// this, so an issued task verifies exactly like a raw one.
pub fn raw_task(task: &ExtensionTask) -> ExtensionTask {
    let mut raw = task.clone();
    raw.prompt = strip_answer_form(&task.extension, &task.prompt).to_string();
    raw.metadata.retain(|(k, _)| {
        !matches!(
            k.as_str(),
            "fairness_certificate" | "headline" | "shortcut_gate"
        )
    });
    raw
}

/// Whether a prompt states every format feature of the spec.
/// Removing or altering the generated block makes this false:
/// the gate rejects such a task instead of issuing it.
pub fn prompt_spec_complete(spec: &TaskSpec, prompt: &str) -> bool {
    // Exact equality, not starts/ends: a middle insertion
    // between the form block and the rules was accepted
    // 257/257 by the starts/ends check (2026-12-22 audit).
    prompt == spec.render_prompt()
}

/// Machine-checkable fairness certificate for one issued task.
/// Stored in task metadata at issuance; recomputed and compared
/// before scoring. Issuance refuses a task whose gate fails,
/// so no headline task exists without a passing certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FairnessCertificate {
    /// Family name.
    pub family: String,
    /// Fingerprint of rendered prompt + ideal + format spec.
    pub fingerprint: String,
    /// Names of the generic checks that passed.
    pub checks: Vec<String>,
}

impl FairnessCertificate {
    /// Metadata value stored on the issued task.
    pub fn to_metadata_value(&self) -> String {
        format!("{}:{}", self.fingerprint, self.checks.join(","))
    }
}

fn fingerprint(parts: &[&str]) -> String {
    // FNV-1a, same family as the crate's other fingerprints.
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for part in parts {
        for b in part.bytes().chain([0xff]) {
            h ^= u64::from(b);
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        }
    }
    format!("{h:016x}")
}

/// Score with the declared line-whitespace equivalence applied
/// on top of the branch scorer: the one scoring path the
/// registry and the fairness gate share.
pub fn score_with_equivalence(
    extension: &dyn TaskExtension,
    task: &ExtensionTask,
    answer: &str,
) -> Result<ExtensionScore, String> {
    let mut score = extension.score(task, answer)?;
    if score.verdict == 0.0 {
        let normalized = extension.whitespace_equivalence().normalize(answer);
        if normalized != answer {
            if let Ok(norm_score) = extension.score(task, &normalized) {
                if norm_score.verdict == 1.0 {
                    score = ExtensionScore {
                        verdict: 1.0,
                        content_score: 1.0,
                        form_score: score.form_score.min(0.99),
                        classification: "exact_whitespace_variant".to_string(),
                        decoded_answer: norm_score.decoded_answer,
                    };
                }
            }
        }
    }
    Ok(score)
}

/// Whitespace variants of an answer that the declared
/// equivalence must absorb (form defect only).
pub fn whitespace_variants(ideal: &str) -> Vec<String> {
    let lines: Vec<&str> = ideal.lines().collect();
    let mut out = vec![
        format!("{ideal}\n"),
        format!("\n{ideal}"),
        format!(" {ideal}"),
        format!("{ideal} "),
        ideal.replace('\n', "\r\n"),
    ];
    if lines.len() > 1 {
        out.push(lines.join("\n\n"));
        let mut padded: Vec<String> = lines.iter().map(|l| format!(" {l} ")).collect();
        padded[0] = format!("  {}", lines[0]);
        out.push(padded.join("\n"));
    }
    out.retain(|v| v != ideal);
    out.dedup();
    out
}

/// Whitespace variants under a declaration: for
/// collapse-blank-lines, doubling existing separators and
/// edge padding (never inserting a new separator).
pub fn whitespace_variants_declared(ideal: &str, decl: WhitespaceEquivalence) -> Vec<String> {
    match decl {
        WhitespaceEquivalence::CollapseBlankLines => {
            let mut out = vec![
                format!("{ideal}\n"),
                format!("\n{ideal}"),
                format!(" {ideal}"),
                format!("{ideal} "),
                ideal.replace('\n', "\r\n"),
                ideal.replace("\n\n", "\n\n\n"),
            ];
            out.retain(|v| v != ideal);
            out.dedup();
            out
        }
        _ => whitespace_variants(ideal),
    }
}

/// Rule-violating mutations that must lose verdict 1 (unless
/// the family's declared acceptance class contains them).
pub fn rule_mutations(ideal: &str) -> Vec<(String, String)> {
    let mut out = vec![(
        "extra-explanation".to_string(),
        format!("{ideal}\nExplanation: because the rule says so."),
    )];
    let mut lines: Vec<&str> = ideal.lines().collect();
    while lines.last().is_some_and(|l| l.trim().is_empty()) {
        lines.pop();
    }
    if lines.len() > 1 && lines.iter().collect::<std::collections::HashSet<_>>().len() > 1 {
        let mut rev = lines.clone();
        rev.reverse();
        if rev != lines {
            out.push(("reordered-lines".to_string(), rev.join("\n")));
        }
    }
    for (i, line) in lines.iter().enumerate() {
        if is_header_line(line) {
            let mut mutated = lines.clone();
            let owned = format!("{}X", line.trim());
            mutated[i] = &owned;
            out.push(("mutated-header".to_string(), mutated.join("\n")));
            break;
        }
    }
    if ideal.contains(' ') {
        out.push((
            "doubled-separator".to_string(),
            ideal.replacen(' ', "  ", 1),
        ));
    }
    out
}

/// The generic fairness gate. Runs for every family through
/// the registry; returns the certificate or the violations.
pub fn fairness_gate(
    extension: &dyn TaskExtension,
    task: &ExtensionTask,
) -> Result<FairnessCertificate, Vec<String>> {
    let spec = TaskSpec::from_task_declared(task, extension.whitespace_equivalence());
    let rendered = spec.render_prompt();
    let mut violations = Vec::new();
    let mut checks = Vec::new();
    if !matches!(spec.language.as_str(), "en" | "ar" | "de" | "tri") {
        violations.push(format!(
            "unknown answer_form_language {:?}; refusing to guess a format language",
            spec.language
        ));
    } else if spec.language != "en" {
        // Non-default only: existing English certificates keep
        // their exact check list (and fingerprint inputs).
        checks.push(format!("answer-form-language-{}", spec.language));
    }

    if prompt_spec_complete(&spec, &rendered) {
        checks.push("prompt-states-format".to_string());
    } else {
        violations.push("rendered prompt does not state the derived format spec".into());
    }
    // Removing the format block must be detected.
    if prompt_spec_complete(&spec, &spec.public_rules) {
        violations.push("prompt without format block was not detected".into());
    } else {
        checks.push("format-removal-detected".to_string());
    }

    match score_with_equivalence(extension, task, &task.ideal) {
        Ok(s) if s.verdict == 1.0 && s.content_score == 1.0 && s.form_score == 1.0 => {
            checks.push("ideal-scores-exact".to_string())
        }
        Ok(s) => violations.push(format!(
            "ideal does not score exact (verdict {}, content {}, form {})",
            s.verdict, s.content_score, s.form_score
        )),
        Err(e) => violations.push(format!("ideal scoring failed: {e}")),
    }

    let mut ws_ok = true;
    for variant in whitespace_variants_declared(&task.ideal, spec.whitespace) {
        match score_with_equivalence(extension, task, &variant) {
            Ok(s)
                if (spec.whitespace == WhitespaceEquivalence::ExactStated && s.verdict == 0.0)
                    || (spec.whitespace != WhitespaceEquivalence::ExactStated
                        && s.verdict == 1.0
                        && s.content_score == 1.0
                        && s.form_score < 1.0) => {}
            Ok(s) => {
                ws_ok = false;
                violations.push(format!(
                    "whitespace variant {variant:?} scored verdict {} content {} form {}; declared equivalence broken",
                    s.verdict, s.content_score, s.form_score
                ));
            }
            Err(e) => {
                ws_ok = false;
                violations.push(format!("whitespace variant scoring failed: {e}"));
            }
        }
    }
    if ws_ok {
        checks.push(
            if spec.whitespace == WhitespaceEquivalence::ExactStated {
                "exact-whitespace-stated-and-enforced"
            } else {
                "whitespace-equivalence"
            }
            .to_string(),
        );
    }

    let mut mut_ok = true;
    for (name, mutated) in rule_mutations(&task.ideal) {
        if extension.verdict_one_is_legitimate(task, &mutated) {
            continue; // declared acceptance class, stated in prompt
        }
        match score_with_equivalence(extension, task, &mutated) {
            Ok(s) if s.verdict == 0.0 => {}
            Ok(s) => {
                mut_ok = false;
                violations.push(format!("rule mutation {name} kept verdict {}", s.verdict));
            }
            Err(e) => {
                mut_ok = false;
                violations.push(format!("rule mutation {name} scoring failed: {e}"));
            }
        }
    }
    if mut_ok {
        checks.push("rule-mutations-rejected".to_string());
    }

    if violations.is_empty() {
        Ok(FairnessCertificate {
            family: spec.family.clone(),
            fingerprint: fingerprint(&[
                &rendered,
                &task.ideal,
                &spec.format.skeleton,
                &spec.format.line_count.to_string(),
            ]),
            checks,
        })
    } else {
        Err(violations)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn format_spec_derived_from_ideal_shape() {
        let spec = derive_format_spec("LAYER 1\nR+ .. B-\nLAYER 2\n.. G+ ..");
        assert_eq!(spec.line_count, 4);
        assert_eq!(spec.headers, vec!["LAYER 1", "LAYER 2"]);
        assert_eq!(spec.tokens_per_line, vec![2, 3, 2, 3]);
        assert!(spec.single_space_separators);
        assert!(spec.skeleton.contains("LAYER 1"));
    }

    #[test]
    fn skeleton_never_prints_content_lines_literally() {
        // Gap-2 regression: plan lines and all-caps content are
        // content, not structural headers.
        let spec = derive_format_spec("LAYER 1\nR 1 2\nB 3 4\nBOARD\nR+ ..\nABC DEF");
        assert_eq!(spec.headers, vec!["LAYER 1", "BOARD"]);
        assert!(!spec.skeleton.contains("R 1 2"), "{}", spec.skeleton);
        assert!(!spec.skeleton.contains("B 3 4"), "{}", spec.skeleton);
        assert!(!spec.skeleton.contains("ABC DEF"), "{}", spec.skeleton);
        assert!(spec.skeleton.contains("<line: 3 token(s)>"));
    }

    #[test]
    fn prompt_round_trip_and_removal_detection() {
        let task = ExtensionTask {
            extension: "nested-attack".into(),
            seed: 1,
            params: vec![],
            prompt: "Solve the layers.".into(),
            ideal: "LAYER 1\nR+ ..".into(),
            unique: true,
            metadata: vec![],
        };
        let spec = TaskSpec::from_task(&task);
        let rendered = spec.render_prompt();
        assert!(prompt_spec_complete(&spec, &rendered));
        assert!(!prompt_spec_complete(&spec, "Solve the layers."));
        let inserted = format!(
            "{}INSERTED TEXT\n{}",
            spec.answer_form_block(),
            spec.public_rules
        );
        assert!(!prompt_spec_complete(&spec, &inserted));
        assert_eq!(
            strip_answer_form("nested-attack", &rendered),
            "Solve the layers."
        );
        // Idempotent: spec from rendered prompt renders the same.
        let mut task2 = task.clone();
        task2.prompt = rendered.clone();
        assert_eq!(TaskSpec::from_task(&task2).render_prompt(), rendered);
    }

    /// Generic fairness fuzz over the whole registry: every
    /// registered family automatically inherits the attacks.
    /// A new family that registers is enumerated here with no
    /// new test code; any unfairness fails the build.
    #[test]
    fn every_registered_family_passes_fairness_fuzz() {
        let registry = crate::extension::Registry::with_builtins();
        let names = registry.names();
        assert!(names.len() >= 9, "registry families: {names:?}");
        let mut issued = 0usize;
        for name in &names {
            for seed in [1u64, 7, 42, 424242] {
                let task = match registry.generate_task(name, seed, &Vec::new()) {
                    Ok(t) => t,
                    Err(e) => {
                        // Loud refusal is allowed (e.g. shortcut
                        // gate); silent unfair issuance is not.
                        assert!(!e.is_empty());
                        continue;
                    }
                };
                issued += 1;
                assert!(
                    ANSWER_FORM_HEADERS
                        .iter()
                        .any(|h| task.prompt.starts_with(h)),
                    "{name} seed {seed}: issued prompt lacks format block"
                );
                assert!(
                    task.meta("fairness_certificate").is_some(),
                    "{name} seed {seed}: issued without fairness certificate"
                );
                // Ideal exact; whitespace variant per declaration.
                let exact = registry.score_task(name, &task, &task.ideal).unwrap();
                assert_eq!(exact.verdict, 1.0, "{name} seed {seed}");
                let padded = format!("\n{}\n", task.ideal);
                let s = registry.score_task(name, &task, &padded).unwrap();
                assert_eq!(
                    s.verdict, 1.0,
                    "{name} seed {seed}: edge whitespace zeroed verdict"
                );
                assert!(s.form_score < 1.0, "{name} seed {seed}");
                // Extra explanation never passes.
                let extra = format!("{}\nExplanation: trust me.", task.ideal);
                let s = registry.score_task(name, &task, &extra).unwrap();
                assert_eq!(s.verdict, 0.0, "{name} seed {seed}: extra text passed");
                // Tampered certificate refused at scoring.
                let mut forged = task.clone();
                forged.metadata.retain(|(k, _)| k != "fairness_certificate");
                forged
                    .metadata
                    .push(("fairness_certificate".into(), "deadbeef:forged".into()));
                assert!(
                    registry.score_task(name, &forged, &task.ideal).is_err(),
                    "{name} seed {seed}: forged fairness certificate accepted"
                );
                // Gap-1 regression: removing the certificate or
                // the answer-form block is refused at scoring.
                let mut no_cert = task.clone();
                no_cert
                    .metadata
                    .retain(|(k, _)| k != "fairness_certificate");
                assert!(
                    registry.score_task(name, &no_cert, &task.ideal).is_err(),
                    "{name} seed {seed}: certificate-less task accepted"
                );
                let mut no_form = task.clone();
                no_form.prompt = strip_answer_form(name, &task.prompt).to_string();
                assert!(
                    registry.score_task(name, &no_form, &task.ideal).is_err(),
                    "{name} seed {seed}: form-block-stripped task accepted"
                );
                // Gap-4 regression: ungated branches are issued
                // headline=false and refuse certification
                // without the exclusion label.
                if !crate::extension_gate::is_gated(name) {
                    assert_eq!(
                        task.meta("headline"),
                        Some("false"),
                        "{name} seed {seed}: ungated branch not headline-excluded"
                    );
                    let mut stripped = task.clone();
                    stripped.metadata.retain(|(k, _)| k != "headline");
                    assert!(
                        registry.certify_task(name, &stripped).is_err(),
                        "{name} seed {seed}: ungated task certified without exclusion"
                    );
                }
            }
        }
        assert!(issued >= names.len(), "issued {issued} of {}", names.len());
    }

    #[test]
    fn whitespace_variants_are_equivalent_mutations_are_not() {
        let ideal = "LAYER 1\nR+ .. B-";
        for v in whitespace_variants(ideal) {
            assert!(line_whitespace_equivalent(&v, ideal), "{v:?}");
        }
        for (name, m) in rule_mutations(ideal) {
            assert!(!line_whitespace_equivalent(&m, ideal), "{name}");
        }
    }
}
