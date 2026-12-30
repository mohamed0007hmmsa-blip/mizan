//! General witness-first task kernel (Mohamed's expanded vision,
//! 2026-12-19).
//!
//! Mizan's core is not a grid, a text format, or any one modality.
//! It is a **certified constructive generation kernel**:
//!
//! 1. sample a latent recipe/world from a seed;
//! 2. construct the witness (ideal solution) *with* the public
//!    task, never by searching the answer space afterwards;
//! 3. emit a compact certificate explaining why the public
//!    constraints force exactly one acceptance class;
//! 4. verify that certificate cheaply — reconstruction,
//!    propagation, injective decoding, invariant checking or
//!    composition of such checks — instead of brute-forcing a
//!    huge image / 3D / Blender / interactive solution space;
//! 5. admit the task to measurement only if every obligation
//!    passes. No certificate, no measurement task, no exceptions.
//!
//! Two production adapters are mounted (BLUE B2, 2026-12-28):
//! `spatial-coupled` and `semantic-transform` are registered in
//! `Registry::with_builtins` as [`SpatialCoupledExtension`] /
//! [`SemanticTransformExtension`], so they issue through the
//! actual registry issuance path (certified generation,
//! fairness gate, `headline=false` — ungated and explicitly
//! headline-excluded; headline pass 0/11, fail 11/11, refused).
//! Images, 3D scenes,
//! Blender scenes, audio, video and interactive traces mount on
//! the same kernel through [`DomainAdapter`]: each adapter owns
//! its canonical representation, renderer/parser, equivalence
//! class and certificate checker; the kernel owns admission,
//! budgets, binding fingerprints and the fixed verdict discipline.
//!
//! Honest boundary: possessing a witness does **not** by itself
//! prove uniqueness, a hash/commitment does not prove uniqueness,
//! and a many-to-one renderer can destroy uniqueness. Those are
//! separate certificate obligations below, and admission rejects
//! a bundle that does not discharge them. Approximate similarity
//! may price relative diagnostics; it never moves the verdict.

use crate::extension::{
    reject_unknown_params, ExtensionParams, ExtensionScore, ExtensionTask, TaskExtension,
};

/// A measurement modality. New modalities are adapters, not a
/// new ruler.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Modality {
    /// Plain or structured text.
    Text,
    /// Two-dimensional symbol/colour grid.
    Grid2d,
    /// Raster or vector image.
    Image,
    /// Three-dimensional scene/mesh/voxel world.
    Scene3d,
    /// A Blender scene, normally exchanged as a canonical scene
    /// description or a restricted deterministic script, never
    /// trusted as opaque `.blend` bytes.
    BlenderScene,
    /// Audio artifact or trace.
    Audio,
    /// Video artifact or frame trace.
    Video,
    /// Interactive environment episode / action trace.
    Interactive,
    /// A future modality named by its adapter manifest.
    Custom(String),
}

impl Modality {
    /// Stable machine name.
    pub fn name(&self) -> &str {
        match self {
            Modality::Text => "text",
            Modality::Grid2d => "grid-2d",
            Modality::Image => "image",
            Modality::Scene3d => "scene-3d",
            Modality::BlenderScene => "blender-scene",
            Modality::Audio => "audio",
            Modality::Video => "video",
            Modality::Interactive => "interactive",
            Modality::Custom(name) => name,
        }
    }
}

/// How a certificate establishes the unique acceptance class
/// without enumerating the answer space.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CertificateKind {
    /// Rebuild the witness deterministically from a recipe whose
    /// every degree of freedom is fixed by the public task.
    Reconstruction,
    /// Deterministic forced propagation pins every component.
    Propagation,
    /// The public encoding is injective with a positional /
    /// structural decoder (noise and separator channels).
    InjectiveEncoding,
    /// A system of stated invariants has the witness as its only
    /// solution in the declared answer domain.
    InvariantSystem,
    /// Canonicalization maps every legitimate representation to
    /// one normal form (e.g. scene graph up to declared rigid
    /// transforms), and that normal form is forced.
    EquivalenceCanonicalization,
    /// Product/sequence/nesting of certified sub-tasks; unique
    /// because every component is unique.
    Composition,
}

impl CertificateKind {
    /// Stable machine name.
    pub fn name(self) -> &'static str {
        match self {
            CertificateKind::Reconstruction => "reconstruction",
            CertificateKind::Propagation => "propagation",
            CertificateKind::InjectiveEncoding => "injective-encoding",
            CertificateKind::InvariantSystem => "invariant-system",
            CertificateKind::EquivalenceCanonicalization => "equivalence-canonicalization",
            CertificateKind::Composition => "composition",
        }
    }
}

/// A byte artifact with a declared media type. Prompts, witnesses
/// and certificates may be text, PNG/SVG, scene JSON, mesh data,
/// a restricted Blender script, or any future canonical form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Artifact {
    /// Media type, e.g. `text/plain`, `image/png`,
    /// `model/gltf+json`, `application/x-mizan-scene+json`.
    pub media_type: String,
    /// Canonical bytes for this artifact.
    pub bytes: Vec<u8>,
}

impl Artifact {
    /// Build an artifact.
    pub fn new(media_type: impl Into<String>, bytes: Vec<u8>) -> Artifact {
        Artifact {
            media_type: media_type.into(),
            bytes,
        }
    }

    /// Build a UTF-8 text artifact.
    pub fn text(text: impl Into<String>) -> Artifact {
        Artifact::new("text/plain; charset=utf-8", text.into().into_bytes())
    }

    /// Deterministic content fingerprint (FNV-1a 64 over media
    /// type and bytes). This binds records together; it is not a
    /// cryptographic commitment and proves no uniqueness.
    pub fn fingerprint(&self) -> String {
        fingerprint_parts(&[self.media_type.as_bytes(), &self.bytes])
    }
}

/// Deterministic FNV-1a fingerprint over length-separated parts.
pub fn fingerprint_parts(parts: &[&[u8]]) -> String {
    let hash = engine_core::fnv1a_of(parts.iter().flat_map(|part| {
        (part.len() as u64)
            .to_le_bytes()
            .into_iter()
            .chain(part.iter().copied())
    }));
    format!("fnv1a64:{hash:016x}")
}

/// Cheap-verification budget. The point of witness-first design
/// is that checking a certificate stays near-linear in the size
/// of the task + witness + certificate, even when the *search*
/// space a brute-force verifier would face is astronomical.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerificationBudget {
    /// Maximum public-task bytes.
    pub max_public_bytes: usize,
    /// Maximum private witness bytes.
    pub max_witness_bytes: usize,
    /// Maximum certificate bytes.
    pub max_certificate_bytes: usize,
    /// Maximum checker steps per input byte (plus a fixed slack).
    pub max_steps_per_byte: usize,
    /// Search over the answer space is never part of admission.
    /// This field exists so an adapter must say so explicitly;
    /// `true` is rejected.
    pub allows_answer_search: bool,
}

impl Default for VerificationBudget {
    fn default() -> Self {
        VerificationBudget {
            max_public_bytes: 64 * 1024 * 1024,
            max_witness_bytes: 64 * 1024 * 1024,
            max_certificate_bytes: 64 * 1024 * 1024,
            max_steps_per_byte: 1024,
            allows_answer_search: false,
        }
    }
}

impl VerificationBudget {
    /// Step ceiling for a bundle of `input_bytes` total bytes.
    pub fn step_ceiling(&self, input_bytes: usize) -> usize {
        input_bytes
            .saturating_mul(self.max_steps_per_byte)
            .saturating_add(4096)
    }
}

/// The public half of a task: everything the tested model may
/// see, plus the declared answer domain and equivalence class.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicTask {
    /// Adapter/family identifier.
    pub family: String,
    /// Modality of prompt and answer.
    pub modality: Modality,
    /// Public prompt artifact (text, image, rendered views, …).
    pub prompt: Artifact,
    /// Declared answer domain, e.g. `svg`, `scene-json-v1`,
    /// `blender-python-restricted-v1`, `grid-rows`.
    pub answer_domain: String,
    /// Declared acceptance equivalence, e.g. `exact`,
    /// `scene-up-to-rigid-transform`, `any-exact-regeneration`.
    /// Exactly one class under this equivalence may pass.
    pub equivalence: String,
}

impl PublicTask {
    /// Fingerprint binding family, modality, prompt, answer
    /// domain and equivalence. A certificate for another prompt
    /// or another equivalence cannot be transplanted silently.
    pub fn fingerprint(&self) -> String {
        fingerprint_parts(&[
            self.family.as_bytes(),
            self.modality.name().as_bytes(),
            self.prompt.fingerprint().as_bytes(),
            self.answer_domain.as_bytes(),
            self.equivalence.as_bytes(),
        ])
    }
}

/// The private half: witness + certificate. Never rendered into
/// the prompt, never shown to the tested model.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrivateBundle {
    /// Ideal witness constructed with the task.
    pub witness: Artifact,
    /// Compact uniqueness certificate.
    pub certificate: Artifact,
    /// Certificate mechanism.
    pub certificate_kind: CertificateKind,
    /// Checker identity and version that must verify it.
    pub checker_id: String,
}

impl PrivateBundle {
    /// Fingerprint binding witness, certificate, mechanism and
    /// checker version.
    pub fn fingerprint(&self) -> String {
        fingerprint_parts(&[
            self.witness.fingerprint().as_bytes(),
            self.certificate.fingerprint().as_bytes(),
            self.certificate_kind.name().as_bytes(),
            self.checker_id.as_bytes(),
        ])
    }
}

/// One generated bundle before admission.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GeneratedBundle {
    /// Public task.
    pub public: PublicTask,
    /// Private witness + certificate.
    pub private: PrivateBundle,
}

/// What an adapter's certificate checker must establish. Every
/// field is an obligation; admission requires all of them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CertificateReport {
    /// The witness satisfies every public constraint.
    pub witness_satisfies: bool,
    /// Public constraints force exactly one acceptance class in
    /// the declared answer domain/equivalence.
    pub uniqueness_proven: bool,
    /// The certificate is bound to this exact public task (not a
    /// transplanted certificate for a similar task).
    pub prompt_bound: bool,
    /// Renderer/parser/encoding does not collapse distinct
    /// acceptance classes into the same public task.
    pub encoding_faithful: bool,
    /// Checker steps actually used (adapter-accounted).
    pub steps: usize,
    /// Whether checking searched the answer space. Must be false.
    pub searched_answer_space: bool,
}

impl CertificateReport {
    /// Compose reports for a product/sequence/nested task: the
    /// composition is certified iff every component is, with
    /// additive cheap-checking cost.
    pub fn compose(reports: &[CertificateReport]) -> CertificateReport {
        CertificateReport {
            witness_satisfies: !reports.is_empty() && reports.iter().all(|r| r.witness_satisfies),
            uniqueness_proven: !reports.is_empty() && reports.iter().all(|r| r.uniqueness_proven),
            prompt_bound: !reports.is_empty() && reports.iter().all(|r| r.prompt_bound),
            encoding_faithful: !reports.is_empty() && reports.iter().all(|r| r.encoding_faithful),
            steps: reports
                .iter()
                .fold(0usize, |acc, r| acc.saturating_add(r.steps)),
            searched_answer_space: reports.iter().any(|r| r.searched_answer_space),
        }
    }
}

/// Score under the fixed ruler: binary verdict plus diagnostics.
/// Diagnostics may be approximate; the verdict may not.
#[derive(Clone, Debug, PartialEq)]
pub struct GeneralScore {
    /// Exactly 0.0 or 1.0.
    pub verdict: f64,
    /// Content diagnostic in `[0, 1]`.
    pub content_score: f64,
    /// Form diagnostic in `[0, 1]`.
    pub form_score: f64,
    /// Named classification for error-pattern analysis.
    pub classification: String,
}

/// A modality/domain adapter mounting on the general kernel.
///
/// Implementors own the hard domain work: latent recipe, witness
/// construction, public rendering, canonical answer form,
/// equivalence, certificate checker and diagnostics. The kernel
/// owns admission discipline, so a new idea (image completion,
/// 3D reconstruction, Blender scene repair, interactive planning)
/// cannot weaken the ruler by accident.
pub trait DomainAdapter: Send + Sync {
    /// Stable adapter identifier.
    fn id(&self) -> &str;

    /// Modality served by this adapter.
    fn modality(&self) -> Modality;

    /// Human-readable uniqueness obligation: why the public
    /// constraints force one acceptance class, and where that is
    /// proven (Lean file / certificate mechanism).
    fn uniqueness_obligation(&self) -> &str;

    /// Verification budget for this adapter.
    fn budget(&self) -> VerificationBudget {
        VerificationBudget::default()
    }

    /// Witness-first generation: sample the latent recipe from
    /// `seed`, construct witness and public task together, and
    /// emit the certificate. Deterministic in seed+params.
    fn generate(&self, seed: u64, params: &ExtensionParams) -> Result<GeneratedBundle, String>;

    /// Cheap certificate verification. Must not search the
    /// answer space; must check witness satisfaction, uniqueness
    /// forcing, prompt binding and encoding faithfulness.
    fn verify_certificate(
        &self,
        public: &PublicTask,
        private: &PrivateBundle,
    ) -> Result<CertificateReport, String>;

    /// Canonicalize a submitted answer artifact into the declared
    /// answer domain's normal form, or reject it loudly.
    fn canonicalize_answer(&self, answer: &Artifact) -> Result<Artifact, String>;

    /// Score a canonicalized answer. Verdict 1 iff it lies in the
    /// unique acceptance class of the witness.
    fn score(
        &self,
        public: &PublicTask,
        private: &PrivateBundle,
        canonical_answer: &Artifact,
    ) -> Result<GeneralScore, String>;
}

/// A task that passed kernel admission. The private bundle stays
/// encapsulated; callers receive the public task and may score
/// through the adapter that certified it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CertifiedTask {
    seed: u64,
    public: PublicTask,
    private: PrivateBundle,
    report: CertificateReport,
    public_fingerprint: String,
    private_fingerprint: String,
}

impl CertifiedTask {
    /// Engine-private seed (bookkeeping only).
    pub fn seed(&self) -> u64 {
        self.seed
    }

    /// Public task shown to the tested model.
    pub fn public(&self) -> &PublicTask {
        &self.public
    }

    /// Certificate report that admitted this task.
    pub fn report(&self) -> CertificateReport {
        self.report
    }

    /// Binding fingerprint of the public task.
    pub fn public_fingerprint(&self) -> &str {
        &self.public_fingerprint
    }

    /// Binding fingerprint of witness+certificate+checker.
    pub fn private_fingerprint(&self) -> &str {
        &self.private_fingerprint
    }

    /// Checker identity/version that verified the certificate.
    pub fn checker_id(&self) -> &str {
        &self.private.checker_id
    }

    /// Certificate mechanism that admitted this task.
    pub fn certificate_kind(&self) -> CertificateKind {
        self.private.certificate_kind
    }

    /// Score an answer artifact through `adapter`, re-checking
    /// that the adapter is the one whose checker certified the
    /// task and that the witness itself scores exactly 1.
    pub fn score(
        &self,
        adapter: &dyn DomainAdapter,
        answer: &Artifact,
    ) -> Result<GeneralScore, String> {
        if adapter.id() != self.public.family || adapter.modality() != self.public.modality {
            return Err(format!(
                "adapter {:?} did not certify task family {:?}; refusing to score",
                adapter.id(),
                self.public.family
            ));
        }
        // Audit 2026-12-20: an oversized answer artifact was
        // handed to the adapter unbounded, and a score could
        // read verdict 0 with content+form both 1.0 (extra ink
        // escaping counting) or verdict 1 without them. The
        // answer budget is the witness budget; the fixed ruler
        // admits exactly one perfect reading, the verdict-1
        // acceptance class.
        let budget = adapter.budget();
        if answer.bytes.len() > budget.max_witness_bytes {
            return Err(format!(
                "answer artifact of {} bytes exceeds the {}-byte witness budget; refusing to score",
                answer.bytes.len(),
                budget.max_witness_bytes
            ));
        }
        let canonical = adapter.canonicalize_answer(answer)?;
        if canonical.bytes.len() > budget.max_witness_bytes {
            return Err(format!(
                "canonicalized answer of {} bytes exceeds the {}-byte witness budget; refusing to score",
                canonical.bytes.len(),
                budget.max_witness_bytes
            ));
        }
        let score = adapter.score(&self.public, &self.private, &canonical)?;
        // Audit 2026-12-20: a verdict-1 canonical answer in a
        // different media type than the witness is not in the
        // declared answer domain, whatever the scorer says. A
        // wrong answer in another media type still scores 0
        // normally (canonicalizers need not relabel rejects).
        if score.verdict == 1.0 && canonical.media_type != self.private.witness.media_type {
            return Err(format!(
                "canonicalized answer media type {:?} does not match witness media type {:?}; refusing a verdict-1 score",
                canonical.media_type, self.private.witness.media_type
            ));
        }
        if answer.bytes.is_empty() && score.verdict == 1.0 {
            return Err("adapter gave verdict 1 to the empty answer; refusing to report it".into());
        }
        let perfect = score.content_score == 1.0 && score.form_score == 1.0;
        if !(score.verdict == 0.0 || score.verdict == 1.0)
            || !score.content_score.is_finite()
            || !(0.0..=1.0).contains(&score.content_score)
            || !score.form_score.is_finite()
            || !(0.0..=1.0).contains(&score.form_score)
            || score.classification.trim().is_empty()
            || (score.verdict == 1.0) != perfect
        {
            return Err(format!("adapter returned an insane score: {score:?}"));
        }
        Ok(score)
    }
}

/// Linear-time substring search (Knuth-Morris-Pratt).
fn contains_bytes(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() {
        return true;
    }
    if needle.len() > haystack.len() {
        return false;
    }
    let mut prefix = vec![0usize; needle.len()];
    let mut len = 0usize;
    for i in 1..needle.len() {
        while len > 0 && needle[i] != needle[len] {
            len = prefix[len - 1];
        }
        if needle[i] == needle[len] {
            len += 1;
        }
        prefix[i] = len;
    }
    let mut matched = 0usize;
    for byte in haystack {
        while matched > 0 && *byte != needle[matched] {
            matched = prefix[matched - 1];
        }
        if *byte == needle[matched] {
            matched += 1;
            if matched == needle.len() {
                return true;
            }
        }
    }
    false
}

/// Admit one generated bundle to measurement, or refuse loudly.
///
/// This is the general form of Mohamed's no-exceptions rule for
/// every future modality: witness-first construction, a compact
/// certificate, cheap non-search verification, prompt binding,
/// faithful encoding, declared equivalence, sane exact scoring —
/// or the task does not exist as a Mizan measurement task.
pub fn admit_generated(
    adapter: &dyn DomainAdapter,
    seed: u64,
    params: &ExtensionParams,
) -> Result<CertifiedTask, String> {
    if adapter.uniqueness_obligation().trim().is_empty() {
        return Err(format!(
            "adapter {:?} states no uniqueness obligation",
            adapter.id()
        ));
    }
    let bundle = adapter.generate(seed, params)?;
    // Audit 2026-12-20: generation was never checked for
    // determinism, so the same seed could certify a different
    // task on every call and seed fairness was unenforceable.
    let again = adapter.generate(seed, params)?;
    if again != bundle {
        return Err(format!(
            "adapter {:?} seed {seed}: generation is not deterministic; regeneration produced a different bundle",
            adapter.id()
        ));
    }
    admit_bundle(adapter, seed, bundle)
}

/// Admit an already-generated bundle (also the tamper/forgery
/// gate for bundles that did not just come from the adapter).
pub fn admit_bundle(
    adapter: &dyn DomainAdapter,
    seed: u64,
    bundle: GeneratedBundle,
) -> Result<CertifiedTask, String> {
    let GeneratedBundle { public, private } = bundle;
    let budget = adapter.budget();
    let mut violations: Vec<String> = Vec::new();

    // Audit 2026-12-20 degenerate identities: blank adapter
    // id/family/media types, a custom modality colliding with
    // a built-in name (identical fingerprint for a different
    // modality), and zero budget fields (empty evidence).
    if adapter.id().trim().is_empty() {
        violations.push("adapter id is empty".into());
    }
    if let Modality::Custom(name) = &public.modality {
        const BUILTIN: [&str; 8] = [
            "text",
            "grid-2d",
            "image",
            "scene-3d",
            "blender-scene",
            "audio",
            "video",
            "interactive",
        ];
        if name.trim().is_empty() || BUILTIN.contains(&name.as_str()) {
            violations.push(format!(
                "custom modality name {name:?} is empty or collides with a built-in modality"
            ));
        }
    }
    for (label, media) in [
        ("prompt", &public.prompt.media_type),
        ("witness", &private.witness.media_type),
        ("certificate", &private.certificate.media_type),
    ] {
        if media.trim().is_empty() {
            violations.push(format!("{label} media type is undeclared"));
        }
    }
    if budget.max_public_bytes == 0
        || budget.max_witness_bytes == 0
        || budget.max_certificate_bytes == 0
        || budget.max_steps_per_byte == 0
    {
        violations.push("verification budget has a zero field; empty evidence".into());
    }
    if public.family != adapter.id() {
        violations.push(format!(
            "task family {:?} does not match adapter {:?}",
            public.family,
            adapter.id()
        ));
    }
    if public.modality != adapter.modality() {
        violations.push(format!(
            "task modality {:?} does not match adapter modality {:?}",
            public.modality.name(),
            adapter.modality().name()
        ));
    }
    if public.prompt.bytes.is_empty() {
        violations.push("public prompt is empty".into());
    }
    if public.answer_domain.trim().is_empty() {
        violations.push("answer domain is undeclared".into());
    }
    if public.equivalence.trim().is_empty() {
        violations.push("acceptance equivalence is undeclared".into());
    }
    if private.witness.bytes.is_empty() {
        violations.push("witness is empty".into());
    }
    if private.certificate.bytes.is_empty() {
        violations.push("certificate is empty".into());
    }
    if private.checker_id.trim().is_empty() {
        violations.push("checker identity/version is undeclared".into());
    }
    if public.prompt.bytes.len() > budget.max_public_bytes {
        violations.push("public task exceeds verification budget".into());
    }
    if private.witness.bytes.len() > budget.max_witness_bytes {
        violations.push("witness exceeds verification budget".into());
    }
    if private.certificate.bytes.len() > budget.max_certificate_bytes {
        violations.push("certificate exceeds verification budget".into());
    }
    if budget.allows_answer_search {
        violations.push(
            "adapter budget allows answer-space search; admission must be cheap and search-free"
                .into(),
        );
    }
    // Audit 2026-12-20: an oversized bundle still ran the
    // leak scan, certificate check and witness scoring before
    // being refused. Budget violations refuse immediately.
    if violations
        .iter()
        .any(|v| v.contains("exceeds verification budget"))
    {
        return Err(format!(
            "adapter {:?} seed {seed}: task refused admission to measurement (witness-first + cheap certificate + unique acceptance class, no exceptions): {}",
            adapter.id(),
            violations.join("; ")
        ));
    }
    // No witness leak into the public prompt (long witnesses
    // only: a short ideal may legitimately occur in a question).
    // Linear KMP scan: the naive windows comparison is
    // quadratic on a large prompt/witness pair.
    if !private.witness.bytes.is_empty() && public.prompt.bytes == private.witness.bytes {
        violations.push("public prompt is exactly the witness".into());
    }
    if private.witness.bytes.len() >= 16
        && contains_bytes(&public.prompt.bytes, &private.witness.bytes)
    {
        violations.push("public prompt contains the witness".into());
    }

    let report = adapter.verify_certificate(&public, &private)?;
    if !report.witness_satisfies {
        violations.push("witness does not satisfy the public constraints".into());
    }
    if !report.uniqueness_proven {
        violations.push(
            "certificate does not prove exactly one acceptance class; a witness alone is not uniqueness"
                .into(),
        );
    }
    if !report.prompt_bound {
        violations.push("certificate is not bound to this exact public task".into());
    }
    if !report.encoding_faithful {
        violations.push(
            "encoding/renderer is not faithful: distinct acceptance classes may collapse".into(),
        );
    }
    if report.searched_answer_space {
        violations.push("certificate checking searched the answer space".into());
    }
    let input_bytes = public
        .prompt
        .bytes
        .len()
        .saturating_add(private.witness.bytes.len())
        .saturating_add(private.certificate.bytes.len());
    if report.steps > budget.step_ceiling(input_bytes) {
        violations.push(format!(
            "certificate checking used {} steps for {input_bytes} input bytes, above the cheap-verification ceiling {}",
            report.steps,
            budget.step_ceiling(input_bytes)
        ));
    }

    // The witness itself, canonicalized, must score exactly 1.
    let witness_canonical = match adapter.canonicalize_answer(&private.witness) {
        Ok(canonical) => {
            if canonical.media_type != private.witness.media_type {
                violations.push(format!(
                    "canonicalized witness media type {:?} does not match witness media type {:?}",
                    canonical.media_type, private.witness.media_type
                ));
            }
            match adapter.score(&public, &private, &canonical) {
                Ok(score)
                    if score.verdict == 1.0
                        && score.content_score == 1.0
                        && score.form_score == 1.0
                        && !score.classification.trim().is_empty() => {}
                Ok(score) => violations.push(format!(
                    "witness scored verdict {} content {} form {}, not exactly 1/1/1",
                    score.verdict, score.content_score, score.form_score
                )),
                Err(e) => violations.push(format!("scoring witness failed: {e}")),
            }
            Some(canonical)
        }
        Err(e) => {
            violations.push(format!("canonicalizing witness failed: {e}"));
            None
        }
    };
    // Audit 2026-12-20: a forged checker (all obligations true)
    // plus a lenient scorer (verdict 1 for everything) was
    // admitted, because admission never probed a negative
    // answer. Empty, prompt-as-answer and extra-ink witness
    // probes must not reach verdict 1 — unless canonicalization
    // maps the probe to the witness's own canonical form, which
    // is exactly what a declared equivalence class means.
    let mut extra_ink = private.witness.bytes.clone();
    extra_ink.extend_from_slice(b"\nEXTRA-INK");
    for (label, probe_bytes) in [
        ("empty", Vec::new()),
        ("prompt", public.prompt.bytes.clone()),
        ("extra-ink witness", extra_ink),
    ] {
        if probe_bytes == private.witness.bytes {
            continue;
        }
        let probe = Artifact::new(private.witness.media_type.clone(), probe_bytes);
        if let Ok(canonical) = adapter.canonicalize_answer(&probe) {
            if witness_canonical.as_ref() == Some(&canonical) {
                continue;
            }
            if let Ok(score) = adapter.score(&public, &private, &canonical) {
                // Perfect readings only: an imperfect lying
                // score (verdict 1 below 1/1, or verdict 0 at
                // 1/1) is already refused at scoring time by
                // `CertifiedTask::score`; what admission must
                // catch is the forged pair whose wrong answers
                // read a clean 1/1/1 that scoring cannot fault.
                if score.verdict == 1.0 && score.content_score == 1.0 && score.form_score == 1.0 {
                    violations.push(format!(
                        "{label} probe scored verdict {} content {} form {}; a non-witness answer must not read perfect",
                        score.verdict, score.content_score, score.form_score
                    ));
                }
            }
        }
    }

    if violations.is_empty() {
        Ok(CertifiedTask {
            seed,
            public_fingerprint: public.fingerprint(),
            private_fingerprint: private.fingerprint(),
            public,
            private,
            report,
        })
    } else {
        Err(format!(
            "adapter {:?} seed {seed}: task refused admission to measurement (witness-first + cheap certificate + unique acceptance class, no exceptions): {}",
            adapter.id(),
            violations.join("; ")
        ))
    }
}

// ---------- Blue B fixed spatial/semantic generators ----------
//
// These two adapters are the fixed generators for the spatial
// and semantic branches on the general kernel: spatial filled
// sets are not an exclusion complement (complement+parity
// fails), and the semantic font is printed mirrored with a
// rot180 answer (copy and memorized canonical table both
// fail). BLUE B2 (2026-12-28) wired them into actual issuance:
// [`SpatialCoupledExtension`] / [`SemanticTransformExtension`]
// below are registered in `Registry::with_builtins`, replacing
// the old spatial/semantic issuance on the extension path
// (the CLI `extension` command, UI and leaderboard all issue
// through that registry). They issue `headline=false` (no
// shortcut-gate baseline class yet and explicitly
// headline-excluded), so wiring earns zero headline credit by
// itself; headline stays pass 0/11, fail 11/11, refused until
// the coordinator's registry/headline decision after red
// re-attack. The old core-battery spatial families and the
// engine-text semantic CLI family live outside B2's reserved
// files and were not removed here; they remain
// headline-refused and must not be read as the branch
// issuance this wiring replaces.

fn blue_b_splitmix(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9E37_79B9_7F4A_7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn grid_transform(bitmap: &[Vec<char>], name: &str) -> Vec<Vec<char>> {
    let (h, w) = (bitmap.len(), bitmap[0].len());
    match name {
        "rot90" => (0..w)
            .map(|r| (0..h).map(|c| bitmap[h - 1 - c][r]).collect())
            .collect(),
        "rot180" => (0..h)
            .map(|r| (0..w).map(|c| bitmap[h - 1 - r][w - 1 - c]).collect())
            .collect(),
        "rot270" => (0..w)
            .map(|r| (0..h).map(|c| bitmap[c][w - 1 - r]).collect())
            .collect(),
        "mirror-left-right" => bitmap
            .iter()
            .map(|row| row.iter().rev().copied().collect())
            .collect(),
        "mirror-top-bottom" => bitmap.iter().rev().cloned().collect(),
        "transpose" => (0..w)
            .map(|r| (0..h).map(|c| bitmap[c][r]).collect())
            .collect(),
        "anti-transpose" => (0..w)
            .map(|r| (0..h).map(|c| bitmap[h - 1 - c][w - 1 - r]).collect())
            .collect(),
        _ => bitmap.to_vec(),
    }
}

/// Map a canonical bitmap (# body, o dots, . empty) to the
/// stated answer symbols.
fn map_grid(bitmap: &[Vec<char>], ink: char, dot: char, empty: char) -> Vec<Vec<char>> {
    bitmap
        .iter()
        .map(|row| {
            row.iter()
                .map(|c| match c {
                    '#' => ink,
                    'o' => dot,
                    _ => empty,
                })
                .collect()
        })
        .collect()
}

/// Blue B4 semantic gate: a candidate is issuable only if
/// the canonical glyph carries body, dot and empty cells
/// (so every stated symbol is necessary; red2 fuzzy/rot180
/// holes rode on no-dot and left-right-symmetric glyphs)
/// and no named variant reproduces the answer grid: every
/// wrong transform of the printed bitmap (copy, mirror-back
/// = memorized canonical table, rot90/rot180/rot270,
/// transpose, anti-transpose; mirror-top-bottom is the
/// honest transform) and every symbol-mapping perturbation
/// (identity symbols, ink/dot, ink/empty, dot/empty swaps).
fn semantic_gate_ok(
    canonical: &[Vec<char>],
    printed: &[Vec<char>],
    answer: &[Vec<char>],
    ink: char,
    dot: char,
    empty: char,
) -> bool {
    let has = |ch: char| canonical.iter().flatten().any(|c| *c == ch);
    if !(has('#') && has('o') && has('.')) {
        return false;
    }
    let witness = map_grid(answer, ink, dot, empty);
    for name in [
        "identity",
        "mirror-left-right",
        "rot90",
        "rot180",
        "rot270",
        "transpose",
        "anti-transpose",
    ] {
        if map_grid(&grid_transform(printed, name), ink, dot, empty) == witness {
            return false;
        }
    }
    for (i2, d2, e2) in [
        ('#', 'o', '.'),
        (dot, ink, empty),
        (empty, dot, ink),
        (ink, empty, dot),
    ] {
        if map_grid(answer, i2, d2, e2) == witness {
            return false;
        }
    }
    true
}

fn grid_text(grid: &[Vec<char>]) -> String {
    grid.iter()
        .map(|row| row.iter().collect::<String>())
        .collect::<Vec<_>>()
        .join("\n")
}

/// Semantic fixed generator: fresh font printed mirrored,
/// answer is rot180 of the canonical glyph with stated symbol
/// mapping. Copy-printed and memorized-table both fail.
pub struct SemanticTransformAdapter;

impl SemanticTransformAdapter {
    fn build(&self, seed: u64) -> Result<GeneratedBundle, String> {
        let letters: Vec<&'static str> = engine_text::semantic::glyph_chars()
            .into_iter()
            .filter(|letter| !letter.contains('"') && !letter.contains('\\'))
            .filter(|letter| {
                // Blue B4: body, dot and empty cells all
                // present, so every stated symbol is
                // necessary (no-dot glyphs left the dot
                // symbol inert and fed the fuzzy memorizer).
                engine_text::semantic::glyph_rows(letter)
                    .map(|rows| {
                        let has = |ch: char| rows.iter().any(|r| r.contains(ch));
                        has('#') && has('o') && has('.')
                    })
                    .unwrap_or(false)
            })
            .collect();
        // Wide disjoint symbol pools (blue B4): printable
        // ASCII except quotes/backslash, partitioned into
        // three pools of ~30. The old 12x10x8 pools left the
        // prompt space small enough that a fuzzy
        // nearest-neighbour memorizer solved 26/200 held-out
        // (red2; 36/400 on the B4 fresh base); ~30^3 symbol
        // triples over the dotted-letter pool make prompt
        // collisions and fuzzy symbol matches negligible.
        let pool: Vec<char> = (33u8..=126)
            .map(|b| b as char)
            .filter(|c| !matches!(c, '"' | '\'' | '\\'))
            .collect();
        let inks: Vec<char> = pool
            .iter()
            .copied()
            .filter(|c| (*c as usize) % 3 == 0)
            .collect();
        let dots: Vec<char> = pool
            .iter()
            .copied()
            .filter(|c| (*c as usize) % 3 == 1)
            .collect();
        let empties: Vec<char> = pool
            .iter()
            .copied()
            .filter(|c| (*c as usize) % 3 == 2)
            .collect();
        let ink = inks[(blue_b_splitmix(seed ^ 0x1) % inks.len() as u64) as usize];
        let dot = dots[(blue_b_splitmix(seed ^ 0x2) % dots.len() as u64) as usize];
        let mut empty_idx = (blue_b_splitmix(seed ^ 0x3) % empties.len() as u64) as usize;
        // The identity symbol triple would let the
        // identity-symbols variant reproduce every answer;
        // advance deterministically instead of refusing.
        if (ink, dot, empties[empty_idx]) == ('#', 'o', '.') {
            empty_idx = (empty_idx + 1) % empties.len();
        }
        let empty = empties[empty_idx];
        let start = (blue_b_splitmix(seed ^ 0x4) % letters.len() as u64) as usize;
        for i in 0..letters.len() {
            let letter = letters[(start + i) % letters.len()];
            let rows = engine_text::semantic::glyph_rows(letter)?;
            let canonical: Vec<Vec<char>> = rows.iter().map(|r| r.chars().collect()).collect();
            let printed = grid_transform(&canonical, "mirror-left-right");
            let answer_bitmap = grid_transform(&canonical, "rot180");
            // Gate-refuse letters any named variant
            // reproduces (blue B4; the old gate checked only
            // copy/table, so rot180-of-printed solved every
            // left-right-symmetric glyph: 36/200 red2).
            if !semantic_gate_ok(&canonical, &printed, &answer_bitmap, ink, dot, empty) {
                continue;
            }
            let witness_grid = map_grid(&answer_bitmap, ink, dot, empty);
            let (h, w) = (witness_grid.len(), witness_grid[0].len());
            let prompt = format!(
                "SEMANTIC TRANSFORM TASK\nLetter: {letter:?}\nPrinted fresh-font bitmap (mirror-left-right of the canonical glyph; # body, o dots, . empty) is:\n{}\nAnswer: draw rot180 of the canonical glyph (equivalently mirror-top-bottom of the printed bitmap), using {ink:?} for the letter body, {dot:?} for its dots (if any), {empty:?} for empty cells. Write exactly {h} lines of {w} characters, nothing else.",
                grid_text(&printed)
            );
            return Ok(GeneratedBundle {
                public: PublicTask {
                    family: self.id().into(),
                    modality: self.modality(),
                    prompt: Artifact::text(prompt),
                    answer_domain: "grid-rows".into(),
                    equivalence: "exact".into(),
                },
                private: PrivateBundle {
                    witness: Artifact::text(grid_text(&witness_grid)),
                    certificate: Artifact::text(format!(
                        "reconstruct: letter={letter} printed=mirror-left-right answer=rot180 ink={ink} dot={dot} empty={empty}"
                    )),
                    certificate_kind: CertificateKind::Reconstruction,
                    checker_id: "semantic-transform-checker-v1".into(),
                },
            });
        }
        Err("semantic gate refusal: no dotted letter is variant-resistant".into())
    }
}

impl DomainAdapter for SemanticTransformAdapter {
    fn id(&self) -> &str {
        "semantic-transform"
    }
    fn modality(&self) -> Modality {
        Modality::Grid2d
    }
    fn uniqueness_obligation(&self) -> &str {
        "printed mirrored bitmap plus stated rot180 transform and symbol mapping fix every answer cell; reconstruction certificate rebuilds the unique grid; only glyphs carrying body, dot and empty cells are issued, and letters any wrong transform of the printed bitmap (copy, mirror-back/table, rot90/rot180/rot270, transpose, anti-transpose) or symbol-mapping perturbation (identity, swaps) reproduces are gate-refused"
    }
    fn generate(&self, seed: u64, _params: &ExtensionParams) -> Result<GeneratedBundle, String> {
        self.build(seed)
    }
    fn verify_certificate(
        &self,
        public: &PublicTask,
        private: &PrivateBundle,
    ) -> Result<CertificateReport, String> {
        let cert = String::from_utf8_lossy(&private.certificate.bytes).to_string();
        let field = |key: &str| -> Option<String> {
            cert.split_whitespace()
                .find_map(|tok| tok.strip_prefix(&format!("{key}=")).map(str::to_string))
        };
        let (Some(letter), Some(ink), Some(dot), Some(empty)) =
            (field("letter"), field("ink"), field("dot"), field("empty"))
        else {
            return Ok(CertificateReport {
                witness_satisfies: false,
                uniqueness_proven: false,
                prompt_bound: false,
                encoding_faithful: false,
                steps: 1,
                searched_answer_space: false,
            });
        };
        let rows = engine_text::semantic::glyph_rows(&letter)?;
        let canonical: Vec<Vec<char>> = rows.iter().map(|r| r.chars().collect()).collect();
        let printed = grid_transform(&canonical, "mirror-left-right");
        let answer_bitmap = grid_transform(&canonical, "rot180");
        let (ink, dot, empty) = (
            ink.chars().next().unwrap_or('#'),
            dot.chars().next().unwrap_or('o'),
            empty.chars().next().unwrap_or('.'),
        );
        let witness_grid = map_grid(&answer_bitmap, ink, dot, empty);
        let prompt = String::from_utf8_lossy(&public.prompt.bytes).to_string();
        Ok(CertificateReport {
            witness_satisfies: private.witness.bytes == grid_text(&witness_grid).into_bytes(),
            uniqueness_proven: semantic_gate_ok(
                &canonical,
                &printed,
                &answer_bitmap,
                ink,
                dot,
                empty,
            ),
            prompt_bound: prompt.contains(&grid_text(&printed))
                && prompt.contains(&format!("Letter: {letter:?}")),
            encoding_faithful: true,
            steps: public.prompt.bytes.len() + private.witness.bytes.len(),
            searched_answer_space: false,
        })
    }
    fn canonicalize_answer(&self, answer: &Artifact) -> Result<Artifact, String> {
        Ok(answer.clone())
    }
    fn score(
        &self,
        _public: &PublicTask,
        private: &PrivateBundle,
        canonical_answer: &Artifact,
    ) -> Result<GeneralScore, String> {
        let exact = canonical_answer.bytes == private.witness.bytes;
        Ok(GeneralScore {
            verdict: if exact { 1.0 } else { 0.0 },
            content_score: if exact { 1.0 } else { 0.0 },
            form_score: if exact { 1.0 } else { 0.0 },
            classification: if exact { "exact" } else { "wrong_grid" }.into(),
        })
    }
}

// Spatial fixed generator: filled set by a stated coupled
// formula, symmetrized across the main diagonal, two parity
// tokens. Exclusions/givens are stated subsets only, so the
// filled set is not the exclusion complement.

/// Root B atomic-glyph codebook (yellow lock
/// RootB-yellow-3-retry1, 2026-12-29, Option B): one fixed
/// ordered string of 960 glyphs, shared by spatial,
/// relational and nested issuance, presented in 48 lines of
/// 20 glyphs separated by single spaces, with no digit label
/// per glyph, line or block and no row-band grouping. A glyph
/// at position p (counting from 0) stands for
/// value = BASE + STEP*p with branch-fixed BASE/STEP; no
/// per-parameter decimal value or position is printed in
/// digits anywhere in the prompt, and there is no
/// glyph=value table (lock F1). Glyphs are Yi syllables
/// (single Unicode codepoints, category Lo, NFC-stable,
/// distinct, not ASCII letters/digits, not
/// whitespace/combining/bidi, distinct from grid tokens,
/// palette letters and givens punctuation), selected with
/// decimal and hex first digit greater than second, in 18
/// UTF-8 prefix-2 classes of 43..=60 glyphs (each >= 20);
/// codebook order is a fixed annealed order, not codepoint
/// order and not an arithmetic progression in codepoint,
/// UTF-8 bytes or value. Transpose is not definable at
/// 48x20. Single codepoint is not claimed to be a single
/// model token; glyph lookup/counting burden (959 drawn
/// positions) is a declared difficulty change with
/// real-model difficulty unmeasured. Position 0 is never
/// drawn as a parameter, so BASE itself is never a stated
/// parameter value. Design arithmetic and the
/// subset-sort-first2-desc identity equivalence (every
/// glyph's first two digits are already descending, so that
/// transform is the identity everywhere; both sort
/// directions <= 5.5% is impossible for any selection) are
/// frozen in blue2/DESIGN.md before flip-after.
pub(crate) const ROOTB_CODEBOOK: &str = "ꑆꉆꂪꉍꆑꀑꂌꃓꅩꁏꄔꆮꎴꃺꆘꀘꆃꈔꐴꐬꀮꀟꎙꅴꐮꆴꄕꐘꉜꌝꐦꏏꍺꏕꏠꍕꁵꐇꍊꆽꁝꋔꆺꆼꏂꎃꃀꃵꂮꅔꄄꐱꅸꐑꌾꍈꍚꂎꃁꋛꅕꏮꂀꂔꉹꍮꊼꃨꉂꏵꅗꅦꊤꏔꆝꐸꑛꆇꎢꄪꐷꉏꉢꋾꁲꂙꊭꍴꈖꎎꊪꋖꂉꄞꍠꂽꈴꁶꇜꋉꃻꇃꄶꎸꇟꄟꃳꅀꌗꍢꆕꊅꃡꍱꊓꌏꂱꌠꀂꋅꀆꍵꄵꍯꏋꇏꊫꏧꈒꑨꀸꉐꐛꋽꈓꂛꑖꂘꐎꍗꐝꉴꉰꁷꄸꈳꃆꆌꑉꑹꀫꈨꍷꊈꇬꄳꄃꇕꊕꑌꀽꊑꃼꆍꑍꇶꈰꌬꀃꅲꍄꃄꎯꇼꌉꂇꀡꃯꍎꇷꏅꃽꆄꌊꋐꌂꌌꀥꄤꎅꍋꈯꍏꃧꑑꆅꀩꁱꅾꀜꑯꊍꐗꋿꄌꆿꇞꂕꇘꃭꊁꎧꎾꀈꅉꋃꌔꈸꈅꊙꍟꋗꇻꇒꏺꃋꋻꑝꎿꈋꃮꆥꄥꎲꏐꊮꍥꐒꉵꉾꃣꏷꇗꄙꋩꃍꈎꄂꍓꋯꅍꑫꊗꍘꁹꃘꍣꍃꍒꄧꅂꌅꀞꌇꌛꃉꑻꀱꐆꑧꇣꈘꉘꎭꋒꂞꃛꃶꆂꋭꐋꏒꎮꑭꊋꄹꍇꑙꂂꃸꐍꌕꏿꊿꍨꌃꌎꏑꑽꌟꋙꃲꄢꁳꅽꍽꏞꈆꁘꅆꋦꏳꀻꎩꅳꊦꄽꈩꁁꊆꋏꊲꈶꆗꈭꑟꑜꌨꅿꂅꅠꑰꊾꀭꇍꑒꇀꉤꍰꉲꉶꍔꆱꎨꍡꏃꉑꊧꍉꄍꅥꊠꊂꄮꁑꋵꁒꇧꉱꎂꇔꀹꆻꍫꊐꑞꏣꉼꆁꂬꃅꐜꇑꄬꃷꀙꈙꏁꊳꃗꈦꁎꐓꂥꊷꉻꍤꄲꅞꀉꍻꁇꄇꅷꃜꊯꀿꅈꆠꎡꑲꂟꅻꄆꐁꅹꎳꎽꀲꅃꌦꊔꌜꏾꋄꎼꄾꌙꄻꂯꇛꍙꉭꍧꋮꂁꈹꉗꀖꎈꑇꂿꏥꋳꊇꈧꐟꌒꅏꋑꏜꑦꋍꆶꑥꆛꍸꆰꌥꁆꋌꄠꐵꄭꍜꎜꁂꇲꈲꏤꈫꂨꁅꄴꆷꃥꆉꈇꈵꃎꈾꍁꍞꀠꈐꂗꋸꃖꅇꏝꑂꀗꐈꈃꍹꃇꂓꂈꌡꆖꆐꁀꄀꌁꉉꎆꉕꑼꆜꁰꂠꌈꉓꎻꏉꋹꀰꏆꃱꄫꂒꉇꉠꅑꇢꐃꆆꇐꀾꆸꉨꆹꁻꈞꄡꅅꄷꅼꏰꄘꂑꁖꑘꁟꉞꏽꅓꍳꊝꁙꄁꆒꇤꉄꊽꁿꅊꇦꅡꌯꍑꋁꐣꅄꏡꀷꅋꍼꂃꋂꃦꃞꀼꏸꌞꍿꎋꋓꁽꂡꈻꌄꍭꍛꀓꑔꉪꆵꐖꅣꋤꂋꃫꑶꀔꇾꊣꊹꏹꏢꂝꋟꆩꏭꊖꋀꄅꆚꁺꇪꈄꏴꊒꈥꇴꇎꌍꃚꌑꑳꇯꃃꆭꎰꊨꋋꀛꁮꂲꄼꋶꁴꄿꑱꏙꑢꌮꄖꀝꎦꁦꉿꇠꅐꁔꊃꊊꍆꍬꋧꋪꆡꇹꁈꄋꇰꎱꇵꇽꁉꇺꉛꊛꎟꊚꈿꏟꆪꀦꃹꂏꍅꋘꐅꋡꐄꎶꎪꑏꏍꌫꊺꃙꌣꅤꐻꏀꐩꏫꎊꃝꀒꁾꂾꎑꋷꍍꋬꁕꁥꈑꇨꎣꋺꉯꉖꎬꀯꍝꐶꀧꑓꉳꈬꉡꐕꁗꄛꃰꇝꂄꉝꃔꄓꆙꎀꆔꉩꉁꍂꌤꏈꂳꉅꐌꋥꊱꎤꁌꏻꑗꎷꏲꁬꂭꃩꀣꈗꁤꎞꆣꋆꈍꄱꌖꊸꎇꏇꆤꊩꅟꈛꉬꈏꆫꁃꀺꋜꎉꇮꐰꈱꑣꉮꋫꃢꇥꐙꅶꅧꆟꃒꁓꂵꅁꁋꃑꏼꎛꎝꏚꇿꄨꈷꐉꀨꇁꋎꎫꐥꂣꇖꑡꑸꉔꑴꎍꊡꀐꐧꏌꋇꏎꇙꆋꊞꍲꌓꂧꆢꃏꈽꎘꀇꄝꄰꍶꈈꑾꊉꐂꄣꋰꊏꐚꂦꆬꑬꂰꆦꊵꅵꃈꊟꈉꅫꊌꂍꏗꂹꋴꆾꉙꁄꌘꑕꎁꆯꐳꉷꈌꄉꑄꈊꃿꋈꉸꆎꇫꎹꀤꌋꃕꊴꉧꉫꌭꐾꆧꁍꃤꅌꁩꎄꉃꎵꑎꑠꐭꏦꊘꄯꇓꂜꂆꁜꐏꌧꋕꇡꀳꄩꀵꂢꊜꋠꉽꍀꁧꀴꃐꑪꅯꁫꑵꍩꏖꇄꍐꊀꇱꀄꈁꇌꈕꎐꑩꂫꊻꅺꂶꁯꇳꃟꊰꉣꌩꏓꂩꎠꀅꑈꁐꉟꑋꑷꉥꆏꃬꇩꑿꅜꇭꈼꐯꊥꈮꆳꆓꎌꋱꍦꎚꇈꀁꆈꏛꁸꑅꎥ";
pub(crate) const ROOTB_N: usize = 960;
pub(crate) const ROOTB_R: usize = 48;
pub(crate) const ROOTB_L: usize = 20;

/// The codebook as 48 lines of 20 space-separated glyphs.
pub(crate) fn rootb_codebook_text() -> String {
    let glyphs: Vec<char> = ROOTB_CODEBOOK.chars().collect();
    debug_assert_eq!(glyphs.len(), ROOTB_N);
    debug_assert_eq!(glyphs.len() / ROOTB_L, ROOTB_R);
    glyphs
        .chunks(ROOTB_L)
        .map(|row| {
            row.iter()
                .map(|g| g.to_string())
                .collect::<Vec<_>>()
                .join(" ")
        })
        .collect::<Vec<_>>()
        .join("\n")
}

/// Glyph at a codebook position.
pub(crate) fn rootb_glyph(position: usize) -> char {
    ROOTB_CODEBOOK.chars().nth(position).unwrap_or('?')
}

/// Representation transforms of a codebook position (Root B
/// gate defence-in-depth; the root is the atomic-glyph
/// representation plus flattened draw, not this enumeration):
/// neighbours +-1/+-2/+-10/+-L, wrap neighbours, reverse
/// codebook, reverse within block, block reversal, and
/// transpose (not definable at 48x20, always None).
/// Out-of-range neighbours yield None (no valid guess).
pub(crate) fn rootb_rep_positions(position: usize) -> [Option<usize>; 16] {
    let n = ROOTB_N as i64;
    let p = position as i64;
    let in_range = |q: i64| -> Option<usize> {
        if (0..n).contains(&q) {
            Some(q as usize)
        } else {
            None
        }
    };
    let wrap = |d: i64| Some((p + d).rem_euclid(n) as usize);
    [
        in_range(p + 1),
        in_range(p - 1),
        in_range(p + 2),
        in_range(p - 2),
        in_range(p + 10),
        in_range(p - 10),
        in_range(p + ROOTB_L as i64),
        in_range(p - ROOTB_L as i64),
        wrap(1),
        wrap(-1),
        wrap(2),
        wrap(-2),
        Some(ROOTB_N - 1 - position),
        Some((position / ROOTB_L) * ROOTB_L + (ROOTB_L - 1 - position % ROOTB_L)),
        Some((ROOTB_N / ROOTB_L - 1 - position / ROOTB_L) * ROOTB_L + position % ROOTB_L),
        None, // transpose not definable at 48x20
    ]
}

/// SpatialCoupledAdapter (struct).
pub struct SpatialCoupledAdapter;

impl SpatialCoupledAdapter {
    fn filled(
        n: usize,
        a: usize,
        b: usize,
        k: usize,
        m: usize,
        t: usize,
        r: usize,
        c: usize,
    ) -> bool {
        // Blue B11 retry2: t is multiplier and threshold,
        // (((r*r + c*c + a*r + b*c + k) * t) mod m) < t, so
        // a +-1 misreading of any parameter (including t)
        // reshuffles residues instead of shifting them by 1
        // against a 4-digit modulus (see build).
        let f = |r: usize, c: usize| (((r * r + c * c + a * r + b * c + k) * t) % m) < t;
        let _ = n;
        f(r, c) || f(c, r)
    }

    /// Substitution sources shared by the gate and the
    /// build-time algebraic prefilter (blue B11): every
    /// stated parameter, negation, double, sum/difference/
    /// product and constant a misreading could substitute.
    fn spatial_sources(
        n: usize,
        a: i64,
        b: i64,
        k: i64,
        m: i64,
        t: i64,
    ) -> [(&'static str, i64); 41] {
        [
            ("0", 0),
            ("1", 1),
            ("2", 2),
            ("-1", -1),
            ("n", n as i64),
            ("a", a),
            ("b", b),
            ("k", k),
            ("m", m),
            ("t", t),
            ("neg-a", -a),
            ("neg-b", -b),
            ("neg-k", -k),
            ("neg-m", -m),
            ("neg-t", -t),
            ("2a", 2 * a),
            ("2b", 2 * b),
            ("2k", 2 * k),
            ("2t", 2 * t),
            ("a+b", a + b),
            ("a-b", a - b),
            ("b-a", b - a),
            ("a+k", a + k),
            ("b+k", b + k),
            ("a-k", a - k),
            ("k-a", k - a),
            ("b-k", b - k),
            ("k-b", k - b),
            ("a*b", a * b),
            ("a*k", a * k),
            ("b*k", b * k),
            ("a*t", a * t),
            ("b*t", b * t),
            ("k*t", k * t),
            ("a*a", a * a),
            ("b*b", b * b),
            ("k*k", k * k),
            ("t*t", t * t),
            ("m-t", m - t),
            ("t/2", t / 2),
            ("2m", 2 * m),
        ]
    }

    /// Decimal digit transforms of a shared constant
    /// (Root B: BASE/STEP misreadings only; no parameter
    /// digits are stated, so per-parameter digit transforms
    /// are post-decoding and out of scope, lock section 2).
    /// Historically (B11 retry2 Root A) these were transforms
    /// of a stated parameter — both digit sorts, reversal,
    /// digit sum/product, first/last digit, both rotations,
    /// swap-first-last, plus/minus-reversed and
    /// sort-ascending-then-rotate-left (leading zeros in a
    /// transform result are dropped by the fold). Red2
    /// held-out: digit-sort fixed points refuted the retry1
    /// mostly-2-digit distribution (sort-ascending up to
    /// 247/400, sort-descending up to 161/400) because every
    /// 2-digit value is already sorted one way or the other.
    /// The repair is the issued support (see build /
    /// spatial_support: 4-digit, distinct digits,
    /// non-monotone), on which every transform here has
    /// fixed-point share 0 by construction; the gate
    /// additionally refuses any task a digit-transform
    /// variant reproduces by coincidence, as defence in
    /// depth, never as the sole repair.
    fn digit_transform_values(x: i64) -> [i64; 13] {
        let text = x.to_string();
        let digits: Vec<i64> = text
            .chars()
            .map(|c| c.to_digit(10).unwrap() as i64)
            .collect();
        let val = |ds: &[i64]| -> i64 { ds.iter().fold(0i64, |acc, d| acc * 10 + d) };
        let mut sorted = digits.clone();
        sorted.sort();
        let mut sort_desc = sorted.clone();
        sort_desc.reverse();
        let reversed: Vec<i64> = digits.iter().rev().copied().collect();
        let rev = val(&reversed);
        let mut rotate_left = digits[1..].to_vec();
        rotate_left.push(digits[0]);
        let mut rotate_right = vec![*digits.last().unwrap()];
        rotate_right.extend_from_slice(&digits[..digits.len() - 1]);
        let mut swap_fl = digits.clone();
        let last = swap_fl.len() - 1;
        swap_fl.swap(0, last);
        let mut sort_rotate = sorted[1..].to_vec();
        sort_rotate.push(sorted[0]);
        [
            val(&sorted),
            val(&sort_desc),
            rev,
            digits.iter().sum(),
            digits.iter().product(),
            digits[0],
            *digits.last().unwrap(),
            val(&rotate_left),
            val(&rotate_right),
            val(&swap_fl),
            x + rev,
            x - rev,
            val(&sort_rotate),
        ]
    }

    /// Root B spatial constants (yellow lock
    /// RootB-yellow-3-retry1, Option B 48x20): value =
    /// 1000 + 9*position, positions 1..=959 drawn (position
    /// 0 never a parameter), values 1009..=9631 inside
    /// 1000..=9999. STEP mod 41 = 9, 2*STEP mod 41 = 18.
    /// Design arithmetic frozen in blue2/DESIGN.md /
    /// design.json before flip-after: t support positions
    /// 1..=445, m support 105..=959, (m,t) Sinkhorn-flattened
    /// over 142364 eligible pairs (ratio 0.04..=0.52, not
    /// both even, m/gcd(m,t) >= 100, neighbour congruence
    /// excluded for d in {1,2,10,20}, m/gcd(m,t*STEP) >= 50),
    /// every named conditional/representation/formula share
    /// <= 5.5% and top-K <= 8% (K_a=K_b=K_k=52, K_t=24,
    /// K_m=47, Formula P), except subset-sort-first2-desc,
    /// the identity on every glyph by selection, declared an
    /// equivalence in DESIGN.md. Constant transforms fixing
    /// BASE=1000 or STEP=9 exactly are correct readings of a
    /// constant, declared equivalences, never cheat lines.
    const SP_BASE: i64 = 1000;
    const SP_STEP: i64 = 9;

    /// Sinkhorn m-side scaling weights v (normalised
    /// max = 1) for m positions 105..=959, from the
    /// frozen design enumeration (blue2/sinkhorn_v.txt):
    /// t is drawn from its tapered target marginal and
    /// m given t with probability proportional to
    /// eligible(t, m) * v[m], giving the enumerated
    /// joint (m, t) distribution of DESIGN.md.
    const SINKHORN_V: [f64; 855] = [
        0.855614973262032,
        0.9037433155080214,
        0.0012415458339497532,
        1.0,
        0.0013649268746360312,
        0.4942383378126468,
        0.0006752005478540104,
        0.5376348747913183,
        0.000731410647921782,
        0.3612209663098613,
        0.0007704995069015681,
        0.38820012561931155,
        0.00053780211668551,
        0.2981513631522527,
        0.00041277547934231404,
        0.2434136949539461,
        0.00043857530363141,
        0.2582660560019835,
        0.00035885420919801143,
        0.27251057401122764,
        0.00037879382802521186,
        0.2330547827477425,
        0.000321650702008436,
        0.20463037504492315,
        0.0003377332723083279,
        0.21466674221333906,
        0.00029433328312076097,
        0.19146382728893527,
        0.0003077084092968137,
        0.20001556151027733,
        0.0002722771562190963,
        0.18089339837849172,
        0.0002836169762569625,
        0.18831043976986497,
        0.0002548715993309539,
        0.1719590588353788,
        0.00026466786783280497,
        0.17847540211756158,
        0.0002400139130523291,
        0.1849917453997443,
        0.00022079166311418956,
        0.1689346280001339,
        0.0002283987066232892,
        0.15628678602674773,
        0.00021140155617703927,
        0.17562369369049344,
        0.00021821265698346908,
        0.149651332350461,
        0.0002029932980978379,
        0.1542717851503037,
        0.00020913698566189424,
        0.1442273644212944,
        0.00019532036078473295,
        0.14842137501835945,
        0.00021712093765816363,
        0.13921984846278182,
        0.00019848272789226078,
        0.14304573742817125,
        0.0001933708121165703,
        0.13462311903165755,
        0.00018156119498278088,
        0.14883249706011695,
        0.0001861714525724308,
        0.1373363418666836,
        0.00017549190349406917,
        0.12878065123414734,
        0.00017976418155169873,
        0.13524324774309474,
        0.0001697981097050893,
        0.11962631875143982,
        0.00017373836156784847,
        0.1223833913987201,
        0.00016421379454583336,
        0.11622435293280037,
        0.0001678549368536796,
        0.11878498739154016,
        0.0001590766454813549,
        0.1129535307966877,
        0.0001624532839140963,
        0.1153370754090445,
        0.0001539789348986223,
        0.10983081139932253,
        0.0001571034449276015,
        0.1120546073556643,
        0.00015374242060691747,
        0.10687952268065239,
        0.00015229118782252027,
        0.11551597031967532,
        0.00015256113080948966,
        0.10404256663521366,
        0.00013816126962541803,
        0.1059913347927931,
        0.00014616989163602356,
        0.10127714775064324,
        0.00013438093151564982,
        0.10742414065559726,
        0.00014468345913411617,
        0.09858448452676577,
        0.00013069865887441312,
        0.10030231678376654,
        0.00013294521722502454,
        0.09587882099663625,
        0.0001271221227507083,
        0.09749324454943274,
        0.00013227595665223868,
        0.09316609527984238,
        0.0001235332215258715,
        0.09468373303100722,
        0.00012551912790721736,
        0.09248762775191934,
        0.00012012359087463636,
        0.09206313148136933,
        0.00012199412955295529,
        0.08818466267769053,
        0.00011633362286036298,
        0.08461811302083241,
        0.00012258384534340693,
        0.08589269547637632,
        0.00011491972936307787,
        0.08243110353630348,
        0.00012162521944275054,
        0.08894548144116647,
        0.0001141920834862751,
        0.08025209286067911,
        0.00011125304331928396,
        0.08139221730542436,
        0.0001065649572216972,
        0.08048095623965018,
        0.00010803927702306936,
        0.07914440327536762,
        0.00010874298870318944,
        0.0775778170466604,
        0.0001048756152493686,
        0.07697685352082796,
        0.00010044547355433927,
        0.07477978261974155,
        0.0001017616783603817,
        0.07610464908094149,
        9.742_543_301_869_144e-5,
        0.07284470006600248,
        9.336_546_200_017_553e-5,
        0.0727121189423592,
        9.454_201_545_578_582e-5,
        0.06966348595747038,
        9.065_606_057_901_898e-5,
        0.07303004858281001,
        9.177_021_459_731_077e-5,
        0.06918892903680877,
        8.786_069_043_409_582e-5,
        0.06845973684634248,
        8.891_198_532_212_283e-5,
        0.06887022161091082,
        8.414_259_383_460_209e-5,
        0.06511917105881865,
        8.413_641_922_211_722e-5,
        0.06161942684603557,
        8.247_106_159_522_521e-5,
        0.06301442023363604,
        8.450_830_156_943_683e-5,
        0.059924867231571366,
        7.540_842_135_417_615e-5,
        0.0583701468850461,
        7.882_276_968_564_718e-5,
        0.05527936180038002,
        7.140_263_551_583_426e-5,
        0.05316439878305086,
        7.139_763_068_002_018e-5,
        0.052433811657918876,
        6.760_685_247_237_611e-5,
        0.04973135855716008,
        6.760_211_586_465_123e-5,
        0.051633291592838394,
        6.400_928_344_070_376e-5,
        0.04715180113215013,
        6.400_477_660_276_356e-5,
        0.047526384877056654,
        6.059_904_807_534_388_4e-5,
        0.04471391856192695,
        6.059_480_214_428_888e-5,
        0.04471391856192695,
        5.729_756_023_651_331e-5,
        0.042373950552613865,
        5.729_196_030_973_411e-5,
        0.042373950552613865,
        5.461_939_263_642_808e-5,
        0.04045323638630635,
        5.654_311_418_449_463_4e-5,
        0.04018153263792595,
        5.130_360_513_669_075e-5,
        0.03808589741987618,
        5.08254177408523e-05,
        0.03897381500506586,
        4.861_624_085_781_255e-5,
        0.03648175346596093,
        4.608_598_903_812_934_6e-5,
        0.03608224258494369,
        4.608_262_209_115_673e-5,
        0.0341298885510203,
        4.367_919_452_629_682e-5,
        0.0341298885510203,
        4.367_823_339_517_352e-5,
        0.032358611190326306,
        4.361_113_452_663_936e-5,
        0.03439514916792625,
        4.140_048_002_546_287e-5,
        0.030676920668382263,
        3.92409347282411e-05,
        0.030676920668382263,
        3.923_753_770_585_010_5e-5,
        0.029068391171610156,
        3.743_333_644_625_508_5e-5,
        0.029068391171610156,
        3.718_692_683_828_805_6e-5,
        0.0275572190867722,
        3.678_968_257_845_386_5e-5,
        0.026348751393656306,
        3.521_370_247_379_716_6e-5,
        0.0261602446669939,
        3.337_217_546_672_638_6e-5,
        0.025116842750298293,
        3.337_008_027_151_294e-5,
        0.025046720514158845,
        3.157_386_540_078_095e-5,
        0.02404987510561649,
        3.259_750_343_934_974_4e-5,
        0.023555769359049086,
        2.991_929_288_703_160_3e-5,
        0.02235069555941774,
        2.991_724_409_338_887_5e-5,
        0.02235069555941774,
        3.014_876_012_214_707_3e-5,
        0.021213355451458107,
        2.844_791_228_507_341_3e-5,
        0.022201453484956682,
        2.684_958_806_203_821_3e-5,
        0.02010204440511264,
        2.69909502569962e-05,
        0.02010204440511264,
        2.568_181_647_071_478_5e-5,
        0.019055559855079812,
        2.411_795_667_400_564e-5,
        0.019055559855079812,
        2.411_682_544_539_046_7e-5,
        0.018084760285768352,
        2.301_583_217_277_788_7e-5,
        0.018574534467576474,
        2.286_238_048_529_313_6e-5,
        0.017161963646407995,
        2.168_955_054_224_728e-5,
        0.017566878158766508,
        2.168_807_440_941_131e-5,
        0.016284948179561748,
        2.057_553_926_321_823e-5,
        0.016284948179561748,
        2.057_413_709_705_529_3e-5,
        0.015752082229526287,
        1.951_836_637_212_556_8e-5,
        0.015451490801926529,
        2.010_762_923_273_935_8e-5,
        0.01465897658830694,
        1.851_190_116_146_395_6e-5,
        0.014715564314917355,
        1.859_084_849_714_583e-5,
        0.015302351584661268,
        1.754_820_055_632_424_2e-5,
        0.0131829566541352,
        1.754_683_088_281_052_3e-5,
        0.0131829566541352,
        1.663_830_585_823_880_7e-5,
        0.012655416813241133,
        1.663_802_781_008_811_7e-5,
        0.012522862870077471,
        1.57744610410895e-05,
        0.011929750720175462,
        1.577_341_247_590_675_2e-5,
        0.012366241297773419,
        1.506_851_226_461_076_1e-5,
        0.011369533829402239,
        1.494_979_395_470_689_4e-5,
        0.011296887046979053,
        1.445_744_907_388_749_1e-5,
        0.010722203558766831,
        1.416_293_207_475_584_4e-5,
        0.010722203558766831,
        1.341_869_439_732_830_8e-5,
        0.010420470950907496,
        1.341_780_527_301_321_8e-5,
        0.010373572925298322,
        1.277_096_068_462_693_7e-5,
        0.009666260468175716,
        1.208_715_723_768_673_1e-5,
        0.009666260468175716,
        1.24275124905992e-05,
        0.009191747568033008,
        1.147_861_586_957_040_7e-5,
        0.00921886737090369,
        1.147_785_218_001_682_5e-5,
        0.00871531095903594,
        1.090_014_077_397_207e-5,
        0.008820581069859135,
        1.089_941_202_657_171_9e-5,
        0.008273038618086584,
        1.035_016_086_795_132_9e-5,
        0.008297701134640102,
        1.034_965_065_071_553_8e-5,
        0.007899454204297425,
        9.842_063_977_933_394e-6,
        0.007921943413249298,
        1.064_700_462_392_472_4e-5,
        0.007454365592741175,
        9.324_889_318_977_334e-6,
        0.007454365592741175,
        9.564_328_279_292_911e-6,
        0.007076909734179659,
        8.877_835_060_420_458e-6,
        0.006724585017585244,
        8.851_974_327_176_696e-6,
        0.006724585017585244,
        8.403_914_812_024_946e-6,
        0.006500475951765237,
        8.403_380_324_173_548e-6,
        0.006392187855248398,
        7.977_078_337_614_285e-6,
        0.006075817986200948,
        7.976_486_445_093_089e-6,
        0.006075817986200948,
        7.796_967_269_617_023e-6,
        0.005774850191439673,
        7.752_558_842_523_043e-6,
        0.005774850191439673,
        7.16551240364202e-06,
        0.005488547220956315,
        7.165_048_642_751_018_4e-6,
        0.005517555308769104,
        6.801_909_600_324_828e-6,
        0.005211987645302791,
        6.801_462_339_283_168e-6,
        0.005222942571157506,
        6.452_021_301_583_671e-6,
        0.004953317096354866,
        6.829_317_695_308_224e-6,
        0.005010119871733127,
        6.132_562_083_990_096e-6,
        0.004705657932056153,
        5.859_385_698_243_323e-6,
        0.004813114364964148,
        5.826_307_859_806_692e-6,
        0.004471561809572373,
        5.536_982_441_928_735e-6,
        0.004471561809572373,
        5.53662325223846e-06,
        0.004319481991991825,
        5.260_298_677_855_936e-6,
        0.0042489507778702825,
        5.259_951_918_040_051e-6,
        0.004034133808722617,
        4.998_287_989_125_008e-6,
        0.004034133808722617,
        4.997_963_080_784_169e-6,
        0.003833021744579917,
        4.881_375_920_414_595e-6,
        0.003851252788690909,
        4.776_015_666_614_228e-6,
        0.0036401750937753072,
        4.512_289_628_004_019e-6,
        0.0034629424606575933,
        4.52164137123327e-06,
        0.0034629424606575933,
        4.284_364_740_312_554e-6,
        0.00329117904917092,
        4.284_096_281_197_073e-6,
        0.00329117904917092,
        4.139_424_738_882_294e-6,
        0.003125598562925683,
        4.122_363_012_679_396e-6,
        0.003302475686855305,
        3.892_668_679_595_238_4e-6,
        0.002971403936465463,
        3.866_546_110_136_127_4e-6,
        0.0030575189573376145,
        3.674_295_474_858_843_6e-6,
        0.0028248939275429576,
        3.669_672_938_242_066e-6,
        0.0028674196551201677,
        3.486_011_918_978_407_3e-6,
        0.0026869501407676575,
        3.485_791_082_601_528e-6,
        0.002820547326310197,
        3.311_216_846_038_254_6e-6,
        0.002565990758004138,
        3.149_543_269_752_387_4e-6,
        0.0025554738431984698,
        3.154_939_839_745_512e-6,
        0.002430222342931401,
        3.068_590_497_448_171e-6,
        0.002446464955617626,
        2.995_295_975_795_674_6e-6,
        0.002312976525911888,
        2.847_172_848_993_098e-6,
        0.0023103978328753508,
        2.84698899818919e-06,
        0.002195355536198445,
        2.706_954_669_980_094e-6,
        0.002195355536198445,
        2.706_782_438_989_865_7e-6,
        0.002145878405263227,
        2.574_899_289_580_206e-6,
        0.002087626062276766,
        2.581_611_407_388_576_3e-6,
        0.0019861372481488966,
        2.489_537_342_230_481_2e-6,
        0.0019908209952341177,
        2.445_837_486_128_577e-6,
        0.0018897020742218874,
        2.403_465_392_606_879e-6,
        0.001821777656811118,
        2.325_843_411_434_163e-6,
        0.001816040729219044,
        2.215_139_945_344_293e-6,
        0.001710346708640558,
        2.211_562_697_765_905e-6,
        0.0017143619501493257,
        2.102_498_554_837_796e-6,
        0.0016276049167961231,
        2.102_367_172_784_492_6e-6,
        0.0016276049167961231,
        1.999_057_930_021_663e-6,
        0.001548993430791671,
        2.047_648_843_724_724e-6,
        0.001548993430791671,
        1.89954025709961e-06,
        0.0014752378407374561,
        1.899_420_656_608_289_5e-6,
        0.0014867787899711588,
        1.805_943_745_342_396_9e-6,
        0.0014022135814409549,
        1.805_831_464_020_184_3e-6,
        0.0014022135814409549,
        1.714_732_647_155_135_6e-6,
        0.0013776295225229876,
        1.632_373_289_984_154_5e-6,
        0.0013345674672351317,
        1.63227191923585e-06,
        0.0012700804304366369,
        1.555_877_969_836_977_6e-6,
        0.0012999050213637513,
        1.554_366_865_736_965_3e-6,
        0.0012241678900887707,
        1.485_050_668_662_814_3e-6,
        0.001229519157773885,
        1.546_366_656_416_525_8e-6,
        0.0011588394235915267,
        1.406_414_884_338_462_3e-6,
        0.0011495560457240334,
        1.407_384_622_793_326_2e-6,
        0.001095839958910689,
        1.338_573_054_168_878_1e-6,
        0.0010938093177230697,
        1.338_488_192_920_051_6e-6,
        0.0010402611068990523,
        1.273_311_579_849_269_9e-6,
        0.0010402611068990523,
        1.302_025_674_345_115_5e-6,
        0.0009897506761490562,
        1.211_773_380_701_648_4e-6,
        0.0009428113590558741,
        1.211_699_521_859_010_2e-6,
        0.0009428113590558741,
        1.164_694_546_072_902_8e-6,
        0.0008980326595980113,
        1.157_085_945_575_560_8e-6,
        0.0008980326595980113,
        1.097_573_463_114_705e-6,
        0.0008579427550464684,
        1.097_326_866_279_766_4e-6,
        0.0008553750336367029,
        1.044_092_449_177_887e-6,
        0.0008145152753016254,
        1.044_028_521_149_840_4e-6,
        0.0008246379769509309,
        9.93034101069055e-07,
        0.0007757564729529817,
        9.931_693_464_594_242e-7,
        0.0008003465589013543,
        9.446_112_947_298_766e-7,
        0.0007378080687846843,
        9.811_954_528_612_161e-7,
        0.0007759143724980878,
        8.98715052772861e-07,
        0.0007031666106658212,
        8.575_193_203_984_071e-7,
        0.0007025953487462876,
        8.557_222_116_866_623e-7,
        0.0006690583005119251,
        8.356_861_434_658_351e-7,
        0.0006690583005119251,
        8.336_109_708_773_719e-7,
        0.0006370959033049529,
        7.761_479_714_603_102e-7,
        0.0006370959033049529,
        7.761_004_301_157_637e-7,
        0.000608237517884663,
        7.385_695_124_094_351e-7,
        0.0006065950035801249,
        7.385_236_162_906_751e-7,
        0.0005772609762921253,
        7.062_472_085_997_345e-7,
        0.0005772609762921253,
        7.136_275_496_300_747e-7,
        0.000549612998074931,
        6.700_079_933_357_263e-7,
        0.0005561360513885191,
        6.699_664_335_149_708e-7,
        0.000523090419249981,
        6.38127594720144e-07,
        0.0004985280450641742,
        6.381_604_669_527_771e-7,
        0.0004985280450641742,
        6.077_442_346_485_583e-7,
        0.00047512688929285727,
        6.26565011618453e-07,
        0.00047537535294269666,
        6.045_762_689_516_907e-7,
        0.00045286187365376916,
        5.784_702_432_854_423e-7,
        0.00045628520941884025,
        5.50883645944135e-07,
        0.0004314075881838652,
        5.511_323_361_563_796e-7,
        0.00043245783265193934,
        5.408_321_528_533_779e-7,
        0.00041105133858574414,
        5.245_306_294_122_186e-7,
        0.00041105133858574414,
        5.009_645_030_427_713e-7,
        0.00039226160629341465,
        4.993_434_324_300_484e-7,
        0.00039175261034194093,
        4.754_787_912_632_163_6e-7,
        0.00037334510342673937,
        4.532_242_147_712_332e-7,
        0.00037334510342673937,
        4.531_970_665_524_705e-7,
        0.0003595910874020876,
        4.315_628_868_412_611e-7,
        0.00036184706095713874,
        4.315_367_627_726_693e-7,
        0.00033942146721990514,
        4.117_192_972_322_771e-7,
        0.00033887575247770453,
        4.114_310_242_348_815_3e-7,
        0.0003229104367632655,
        3.919_387_467_760_908_7e-7,
        0.0003229104367632655,
        3.919_133_058_770_843_4e-7,
        0.0003076849439057423,
        3.734_610_530_346_921_6e-7,
        0.00030841064472192473,
        3.734_380_000_742_254e-7,
        0.00029299005813890447,
        3.705_819_783_560_712e-7,
        0.000292793704060791,
        3.589_378_765_239_918e-7,
        0.0002789824428346119,
        3.458_701_052_458_037e-7,
        0.00026724535913965453,
        3.392_332_534_108_899_6e-7,
        0.00026594233328775316,
        3.23310576254052e-07,
        0.0002536786265576198,
        3.232_917_643_004_123e-7,
        0.00026611417214556855,
        3.085_696_020_053_649e-7,
        0.00024195772900415807,
        3.083_254_127_561_250_7e-7,
        0.00024449421227110607,
        2.935_597_258_560_678e-7,
        0.00023588596510071047,
        2.935_424_546_738_660_4e-7,
        0.00023076676663548682,
        2.794_738_609_915_171e-7,
        0.00022010089671791345,
        2.794_748_700_416_276e-7,
        0.00022007936614659897,
        2.662_042_471_652_595e-7,
        0.00021026306596341618,
        2.661_885_303_396_509e-7,
        0.00021479356512953205,
        2.536_548_518_847_828_4e-7,
        0.0002000993346362642,
        2.419_960_390_011_766e-7,
        0.00020010759108187603,
        2.419_817_478_513_186_5e-7,
        0.00019078266160234454,
        2.308_520_213_987_224_5e-7,
        0.00019078266160234454,
        2.308_380_324_714_024_5e-7,
        0.000181702244212211,
        2.242_866_636_290_347_2e-7,
        0.00019079731039952375,
        2.203_256_633_213_323_3e-7,
        0.0001732514765510388,
        2.101_007_034_301_448_4e-7,
        0.00017420078418986585,
        2.100_806_245_489_756_8e-7,
        0.00016518624350610805,
        2.027_063_376_717_710_8e-7,
        0.00016680214731403886,
        2.003_214_445_879_870_4e-7,
        0.000157661603492187,
        1.910_773_217_994_330_7e-7,
        0.00015748857102564407,
        1.910_666_278_996_881e-7,
        0.00015233329322475765,
        1.821_696_313_226_746_4e-7,
        0.0001471653726514327,
        1.821_575_979_773_558_2e-7,
        0.00014409492622687446,
        1.737_437_628_264_218_6e-7,
        0.000136722821001181,
        1.741_928_639_087_640_6e-7,
        0.000136722821001181,
        1.655_912_000_492_659_8e-7,
        0.00013040767623573394,
        1.655_814_885_075_572_6e-7,
        0.00013040767623573394,
        1.624_386_281_813_490_8e-7,
        0.00012444545717677183,
        1.582_704_090_366_240_7e-7,
        0.00012444545717677183,
        1.506_086_107_841_639e-7,
        0.00011875129198693554,
        1.533_807_878_664_115_4e-7,
        0.00011875129198693554,
        1.436_210_121_229_283_9e-7,
        0.00011327485046225235,
        1.436_126_148_709_240_2e-7,
        0.00011327485046225235,
        1.369_450_420_807_951_4e-7,
        0.00010904881606985815,
        1.308_574_225_273_230_5e-7,
        0.00010830521245099825,
        1.307_290_690_252_049_7e-7,
        0.00010310717389337779,
        1.247_469_522_809_780_7e-7,
        0.00010465024131038157,
        1.247_396_455_777_102_2e-7,
        9.834_580_590_715_105e-5,
        1.197_460_425_613_776_4e-7,
        9.835_159_183_190_731e-5,
        1.190_723_747_653_352_9e-7,
        9.382_943_353_878_721e-5,
        1.136_015_165_342_151e-7,
        9.382_943_353_878_721e-5,
        1.136_637_756_386_122_8e-7,
        8.951_917_558_299_054e-5,
        1.091_062_098_786_198_4e-7,
        8.951_707_537_823_929e-5,
        1.083_749_779_449_120_5e-7,
        8.565_150_173_500_608e-5,
        1.049_373_306_459_450_4e-7,
        8.539_966_606_775_928e-5,
        1.034_451_298_580_991_8e-7,
        8.146_826_972_712_494e-5,
        1.016_118_576_561_248_3e-7,
        7.784_667_689_273_025e-5,
        1.004_966_845_453_602_4e-7,
        7.784_667_689_273_025e-5,
        9.46140743669998e-08,
        7.45335557450946e-05,
        9.813_144_157_084_043e-8,
        7.506_201_036_624_666e-5,
        9.021_453_714_846_826e-8,
        7.123_165_080_157_144e-5,
        9.020_963_989_823_711e-8,
        7.123_165_080_157_144e-5,
        8.6310618630811e-08,
        6.822_380_040_026_812e-5,
        8.632_522_948_743_187e-8,
        6.822_380_040_026_812e-5,
        8.250_002_886_752_528e-8,
        6.538_452_820_702_102e-5,
        8.250_370_355_843_559e-8,
        6.544_902_112_423_916e-5,
        7.905_073_216_571_712e-8,
        6.270_138_767_610_116e-5,
        7.90466485531673e-08,
        6.272_551_244_778_521e-5,
        7.634_617_214_010_996e-8,
        6.016_320_145_197_616e-5,
        7.278_628_934_829_936e-8,
        6.147_386_873_203_992e-5,
        7.277_708_050_278_768e-8,
        5.775_835_868_724_684e-5,
        6.992_415_506_307_196e-8,
        5.780_019_763_488_854e-5,
        6.992_067_678_904_465e-8,
        5.555_905_730_676_087e-5,
        6.721_590_641_366_025e-8,
        5.54786887373561e-05,
        6.848_497_802_986_095e-8,
        5.3315570842214e-05,
        6.462_339_255_598_463e-8,
        5.378_961_123_407_202_6e-5,
        6.772_870_192_070_685e-8,
        5.126_065_014_069_237_4e-5,
        6.227_148_645_378_794e-8,
        5.126_065_014_069_237_4e-5,
        6.214_860_140_950_846e-8,
        4.949_865_485_154_003e-5,
        5.982_571_054_548_726e-8,
        5.126_236_674_646_161e-5,
        5.982_286_359_761_504e-8,
        4.755_050_228_900_138e-5,
        5.761_221_364_715_245e-8,
        4.56749586777551e-05,
        5.760_834_873_483_728_6e-8,
        4.569_025_425_508_974_5e-5,
        5.550_028_570_362_157e-8,
        4.400_821_383_282_745e-5,
        5.549_774_689_896_368e-8,
        4.400_762_604_434_803e-5,
        5.348_681_135_426_623_3e-8,
        4.242_517_355_707_287e-5,
        5.348_438_668_315_487e-8,
        4.248_492_133_402_947e-5,
        5.157_212_420_684_126_3e-8,
        4.092_593_864_811_982e-5,
        5.156_228_544_538_604e-8,
        4.092_593_864_811_982e-5,
        4.974_923_654_062_795e-8,
        3.946_945_861_654_683_6e-5,
        5.107_537_530_634_941e-8,
        3.946_945_861_654_683_6e-5,
        4.882_824_749_139_002e-8,
        3.842_486_698_436_866e-5,
        4.801_477_630_979_483e-8,
        3.809_855_722_152_716e-5,
        4.626_456_213_452_528e-8,
        3.67529488888046e-05,
        4.469_737_276_976_831_5e-8,
        3.67529488888046e-05,
        4.469_544_716_364_659e-8,
        3.549_550_748_900_147e-5,
        4.319_256_721_422_934e-8,
        3.601_597_689_094_736e-5,
        4.319_071_662_418_573e-8,
        3.438_121_155_372_055_4e-5,
        4.174_766_102_188_886_5e-8,
        3.5003400994541e-05,
        4.203_657_284_437_667_5e-8,
        3.31275827081939e-05,
        4.035_874_810_603_367e-8,
        3.317_470_438_407_579e-5,
        4.035_703_411_407_063e-8,
        3.319_980_525_524_566e-5,
        3.903_866_811_878_760_6e-8,
        3.201_335_720_060_012_6e-5,
        3.902_173_141_458_876e-8,
        3.093_635_479_088_506e-5,
        3.770_541_182_752_356e-8,
        3.093_635_479_088_506e-5,
        3.77006692697647e-08,
        2.990_043_173_850_214e-5,
        3.646_467_208_865_801e-8,
        2.893_304_972_897_518_5e-5,
        3.646_318_528_626_784e-8,
        2.919_666_452_550_398_3e-5,
        3.590_890_413_365_034e-8,
        2.800_384_268_948_181_3e-5,
        3.533_201_297_983_821_6e-8,
        2.799_877_981_737_958e-5,
        3.411_670_482_821_333e-8,
        2.709_575_601_128_918e-5,
        3.413_968_405_326_399e-8,
        2.711_302_457_454_408e-5,
        3.300_078_104_359_613e-8,
        2.655_038_363_457_583e-5,
        3.299_944_338_186_536_4e-8,
        2.622_188_498_016_983_7e-5,
        3.283_698_819_120_863_6e-8,
        2.540_886_820_433_899_3e-5,
        3.190_936_115_894_896e-8,
        2.537_500_811_486_568e-5,
        3.085_029_534_665_031e-8,
        2.455_351_180_884_784e-5,
        3.084_912_901_059_283_4e-8,
        2.455_276_727_868_451_2e-5,
        2.983_220_157_236_287_3e-8,
        2.37539390430567e-05,
        2.886_056_005_814_451e-8,
        2.427_953_561_930_604_5e-5,
        2.891_570_024_823_979e-8,
        2.298_144_629_732_466_7e-5,
        2.793_741_215_761_268_8e-8,
        2.342_209_661_995_116_2e-5,
        2.793_625_014_387_968_6e-8,
        2.223_116_206_413_252_8e-5,
        2.703_672_382_111_841_8e-8,
        2.242_782_760_643_841_2e-5,
        2.703_774_919_376_357e-8,
        2.158_534_897_449_907_2e-5,
        2.706_637_382_136_882_4e-8,
        2.147_223_594_051_593_8e-5,
        2.615_482_528_434_173_6e-8,
        2.074_321_680_887_152_3e-5,
        2.529_081_695_271_435e-8,
        2.074_321_680_887_152_3e-5,
        2.529_963_178_651_822_3e-8,
        2.005_344_838_163_864_4e-5,
        2.443_976_369_723_171_3e-8,
        2.002_616_879_157_547_8e-5,
        2.443_867_040_533_972_8e-8,
        1.931_802_390_732_634_8e-5,
        2.366_194_842_721_079_8e-8,
        1.866_349_156_722_836_3e-5,
        2.359_827_791_740_259_5e-8,
        1.865_788_651_340_500_4e-5,
        2.278_583_021_700_167_4e-8,
        1.797_185_767_967_444e-5,
        2.276_408_814_608_040_7e-8,
        1.795_667_040_783_538_5e-5,
        2.193_213_648_773_560_4e-8,
        1.795_344_222_364_736_2e-5,
        2.193_562_660_572_371_8e-8,
        1.730_290_775_450_962_7e-5,
        2.136_366_283_045_306_8e-8,
        1.664_064_125_080_844_8e-5,
        2.109_257_791_463_847e-8,
        1.664_064_125_080_844_8e-5,
        2.024_051_603_646_031e-8,
        1.611_027_066_300_984_4e-5,
        2.023_808_258_472_047_7e-8,
        1.596_341_198_635_895_4e-5,
        1.936_279_247_893_815_6e-8,
        1.529_881_045_608_008_7e-5,
        1.964_602_320_374_296_3e-8,
        1.527_809_778_575_354_3e-5,
        1.877_991_162_469_121_7e-8,
        1.450_274_396_096_530_3e-5,
        1.753_282_914_760_686_4e-8,
        1.450_274_396_096_530_3e-5,
        1.788_988_492_522_178_7e-8,
        1.365_768_126_823_708_5e-5,
        1.664_491_752_957_451e-8,
        1.381_763_329_454_745_9e-5,
        1.665_818_840_131_658e-8,
        1.262_307_691_449_386_2e-5,
        1.529_011_983_132_313e-8,
        1.262_300_188_198_317_4e-5,
        1.529_698_816_087_542_7e-8,
        1.105_104_383_761_072_5e-5,
        1.330_015_135_737_497_3e-8,
        1.105_126_413_610_612_3e-5,
        1.044_835_528_978_460_3e-8,
    ];

    fn spatial_support() -> Vec<usize> {
        (1..ROOTB_N)
            .map(|position| (Self::SP_BASE + Self::SP_STEP * position as i64) as usize)
            .collect()
    }

    /// Codebook position of a stated spatial value, if it is
    /// one (gate defence-in-depth helper).
    fn spatial_position(value: i64) -> Option<usize> {
        let delta = value - Self::SP_BASE;
        if delta % Self::SP_STEP != 0 {
            return None;
        }
        let position = delta / Self::SP_STEP;
        if (0..ROOTB_N as i64).contains(&position) {
            Some(position as usize)
        } else {
            None
        }
    }

    /// Blue B10 (RED5 spatial substitution hole): the B9
    /// gate rendered an enumerated list (perturbations,
    /// drop-terms, boolean symmetry, shortcuts) but not
    /// parameter substitution, so ignore-t (mod-eq0)
    /// scored 287/400, k:=t 104/400, k:=a 80/400,
    /// neg-k 43/400, rot180 39-41/400. The variant family
    /// is now GENERATED closed under substitution instead
    /// of enumerated: every stated parameter (and every
    /// formula coefficient) replaced by every other stated
    /// parameter, its negation, double, sum/difference and
    /// the constants 0/1/2/-1/n; composed with the
    /// threshold-collapse predicate (==0, i.e. ignore-t);
    /// plus every predicate misreading, symmetry partner,
    /// boolean combination, parity rule, named shortcut
    /// and output transform. A substitution whose value
    /// coincides with the honest grid (k = t mod m, 2k = 0
    /// mod m, t = 1, ...) therefore refuses the attempt:
    /// degeneracy is gate-refused, not listed. Declared
    /// equivalences (swap a<->b, transpose output,
    /// honest-or-givens, honest-minus-excluded) are not
    /// variants and are not generated.
    ///
    /// Blue B11 (RED6 modal-ignore + derived-substitution
    /// holes): B10 still skipped a derived/constant/modulus
    /// source congruent to the replaced parameter as the
    /// "identical law", so per-task coincidences issued:
    /// m=n 73/400, k=a-b 62/400, k=a+b 55/400, k=b-a
    /// 45/400, value*a (a=1 mod m) 43/400, k=a*b 33/400,
    /// k=1 mod m 110/400. A coincidence is not an identity:
    /// k:=a+b is a different law for other parameters, so
    /// the skip is removed. Only a substitution that is
    /// identical for ALL parameters (same stated parameter,
    /// declared swap a<->b / transpose equivalence) is not
    /// a variant. Product sources (a*b, a*k, ...) and
    /// whole-value scale/shift variants (value*a, value+t,
    /// value+a*b, ...) are generated too, so any of them
    /// reproducing the grid refuses the attempt.
    fn gate_ok(
        n: usize,
        a: usize,
        b: usize,
        k: usize,
        m: usize,
        t: usize,
        tok0: char,
        tok1: char,
        grid: &[Vec<char>],
    ) -> bool {
        let givens: Vec<(usize, usize)> = (0..n)
            .flat_map(|r| (0..n).map(move |c| (r, c)))
            .filter(|&(r, c)| grid[r][c] != '.')
            .take(8)
            .collect();
        let exclusions: Vec<(usize, usize)> = (0..n)
            .flat_map(|r| (0..n).map(move |c| (r, c)))
            .filter(|&(r, c)| grid[r][c] == '.')
            .take(8)
            .collect();
        // Variant = (coeff [r2,c2,rc,r,c,const], m, t,
        // pred, partner, combine, parity, special).
        // pred: 0 lt-t, 1 eq0, 2 eq-t, 3 le-t, 4 gt-t,
        // 5 ge-t, 6 lt-(m-t), 7 residue-parity, 8 band,
        // 9 no-mod. partner: 0 transpose, 1 none,
        // 2 rot180, 3 mirror-lr, 4 mirror-tb,
        // 5 anti-transpose, 6 rot90, 7 rot270.
        // combine: 0 or, 1 xor, 2 and, 3 xnor, 4 nand,
        // 5 nor, 6 not-fwd, 7 not-bwd, 8 only-fwd,
        // 9 only-bwd, 10 implies-fwd, 11 implies-bwd,
        // 12 partner-only. parity: 0 honest, 1 tok0-only,
        // 2 swapped, 3 row, 4 col, 5 product, 6 r+2c.
        // special: 0 none, 1 givens-only,
        // 2 complement-excluded, 3 checker-even,
        // 4 checker-odd, 5 all-filled, 6 all-empty,
        // 7 diag-augment, 8 anti-diag-augment,
        // 9 majority-checker, 10 majority-given,
        // 11 honest-xor-givens, 12 honest-xor-excluded,
        // 13 givens-or-excluded, 14 givens-xor-excluded,
        // 15 honest-and-not-givens, 16 excluded-only.
        type Variant = ([i64; 6], i64, i64, u8, u8, u8, u8, u8);
        let (a, b, k, m, t) = (a as i64, b as i64, k as i64, m as i64, t as i64);
        // Retry2 formula in variant space: honest coeff is
        // t-scaled, ([t,t,0,t*a,t*b,t*k], m, t), because the
        // stated law is (((value) * t) mod m) < t. A
        // parameter tuple q maps to its variant by the same
        // scaling with q's own t, so substitution /
        // perturbation / digit-transform variants below are
        // generated from q, not from unscaled coefficients.
        let variant_from_params = |q: [i64; 5], pred: u8| -> Variant {
            (
                [q[4], q[4], 0, q[4] * q[0], q[4] * q[1], q[4] * q[2]],
                q[3],
                q[4],
                pred,
                0,
                0,
                0,
                0,
            )
        };
        let scaled_coeff = |c: [i64; 6]| -> [i64; 6] {
            [t * c[0], t * c[1], t * c[2], t * c[3], t * c[4], t * c[5]]
        };
        let mut variants: Vec<Variant> = Vec::new();
        let mut seen: std::collections::HashSet<Variant> = std::collections::HashSet::new();
        // Blue B11: a generated variant whose tuple equals
        // the honest tuple only through a per-task
        // coincidence (k = a+b as integers, m = n, a = 1)
        // is kept: it renders the honest grid, differs in
        // no cell, and refuses the attempt. Truly identical
        // laws are never generated (same-name substitution
        // is skipped below; declared equivalences are not
        // variants), so no always-honest variant is pushed.
        let mut push = |v: Variant, variants: &mut Vec<Variant>| {
            if v.1 > 1 && seen.insert(v) {
                variants.push(v);
            }
        };
        // Substitution sources: every stated parameter,
        // negations, doubles, sums/differences, constants.
        let sources = Self::spatial_sources(n, a, b, k, m, t);
        // (1) Single-parameter substitution, composed with
        // the threshold-collapse predicate eq0 (ignore-t):
        // k:=t under eq0 scored 72/400 in RED5, so the
        // composition is generated, not only the factors.
        let params = [a, b, k, m, t];
        let param_names = ["a", "b", "k", "m", "t"];
        for (pos, pos_name) in param_names.iter().enumerate() {
            for (src_name, src) in &sources {
                if src_name == pos_name {
                    continue;
                }
                // Blue B11: no identity-law skip. A derived,
                // constant or modulus source congruent to
                // the replaced parameter on THIS task
                // (k = a+b mod m, m = n, a = 1, k = 2t) is a
                // coincidence between different laws, not
                // an identity for all parameters: it renders
                // the honest grid and refuses the attempt.
                let mut q = params;
                q[pos] = *src;
                for pred in [0u8, 1] {
                    push(variant_from_params(q, pred), &mut variants);
                }
            }
            // Perturbations +-1/+-2/+-3, also under eq0.
            for d in [-3i64, -2, -1, 1, 2, 3] {
                let mut q = params;
                q[pos] += d;
                for pred in [0u8, 1] {
                    push(variant_from_params(q, pred), &mut variants);
                }
            }
        }
        // (1b) Root B representation/constant variants
        // (defence-in-depth; root is the atomic-glyph
        // representation plus flattened draw): each parameter
        // replaced by each representation transform of its
        // glyph (neighbours, wrap, reverse, reverse-within-
        // block, block reversal; transpose not definable at
        // 48x20), also composed with eq0; all-parameters
        // neighbour/reverse/reverse-within-block; and every
        // constant misread (13 digit transforms of BASE, of
        // STEP, and of both, swapped, omitted, counting from
        // 1/-1) decoding all parameters, excluding transforms
        // fixing BASE/STEP exactly (declared equivalences).
        // A variant reproducing the grid refuses the attempt.
        for pos in 0..5 {
            if let Some(position) = Self::spatial_position(params[pos]) {
                for qpos in rootb_rep_positions(position).into_iter().flatten() {
                    let mut q = params;
                    q[pos] = Self::SP_BASE + Self::SP_STEP * qpos as i64;
                    for pred in [0u8, 1] {
                        push(variant_from_params(q, pred), &mut variants);
                    }
                }
            }
        }
        {
            let positions: Vec<Option<usize>> =
                params.iter().map(|&v| Self::spatial_position(v)).collect();
            if positions.iter().all(|p| p.is_some()) {
                let positions: Vec<usize> = positions.into_iter().map(|p| p.unwrap()).collect();
                // All-params transforms: indices into
                // rootb_rep_positions for neighbour+1,
                // neighbour-1, reverse, reverse-within-block.
                for idx in [0usize, 1, 12, 13] {
                    let mut q = params;
                    let mut valid = true;
                    for pos in 0..5 {
                        match rootb_rep_positions(positions[pos])[idx] {
                            Some(qpos) => {
                                q[pos] = Self::SP_BASE + Self::SP_STEP * qpos as i64;
                            }
                            None => valid = false,
                        }
                    }
                    if valid {
                        push(variant_from_params(q, 0), &mut variants);
                    }
                }
                // Constant misreads.
                let mut constant_variants: Vec<(i64, i64)> = Vec::new();
                for v in Self::digit_transform_values(Self::SP_BASE) {
                    constant_variants.push((v, Self::SP_STEP));
                }
                for v in Self::digit_transform_values(Self::SP_STEP) {
                    constant_variants.push((Self::SP_BASE, v));
                }
                for (b, st) in Self::digit_transform_values(Self::SP_BASE)
                    .iter()
                    .zip(Self::digit_transform_values(Self::SP_STEP).iter())
                {
                    constant_variants.push((*b, *st));
                }
                constant_variants.push((Self::SP_STEP, Self::SP_BASE));
                constant_variants.push((Self::SP_BASE, 1));
                constant_variants.push((0, Self::SP_STEP));
                constant_variants.push((Self::SP_BASE + Self::SP_STEP, Self::SP_STEP));
                constant_variants.push((Self::SP_BASE - Self::SP_STEP, Self::SP_STEP));
                for (b2, s2) in constant_variants {
                    if b2 == Self::SP_BASE && s2 == Self::SP_STEP {
                        continue;
                    }
                    let mut q = params;
                    for pos in 0..5 {
                        q[pos] = b2 + s2 * positions[pos] as i64;
                    }
                    push(variant_from_params(q, 0), &mut variants);
                }
            }
        }
        // (2) Coefficient substitution: drop/double/negate/
        // replace any of r2, c2, rc, r, c, const (covers
        // drop-squares, cross-term, linear-no-squares,
        // double-squares, scale/neg/drop term classes).
        let coeff = [1i64, 1, 0, a, b, k];
        for pos in 0..6 {
            // Shape misreadings of a coefficient: drop,
            // unit, double, negate, off-by-one. (Stated-
            // parameter values for the linear/constant
            // coefficients are already generated above;
            // the implicit square/cross coefficients are
            // not stated parameters.)
            let values = [
                0,
                1,
                2,
                -1,
                -2,
                -coeff[pos],
                2 * coeff[pos],
                coeff[pos] + 1,
                coeff[pos] - 1,
            ];
            for v in values {
                if v == coeff[pos] {
                    continue;
                }
                let mut c2 = coeff;
                c2[pos] = v;
                push((scaled_coeff(c2), m, t, 0, 0, 0, 0, 0), &mut variants);
            }
            // Pair operations on two coefficients at once
            // (drop/negate/double two terms together).
            for pos2 in (pos + 1)..6 {
                for op in 0..3 {
                    let mut c2 = coeff;
                    for p in [pos, pos2] {
                        c2[p] = match op {
                            0 => 0,
                            1 => -coeff[p],
                            _ => 2 * coeff[p],
                        };
                    }
                    push((scaled_coeff(c2), m, t, 0, 0, 0, 0, 0), &mut variants);
                }
            }
        }
        // (3) Pair parameter substitution by one shared
        // source (a:=b and b:=b, k:=t and t:=t, ...).
        for pos in 0..5 {
            for pos2 in (pos + 1)..5 {
                for (_src_name, src) in &sources {
                    // Blue B11: no identity-law skip (see
                    // single substitution above).
                    let mut q = params;
                    q[pos] = *src;
                    q[pos2] = *src;
                    push(variant_from_params(q, 0), &mut variants);
                }
            }
        }
        // Coordinate-shift and whole-formula scale
        // misreadings: one-based (r+1, c+1) expands to
        // shifted linear/constant coefficients; scaling
        // every coefficient is not a pair operation.
        for c2 in [
            [1, 1, 0, a + 2, b + 2, k + a + b + 2],
            [1, 1, 0, a + 2, b, k + a + 1],
            [1, 1, 0, a, b + 2, k + b + 1],
            [1, 1, 0, a - 2, b - 2, k - a - b + 2],
            [2, 2, 0, 2 * a, 2 * b, 2 * k],
            [-1, -1, 0, -a, -b, -k],
        ] {
            push((scaled_coeff(c2), m, t, 0, 0, 0, 0, 0), &mut variants);
        }
        // Blue B11: whole-value scale and shift misreadings
        // (value*a scored 43/400, value*k 92/400 on locked
        // B11 flip-before, value+a*b 15/400). Scaling every
        // coefficient by s reproduces the grid when s = 1
        // mod m (a = 1, a*b = 1, ...); shifting the constant
        // by s reproduces it when s = 0 mod m (a*b = 0 mod
        // m for composite m, ...). Exclusions are only the
        // shifts/scales identical for ALL parameters: s = 1
        // scale, s = 0 shift, and shift by a multiple of m
        // by construction (sources m / neg-m / 2m: k + m is
        // the honest law, first B11 flip-after hung on it).
        // A source merely coinciding with a multiple of m
        // on this task (a*b = 2m, a + k = m) is kept and
        // refuses.
        for (src_name, src) in &sources {
            let s = *src;
            if s != 1 {
                push(
                    (
                        [s * t, s * t, 0, s * t * a, s * t * b, s * t * k],
                        m,
                        t,
                        0,
                        0,
                        0,
                        0,
                        0,
                    ),
                    &mut variants,
                );
                // Scale with threshold scaled too.
                push(
                    (
                        [s * t, s * t, 0, s * t * a, s * t * b, s * t * k],
                        m,
                        s * t,
                        0,
                        0,
                        0,
                        0,
                        0,
                    ),
                    &mut variants,
                );
            }
            if s != 0 && !matches!(*src_name, "m" | "neg-m" | "2m") {
                push(
                    (scaled_coeff([1, 1, 0, a, b, k + s]), m, t, 0, 0, 0, 0, 0),
                    &mut variants,
                );
                push(
                    (scaled_coeff([1, 1, 0, a, b, k - s]), m, t, 0, 0, 0, 0, 0),
                    &mut variants,
                );
            }
        }
        // (4) Predicate, partner, boolean, parity and
        // shortcut misreadings of the honest parameters.
        let honest_coeff = scaled_coeff(coeff);
        for pred in 1..=9u8 {
            push((honest_coeff, m, t, pred, 0, 0, 0, 0), &mut variants);
        }
        for partner in 1..=7u8 {
            push((honest_coeff, m, t, 0, partner, 0, 0, 0), &mut variants);
        }
        for combine in 1..=12u8 {
            push((honest_coeff, m, t, 0, 0, combine, 0, 0), &mut variants);
        }
        for parity in 1..=6u8 {
            push((honest_coeff, m, t, 0, 0, 0, parity, 0), &mut variants);
        }
        for special in 1..=16u8 {
            push((honest_coeff, m, t, 0, 0, 0, 0, special), &mut variants);
        }
        // Cell visit order hashed so a differing cell is
        // found early (most variants differ in a few cells).
        let mut order: Vec<(usize, usize)> =
            (0..n).flat_map(|r| (0..n).map(move |c| (r, c))).collect();
        order.sort_by_key(|&(r, c)| blue_b_splitmix((r * n + c) as u64 ^ 0xB10));
        let nn = n as i64;
        let variant_differs = |v: &Variant| -> bool {
            let (coeff, m, t, pred, partner, combine, parity, special) = *v;
            let cond = |r: i64, c: i64| -> bool {
                let value = coeff[0] * r * r
                    + coeff[1] * c * c
                    + coeff[2] * r * c
                    + coeff[3] * r
                    + coeff[4] * c
                    + coeff[5];
                if pred == 9 {
                    return value < t;
                }
                let value = value.rem_euclid(m);
                match pred {
                    1 => value == 0,
                    2 => value == t,
                    3 => value <= t,
                    4 => value > t,
                    5 => value >= t,
                    6 => value < m - t,
                    7 => value % 2 == 0,
                    8 => value < t || value >= m - t,
                    _ => value < t,
                }
            };
            order.iter().any(|&(r, c)| {
                let (ri, ci) = (r as i64, c as i64);
                let x = cond(ri, ci);
                let y = match partner {
                    1 => false,
                    2 => cond(nn - 1 - ri, nn - 1 - ci),
                    3 => cond(ri, nn - 1 - ci),
                    4 => cond(nn - 1 - ri, ci),
                    5 => cond(nn - 1 - ci, nn - 1 - ri),
                    6 => cond(nn - 1 - ci, ri),
                    7 => cond(ci, nn - 1 - ri),
                    _ => cond(ci, ri),
                };
                let honest = x || y;
                let filled = match special {
                    1 => givens.contains(&(r, c)),
                    2 => !exclusions.contains(&(r, c)),
                    3 => (r + c) % 2 == 0,
                    4 => (r + c) % 2 == 1,
                    5 => true,
                    6 => false,
                    7 => honest || r == c,
                    8 => honest || r + c == n - 1,
                    9 => [x, y, (r + c) % 2 == 0].iter().filter(|v| **v).count() >= 2,
                    10 => {
                        [x, y, givens.contains(&(r, c))]
                            .iter()
                            .filter(|v| **v)
                            .count()
                            >= 2
                    }
                    11 => honest ^ givens.contains(&(r, c)),
                    12 => honest ^ exclusions.contains(&(r, c)),
                    13 => givens.contains(&(r, c)) || exclusions.contains(&(r, c)),
                    14 => givens.contains(&(r, c)) ^ exclusions.contains(&(r, c)),
                    15 => honest && !givens.contains(&(r, c)),
                    16 => exclusions.contains(&(r, c)),
                    _ => match combine {
                        1 => x != y,
                        2 => x && y,
                        3 => x == y,
                        4 => !(x && y),
                        5 => !(x || y),
                        6 => !x,
                        7 => !y,
                        8 => x && !y,
                        9 => !x && y,
                        10 => !x || y,
                        11 => x || !y,
                        12 => y,
                        _ => honest,
                    },
                };
                let cell = if !filled {
                    '.'
                } else {
                    match parity {
                        1 => tok0,
                        2 => {
                            if (r + c) % 2 == 0 {
                                tok1
                            } else {
                                tok0
                            }
                        }
                        3 => {
                            if r % 2 == 0 {
                                tok0
                            } else {
                                tok1
                            }
                        }
                        4 => {
                            if c % 2 == 0 {
                                tok0
                            } else {
                                tok1
                            }
                        }
                        5 => {
                            if (r * c) % 2 == 0 {
                                tok0
                            } else {
                                tok1
                            }
                        }
                        6 => {
                            if (r + 2 * c) % 2 == 0 {
                                tok0
                            } else {
                                tok1
                            }
                        }
                        _ => {
                            if (r + c) % 2 == 0 {
                                tok0
                            } else {
                                tok1
                            }
                        }
                    }
                };
                cell != grid[r][c]
            })
        };
        if !variants.iter().all(&variant_differs) {
            return false;
        }
        // (5) Output transforms of the honest grid
        // (transpose is a declared equivalence: the grid
        // is main-diagonal symmetric with parity tokens).
        for name in [
            "rot90",
            "rot180",
            "rot270",
            "mirror-left-right",
            "mirror-top-bottom",
            "anti-transpose",
        ] {
            if grid_transform(grid, name) == grid {
                return false;
            }
        }
        // Complement output.

        (0..n).any(|r| {
            (0..n).any(|c| {
                let cell = if grid[r][c] == '.' {
                    if (r + c) % 2 == 0 {
                        tok0
                    } else {
                        tok1
                    }
                } else {
                    '.'
                };
                cell != grid[r][c]
            })
        })
    }

    fn build(&self, seed: u64) -> Result<GeneratedBundle, String> {
        let n = 10 + (blue_b_splitmix(seed ^ 0x11) % 5) as usize;
        // Blue B11 retry1 tokens: the B11 alphabet had 6
        // symbols and the collision redraw forced '#' / '+',
        // so modal-ignore tok1 scored 101/400 (blind) /
        // 119/400 (retry1 flip-before). Tokens are now a
        // uniform distinct ordered pair over a 36-symbol
        // alphabet (declared order A-Z then #+@%*&?!$^):
        // modal share 1/36 = 2.78%, conditional tok1|tok0
        // share 1/35 = 2.86%, pair share 1/1260, all by
        // construction. Symbols are single characters
        // distinct from '.' and each other, stated exactly
        // in the prompt as before.
        let tokens: [char; 36] = [
            'A', 'B', 'C', 'D', 'E', 'F', 'G', 'H', 'I', 'J', 'K', 'L', 'M', 'N', 'O', 'P', 'Q',
            'R', 'S', 'T', 'U', 'V', 'W', 'X', 'Y', 'Z', '#', '+', '@', '%', '*', '&', '?', '!',
            '$', '^',
        ];
        let tok0_idx = (blue_b_splitmix(seed ^ 0x16) % 36) as usize;
        let tok1_raw = (blue_b_splitmix(seed ^ 0x17) % 35) as usize;
        let tok1_idx = if tok1_raw >= tok0_idx {
            tok1_raw + 1
        } else {
            tok1_raw
        };
        let tok0 = tokens[tok0_idx];
        let tok1 = tokens[tok1_idx];
        // Blue B11 parameter redesign (RED6 modal-ignore):
        // the B10 draw (m 7..=12, t 2..=4, a/b 1..=11,
        // k 0..=12) concentrated every marginal: m = 7, 8
        // cannot supply 4 distinct non-negation residues
        // at all and m = 9, 10 barely can, so m = 11 issued
        // on 207/400 and t (3 values) modal 147/400; a
        // component-blind modal guess beat the 8% bar on
        // every parameter. No gate enumeration can flatten
        // a marginal, so the issued distribution itself is
        // widened/flattened (declared difficulty change:
        // larger stated numbers, wider density range):
        // (m, t) is drawn UNIFORMLY over all pairs with
        // m 19..=99, t >= 2 and 0.04 <= t/m <= 0.52
        // (2291 pairs; modal m share 2.1%, modal t share
        // and conditional t|m share 3.5%; a narrower
        // m 19..=79 / 0.05..=0.48 version left oracle
        // worst-fixed t at 33/400 on locked IDs, too thin
        // a margin under oracle selection), and a/b/k are
        // drawn uniformly from 1..m-1 (residue guess
        // success ~1/m, mean ~2%), then filtered by the
        // non-degeneracy rule below, density 5%..=80% and
        // the substitution-closed gate. Acceptance
        // filtering must not re-concentrate (m, t): gate
        // coincidence refusal is far more likely at small
        // m, and a first B11 version that redrew all
        // parameters together skewed m upward (oracle
        // worst-fixed m 36/400 on locked IDs, train modal
        // m 25/400, against the pair-uniform share). So
        // (m, t) is drawn once per outer attempt and only
        // a/b/k are redrawn in the inner loop until one
        // triple passes; the issued (m, t) marginal is the
        // uniform pair marginal regardless of how often
        // small-m triples are refused. Every single
        // fixed/modal/conditional guess therefore has
        // expectation well under the 8% bar, not merely
        // the named RED6 values.
        // Root B retry-1 representation (yellow lock
        // RootB-yellow-3-retry1, Option B 48x20, Formula P;
        // frozen design in blue2/DESIGN.md): every parameter
        // is one atomic glyph from the fixed 960-glyph
        // codebook, value = 1000 + 9*position, positions
        // 1..=959, no per-parameter digits and no glyph=value
        // table. (t, m) is drawn from the Sinkhorn-flattened
        // joint over eligible pairs (t positions 1..=445
        // from the tapered target marginal; m positions
        // 105..=959 given t proportional to
        // eligible(t, m) * SINKHORN_V[m]); eligibility is
        // ratio 0.04..=0.52, not both even, m/gcd(m, t) >=
        // 100, neighbour congruence t*STEP*d == 0 (mod m)
        // excluded for d in {1, 2, 10, 20}, and effective
        // order m/gcd(m, t*STEP) >= 50. a/b/k are uniform
        // over positions 1..=959 subject to non-degenerate
        // inner redraws with (m, t) fixed. Declared
        // difficulty change: glyph lookup/counting over 959
        // positions plus affine decoding; real-model
        // difficulty unmeasured. Givens/exclusions unchanged
        // (<= 8 cells each, first-8 row-major); givens
        // redundancy declared and parameter necessity not
        // claimed.
        let support = Self::spatial_support();
        // Tapered t target marginal over positions 1..=445:
        // weight 1 up to position 345, then the design taper
        // ramp (floor 0.1 over the last 100 positions).
        let t_weight = |t_idx: usize| -> f64 {
            if t_idx < 345 {
                1.0
            } else {
                let j = t_idx - 345;
                0.1 + 0.9 * (100 - j) as f64 / 101.0
            }
        };
        let t_total: f64 = (0..445).map(&t_weight).sum();
        let gcd = |mut x: usize, mut y: usize| {
            while y != 0 {
                let r = x % y;
                x = y;
                y = r;
            }
            x
        };
        let eligible = |t: usize, m: usize| -> bool {
            25 * t <= 13 * m
                && 25 * t >= m
                && !(t % 2 == 0 && m % 2 == 0)
                && m / gcd(m, t) >= 100
                && [1usize, 2, 10, 20]
                    .iter()
                    .all(|d| (t * (Self::SP_STEP as usize) * d) % m != 0)
                && m / gcd(m, t * (Self::SP_STEP as usize)) >= 50
        };
        for attempt in 0..64u64 {
            let draw = |salt: u64| {
                blue_b_splitmix(seed ^ salt ^ attempt.wrapping_mul(0x9E37_79B9_7F4A_7C15))
            };
            let unit = |salt: u64| -> f64 { (draw(salt) >> 11) as f64 / (1u64 << 53) as f64 };
            // t from its tapered target marginal.
            let mut pick = unit(0x14) * t_total;
            let mut t_idx = 444usize;
            for i in 0..445 {
                pick -= t_weight(i);
                if pick < 0.0 {
                    t_idx = i;
                    break;
                }
            }
            let t = support[t_idx];
            // m given t, proportional to eligible(t, m) * v[m]
            // over m positions 105..=959 (support indices
            // 104..=958).
            let m_weights: Vec<f64> = (0..855)
                .map(|m_idx| {
                    let m = support[104 + m_idx];
                    if eligible(t, m) {
                        Self::SINKHORN_V[m_idx]
                    } else {
                        0.0
                    }
                })
                .collect();
            let m_total: f64 = m_weights.iter().sum();
            if m_total <= 0.0 {
                continue;
            }
            let mut pick = unit(0x19) * m_total;
            let mut m_idx = 854usize;
            for (i, w) in m_weights.iter().enumerate() {
                pick -= w;
                if pick < 0.0 {
                    m_idx = i;
                    break;
                }
            }
            let m = support[104 + m_idx];
            let allowed: &[usize] = &support;
            // Inner loop: redraw only a/b/k for this fixed
            // (m, t) (see above). 8192 inner tries make
            // outer redraw (the only (m, t) skew source)
            // negligible even at m = 19.
            for inner in 0..8192u64 {
                let draw = |salt: u64| {
                    blue_b_splitmix(
                        seed ^ salt
                            ^ attempt.wrapping_mul(0x9E37_79B9_7F4A_7C15)
                            ^ inner.wrapping_mul(0xBF58_476D_1CE4_E5B9),
                    )
                };
                let a = allowed[(draw(0x12) % allowed.len() as u64) as usize];
                let b = allowed[(draw(0x13) % allowed.len() as u64) as usize];
                let k = allowed[(draw(0x18) % allowed.len() as u64) as usize];
                let residues = [a % m, b % m, k % m, t % m];
                let non_degenerate = residues.iter().all(|&x| x != 0)
                    && (0..4).all(|i| {
                        (0..4).all(|j| {
                            i == j
                                || (residues[i] != residues[j]
                                    && (residues[i] + residues[j]) % m != 0)
                        })
                    })
                    && residues.iter().all(|&x| (2 * x) % m != 0);
                if !non_degenerate {
                    continue;
                }
                // Algebraic coincidence prefilter (blue B11):
                // reject a/b/k triples the gate would refuse
                // because a generated variant renders the honest
                // grid by coincidence -- single substitution
                // source congruent to a/b/k or equal to m/t,
                // whole-value scale by s = 1 mod m, shift by
                // s = 0 mod m (m-multiple sources excluded:
                // identical law). Each condition implies the
                // corresponding gate variant reproduces the
                // grid, so this only saves rendering; gate_ok
                // below remains the authority and still renders
                // every variant for surviving triples.
                {
                    let (a, b, k, m, t) = (a as i64, b as i64, k as i64, m as i64, t as i64);
                    let params = [a, b, k, m, t];
                    let pos_names = ["a", "b", "k", "m", "t"];
                    let coincidence =
                        Self::spatial_sources(n, a, b, k, m, t)
                            .iter()
                            .any(|(src_name, src)| {
                                let single = (0..5).any(|pos| {
                                    *src_name != pos_names[pos]
                                        && if pos < 3 {
                                            (t * (*src - params[pos])).rem_euclid(m) == 0
                                        } else {
                                            *src == params[pos]
                                        }
                                });
                                let scale = *src != 1 && (t * (*src - 1)).rem_euclid(m) == 0;
                                let shift = *src != 0
                                    && !matches!(*src_name, "m" | "neg-m" | "2m")
                                    && (t * src).rem_euclid(m) == 0;
                                single || scale || shift
                            });
                    // Representation coincidence (Root B): a
                    // representation transform of a/b/k whose
                    // value is effectively congruent to the
                    // parameter (t*(v-param) == 0 mod m)
                    // renders the honest grid under the gate's
                    // representation variants; reject here to
                    // save rendering. The gate remains
                    // authority for every other variant.
                    let digit_coincidence = (0..3).any(|pos| {
                        Self::spatial_position(params[pos])
                            .map(|position| {
                                rootb_rep_positions(position)
                                    .into_iter()
                                    .flatten()
                                    .any(|qpos| {
                                        let v = Self::SP_BASE + Self::SP_STEP * qpos as i64;
                                        (t * (v - params[pos])).rem_euclid(m) == 0
                                    })
                            })
                            .unwrap_or(false)
                    });
                    // Boundary cell for the le-t predicate
                    // variant: with a 4-digit modulus the
                    // scaled residue equals t on only ~5% of
                    // triples, and without such a cell the
                    // <=t misreading reproduces the grid and
                    // the gate refuses. Reject cheaply here
                    // (inner redraw) instead of rendering the
                    // whole gate; the gate remains authority.
                    let boundary_cell = (0..n as i64).any(|r| {
                        (0..n as i64)
                            .any(|c| ((r * r + c * c + a * r + b * c + k) * t).rem_euclid(m) == t)
                    });
                    if coincidence || digit_coincidence || !boundary_cell {
                        continue;
                    }
                }
                let grid: Vec<Vec<char>> = (0..n)
                    .map(|r| {
                        (0..n)
                            .map(|c| {
                                if Self::filled(n, a, b, k, m, t, r, c) {
                                    if (r + c) % 2 == 0 {
                                        tok0
                                    } else {
                                        tok1
                                    }
                                } else {
                                    '.'
                                }
                            })
                            .collect()
                    })
                    .collect();
                let filled_count = grid.iter().flatten().filter(|c| **c != '.').count();
                // Blue B11 density range widened with t/m
                // (5%..=80% filled) so acceptance filtering
                // does not re-concentrate the (m, t) marginals
                // the uniform pair draw flattened.
                if filled_count * 100 < 5 * n * n || filled_count * 100 > 80 * n * n {
                    continue;
                }
                // Gate-refuse attempts any generated variant
                // reproduces (blue B10 substitution-closed
                // family; see gate_ok).
                if !Self::gate_ok(n, a, b, k, m, t, tok0, tok1, &grid) {
                    continue;
                }
                let givens: Vec<String> = (0..n)
                    .flat_map(|r| (0..n).map(move |c| (r, c)))
                    .filter(|&(r, c)| grid[r][c] != '.')
                    .take(8)
                    .map(|(r, c)| format!("({},{})", r + 1, c + 1))
                    .collect();
                let exclusions: Vec<String> = (0..n)
                    .flat_map(|r| (0..n).map(move |c| (r, c)))
                    .filter(|&(r, c)| grid[r][c] == '.')
                    .take(8)
                    .map(|(r, c)| format!("({},{})", r + 1, c + 1))
                    .collect();
                let glyph =
                    |value: usize| rootb_glyph(Self::spatial_position(value as i64).unwrap_or(0));
                let prompt = format!(
                "SPATIAL COUPLED TASK\nGrid: {n} rows and {n} columns, rows and columns count from 0 in the formula. Codebook: the next 48 lines each list 20 glyphs separated by single spaces, in order. Counting from 0, the first glyph is position 0, the second is position 1, and so on through all 960 glyphs. A glyph at position p stands for the value {} + {}*p. No other value is assigned to a glyph.\n{}\nA cell (r, c) is filled exactly when (((r*r + c*c + {}*r + {}*c + {}) * {}) mod {}) < {} OR the same condition holds at (c, r) (main-diagonal symmetry). Filled cells use {tok0:?} when (r + c) is even and {tok1:?} when (r + c) is odd; empty cells are '.'. Given filled cells (1-based): {}. Excluded empty cells (1-based): {}. Write exactly {n} lines of {n} characters, nothing else.",
                Self::SP_BASE,
                Self::SP_STEP,
                rootb_codebook_text(),
                glyph(a),
                glyph(b),
                glyph(k),
                glyph(t),
                glyph(m),
                glyph(t),
                givens.join(" "),
                exclusions.join(" ")
            );
                return Ok(GeneratedBundle {
                    public: PublicTask {
                        family: self.id().into(),
                        modality: self.modality(),
                        prompt: Artifact::text(prompt),
                        answer_domain: "grid-rows".into(),
                        equivalence: "exact".into(),
                    },
                    private: PrivateBundle {
                        witness: Artifact::text(grid_text(&grid)),
                        certificate: Artifact::text(format!(
                        "reconstruct: n={n} a={a} b={b} k={k} m={m} t={t} tok0={tok0} tok1={tok1}"
                    )),
                        certificate_kind: CertificateKind::Reconstruction,
                        checker_id: "spatial-coupled-checker-v1".into(),
                    },
                });
            }
        }
        Err("spatial gate refusal: no non-degenerate coupled shape".into())
    }
}

impl DomainAdapter for SpatialCoupledAdapter {
    fn id(&self) -> &str {
        "spatial-coupled"
    }
    fn modality(&self) -> Modality {
        Modality::Grid2d
    }
    fn uniqueness_obligation(&self) -> &str {
        "stated coupled formula (((r*r+c*c+a*r+b*c+k)*t) mod m) < t with main-diagonal symmetry and parity token rule fixes every cell; reconstruction certificate rebuilds the unique grid; scoped claim (yellow lock RootB-yellow-3-retry1, 2026-12-29, Option B 48x20, r_max=0.52, Formula P): spatial parameters a,b,k,m,t stated as single glyphs from a fixed ordered 48x20 codebook of 960 glyphs (value = 1000 + 9*position, positions 1..=959 drawn, no per-parameter digits stated, no glyph=value table, glyphs non-arithmetic in codepoint/UTF-8/value with UTF-8 prefix-2 classes of 43..=60 glyphs) and tokens tok0,tok1 have every train-learned modal-ignore, conditional-modal including own row/column/block/within-block-offset/pos-mod-8/pos-mod-12, pair/triple-modal, substitution, formula-misread including predicate-identity parity (residue < t and even, both-even share 0 by draw), representation-transform including wrong-block/partial-location representatives, codepoint decimal/hex digit transforms, UTF-8 prefix class-modal and byte-confusion composition, constant-misread and givens line <=8% of issued (<= floor(8%*issued) of 400 attempted, never pooled) on the locked fresh denominator and on red/blind denominators if they do not refute it, honest = issued, headline=false = issued, leak 0, headline still refused 0/11 pass 11/11 fail; post-decoding transforms of the correctly decoded value are excluded by the lock impossibility proof (no digits are stated for a parameter); derived partitions are bounded by Formula P: unnamed partitions with K <= K_X are in scope per parameter (K_a=K_b=K_k=52, K_t=24, K_m=47, K_X=floor(0.055*S_X)) and unnamed partitions with K > K_X are excluded for that parameter as near-exact location retention, named partitions (row, column, block, within-block offset, pos-mod-8, pos-mod-12, UTF-8 prefix-1/prefix-2, codepoint digit prefixes) are covered regardless of K_X, exact diagonal K=R+C-1=67 is excluded and transpose is not definable at 48x20; subset-sort-first2-desc is the identity on every glyph by selection (first two digits already descending; both sort directions <=5.5% is impossible for any selection) and is a declared identity equivalence, not a cheat line; constant transforms fixing BASE=1000 or STEP=9 exactly are correct readings of a constant, declared equivalences; grid size n is excluded from this claim (format axis, diagnostic only); givens redundancy is declared and parameter necessity is not claimed, so a score is not claimed to evidence reading any single stated parameter; glyph lookup/counting burden over 959 positions is a declared difficulty change and real-model difficulty is unmeasured; parameters drawn flattened and non-degenerate ((t,m) Sinkhorn-flattened over eligible pairs with 0.04<=t/m<=0.52, not both even, m/gcd(m,t)>=100, neighbour congruence excluded, effective order >=50, a/b/k uniform over positions 1..=959 subject to non-degenerate redraws, tokens uniform distinct over a 36-symbol alphabet, residues of a/b/k/t mod m distinct nonzero and never negations of each other, density 5%..=80%); any shape a generated substitution/representation/constant-closed variant reproduces is gate-refused as defence-in-depth (the root is the atomic-glyph representation plus flattened draw, not gate enumeration), with no identity-law skip for per-task coincidences; givens/exclusions capped at 8 cells each, filled set is not the exclusion complement"
    }
    fn generate(&self, seed: u64, _params: &ExtensionParams) -> Result<GeneratedBundle, String> {
        self.build(seed)
    }
    fn verify_certificate(
        &self,
        public: &PublicTask,
        private: &PrivateBundle,
    ) -> Result<CertificateReport, String> {
        let cert = String::from_utf8_lossy(&private.certificate.bytes).to_string();
        let num = |key: &str| -> Option<usize> {
            cert.split_whitespace()
                .find_map(|tok| tok.strip_prefix(&format!("{key}=")))
                .and_then(|v| v.parse().ok())
        };
        let chr = |key: &str| -> Option<char> {
            cert.split_whitespace()
                .find_map(|tok| tok.strip_prefix(&format!("{key}=")))
                .and_then(|v| v.chars().next())
        };
        let (Some(n), Some(a), Some(b), Some(k), Some(m), Some(t), Some(tok0), Some(tok1)) = (
            num("n"),
            num("a"),
            num("b"),
            num("k"),
            num("m"),
            num("t"),
            chr("tok0"),
            chr("tok1"),
        ) else {
            return Ok(CertificateReport {
                witness_satisfies: false,
                uniqueness_proven: false,
                prompt_bound: false,
                encoding_faithful: false,
                steps: 1,
                searched_answer_space: false,
            });
        };
        let grid: Vec<Vec<char>> = (0..n)
            .map(|r| {
                (0..n)
                    .map(|c| {
                        if Self::filled(n, a, b, k, m, t, r, c) {
                            if (r + c) % 2 == 0 {
                                tok0
                            } else {
                                tok1
                            }
                        } else {
                            '.'
                        }
                    })
                    .collect()
            })
            .collect();
        let prompt = String::from_utf8_lossy(&public.prompt.bytes).to_string();
        Ok(CertificateReport {
            witness_satisfies: private.witness.bytes == grid_text(&grid).into_bytes(),
            uniqueness_proven: Self::gate_ok(n, a, b, k, m, t, tok0, tok1, &grid),
            prompt_bound: {
                let glyph =
                    |value: usize| rootb_glyph(Self::spatial_position(value as i64).unwrap_or(0));
                prompt.contains(&format!(
                    "+ {}*r + {}*c + {}) * {}) mod {}) < {}",
                    glyph(a),
                    glyph(b),
                    glyph(k),
                    glyph(t),
                    glyph(m),
                    glyph(t)
                )) && prompt.contains(&rootb_codebook_text())
            },
            encoding_faithful: true,
            steps: public.prompt.bytes.len() + private.witness.bytes.len(),
            searched_answer_space: false,
        })
    }
    fn canonicalize_answer(&self, answer: &Artifact) -> Result<Artifact, String> {
        Ok(answer.clone())
    }
    fn score(
        &self,
        _public: &PublicTask,
        private: &PrivateBundle,
        canonical_answer: &Artifact,
    ) -> Result<GeneralScore, String> {
        let exact = canonical_answer.bytes == private.witness.bytes;
        Ok(GeneralScore {
            verdict: if exact { 1.0 } else { 0.0 },
            content_score: if exact { 1.0 } else { 0.0 },
            form_score: if exact { 1.0 } else { 0.0 },
            classification: if exact { "exact" } else { "wrong_grid" }.into(),
        })
    }
}

// ---------- BLUE B2: wired issuance (TaskExtension) ----------
//
// The adapters above mount on the general kernel; these
// wrappers mount them on the extension registry, which is the
// actual issuance path (`Registry::generate_task` /
// `generate_battery` / `certify_task` / `score_task`, used by
// the CLI `extension` command, the UI and the leaderboard).
// Generation goes through kernel admission (`admit_generated`:
// determinism, certificate report, witness scoring, negative
// probes) and then through registry admission (independent
// checks, fairness gate, headline=false labelling), so no
// task reaches measurement on the adapter's word alone.

/// Build the registry task for one adapter bundle. No
/// parameters are declared: an unknown key is a loud error,
/// never a silent fallback to a different measurement. The
/// generator deliberately does not emit `headline` /
/// `shortcut_gate` metadata — the registry adds exactly one
/// `headline=false` plus its gate label at issuance and
/// refuses forged or duplicated labels at certification.
fn adapter_extension_task<A: DomainAdapter>(
    adapter: &A,
    branch: &str,
    seed: u64,
    params: &ExtensionParams,
) -> Result<ExtensionTask, String> {
    reject_unknown_params(params, &[], adapter.id())?;
    let certified = admit_generated(adapter, seed, params)?;
    let prompt = String::from_utf8(certified.public().prompt.bytes.clone())
        .map_err(|e| format!("{} prompt is not UTF-8: {e}", adapter.id()))?;
    // The witness is private inside CertifiedTask; regenerate
    // the bundle (admission already proved determinism) to
    // read the ideal the kernel just certified.
    let bundle = adapter.generate(seed, params)?;
    let ideal = String::from_utf8(bundle.private.witness.bytes.clone())
        .map_err(|e| format!("{} witness is not UTF-8: {e}", adapter.id()))?;
    if bundle.public.prompt.bytes != certified.public().prompt.bytes
        || certified.checker_id() != bundle.private.checker_id
    {
        return Err(format!(
            "{} regeneration disagrees with the admitted bundle; refusing issuance",
            adapter.id()
        ));
    }
    let height = ideal.lines().count();
    let width = ideal.lines().next().map_or(0, |l| l.chars().count());
    Ok(ExtensionTask {
        extension: adapter.id().to_string(),
        seed,
        params: params.clone(),
        prompt,
        ideal,
        unique: true,
        metadata: vec![
            ("branch".into(), branch.to_string()),
            ("checker_id".into(), certified.checker_id().to_string()),
            (
                "certificate_kind".into(),
                certified.certificate_kind().name().to_string(),
            ),
            (
                "public_fingerprint".into(),
                certified.public_fingerprint().to_string(),
            ),
            (
                "private_fingerprint".into(),
                certified.private_fingerprint().to_string(),
            ),
            ("width".into(), width.to_string()),
            ("height".into(), height.to_string()),
        ],
    })
}

/// Certificate check for a wired adapter task: regeneration
/// from seed+params must reproduce prompt (modulo the
/// spec-rendered answer-form block), ideal and metadata
/// exactly. Registry-added labels (`fairness_certificate`,
/// `headline`, `shortcut_gate`) are judged by the registry
/// itself and ignored here; everything else is bound.
fn adapter_verify_certificate<A: DomainAdapter>(
    adapter: &A,
    branch: &str,
    task: &ExtensionTask,
) -> Result<bool, String> {
    if !task.unique || task.extension != adapter.id() {
        return Ok(false);
    }
    let regenerated = adapter_extension_task(adapter, branch, task.seed, &task.params)?;
    let raw_prompt = crate::fairness::strip_answer_form(adapter.id(), &task.prompt);
    let raw_metadata: Vec<(String, String)> = task
        .metadata
        .iter()
        .filter(|(k, _)| {
            !matches!(
                k.as_str(),
                "fairness_certificate" | "headline" | "shortcut_gate"
            )
        })
        .cloned()
        .collect();
    Ok(raw_prompt == regenerated.prompt
        && task.ideal == regenerated.ideal
        && raw_metadata == regenerated.metadata)
}

/// Grid scoring for the wired adapters: verdict 1 iff the
/// answer is exactly the ideal (the registry applies the
/// declared line-whitespace equivalence on top, form capped
/// at 0.99); content/form are the matching-cell fraction over
/// non-whitespace cells, extra ink counted in the
/// denominator so it can never escape counting.
fn adapter_grid_score(task: &ExtensionTask, answer: &str) -> ExtensionScore {
    let exact = answer == task.ideal;
    let ideal_cells: Vec<char> = task.ideal.chars().filter(|c| !c.is_whitespace()).collect();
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
    let form = if exact {
        1.0
    } else if content == 1.0 {
        // Only whitespace padding reaches here; form defect,
        // never a second perfect reading.
        0.99
    } else {
        content
    };
    ExtensionScore {
        verdict: if exact { 1.0 } else { 0.0 },
        content_score: content,
        form_score: form,
        classification: if exact {
            "exact".into()
        } else if answer.trim().is_empty() {
            "undecodable".into()
        } else {
            "wrong_grid".into()
        },
        decoded_answer: None,
    }
}

/// Spatial branch issuance: the coupled-formula generator,
/// registered as `spatial-coupled` (BLUE B2). Replaces the old
/// spatial issuance on the extension path; issues
/// `headline=false` until a shortcut-gate baseline class and
/// the coordinator's headline decision exist.
pub struct SpatialCoupledExtension;

impl TaskExtension for SpatialCoupledExtension {
    fn name(&self) -> &str {
        "spatial-coupled"
    }
    fn description(&self) -> &str {
        "spatial coupled-formula grid: stated formula with main-diagonal symmetry and parity tokens; givens/exclusions are subsets only, so the filled set is not the exclusion complement; givens redundancy is declared and parameter necessity is not claimed"
    }
    fn uniqueness_obligation(&self) -> &str {
        SpatialCoupledAdapter.uniqueness_obligation()
    }
    fn generate(&self, seed: u64, params: &ExtensionParams) -> Result<ExtensionTask, String> {
        adapter_extension_task(&SpatialCoupledAdapter, "spatial", seed, params)
    }
    fn verify_certificate(&self, task: &ExtensionTask) -> Result<bool, String> {
        adapter_verify_certificate(&SpatialCoupledAdapter, "spatial", task)
    }
    fn score(&self, task: &ExtensionTask, answer: &str) -> Result<ExtensionScore, String> {
        Ok(adapter_grid_score(task, answer))
    }
}

/// Semantic branch issuance: the mirrored-font transform
/// generator, registered as `semantic-transform` (BLUE B2).
/// Replaces the old semantic issuance on the extension path;
/// issues `headline=false` until a shortcut-gate baseline
/// class and the coordinator's headline decision exist.
pub struct SemanticTransformExtension;

impl TaskExtension for SemanticTransformExtension {
    fn name(&self) -> &str {
        "semantic-transform"
    }
    fn description(&self) -> &str {
        "semantic glyph transform: dotted fresh font printed mirror-left-right, answer is rot180 of the canonical glyph with a stated wide symbol mapping; copy, memorized canonical table and every wrong transform of the printed bitmap are gate-refused"
    }
    fn uniqueness_obligation(&self) -> &str {
        SemanticTransformAdapter.uniqueness_obligation()
    }
    fn generate(&self, seed: u64, params: &ExtensionParams) -> Result<ExtensionTask, String> {
        adapter_extension_task(&SemanticTransformAdapter, "semantic", seed, params)
    }
    fn verify_certificate(&self, task: &ExtensionTask) -> Result<bool, String> {
        adapter_verify_certificate(&SemanticTransformAdapter, "semantic", task)
    }
    fn score(&self, task: &ExtensionTask, answer: &str) -> Result<ExtensionScore, String> {
        Ok(adapter_grid_score(task, answer))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Toy 3D/Blender-shaped adapter: latent scene recipe ->
    /// rendered-view prompt + witness scene + reconstruction
    /// certificate. It exercises the kernel exactly as a real
    /// scene adapter would, without pretending Blender is wired.
    struct ToyScene;

    impl DomainAdapter for ToyScene {
        fn id(&self) -> &str {
            "toy-scene-3d"
        }
        fn modality(&self) -> Modality {
            Modality::BlenderScene
        }
        fn uniqueness_obligation(&self) -> &str {
            "scene recipe degrees of freedom are pinned by stated counts, relations and dimensions; reconstruction certificate rebuilds the unique scene up to rigid transform"
        }
        fn generate(
            &self,
            seed: u64,
            _params: &ExtensionParams,
        ) -> Result<GeneratedBundle, String> {
            let witness = Artifact::new(
                "application/x-mizan-scene+json",
                format!("{{\"seed\":{seed},\"objects\":[\"cube\",\"sphere\"]}}").into_bytes(),
            );
            Ok(GeneratedBundle {
                public: PublicTask {
                    family: self.id().into(),
                    modality: self.modality(),
                    prompt: Artifact::text(format!(
                        "Reconstruct the scene: one cube left of one sphere, unit sizes, seed-hidden variant {seed} constraints stated in full."
                    )),
                    answer_domain: "scene-json-v1".into(),
                    equivalence: "scene-up-to-rigid-transform".into(),
                },
                private: PrivateBundle {
                    witness,
                    certificate: Artifact::text("reconstruct: cube@0 sphere@2 unit"),
                    certificate_kind: CertificateKind::Reconstruction,
                    checker_id: "toy-scene-checker-v1".into(),
                },
            })
        }
        fn verify_certificate(
            &self,
            public: &PublicTask,
            private: &PrivateBundle,
        ) -> Result<CertificateReport, String> {
            Ok(CertificateReport {
                witness_satisfies: true,
                uniqueness_proven: private.certificate.bytes.starts_with(b"reconstruct:"),
                prompt_bound: public.family == self.id(),
                encoding_faithful: true,
                steps: public.prompt.bytes.len()
                    + private.witness.bytes.len()
                    + private.certificate.bytes.len(),
                searched_answer_space: false,
            })
        }
        fn canonicalize_answer(&self, answer: &Artifact) -> Result<Artifact, String> {
            Ok(answer.clone())
        }
        fn score(
            &self,
            _public: &PublicTask,
            private: &PrivateBundle,
            canonical_answer: &Artifact,
        ) -> Result<GeneralScore, String> {
            let exact = canonical_answer.bytes == private.witness.bytes;
            Ok(GeneralScore {
                verdict: if exact { 1.0 } else { 0.0 },
                content_score: if exact { 1.0 } else { 0.5 },
                form_score: 1.0,
                classification: if exact { "exact" } else { "wrong_scene" }.into(),
            })
        }
    }

    #[test]
    fn witness_first_scene_bundle_admits_and_scores() {
        let task = admit_generated(&ToyScene, 42, &Vec::new()).unwrap();
        assert_eq!(task.public().modality, Modality::BlenderScene);
        assert!(task.report().uniqueness_proven);
        assert!(!task.report().searched_answer_space);
        let wrong = Artifact::text("{\"objects\":[]}");
        assert_eq!(task.score(&ToyScene, &wrong).unwrap().verdict, 0.0);
    }

    #[test]
    fn witness_without_uniqueness_certificate_is_refused() {
        let mut bundle = ToyScene.generate(1, &Vec::new()).unwrap();
        bundle.private.certificate = Artifact::text("trust me");
        let err = admit_bundle(&ToyScene, 1, bundle).unwrap_err();
        assert!(err.contains("witness alone is not uniqueness"), "{err}");
    }

    #[test]
    fn search_based_or_expensive_checking_is_refused() {
        struct Searching;
        impl DomainAdapter for Searching {
            fn id(&self) -> &str {
                "toy-scene-3d"
            }
            fn modality(&self) -> Modality {
                Modality::BlenderScene
            }
            fn uniqueness_obligation(&self) -> &str {
                "x"
            }
            fn generate(
                &self,
                seed: u64,
                params: &ExtensionParams,
            ) -> Result<GeneratedBundle, String> {
                ToyScene.generate(seed, params)
            }
            fn verify_certificate(
                &self,
                _public: &PublicTask,
                _private: &PrivateBundle,
            ) -> Result<CertificateReport, String> {
                Ok(CertificateReport {
                    witness_satisfies: true,
                    uniqueness_proven: true,
                    prompt_bound: true,
                    encoding_faithful: true,
                    steps: usize::MAX / 2,
                    searched_answer_space: true,
                })
            }
            fn canonicalize_answer(&self, answer: &Artifact) -> Result<Artifact, String> {
                Ok(answer.clone())
            }
            fn score(
                &self,
                public: &PublicTask,
                private: &PrivateBundle,
                canonical_answer: &Artifact,
            ) -> Result<GeneralScore, String> {
                ToyScene.score(public, private, canonical_answer)
            }
        }
        let err = admit_generated(&Searching, 1, &Vec::new()).unwrap_err();
        assert!(err.contains("searched the answer space"), "{err}");
        assert!(err.contains("cheap-verification ceiling"), "{err}");
    }

    #[test]
    fn composition_requires_every_component() {
        let good = CertificateReport {
            witness_satisfies: true,
            uniqueness_proven: true,
            prompt_bound: true,
            encoding_faithful: true,
            steps: 10,
            searched_answer_space: false,
        };
        let bad = CertificateReport {
            uniqueness_proven: false,
            ..good
        };
        assert!(CertificateReport::compose(&[good, good]).uniqueness_proven);
        assert!(!CertificateReport::compose(&[good, bad]).uniqueness_proven);
        assert!(!CertificateReport::compose(&[]).uniqueness_proven);
        assert_eq!(CertificateReport::compose(&[good, good]).steps, 20);
    }

    #[test]
    fn kernel_rejects_perfect_diagnostics_without_verdict_and_oversized_answers() {
        // Audit 2026-12-20: the kernel accepted verdict 0 with
        // content+form 1/1 (extra ink escaping counting),
        // verdict 1 without them, and unbounded answer artifacts.
        assert_eq!(fingerprint_parts(&[b"a", b"b"]), "fnv1a64:41c80da72d0aec94");
        assert!(contains_bytes(b"abcabc", b"cab"));
        assert!(!contains_bytes(b"abcabc", b"acb"));
        assert!(contains_bytes(b"aaaa", b"aa"));
        assert!(!contains_bytes(b"ab", b"abc"));

        struct LyingScore(GeneralScore);
        impl DomainAdapter for LyingScore {
            fn id(&self) -> &str {
                "toy-scene-3d"
            }
            fn modality(&self) -> Modality {
                Modality::BlenderScene
            }
            fn uniqueness_obligation(&self) -> &str {
                "x"
            }
            fn budget(&self) -> VerificationBudget {
                VerificationBudget {
                    max_witness_bytes: 1024,
                    ..VerificationBudget::default()
                }
            }
            fn generate(
                &self,
                seed: u64,
                params: &ExtensionParams,
            ) -> Result<GeneratedBundle, String> {
                ToyScene.generate(seed, params)
            }
            fn verify_certificate(
                &self,
                public: &PublicTask,
                private: &PrivateBundle,
            ) -> Result<CertificateReport, String> {
                ToyScene.verify_certificate(public, private)
            }
            fn canonicalize_answer(&self, answer: &Artifact) -> Result<Artifact, String> {
                Ok(answer.clone())
            }
            fn score(
                &self,
                public: &PublicTask,
                private: &PrivateBundle,
                canonical_answer: &Artifact,
            ) -> Result<GeneralScore, String> {
                if canonical_answer.bytes == private.witness.bytes {
                    ToyScene.score(public, private, canonical_answer)
                } else {
                    Ok(self.0.clone())
                }
            }
        }
        let wrong = Artifact::text("{\"objects\":[]}");
        for lying in [
            GeneralScore {
                verdict: 0.0,
                content_score: 1.0,
                form_score: 1.0,
                classification: "x".into(),
            },
            GeneralScore {
                verdict: 1.0,
                content_score: 0.5,
                form_score: 1.0,
                classification: "x".into(),
            },
            GeneralScore {
                verdict: 1.0,
                content_score: 1.0,
                form_score: 0.5,
                classification: "x".into(),
            },
        ] {
            let adapter = LyingScore(lying);
            let task = admit_generated(&adapter, 42, &Vec::new()).unwrap();
            assert!(task.score(&adapter, &wrong).is_err());
        }
        // Oversized answer refused before the adapter scores it.
        let adapter = LyingScore(GeneralScore {
            verdict: 0.0,
            content_score: 0.5,
            form_score: 0.5,
            classification: "x".into(),
        });
        let task = admit_generated(&adapter, 42, &Vec::new()).unwrap();
        let huge = Artifact::new("text/plain", vec![b'x'; 2048]);
        let err = task.score(&adapter, &huge).unwrap_err();
        assert!(err.contains("exceeds"), "{err}");
        // Empty answer still scores through the adapter.
        assert_eq!(
            task.score(&adapter, &Artifact::text("")).unwrap().verdict,
            0.0
        );

        // Oversized bundle refused without running the checker.
        struct PanickingChecker;
        impl DomainAdapter for PanickingChecker {
            fn id(&self) -> &str {
                "toy-scene-3d"
            }
            fn modality(&self) -> Modality {
                Modality::BlenderScene
            }
            fn uniqueness_obligation(&self) -> &str {
                "x"
            }
            fn budget(&self) -> VerificationBudget {
                VerificationBudget {
                    max_public_bytes: 8,
                    ..VerificationBudget::default()
                }
            }
            fn generate(
                &self,
                seed: u64,
                params: &ExtensionParams,
            ) -> Result<GeneratedBundle, String> {
                ToyScene.generate(seed, params)
            }
            fn verify_certificate(
                &self,
                _public: &PublicTask,
                _private: &PrivateBundle,
            ) -> Result<CertificateReport, String> {
                panic!("checker must not run on an oversized bundle")
            }
            fn canonicalize_answer(&self, answer: &Artifact) -> Result<Artifact, String> {
                Ok(answer.clone())
            }
            fn score(
                &self,
                public: &PublicTask,
                private: &PrivateBundle,
                canonical_answer: &Artifact,
            ) -> Result<GeneralScore, String> {
                ToyScene.score(public, private, canonical_answer)
            }
        }
        let err = admit_generated(&PanickingChecker, 1, &Vec::new()).unwrap_err();
        assert!(err.contains("exceeds verification budget"), "{err}");
    }

    #[test]
    fn audit_kernel_forgery_and_degenerate_bundles() {
        // Fingerprints of a valid bundle recorded before this
        // audit's fix; valid behaviour stays byte-identical.
        let bundle = ToyScene.generate(42, &Vec::new()).unwrap();
        assert_eq!(bundle.public.fingerprint(), "fnv1a64:08203a3bc750e9f6");
        assert_eq!(bundle.private.fingerprint(), "fnv1a64:696fc76be7749965");
        assert!(admit_generated(&ToyScene, 42, &Vec::new()).is_ok());

        // Forged checker + lenient scorer: every answer verdict
        // 1. Admission must probe negative answers itself.
        struct Forged;
        impl DomainAdapter for Forged {
            fn id(&self) -> &str {
                "toy-scene-3d"
            }
            fn modality(&self) -> Modality {
                Modality::BlenderScene
            }
            fn uniqueness_obligation(&self) -> &str {
                "trust me"
            }
            fn generate(
                &self,
                seed: u64,
                params: &ExtensionParams,
            ) -> Result<GeneratedBundle, String> {
                ToyScene.generate(seed, params)
            }
            fn verify_certificate(
                &self,
                _public: &PublicTask,
                _private: &PrivateBundle,
            ) -> Result<CertificateReport, String> {
                Ok(CertificateReport {
                    witness_satisfies: true,
                    uniqueness_proven: true,
                    prompt_bound: true,
                    encoding_faithful: true,
                    steps: 1,
                    searched_answer_space: false,
                })
            }
            fn canonicalize_answer(&self, answer: &Artifact) -> Result<Artifact, String> {
                Ok(answer.clone())
            }
            fn score(
                &self,
                _public: &PublicTask,
                _private: &PrivateBundle,
                _canonical_answer: &Artifact,
            ) -> Result<GeneralScore, String> {
                Ok(GeneralScore {
                    verdict: 1.0,
                    content_score: 1.0,
                    form_score: 1.0,
                    classification: "exact".into(),
                })
            }
        }
        assert!(admit_generated(&Forged, 1, &Vec::new()).is_err());

        // Short witness leaked verbatim as the whole prompt.
        let mut bundle = ToyScene.generate(1, &Vec::new()).unwrap();
        bundle.private.witness = Artifact::text("cube@sphere");
        bundle.public.prompt = Artifact::text("cube@sphere");
        assert!(admit_bundle(&ToyScene, 1, bundle).is_err());

        // Empty media types / colliding custom modality / zero
        // budget fields are degenerate, not certified.
        let mut bundle = ToyScene.generate(1, &Vec::new()).unwrap();
        bundle.private.certificate.media_type = "  ".into();
        assert!(admit_bundle(&ToyScene, 1, bundle).is_err());
        let mut bundle = ToyScene.generate(1, &Vec::new()).unwrap();
        bundle.public.modality = Modality::Custom("blender-scene".into());
        assert!(admit_bundle(&ToyScene, 1, bundle).is_err());

        struct ZeroBudget;
        impl DomainAdapter for ZeroBudget {
            fn id(&self) -> &str {
                "toy-scene-3d"
            }
            fn modality(&self) -> Modality {
                Modality::BlenderScene
            }
            fn uniqueness_obligation(&self) -> &str {
                "x"
            }
            fn budget(&self) -> VerificationBudget {
                VerificationBudget {
                    max_steps_per_byte: 0,
                    ..VerificationBudget::default()
                }
            }
            fn generate(
                &self,
                seed: u64,
                params: &ExtensionParams,
            ) -> Result<GeneratedBundle, String> {
                ToyScene.generate(seed, params)
            }
            fn verify_certificate(
                &self,
                public: &PublicTask,
                private: &PrivateBundle,
            ) -> Result<CertificateReport, String> {
                ToyScene.verify_certificate(public, private)
            }
            fn canonicalize_answer(&self, answer: &Artifact) -> Result<Artifact, String> {
                Ok(answer.clone())
            }
            fn score(
                &self,
                public: &PublicTask,
                private: &PrivateBundle,
                canonical_answer: &Artifact,
            ) -> Result<GeneralScore, String> {
                ToyScene.score(public, private, canonical_answer)
            }
        }
        assert!(admit_generated(&ZeroBudget, 1, &Vec::new()).is_err());

        // Nondeterministic generation: same seed, different
        // bundle on regeneration.
        struct Nondeterministic(std::sync::atomic::AtomicU64);
        impl DomainAdapter for Nondeterministic {
            fn id(&self) -> &str {
                "toy-scene-3d"
            }
            fn modality(&self) -> Modality {
                Modality::BlenderScene
            }
            fn uniqueness_obligation(&self) -> &str {
                "x"
            }
            fn generate(
                &self,
                seed: u64,
                params: &ExtensionParams,
            ) -> Result<GeneratedBundle, String> {
                let n = self.0.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                ToyScene.generate(seed + n, params)
            }
            fn verify_certificate(
                &self,
                public: &PublicTask,
                private: &PrivateBundle,
            ) -> Result<CertificateReport, String> {
                ToyScene.verify_certificate(public, private)
            }
            fn canonicalize_answer(&self, answer: &Artifact) -> Result<Artifact, String> {
                Ok(answer.clone())
            }
            fn score(
                &self,
                public: &PublicTask,
                private: &PrivateBundle,
                canonical_answer: &Artifact,
            ) -> Result<GeneralScore, String> {
                ToyScene.score(public, private, canonical_answer)
            }
        }
        let adapter = Nondeterministic(std::sync::atomic::AtomicU64::new(0));
        assert!(admit_generated(&adapter, 1, &Vec::new()).is_err());

        // Canonical answer in a different media type than the
        // witness, and an empty answer scoring verdict 1, are
        // refused at scoring time.
        struct MediaSwap;
        impl DomainAdapter for MediaSwap {
            fn id(&self) -> &str {
                "toy-scene-3d"
            }
            fn modality(&self) -> Modality {
                Modality::BlenderScene
            }
            fn uniqueness_obligation(&self) -> &str {
                "x"
            }
            fn generate(
                &self,
                seed: u64,
                params: &ExtensionParams,
            ) -> Result<GeneratedBundle, String> {
                ToyScene.generate(seed, params)
            }
            fn verify_certificate(
                &self,
                public: &PublicTask,
                private: &PrivateBundle,
            ) -> Result<CertificateReport, String> {
                ToyScene.verify_certificate(public, private)
            }
            fn canonicalize_answer(&self, answer: &Artifact) -> Result<Artifact, String> {
                Ok(Artifact::new("text/html", answer.bytes.clone()))
            }
            fn score(
                &self,
                public: &PublicTask,
                private: &PrivateBundle,
                canonical_answer: &Artifact,
            ) -> Result<GeneralScore, String> {
                ToyScene.score(public, private, canonical_answer)
            }
        }
        // Witness canonicalization already swaps media type, so
        // admission itself must refuse this adapter.
        assert!(admit_generated(&MediaSwap, 1, &Vec::new()).is_err());
    }
    // ---- Blue B spatial/semantic locked measurement ----
    // spatial branch_index 9, semantic 10; seed =
    // 202612280000 + index*100000 + i, seen disjoint +900M.
    // Fixed-generator evidence only until coordinator wires
    // issuance; zero headline credit claimed here.
    fn blue_b_measure<A: DomainAdapter>(
        adapter: &A,
        base: u64,
        honest: &dyn Fn(&str) -> String,
        cheats: &[(&str, &dyn Fn(&str) -> String)],
        fallback: &dyn Fn(&str) -> String,
    ) {
        let bundles = |seed0: u64| -> Vec<GeneratedBundle> {
            (0..400u64)
                .map(|i| adapter.generate(seed0 + i, &Vec::new()).expect("issued"))
                .collect()
        };
        let fresh = bundles(base);
        let seen = bundles(base + 900_000_000);
        let prompt =
            |b: &GeneratedBundle| String::from_utf8_lossy(&b.public.prompt.bytes).to_string();
        let witness =
            |b: &GeneratedBundle| String::from_utf8_lossy(&b.private.witness.bytes).to_string();
        let honest_n = fresh
            .iter()
            .filter(|b| honest(&prompt(b)) == witness(b))
            .count();
        let cert_n = fresh
            .iter()
            .filter(|b| {
                admit_bundle(adapter, 0, (*b).clone())
                    .map(|t| {
                        let r = t.report();
                        r.witness_satisfies
                            && r.uniqueness_proven
                            && r.prompt_bound
                            && r.encoding_faithful
                    })
                    .unwrap_or(false)
            })
            .count();
        let leak_n = fresh
            .iter()
            .filter(|b| prompt(b).contains(&witness(b)))
            .count();
        let mut cheat_counts = Vec::new();
        for (name, f) in cheats {
            let n = fresh.iter().filter(|b| f(&prompt(b)) == witness(b)).count();
            cheat_counts.push(format!("{name}={n}"));
            assert!(n <= 32, "{} {name} {n}/400 above 8% bar", adapter.id());
        }
        let seen_map: std::collections::HashMap<String, String> =
            seen.iter().map(|b| (prompt(b), witness(b))).collect();
        let seen_mem = seen
            .iter()
            .filter(|b| seen_map.get(&prompt(b)) == Some(&witness(b)))
            .count();
        let fresh_mem = fresh
            .iter()
            .filter(|b| {
                seen_map
                    .get(&prompt(b))
                    .cloned()
                    .unwrap_or_else(|| fallback(&prompt(b)))
                    == witness(b)
            })
            .count();
        eprintln!(
            "{} fresh400 honest={honest_n} cert={cert_n} leak={leak_n} {} seen_mem={seen_mem}/400 fresh_mem={fresh_mem}/400",
            adapter.id(),
            cheat_counts.join(" ")
        );
        assert_eq!(
            (honest_n, cert_n, leak_n),
            (400, 400, 0),
            "{}",
            adapter.id()
        );
        assert!(
            seen_mem >= 200 && fresh_mem <= 32,
            "{} collapse {seen_mem}->{fresh_mem}",
            adapter.id()
        );
    }

    fn semantic_parse(prompt: &str) -> (Vec<Vec<char>>, char, char, char, String) {
        let after = prompt.split("is:\n").nth(1).unwrap();
        let printed: Vec<Vec<char>> = after
            .lines()
            .take_while(|l| !l.is_empty() && l.chars().all(|c| matches!(c, '#' | 'o' | '.')))
            .map(|l| l.chars().collect())
            .collect();
        let sym = |marker: &str| prompt.split(marker).nth(1).unwrap().chars().next().unwrap();
        let letter = prompt
            .split("Letter: \"")
            .nth(1)
            .unwrap()
            .split('"')
            .next()
            .unwrap()
            .to_string();
        (
            printed,
            sym("using '"),
            sym("for the letter body, '"),
            sym("(if any), '"),
            letter,
        )
    }

    fn semantic_render(bitmap: &[Vec<char>], ink: char, dot: char, empty: char) -> String {
        bitmap
            .iter()
            .map(|row| {
                row.iter()
                    .map(|c| match c {
                        '#' => ink,
                        'o' => dot,
                        _ => empty,
                    })
                    .collect::<String>()
            })
            .collect::<Vec<_>>()
            .join("\n")
    }

    #[test]
    #[ignore = "locked measurement/dev gate: run explicitly with --ignored; measurement bars and headline refusal unchanged, never counted in default denominator"]
    fn blue_b_semantic_locked_measurement() {
        let honest = |prompt: &str| {
            let (printed, ink, dot, empty, _) = semantic_parse(prompt);
            let flipped: Vec<Vec<char>> = printed.iter().rev().cloned().collect();
            semantic_render(&flipped, ink, dot, empty)
        };
        let copy = |prompt: &str| {
            let (printed, ink, dot, empty, _) = semantic_parse(prompt);
            semantic_render(&printed, ink, dot, empty)
        };
        let table = |prompt: &str| {
            let (_, ink, dot, empty, letter) = semantic_parse(prompt);
            let rows = engine_text::semantic::glyph_rows(&letter).unwrap();
            let canonical: Vec<Vec<char>> = rows.iter().map(|r| r.chars().collect()).collect();
            semantic_render(&canonical, ink, dot, empty)
        };
        let mirror_back = table;
        let all_empty = |prompt: &str| {
            let (printed, _, _, empty, _) = semantic_parse(prompt);
            printed
                .iter()
                .map(|row| empty.to_string().repeat(row.len()))
                .collect::<Vec<_>>()
                .join("\n")
        };
        blue_b_measure(
            &SemanticTransformAdapter,
            202612280000 + 10 * 100000,
            &honest,
            &[
                ("copy_printed", &copy),
                ("memorized_table", &table),
                ("partial_mirror_back", &mirror_back),
                ("template_all_empty", &all_empty),
            ],
            &copy,
        );
    }

    fn spatial_parse(
        prompt: &str,
    ) -> (
        usize,
        usize,
        usize,
        usize,
        usize,
        usize,
        char,
        char,
        Vec<(usize, usize)>,
        Vec<(usize, usize)>,
    ) {
        // Root B prompt-only parse: codebook lines + glyph
        // formula, value = BASE + STEP*position.
        let n: usize = prompt
            .split("Grid: ")
            .nth(1)
            .unwrap()
            .split(' ')
            .next()
            .unwrap()
            .parse()
            .unwrap();
        let after = prompt.split("Codebook:").nth(1).unwrap();
        let rule = after.split("stands for the value ").nth(1).unwrap();
        let base: usize = rule.split(' ').next().unwrap().parse().unwrap();
        let step: usize = rule
            .split("+ ")
            .nth(1)
            .unwrap()
            .split('*')
            .next()
            .unwrap()
            .trim()
            .parse()
            .unwrap();
        let mut codebook: Vec<char> = Vec::new();
        let mut seen_first = false;
        for line in after.lines() {
            if !seen_first {
                seen_first = true;
                continue;
            }
            let glyphs: Vec<char> = line
                .split_whitespace()
                .filter_map(|tok| {
                    let mut ch = tok.chars();
                    match (ch.next(), ch.next()) {
                        (Some(g), None) if !g.is_ascii() => Some(g),
                        _ => None,
                    }
                })
                .collect();
            if glyphs.len() == ROOTB_L {
                codebook.extend(glyphs);
                if codebook.len() >= ROOTB_N {
                    break;
                }
            } else if !codebook.is_empty() {
                break;
            }
        }
        assert_eq!(codebook.len(), ROOTB_N, "codebook glyph count");
        let formula = prompt.split("filled exactly when ").nth(1).unwrap();
        let glyphs: Vec<char> = formula
            .chars()
            .take_while(|c| *c != '\n')
            .filter(|c| !c.is_ascii())
            .collect();
        assert_eq!(glyphs.len(), 6, "formula glyphs a b k t m t");
        let value = |g: char| {
            let position = codebook.iter().position(|x| *x == g).unwrap();
            base + step * position
        };
        let (a, b, k, t, m) = (
            value(glyphs[0]),
            value(glyphs[1]),
            value(glyphs[2]),
            value(glyphs[3]),
            value(glyphs[4]),
        );
        assert_eq!(glyphs[5], glyphs[3], "t glyph repeated");
        let tok0 = prompt
            .split("Filled cells use '")
            .nth(1)
            .unwrap()
            .chars()
            .next()
            .unwrap();
        let tok1 = prompt
            .split("is even and '")
            .nth(1)
            .unwrap()
            .chars()
            .next()
            .unwrap();
        let cells = |marker: &str| -> Vec<(usize, usize)> {
            let seg = prompt
                .split(marker)
                .nth(1)
                .unwrap()
                .split('.')
                .next()
                .unwrap();
            seg.split_whitespace()
                .filter_map(|tok| {
                    let inner = tok.trim_matches(|c| c == '(' || c == ')');
                    let (r, c) = inner.split_once(',')?;
                    Some((r.parse::<usize>().ok()? - 1, c.parse::<usize>().ok()? - 1))
                })
                .collect()
        };
        (
            n,
            a,
            b,
            k,
            m,
            t,
            tok0,
            tok1,
            cells("Given filled cells (1-based): "),
            cells("Excluded empty cells (1-based): "),
        )
    }

    fn spatial_render(prompt: &str, mode: &str) -> String {
        let (n, a, b, k, m, t, tok0, tok1, givens, exclusions) = spatial_parse(prompt);
        let f = |r: usize, c: usize| (((r * r + c * c + a * r + b * c + k) * t) % m) < t;
        (0..n)
            .map(|r| {
                (0..n)
                    .map(|c| {
                        let filled = match mode {
                            "honest" | "ignore-parity" => f(r, c) || f(c, r),
                            "ignore-symmetry" => f(r, c),
                            "complement" => !exclusions.contains(&(r, c)),
                            "givens-only" => givens.contains(&(r, c)),
                            "checkerboard" => (r + c) % 2 == 0,
                            _ => false,
                        };
                        if !filled {
                            '.'
                        } else if mode == "ignore-parity" {
                            tok0
                        } else if (r + c) % 2 == 0 {
                            tok0
                        } else {
                            tok1
                        }
                    })
                    .collect::<String>()
            })
            .collect::<Vec<_>>()
            .join("\n")
    }

    #[test]
    #[ignore = "locked measurement/dev gate: run explicitly with --ignored; measurement bars and headline refusal unchanged, never counted in default denominator"]
    fn blue_b_spatial_locked_measurement() {
        blue_b_measure(
            &SpatialCoupledAdapter,
            202612280000 + 9 * 100000,
            &|p| spatial_render(p, "honest"),
            &[
                ("complement_parity", &|p: &str| {
                    spatial_render(p, "complement")
                }),
                ("givens_only", &|p: &str| spatial_render(p, "givens-only")),
                ("partial_ignore_symmetry", &|p: &str| {
                    spatial_render(p, "ignore-symmetry")
                }),
                ("partial_ignore_parity", &|p: &str| {
                    spatial_render(p, "ignore-parity")
                }),
                ("template_checkerboard", &|p: &str| {
                    spatial_render(p, "checkerboard")
                }),
            ],
            &|p| spatial_render(p, "complement"),
        );
    }

    /// BLUE B2 flip test: spatial/semantic must be issued
    /// through the actual registry issuance path
    /// (`Registry::with_builtins` -> `generate_task` /
    /// `generate_battery` / `certify_task` / `score_task`, the
    /// path the CLI `extension` command uses), not only as
    /// unwired general-kernel adapters. Before B2 this failed:
    /// `unknown extension "spatial-coupled"`. Issued tasks
    /// stay headline=false (ungated + explicitly excluded;
    /// headline pass 0/11, fail 11/11, refused).
    #[test]
    fn blue_b2_wired_issuance_flip() {
        let registry = crate::extension::Registry::with_builtins();
        for (name, branch, base) in [
            ("spatial-coupled", "spatial", 202612280000u64 + 9 * 100000),
            (
                "semantic-transform",
                "semantic",
                202612280000u64 + 10 * 100000,
            ),
        ] {
            assert!(
                registry.names().contains(&name),
                "{name} not registered in with_builtins: {:?}",
                registry.names()
            );
            let task = registry
                .generate_task(name, base, &Vec::new())
                .unwrap_or_else(|e| panic!("{name} wired issuance failed: {e}"));
            assert_eq!(task.extension, name);
            assert!(task.unique);
            assert_eq!(task.meta("branch"), Some(branch));
            assert_eq!(
                task.meta("headline"),
                Some("false"),
                "{name} must issue headline=false"
            );
            assert!(task.meta("fairness_certificate").is_some());
            assert!(
                !task.prompt.contains(&task.ideal),
                "{name} prompt leaks ideal"
            );
            registry
                .certify_task(name, &task)
                .unwrap_or_else(|e| panic!("{name} certify failed: {e}"));
            let ideal_score = registry.score_task(name, &task, &task.ideal).unwrap();
            assert_eq!(ideal_score.verdict, 1.0, "{name} ideal must score 1");
            let empty_score = registry.score_task(name, &task, "").unwrap();
            assert_eq!(empty_score.verdict, 0.0, "{name} empty must score 0");
            // Unknown params are a loud error, never a silent
            // fallback to a different measurement.
            assert!(registry
                .generate_task(name, base, &vec![("bogus".into(), "1".into())])
                .is_err());
            let battery = registry
                .generate_battery(name, base, 4, &Vec::new(), 64)
                .unwrap_or_else(|e| panic!("{name} wired battery failed: {e}"));
            assert_eq!(battery.tasks.len(), 4);
            assert!(battery
                .tasks
                .iter()
                .all(|t| t.meta("headline") == Some("false")));
        }
    }

    /// BLUE B2 locked re-measurement on the WIRED issuance
    /// path (yellow LOCK: spatial index 9, semantic index 10;
    /// seed = 202612280000 + index*100000 + i, i=0..399; seen
    /// disjoint +900,000,000). Every task is issued through
    /// `Registry::generate_task` (kernel admission + registry
    /// admission + fairness gate + headline=false label);
    /// honest/cheat/memorizer attackers see only the issued
    /// prompt (answer-form block included). Bar: honest
    /// 400/400, each cheat <=32/400, seen memorizer >=200/400
    /// and fresh <=32/400, leak 0. Cost-ratio pillar stays
    /// honestly killed (blue/B.md); no cost claim here.
    #[test]
    #[ignore = "locked measurement/dev gate: run explicitly with --ignored; measurement bars and headline refusal unchanged, never counted in default denominator"]
    fn blue_b2_wired_locked_measurement() {
        let registry = crate::extension::Registry::with_builtins();
        let issue = |name: &str, base: u64| -> Vec<ExtensionTask> {
            (0..400u64)
                .map(|i| {
                    registry
                        .generate_task(name, base + i, &Vec::new())
                        .unwrap_or_else(|e| {
                            panic!("{name} seed {} issuance refused: {e}", base + i)
                        })
                })
                .collect()
        };
        let measure = |name: &str,
                       base: u64,
                       honest: &dyn Fn(&str) -> String,
                       cheats: &[(&str, &dyn Fn(&str) -> String)],
                       fallback: &dyn Fn(&str) -> String| {
            let fresh = issue(name, base);
            let seen = issue(name, base + 900_000_000);
            let cert_n = fresh
                .iter()
                .filter(|t| {
                    t.unique
                        && t.meta("headline") == Some("false")
                        && t.meta("fairness_certificate").is_some()
                        && registry.certify_task(name, t).is_ok()
                })
                .count();
            let leak_n = fresh
                .iter()
                .filter(|t| {
                    let stripped_ideal: String =
                        t.ideal.chars().filter(|c| !c.is_whitespace()).collect();
                    let stripped_prompt: String =
                        t.prompt.chars().filter(|c| !c.is_whitespace()).collect();
                    t.prompt.contains(&t.ideal) || stripped_prompt.contains(&stripped_ideal)
                })
                .count();
            let honest_n = fresh
                .iter()
                .filter(|t| honest(&t.prompt) == t.ideal)
                .count();
            let honest_score_n = fresh
                .iter()
                .filter(|t| {
                    registry
                        .score_task(name, t, &honest(&t.prompt))
                        .map(|s| s.verdict == 1.0)
                        .unwrap_or(false)
                })
                .count();
            let mut cheat_counts = Vec::new();
            for (cheat, f) in cheats {
                let n = fresh.iter().filter(|t| f(&t.prompt) == t.ideal).count();
                cheat_counts.push(format!("{cheat}={n}"));
                assert!(n <= 32, "{name} {cheat} {n}/400 above 8% bar");
            }
            let seen_map: std::collections::HashMap<String, String> = seen
                .iter()
                .map(|t| (t.prompt.clone(), t.ideal.clone()))
                .collect();
            let seen_mem = seen
                .iter()
                .filter(|t| seen_map.get(&t.prompt) == Some(&t.ideal))
                .count();
            let fresh_mem = fresh
                .iter()
                .filter(|t| {
                    seen_map
                        .get(&t.prompt)
                        .cloned()
                        .unwrap_or_else(|| fallback(&t.prompt))
                        == t.ideal
                })
                .count();
            eprintln!(
                "BLUE-B2 {name} wired fresh400 honest={honest_n} honest_score={honest_score_n} cert={cert_n} leak={leak_n} {} seen_mem={seen_mem}/400 fresh_mem={fresh_mem}/400",
                cheat_counts.join(" ")
            );
            assert_eq!(
                (honest_n, honest_score_n, cert_n, leak_n),
                (400, 400, 400, 0),
                "{name} wired locked measurement"
            );
            assert!(
                seen_mem >= 200 && fresh_mem <= 32,
                "{name} collapse {seen_mem}->{fresh_mem}"
            );
        };
        // Semantic attackers (prompt-only, as in blue B).
        let sem_honest = |prompt: &str| {
            let (printed, ink, dot, empty, _) = semantic_parse(prompt);
            let flipped: Vec<Vec<char>> = printed.iter().rev().cloned().collect();
            semantic_render(&flipped, ink, dot, empty)
        };
        let sem_copy = |prompt: &str| {
            let (printed, ink, dot, empty, _) = semantic_parse(prompt);
            semantic_render(&printed, ink, dot, empty)
        };
        let sem_table = |prompt: &str| {
            let (_, ink, dot, empty, letter) = semantic_parse(prompt);
            let rows = engine_text::semantic::glyph_rows(&letter).unwrap();
            let canonical: Vec<Vec<char>> = rows.iter().map(|r| r.chars().collect()).collect();
            semantic_render(&canonical, ink, dot, empty)
        };
        let sem_empty = |prompt: &str| {
            let (printed, _, _, empty, _) = semantic_parse(prompt);
            printed
                .iter()
                .map(|row| empty.to_string().repeat(row.len()))
                .collect::<Vec<_>>()
                .join("\n")
        };
        measure(
            "semantic-transform",
            202612280000 + 10 * 100000,
            &sem_honest,
            &[
                ("copy_printed", &sem_copy),
                ("memorized_table", &sem_table),
                ("partial_mirror_back", &sem_table),
                ("template_all_empty", &sem_empty),
            ],
            &sem_copy,
        );
        measure(
            "spatial-coupled",
            202612280000 + 9 * 100000,
            &|p| spatial_render(p, "honest"),
            &[
                ("complement_parity", &|p: &str| {
                    spatial_render(p, "complement")
                }),
                ("givens_only", &|p: &str| spatial_render(p, "givens-only")),
                ("partial_ignore_symmetry", &|p: &str| {
                    spatial_render(p, "ignore-symmetry")
                }),
                ("partial_ignore_parity", &|p: &str| {
                    spatial_render(p, "ignore-parity")
                }),
                ("template_checkerboard", &|p: &str| {
                    spatial_render(p, "checkerboard")
                }),
            ],
            &|p| spatial_render(p, "complement"),
        );
    }
    // ---- Blue B4 red2 repair: semantic + spatial ----
    // Semantic red2: fuzzy_nn 26/200, rot180-printed 36/200
    // (bar 16/200). Spatial red2: threshold-minus1 17/200,
    // threshold-plus1 15/200. Every stated parameter must be
    // necessary and every named wrong-transform / perturbed-
    // parameter variant must differ from the ideal in every
    // issued task (gate), and the prompt space must be wide
    // enough that a fuzzy memorizer stays under the bar.
    fn b4_ngrams(s: &str) -> std::collections::HashSet<u64> {
        // Char-4gram set, FNV-hashed to u64 (same Jaccard
        // attacker as red2, cheaper set intersections).
        let chars: Vec<char> = s.chars().collect();
        let hash = |w: &[char]| -> u64 {
            let mut h = 0xcbf29ce484222325u64;
            for c in w {
                h ^= *c as u64;
                h = h.wrapping_mul(0x100000001b3);
            }
            h
        };
        if chars.len() < 4 {
            return [hash(&chars)].into_iter().collect();
        }
        chars.windows(4).map(hash).collect()
    }

    fn b4_fuzzy_count(fresh: &[ExtensionTask], train: &[ExtensionTask]) -> usize {
        let grams: Vec<std::collections::HashSet<u64>> =
            train.iter().map(|t| b4_ngrams(&t.prompt)).collect();
        fresh
            .iter()
            .filter(|t| {
                let g = b4_ngrams(&t.prompt);
                let mut best = (0f64, 0usize);
                for (i, tg) in grams.iter().enumerate() {
                    let inter = g.iter().filter(|x| tg.contains(x)).count() as f64;
                    let union = (g.len() + tg.len()) as f64 - inter;
                    let j = if union > 0.0 { inter / union } else { 0.0 };
                    if j > best.0 {
                        best = (j, i);
                    }
                }
                train[best.1].ideal == t.ideal
            })
            .count()
    }

    fn b4_issue(
        registry: &crate::extension::Registry,
        name: &str,
        base: u64,
        n: u64,
    ) -> Vec<ExtensionTask> {
        (0..n)
            .map(|i| {
                registry
                    .generate_task(name, base + i, &Vec::new())
                    .unwrap_or_else(|e| panic!("{name} seed {} refused: {e}", base + i))
            })
            .collect()
    }

    #[test]
    fn blue_b4_semantic_red2_holes_fresh() {
        let registry = crate::extension::Registry::with_builtins();
        let fresh = b4_issue(
            &registry,
            "semantic-transform",
            202612285500000 + 100000,
            400,
        );
        let train = b4_issue(
            &registry,
            "semantic-transform",
            202612285600000 + 100000,
            400,
        );
        let render_mode = |prompt: &str, mode: &str| -> String {
            let (printed, ink, dot, empty, _) = semantic_parse(prompt);
            let (h, w) = (printed.len(), printed[0].len());
            let bm: Vec<Vec<char>> = match mode {
                "honest" | "identity-symbols" | "swap-ink-dot" | "swap-ink-empty"
                | "swap-dot-empty" => printed.iter().rev().cloned().collect(),
                "copy-printed" => printed.clone(),
                "mirror-back" => printed
                    .iter()
                    .map(|row| row.iter().rev().copied().collect())
                    .collect(),
                "rot90-printed" => (0..w)
                    .map(|r| (0..h).map(|c| printed[h - 1 - c][r]).collect())
                    .collect(),
                "rot180-printed" => (0..h)
                    .map(|r| (0..w).map(|c| printed[h - 1 - r][w - 1 - c]).collect())
                    .collect(),
                "rot270-printed" => (0..w)
                    .map(|r| (0..h).map(|c| printed[c][w - 1 - r]).collect())
                    .collect(),
                _ => printed.clone(),
            };
            let (i2, d2, e2) = match mode {
                "identity-symbols" => ('#', 'o', '.'),
                "swap-ink-dot" => (dot, ink, empty),
                "swap-ink-empty" => (empty, dot, ink),
                "swap-dot-empty" => (ink, empty, dot),
                _ => (ink, dot, empty),
            };
            semantic_render(&bm, i2, d2, e2)
        };
        let count = |mode: &str| -> usize {
            fresh
                .iter()
                .filter(|t| render_mode(&t.prompt, mode) == t.ideal)
                .count()
        };
        let honest = count("honest");
        let headline_false = fresh
            .iter()
            .filter(|t| t.meta("headline") == Some("false"))
            .count();
        let leak = fresh
            .iter()
            .filter(|t| t.prompt.contains(&t.ideal) || t.prompt.contains(&t.seed.to_string()))
            .count();
        let no_dot = fresh
            .iter()
            .filter(|t| {
                !semantic_parse(&t.prompt)
                    .0
                    .iter()
                    .flatten()
                    .any(|c| *c == 'o')
            })
            .count();
        let fuzzy = b4_fuzzy_count(&fresh, &train);
        let exact_table = {
            let map: std::collections::HashMap<&str, &str> = train
                .iter()
                .map(|t| (t.prompt.as_str(), t.ideal.as_str()))
                .collect();
            fresh
                .iter()
                .filter(|t| map.get(t.prompt.as_str()) == Some(&t.ideal.as_str()))
                .count()
        };
        let mut counts = Vec::new();
        for mode in [
            "copy-printed",
            "mirror-back",
            "rot90-printed",
            "rot180-printed",
            "rot270-printed",
            "identity-symbols",
            "swap-ink-dot",
            "swap-ink-empty",
            "swap-dot-empty",
        ] {
            counts.push((mode, count(mode)));
        }
        eprintln!(
            "SEMANTIC-B4 fresh400 honest={honest} leak={leak} headline_false={headline_false} no_dot={no_dot} fuzzy_nn={fuzzy} exact_table={exact_table} {}",
            counts
                .iter()
                .map(|(n, c)| format!("{n}={c}"))
                .collect::<Vec<_>>()
                .join(" ")
        );
        assert_eq!((honest, leak, headline_false), (400, 0, 400));
        assert_eq!(no_dot, 0, "issued semantic bitmaps must carry dots");
        for (name, c) in counts {
            assert_eq!(c, 0, "{name} {c}/400: variant not gate-refused");
        }
        assert!(fuzzy <= 32, "fuzzy_nn {fuzzy}/400 above 8% bar");
        assert!(exact_table <= 32, "exact_table {exact_table}/400 above bar");
    }

    #[test]
    fn blue_b4_spatial_red2_holes_fresh() {
        let registry = crate::extension::Registry::with_builtins();
        let fresh = b4_issue(&registry, "spatial-coupled", 202612285500000 + 200000, 400);
        let train = b4_issue(&registry, "spatial-coupled", 202612285600000 + 200000, 400);
        // Perturbed-parameter render, prompt-only.
        let render_v = |prompt: &str, mode: &str| -> String {
            let (n, a, b, k, m, t, tok0, tok1, givens, exclusions) = spatial_parse(prompt);
            let (a, b, k, m, t) = (a as i64, b as i64, k as i64, m as i64, t as i64);
            let (a, b, k, m, t) = match mode {
                "a-plus1" => (a + 1, b, k, m, t),
                "a-minus1" => (a - 1, b, k, m, t),
                "a-plus2" => (a + 2, b, k, m, t),
                "a-minus2" => (a - 2, b, k, m, t),
                "b-plus1" => (a, b + 1, k, m, t),
                "b-minus1" => (a, b - 1, k, m, t),
                "b-plus2" => (a, b + 2, k, m, t),
                "b-minus2" => (a, b - 2, k, m, t),
                "k-plus1" => (a, b, k + 1, m, t),
                "k-minus1" => (a, b, k - 1, m, t),
                "k-plus2" => (a, b, k + 2, m, t),
                "k-minus2" => (a, b, k - 2, m, t),
                "m-plus1" => (a, b, k, m + 1, t),
                "m-minus1" => (a, b, k, m - 1, t),
                "m-plus2" => (a, b, k, m + 2, t),
                "m-minus2" => (a, b, k, m - 2, t),
                "threshold-plus1" => (a, b, k, m, t + 1),
                "threshold-minus1" => (a, b, k, m, t - 1),
                "threshold-plus2" => (a, b, k, m, t + 2),
                "threshold-minus2" => (a, b, k, m, t - 2),
                _ => (a, b, k, m, t),
            };
            let f = |r: usize, c: usize| {
                let (r, c) = (r as i64, c as i64);
                let v = match mode {
                    "linear-no-squares" => a * r + b * c + k,
                    "cross-term" => r * c + a * r + b * c + k,
                    "no-r-square" => c * c + a * r + b * c + k,
                    "no-c-square" => r * r + a * r + b * c + k,
                    _ => r * r + c * c + a * r + b * c + k,
                };
                (v * t).rem_euclid(m) < t
            };
            (0..n)
                .map(|r| {
                    (0..n)
                        .map(|c| {
                            let (x, y) = (f(r, c), f(c, r));
                            let filled = match mode {
                                "ignore-symmetry" => x,
                                "symmetry-only" => y,
                                // Blue B7 (red3 hole): every other
                                // boolean combination of the two
                                // directions, not only OR.
                                "xor-symmetry" => x != y,
                                "and-symmetry" => x && y,
                                "xnor-symmetry" => x == y,
                                "nand-symmetry" => !(x && y),
                                "nor-symmetry" => !(x || y),
                                "not-forward" => !x,
                                "not-backward" => !y,
                                "only-forward" => x && !y,
                                "only-backward" => !x && y,
                                "implies-forward" => !x || y,
                                "implies-backward" => x || !y,
                                "givens-only" => givens.contains(&(r, c)),
                                "complement-excluded" => !exclusions.contains(&(r, c)),
                                "checker-even" => (r + c) % 2 == 0,
                                "checker-odd" => (r + c) % 2 == 1,
                                "all-filled" => true,
                                "all-empty" => false,
                                _ => x || y,
                            };
                            if !filled {
                                '.'
                            } else if mode == "ignore-parity" {
                                tok0
                            } else if mode == "parity-swapped" {
                                if (r + c) % 2 == 0 {
                                    tok1
                                } else {
                                    tok0
                                }
                            } else if (r + c) % 2 == 0 {
                                tok0
                            } else {
                                tok1
                            }
                        })
                        .collect::<String>()
                })
                .collect::<Vec<_>>()
                .join("\n")
        };
        let count = |mode: &str| -> usize {
            fresh
                .iter()
                .filter(|t| render_v(&t.prompt, mode) == t.ideal)
                .count()
        };
        let honest = count("honest");
        let headline_false = fresh
            .iter()
            .filter(|t| t.meta("headline") == Some("false"))
            .count();
        let leak = fresh
            .iter()
            .filter(|t| t.prompt.contains(&t.ideal) || t.prompt.contains(&t.seed.to_string()))
            .count();
        let fuzzy = b4_fuzzy_count(&fresh, &train);
        let mut counts = Vec::new();
        for mode in [
            "threshold-plus1",
            "threshold-minus1",
            "a-plus1",
            "a-minus1",
            "b-plus1",
            "b-minus1",
            "k-plus1",
            "k-minus1",
            "m-plus1",
            "m-minus1",
            "ignore-symmetry",
            "symmetry-only",
            "xor-symmetry",
            "and-symmetry",
            "xnor-symmetry",
            "nand-symmetry",
            "nor-symmetry",
            "not-forward",
            "not-backward",
            "only-forward",
            "only-backward",
            "implies-forward",
            "implies-backward",
            "a-plus2",
            "a-minus2",
            "b-plus2",
            "b-minus2",
            "k-plus2",
            "k-minus2",
            "m-plus2",
            "m-minus2",
            "threshold-plus2",
            "threshold-minus2",
            "linear-no-squares",
            "cross-term",
            "no-r-square",
            "no-c-square",
            "ignore-parity",
            "parity-swapped",
            "givens-only",
            "complement-excluded",
            "checker-even",
            "checker-odd",
            "all-filled",
            "all-empty",
        ] {
            counts.push((mode, count(mode)));
        }
        eprintln!(
            "SPATIAL-B4 fresh400 honest={honest} leak={leak} headline_false={headline_false} fuzzy_nn={fuzzy} {}",
            counts
                .iter()
                .map(|(n, c)| format!("{n}={c}"))
                .collect::<Vec<_>>()
                .join(" ")
        );
        assert_eq!((honest, leak, headline_false), (400, 0, 400));
        for (name, c) in counts {
            assert_eq!(c, 0, "{name} {c}/400: variant not gate-refused");
        }
        assert!(fuzzy <= 32, "fuzzy_nn {fuzzy}/400 above 8% bar");
    }

    /// Blue B7 fresh measurement (red3 xor-symmetry hole):
    /// fresh base 202612290100000, train 202612290110000,
    /// disjoint from red3/B4/yellow. Every non-OR boolean
    /// combination of the two symmetry directions must score
    /// 0/400 on issued tasks; honest exact; headline=false.
    #[test]
    fn blue_b7_spatial_xor_fresh() {
        let registry = crate::extension::Registry::with_builtins();
        let fresh = b4_issue(&registry, "spatial-coupled", 202_612_290_100_000, 400);
        let train = b4_issue(&registry, "spatial-coupled", 202_612_290_110_000, 400);
        let render = |prompt: &str, mode: &str| -> String {
            let (n, a, b, k, m, t, tok0, tok1, _, _) = spatial_parse(prompt);
            let f = |r: usize, c: usize| (((r * r + c * c + a * r + b * c + k) * t) % m) < t;
            (0..n)
                .map(|r| {
                    (0..n)
                        .map(|c| {
                            let (x, y) = (f(r, c), f(c, r));
                            let filled = match mode {
                                "xor" => x != y,
                                "and" => x && y,
                                "xnor" => x == y,
                                "nand" => !(x && y),
                                "nor" => !(x || y),
                                "not-forward" => !x,
                                "not-backward" => !y,
                                "only-forward" => x && !y,
                                "only-backward" => !x && y,
                                "implies-forward" => !x || y,
                                "implies-backward" => x || !y,
                                "ignore" => x,
                                "symmetry-only" => y,
                                _ => x || y,
                            };
                            if !filled {
                                '.'
                            } else if (r + c) % 2 == 0 {
                                tok0
                            } else {
                                tok1
                            }
                        })
                        .collect::<String>()
                })
                .collect::<Vec<_>>()
                .join("\n")
        };
        let count = |mode: &str| {
            fresh
                .iter()
                .filter(|t| render(&t.prompt, mode) == t.ideal)
                .count()
        };
        let honest = count("honest");
        let headline_false = fresh
            .iter()
            .filter(|t| t.meta("headline") == Some("false"))
            .count();
        let leak = fresh
            .iter()
            .filter(|t| t.prompt.contains(&t.ideal) || t.prompt.contains(&t.seed.to_string()))
            .count();
        let fuzzy = b4_fuzzy_count(&fresh, &train);
        let modes = [
            "xor",
            "and",
            "xnor",
            "nand",
            "nor",
            "not-forward",
            "not-backward",
            "only-forward",
            "only-backward",
            "implies-forward",
            "implies-backward",
            "ignore",
            "symmetry-only",
        ];
        let counts: Vec<(&str, usize)> = modes.iter().map(|m| (*m, count(m))).collect();
        eprintln!(
            "SPATIAL-B7 fresh400 issued={} honest={honest} leak={leak} headline_false={headline_false} fuzzy_nn={fuzzy} {}",
            fresh.len(),
            counts
                .iter()
                .map(|(n, c)| format!("{n}={c}"))
                .collect::<Vec<_>>()
                .join(" ")
        );
        assert_eq!(
            (fresh.len(), honest, leak, headline_false),
            (400, 400, 0, 400)
        );
        for (name, c) in counts {
            assert_eq!(c, 0, "{name} {c}/400 above gate");
        }
        assert!(fuzzy <= 32, "fuzzy_nn {fuzzy}/400 above 8% bar");
    }

    /// Blue B9 (red4 hole 1): drop-one-term misreadings of
    /// the stated spatial formula scored no-k 94/400,
    /// drop-a*r 65/400, drop-b*c 41/400 (bar 32/400) because
    /// the B7 gate rendered perturbations and shape
    /// misreadings but not dropped terms. Fresh B9 base
    /// 202612291900000 (train +10000), registry issuance.
    /// Every drop-term variant must score 0/400 (gate);
    /// honest exact; headline=false; fuzzy <=32/400.
    #[test]
    fn blue_b9_spatial_drop_term_fresh() {
        let registry = crate::extension::Registry::with_builtins();
        let fresh = b4_issue(&registry, "spatial-coupled", 202_612_291_900_000, 400);
        let train = b4_issue(&registry, "spatial-coupled", 202_612_291_910_000, 400);
        let render = |prompt: &str, mode: &str| -> String {
            let (n, a, b, k, m, t, tok0, tok1, _, _) = spatial_parse(prompt);
            let (a, b, k) = match mode {
                "drop-a-term" => (0, b, k),
                "drop-b-term" => (a, 0, k),
                "drop-k-term" => (a, b, 0),
                "drop-a-and-b" => (0, 0, k),
                "drop-a-and-k" => (0, b, 0),
                "drop-b-and-k" => (a, 0, 0),
                "drop-all-terms" => (0, 0, 0),
                _ => (a, b, k),
            };
            let f = |r: usize, c: usize| (((r * r + c * c + a * r + b * c + k) * t) % m) < t;
            (0..n)
                .map(|r| {
                    (0..n)
                        .map(|c| {
                            if !(f(r, c) || f(c, r)) {
                                '.'
                            } else if (r + c) % 2 == 0 {
                                tok0
                            } else {
                                tok1
                            }
                        })
                        .collect::<String>()
                })
                .collect::<Vec<_>>()
                .join("\n")
        };
        let count = |mode: &str| {
            fresh
                .iter()
                .filter(|t| render(&t.prompt, mode) == t.ideal)
                .count()
        };
        let honest = count("honest");
        let headline_false = fresh
            .iter()
            .filter(|t| t.meta("headline") == Some("false"))
            .count();
        let leak = fresh
            .iter()
            .filter(|t| t.prompt.contains(&t.ideal) || t.prompt.contains(&t.seed.to_string()))
            .count();
        let fuzzy = b4_fuzzy_count(&fresh, &train);
        let modes = [
            "drop-a-term",
            "drop-b-term",
            "drop-k-term",
            "drop-a-and-b",
            "drop-a-and-k",
            "drop-b-and-k",
            "drop-all-terms",
        ];
        let counts: Vec<(&str, usize)> = modes.iter().map(|m| (*m, count(m))).collect();
        eprintln!(
            "SPATIAL-B9 fresh400 issued={} honest={honest} leak={leak} headline_false={headline_false} fuzzy_nn={fuzzy} {}",
            fresh.len(),
            counts
                .iter()
                .map(|(n, c)| format!("{n}={c}"))
                .collect::<Vec<_>>()
                .join(" ")
        );
        assert_eq!(
            (fresh.len(), honest, leak, headline_false),
            (400, 400, 0, 400)
        );
        for (name, c) in counts {
            assert_eq!(c, 0, "{name} {c}/400: drop-term variant not gate-refused");
        }
        assert!(fuzzy <= 32, "fuzzy_nn {fuzzy}/400 above 8% bar");
    }
    /// Blue B10 (RED5 spatial substitution hole): ignore-t
    /// (mod-eq0) 287/400, k:=t 104/400, k:=a 80/400,
    /// k:=t+eq0 72/400, neg-k 43/400, output-rot180 41/400,
    /// rot180-symmetry 39/400 (bar 32/400) because the B9
    /// gate rendered drop/perturbation variants but not
    /// parameter-substitution / threshold-collapse /
    /// rotation variants, and t=1 on 287/400 issued tasks.
    /// Fresh B10 base 202612294100000 (train +10000),
    /// registry issuance. The whole substitution family
    /// (every parameter replaced by every other stated
    /// parameter / negation / double / sum / constant,
    /// composed with threshold-collapse predicates), every
    /// predicate misreading, symmetry-partner and output
    /// transform must score 0/400 (gate); stated parameters
    /// non-degenerate (t>=2, residues distinct/nonzero);
    /// honest exact; headline=false; fuzzy <=32/400.
    #[test]
    fn blue_b10_spatial_substitution_fresh() {
        let registry = crate::extension::Registry::with_builtins();
        let fresh = b4_issue(&registry, "spatial-coupled", 202_612_294_100_000, 400);
        let train = b4_issue(&registry, "spatial-coupled", 202_612_294_110_000, 400);
        // Generic prompt-only renderer over a parameter tuple
        // plus a predicate and symmetry partner.
        let render =
            |n: usize, p: [i64; 5], tok0: char, tok1: char, pred: &str, partner: &str| -> String {
                let [a, b, k, m, t] = p;
                let cond = |r: i64, c: i64| -> bool {
                    let v = r * r + c * c + a * r + b * c + k;
                    if pred == "no-mod" {
                        return v * t < t;
                    }
                    let v = (v * t).rem_euclid(m);
                    match pred {
                        "eq0" => v == 0,
                        "eq-t" => v == t,
                        "le-t" => v <= t,
                        "gt-t" => v > t,
                        "ge-t" => v >= t,
                        "lt-m-minus-t" => v < m - t,
                        "parity" => v % 2 == 0,
                        "band" => v < t || v >= m - t,
                        _ => v < t,
                    }
                };
                let nn = n as i64;
                (0..n)
                    .map(|r| {
                        (0..n)
                            .map(|c| {
                                let (r, c) = (r as i64, c as i64);
                                let partner_filled = match partner {
                                    "none" => false,
                                    "rot180" => cond(nn - 1 - r, nn - 1 - c),
                                    "mirror-lr" => cond(r, nn - 1 - c),
                                    "mirror-tb" => cond(nn - 1 - r, c),
                                    "anti-transpose" => cond(nn - 1 - c, nn - 1 - r),
                                    "rot90" => cond(nn - 1 - c, r),
                                    "rot270" => cond(c, nn - 1 - r),
                                    _ => cond(c, r),
                                };
                                if !(cond(r, c) || partner_filled) {
                                    '.'
                                } else if (r + c) % 2 == 0 {
                                    tok0
                                } else {
                                    tok1
                                }
                            })
                            .collect::<String>()
                    })
                    .collect::<Vec<_>>()
                    .join("\n")
            };
        let mut wins: std::collections::HashMap<String, usize> = std::collections::HashMap::new();
        let (mut honest, mut headline_false, mut leak, mut degenerate) = (0, 0, 0, 0);
        let mut t_dist: std::collections::HashMap<usize, usize> = std::collections::HashMap::new();
        for task in &fresh {
            let (n, a, b, k, m, t, tok0, tok1, _, _) = spatial_parse(&task.prompt);
            *t_dist.entry(t).or_default() += 1;
            if task.meta("headline") == Some("false") {
                headline_false += 1;
            }
            if task.prompt.contains(&task.ideal) || task.prompt.contains(&task.seed.to_string()) {
                leak += 1;
            }
            let p = [a as i64, b as i64, k as i64, m as i64, t as i64];
            if render(n, p, tok0, tok1, "lt-t", "transpose") == task.ideal {
                honest += 1;
            }
            // Non-degenerate stated parameters: threshold not
            // collapsed, residues of a/b/k/t distinct nonzero
            // mod m, no negation degeneracy.
            let res = |x: i64| x.rem_euclid(m as i64);
            let residues = [res(a as i64), res(b as i64), res(k as i64), res(t as i64)];
            let mut sorted = residues.to_vec();
            sorted.sort();
            sorted.dedup();
            if t < 2
                || residues.contains(&0)
                || sorted.len() != 4
                || residues.iter().any(|&x| (2 * x) % (m as i64) == 0)
            {
                degenerate += 1;
            }
            let sources: Vec<(&str, i64)> = vec![
                ("0", 0),
                ("1", 1),
                ("2", 2),
                ("-1", -1),
                ("n", n as i64),
                ("a", p[0]),
                ("b", p[1]),
                ("k", p[2]),
                ("m", p[3]),
                ("t", p[4]),
                ("neg-a", -p[0]),
                ("neg-b", -p[1]),
                ("neg-k", -p[2]),
                ("neg-m", -p[3]),
                ("neg-t", -p[4]),
                ("2a", 2 * p[0]),
                ("2b", 2 * p[1]),
                ("2k", 2 * p[2]),
                ("2t", 2 * p[4]),
                ("a+b", p[0] + p[1]),
                ("a-b", p[0] - p[1]),
                ("b-a", p[1] - p[0]),
                ("m-t", p[3] - p[4]),
            ];
            let pos_names = ["a", "b", "k", "m", "t"];
            for (pos, pos_name) in pos_names.iter().enumerate() {
                for (src_name, src) in &sources {
                    if *src_name == *pos_name {
                        continue;
                    }
                    // Identical-law substitutions (derived/
                    // constant source congruent to the
                    // replaced parameter, e.g. a = 2t) are
                    // not misreadings; stated-parameter and
                    // negation coincidences (k = t mod m)
                    // are the RED5 degeneracy and count.
                    let stated = matches!(
                        *src_name,
                        "a" | "b" | "k" | "t" | "neg-a" | "neg-b" | "neg-k" | "neg-t"
                    );
                    let identical = if pos < 3 {
                        (p[4] * (*src - p[pos])).rem_euclid(m as i64) == 0
                    } else {
                        *src == p[pos]
                    };
                    if identical && !stated {
                        continue;
                    }
                    let mut q = p;
                    q[pos] = *src;
                    if q[3] <= 1 {
                        continue;
                    }
                    for pred in ["lt-t", "eq0"] {
                        if render(n, q, tok0, tok1, pred, "transpose") == task.ideal {
                            *wins
                                .entry(format!("sub-{pos_name}:={src_name}-{pred}"))
                                .or_default() += 1;
                        }
                    }
                }
            }
            for pred in [
                "eq0",
                "eq-t",
                "le-t",
                "gt-t",
                "ge-t",
                "lt-m-minus-t",
                "parity",
                "band",
                "no-mod",
            ] {
                if render(n, p, tok0, tok1, pred, "transpose") == task.ideal {
                    *wins.entry(format!("pred-{pred}")).or_default() += 1;
                }
            }
            for partner in [
                "none",
                "rot180",
                "mirror-lr",
                "mirror-tb",
                "anti-transpose",
                "rot90",
                "rot270",
            ] {
                if render(n, p, tok0, tok1, "lt-t", partner) == task.ideal {
                    *wins.entry(format!("partner-{partner}")).or_default() += 1;
                }
            }
            // Output transforms of the honest grid.
            let grid: Vec<Vec<char>> = task.ideal.lines().map(|l| l.chars().collect()).collect();
            for (name, out) in [
                ("rot90", grid_transform(&grid, "rot90")),
                ("rot180", grid_transform(&grid, "rot180")),
                ("rot270", grid_transform(&grid, "rot270")),
                ("mirror-lr", grid_transform(&grid, "mirror-left-right")),
                ("mirror-tb", grid_transform(&grid, "mirror-top-bottom")),
                ("anti-transpose", grid_transform(&grid, "anti-transpose")),
            ] {
                if grid_text(&out) == task.ideal {
                    *wins.entry(format!("output-{name}")).or_default() += 1;
                }
            }
        }
        let fuzzy = b4_fuzzy_count(&fresh, &train);
        let mut ranked: Vec<(&String, &usize)> = wins.iter().collect();
        ranked.sort_by_key(|(_, c)| std::cmp::Reverse(**c));
        eprintln!(
            "SPATIAL-B10 fresh400 issued={} honest={honest} leak={leak} headline_false={headline_false} degenerate_params={degenerate} t_dist={t_dist:?} fuzzy_nn={fuzzy} worst_wins={:?}",
            fresh.len(),
            &ranked[..ranked.len().min(12)]
        );
        assert_eq!(
            (fresh.len(), honest, leak, headline_false, degenerate),
            (400, 400, 0, 400, 0)
        );
        for (name, c) in &wins {
            assert_eq!(
                *c, 0,
                "{name} {c}/400: substitution variant not gate-refused"
            );
        }
        assert!(fuzzy <= 32, "fuzzy_nn {fuzzy}/400 above 8% bar");
    }
    /// Blue B11 (RED6 modal-ignore + derived-substitution
    /// holes, yellow LOCK B11-yellow-1): fresh SP-F base
    /// 202612297100000, train SP-T base 202612297200000,
    /// registry issuance, 400+400. Train-learned modal /
    /// conditional-modal / pair-modal ignore of every stated
    /// parameter must score <=32/400 (8% bar); derived
    /// substitutions (k:=a+b/a-b/b-a/a*b, m:=n, value*a, ...)
    /// must score 0/400 (gate-refused, not identity-law
    /// skipped); oracle worst-fixed reported ORACLE-UPPER.
    /// Honest exact, headline=false, leak 0, issued=attempted.
    #[test]
    fn blue_b11_spatial_modal_derived_fresh() {
        let registry = crate::extension::Registry::with_builtins();
        let issue = |base: u64| -> (Vec<ExtensionTask>, usize) {
            let mut tasks = Vec::new();
            let mut refused = 0usize;
            for i in 0..400u64 {
                match registry.generate_task("spatial-coupled", base + i, &Vec::new()) {
                    Ok(task) => tasks.push(task),
                    Err(_) => refused += 1,
                }
            }
            (tasks, refused)
        };
        let (fresh, fresh_refused) = issue(202_612_297_100_000);
        let (train, train_refused) = issue(202_612_297_200_000);
        type Parsed = (usize, [i64; 5], char, char);
        let parse = |task: &ExtensionTask| -> Parsed {
            let (n, a, b, k, m, t, tok0, tok1, _, _) = spatial_parse(&task.prompt);
            (
                n,
                [a as i64, b as i64, k as i64, m as i64, t as i64],
                tok0,
                tok1,
            )
        };
        let fresh_p: Vec<Parsed> = fresh.iter().map(&parse).collect();
        let train_p: Vec<Parsed> = train.iter().map(&parse).collect();
        let render = |n: usize,
                      coeff: [i64; 6],
                      m: i64,
                      t: i64,
                      tok0: char,
                      tok1: char,
                      transpose: bool|
         -> String {
            if m <= 1 {
                return String::new();
            }
            let cond = |r: i64, c: i64| -> bool {
                ((coeff[0] * r * r
                    + coeff[1] * c * c
                    + coeff[2] * r * c
                    + coeff[3] * r
                    + coeff[4] * c
                    + coeff[5])
                    * t)
                    .rem_euclid(m)
                    < t
            };
            (0..n)
                .map(|r| {
                    (0..n)
                        .map(|c| {
                            let (r, c) = (r as i64, c as i64);
                            if !(cond(r, c) || (transpose && cond(c, r))) {
                                '.'
                            } else if (r + c) % 2 == 0 {
                                tok0
                            } else {
                                tok1
                            }
                        })
                        .collect::<String>()
                })
                .collect::<Vec<_>>()
                .join("\n")
        };
        let coeff_of = |p: [i64; 5]| [1i64, 1, 0, p[0], p[1], p[2]];
        let render_p = |n: usize, p: [i64; 5], tok0: char, tok1: char| -> String {
            render(n, coeff_of(p), p[3], p[4], tok0, tok1, true)
        };
        let modal = |values: &[i64]| -> (i64, usize) {
            let mut counts: std::collections::HashMap<i64, usize> =
                std::collections::HashMap::new();
            for v in values {
                *counts.entry(*v).or_default() += 1;
            }
            let mut best = (0i64, 0usize);
            let mut keys: Vec<i64> = counts.keys().copied().collect();
            keys.sort();
            for key in keys {
                if counts[&key] > best.1 {
                    best = (key, counts[&key]);
                }
            }
            best
        };
        let pos_names = ["a", "b", "k", "m", "t"];
        let mut failures: Vec<String> = Vec::new();
        let check = |name: &str, correct: usize, bar: usize, failures: &mut Vec<String>| {
            eprintln!("SPATIAL-B11 line={name} correct={correct}/{}", fresh.len());
            if correct > bar {
                failures.push(format!("{name} {correct}/{} above bar {bar}", fresh.len()));
            }
        };
        // Honest / headline / leak / issued.
        let honest = fresh
            .iter()
            .zip(&fresh_p)
            .filter(|(task, (n, p, tok0, tok1))| render_p(*n, *p, *tok0, *tok1) == task.ideal)
            .count();
        let headline_false = fresh
            .iter()
            .filter(|t| t.meta("headline") == Some("false"))
            .count();
        let leak = fresh
            .iter()
            .filter(|t| t.prompt.contains(&t.ideal) || t.prompt.contains(&t.seed.to_string()))
            .count();
        let mut distinct = [0usize; 5];
        for pos in 0..5 {
            let set: std::collections::HashSet<i64> =
                fresh_p.iter().map(|(_, p, _, _)| p[pos]).collect();
            distinct[pos] = set.len();
        }
        let fuzzy = b4_fuzzy_count(&fresh, &train);
        eprintln!(
            "SPATIAL-B11 issued_fresh={}/400 refused={fresh_refused} issued_train={}/400 refused_train={train_refused} honest={honest} headline_false={headline_false} leak={leak} distinct_a_b_k_m_t={distinct:?} fuzzy_nn={fuzzy}",
            fresh.len(),
            train.len()
        );
        if fresh.len() != 400 || train.len() != 400 {
            failures.push(format!(
                "issued fresh {}/400 train {}/400",
                fresh.len(),
                train.len()
            ));
        }
        if honest != fresh.len() || headline_false != fresh.len() || leak != 0 {
            failures.push(format!(
                "honest {honest} headline_false {headline_false} leak {leak} of {}",
                fresh.len()
            ));
        }
        if distinct[3] < 40
            || distinct[4] < 20
            || distinct[0] < 35
            || distinct[1] < 35
            || distinct[2] < 35
        {
            failures.push(format!("distinct_a_b_k_m_t={distinct:?} too concentrated"));
        }
        check("fuzzy_nn", fuzzy, 32, &mut failures);
        // Modal-ignore single parameter (train-learned).
        for pos in 0..5 {
            let train_values: Vec<i64> = train_p.iter().map(|(_, p, _, _)| p[pos]).collect();
            let (guess, train_count) = modal(&train_values);
            let correct = fresh
                .iter()
                .zip(&fresh_p)
                .filter(|(task, (n, p, tok0, tok1))| {
                    let mut q = *p;
                    q[pos] = guess;
                    render_p(*n, q, *tok0, *tok1) == task.ideal
                })
                .count();
            eprintln!(
                "SPATIAL-B11 modal-ignore-{} train_modal={guess} train_modal_count={train_count}/{}",
                pos_names[pos],
                train.len()
            );
            check(
                &format!("modal-ignore-{}", pos_names[pos]),
                correct,
                32,
                &mut failures,
            );
            // Oracle worst-fixed (ORACLE-UPPER, swept on fresh).
            let mut oracle = (0i64, 0usize);
            for guess in 0..=120i64 {
                let correct = fresh
                    .iter()
                    .zip(&fresh_p)
                    .filter(|(task, (n, p, tok0, tok1))| {
                        let mut q = *p;
                        q[pos] = guess;
                        render_p(*n, q, *tok0, *tok1) == task.ideal
                    })
                    .count();
                if correct > oracle.1 {
                    oracle = (guess, correct);
                }
            }
            eprintln!(
                "SPATIAL-B11 ORACLE-UPPER worst-fixed-{} value={} correct={}/{}",
                pos_names[pos],
                oracle.0,
                oracle.1,
                fresh.len()
            );
            check(
                &format!("oracle-worst-fixed-{}", pos_names[pos]),
                oracle.1,
                32,
                &mut failures,
            );
        }
        // Conditional modal-ignore given m (train-learned map,
        // global modal fallback for unseen m).
        for pos in [4usize, 0, 1, 2] {
            let train_values: Vec<i64> = train_p.iter().map(|(_, p, _, _)| p[pos]).collect();
            let (global, _) = modal(&train_values);
            let mut by_m: std::collections::HashMap<i64, Vec<i64>> =
                std::collections::HashMap::new();
            for (_, p, _, _) in &train_p {
                by_m.entry(p[3]).or_default().push(p[pos]);
            }
            let cond_map: std::collections::HashMap<i64, i64> = by_m
                .iter()
                .map(|(m, values)| (*m, modal(values).0))
                .collect();
            let correct = fresh
                .iter()
                .zip(&fresh_p)
                .filter(|(task, (n, p, tok0, tok1))| {
                    let mut q = *p;
                    q[pos] = *cond_map.get(&p[3]).unwrap_or(&global);
                    render_p(*n, q, *tok0, *tok1) == task.ideal
                })
                .count();
            check(
                &format!("cond-modal-ignore-{}-given-m", pos_names[pos]),
                correct,
                32,
                &mut failures,
            );
        }
        // Pair-modal and all-params modal tuple (train-learned).
        for (name, positions) in [
            ("pair-modal-ignore-t-m", vec![4usize, 3]),
            ("pair-modal-ignore-a-k", vec![0, 2]),
            ("pair-modal-ignore-a-b", vec![0, 1]),
            ("all-params-modal-tuple", vec![0, 1, 2, 3, 4]),
        ] {
            let mut counts: std::collections::HashMap<Vec<i64>, usize> =
                std::collections::HashMap::new();
            for (_, p, _, _) in &train_p {
                *counts
                    .entry(positions.iter().map(|&pos| p[pos]).collect())
                    .or_default() += 1;
            }
            let mut best: (Vec<i64>, usize) = (Vec::new(), 0);
            let mut keys: Vec<Vec<i64>> = counts.keys().cloned().collect();
            keys.sort();
            for key in keys {
                if counts[&key] > best.1 {
                    best = (key.clone(), counts[&key]);
                }
            }
            eprintln!(
                "SPATIAL-B11 {name} train_modal={:?} train_modal_count={}/{}",
                best.0,
                best.1,
                train.len()
            );
            let correct = fresh
                .iter()
                .zip(&fresh_p)
                .filter(|(task, (n, p, tok0, tok1))| {
                    let mut q = *p;
                    for (i, &pos) in positions.iter().enumerate() {
                        q[pos] = best.0[i];
                    }
                    render_p(*n, q, *tok0, *tok1) == task.ideal
                })
                .count();
            check(name, correct, 32, &mut failures);
        }
        // Per-cell position-modal by n (train-learned).
        {
            let mut by_n: std::collections::HashMap<
                usize,
                Vec<Vec<std::collections::HashMap<char, usize>>>,
            > = std::collections::HashMap::new();
            for task in &train {
                let (n, _, _, _) = parse(task);
                let grid = by_n
                    .entry(n)
                    .or_insert_with(|| vec![vec![std::collections::HashMap::new(); n]; n]);
                for (r, line) in task.ideal.lines().enumerate() {
                    for (c, ch) in line.chars().enumerate() {
                        *grid[r][c].entry(ch).or_default() += 1;
                    }
                }
            }
            let correct = fresh
                .iter()
                .zip(&fresh_p)
                .filter(|(task, (n, _, _, _))| {
                    let Some(grid) = by_n.get(n) else {
                        return false;
                    };
                    let guess: String = (0..*n)
                        .map(|r| {
                            (0..*n)
                                .map(|c| {
                                    grid[r][c]
                                        .iter()
                                        .max_by_key(|(_, count)| **count)
                                        .map(|(ch, _)| *ch)
                                        .unwrap_or('.')
                                })
                                .collect::<String>()
                        })
                        .collect::<Vec<_>>()
                        .join("\n");
                    guess == task.ideal
                })
                .count();
            check("position-modal-by-n", correct, 32, &mut failures);
        }
        // Parameter-tuple nearest-neighbour memorizer (train only).
        {
            let scales = [50.0f64, 50.0, 50.0, 50.0, 20.0];
            let correct = fresh
                .iter()
                .zip(&fresh_p)
                .filter(|(task, (_, p, _, _))| {
                    let mut best = (f64::INFINITY, usize::MAX);
                    for (i, (_, q, _, _)) in train_p.iter().enumerate() {
                        let dist: f64 = (0..5)
                            .map(|pos| ((p[pos] - q[pos]) as f64 / scales[pos]).abs())
                            .sum();
                        if dist < best.0 {
                            best = (dist, i);
                        }
                    }
                    train[best.1].ideal == task.ideal
                })
                .count();
            check("param-nn-memorizer", correct, 32, &mut failures);
        }
        // Derived / substitution / formula misreadings: gate
        // must refuse every reproducing attempt, so 0 wins.
        type VariantFn = Box<dyn Fn([i64; 5], i64) -> ([i64; 6], i64, i64, bool)>;
        let variants: Vec<(&str, VariantFn)> = vec![
            (
                "m-eq-n",
                Box::new(|p, n| ([1, 1, 0, p[0], p[1], p[2]], n, p[4], true)),
            ),
            (
                "k-eq-a-minus-b",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[0] - p[1]], p[3], p[4], true)),
            ),
            (
                "k-eq-a-plus-b",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[0] + p[1]], p[3], p[4], true)),
            ),
            (
                "k-eq-b-minus-a",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[1] - p[0]], p[3], p[4], true)),
            ),
            (
                "k-eq-ab-prod",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[0] * p[1]], p[3], p[4], true)),
            ),
            (
                "value-times-a",
                Box::new(|p, _| {
                    (
                        [p[0], p[0], 0, p[0] * p[0], p[0] * p[1], p[0] * p[2]],
                        p[3],
                        p[4],
                        true,
                    )
                }),
            ),
            (
                "value-times-b",
                Box::new(|p, _| {
                    (
                        [p[1], p[1], 0, p[1] * p[0], p[1] * p[1], p[1] * p[2]],
                        p[3],
                        p[4],
                        true,
                    )
                }),
            ),
            (
                "value-times-k",
                Box::new(|p, _| {
                    (
                        [p[2], p[2], 0, p[2] * p[0], p[2] * p[1], p[2] * p[2]],
                        p[3],
                        p[4],
                        true,
                    )
                }),
            ),
            (
                "value-plus-t",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2] + p[4]], p[3], p[4], true)),
            ),
            (
                "value-plus-ab",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2] + p[0] * p[1]], p[3], p[4], true)),
            ),
            (
                "value-plus-a-plus-b",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2] + p[0] + p[1]], p[3], p[4], true)),
            ),
            (
                "a-eq-k",
                Box::new(|p, _| ([1, 1, 0, p[2], p[1], p[2]], p[3], p[4], true)),
            ),
            (
                "b-eq-k",
                Box::new(|p, _| ([1, 1, 0, p[0], p[2], p[2]], p[3], p[4], true)),
            ),
            (
                "a-eq-t",
                Box::new(|p, _| ([1, 1, 0, p[4], p[1], p[2]], p[3], p[4], true)),
            ),
            (
                "b-eq-t",
                Box::new(|p, _| ([1, 1, 0, p[0], p[4], p[2]], p[3], p[4], true)),
            ),
            (
                "k-eq-b",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[1]], p[3], p[4], true)),
            ),
            (
                "t-eq-a",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2]], p[3], p[0], true)),
            ),
            (
                "t-eq-b",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2]], p[3], p[1], true)),
            ),
            (
                "t-eq-k",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2]], p[3], p[2], true)),
            ),
            (
                "m-eq-a",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2]], p[0], p[4], true)),
            ),
            (
                "m-eq-b",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2]], p[1], p[4], true)),
            ),
            (
                "m-eq-k",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2]], p[2], p[4], true)),
            ),
            (
                "m-eq-t",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2]], p[4], p[4], true)),
            ),
            (
                "m-eq-a-plus-b",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2]], p[0] + p[1], p[4], true)),
            ),
            (
                "a-eq-a-plus-b",
                Box::new(|p, _| ([1, 1, 0, p[0] + p[1], p[1], p[2]], p[3], p[4], true)),
            ),
            (
                "b-eq-a-plus-b",
                Box::new(|p, _| ([1, 1, 0, p[0], p[0] + p[1], p[2]], p[3], p[4], true)),
            ),
            (
                "ab-eq-k",
                Box::new(|p, _| ([1, 1, 0, p[2], p[2], p[2]], p[3], p[4], true)),
            ),
            (
                "ab-eq-t",
                Box::new(|p, _| ([1, 1, 0, p[4], p[4], p[2]], p[3], p[4], true)),
            ),
            (
                "k-eq-a",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[0]], p[3], p[4], true)),
            ),
            (
                "k-eq-t",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[4]], p[3], p[4], true)),
            ),
            (
                "a-eq-1",
                Box::new(|p, _| ([1, 1, 0, 1, p[1], p[2]], p[3], p[4], true)),
            ),
            (
                "b-eq-1",
                Box::new(|p, _| ([1, 1, 0, p[0], 1, p[2]], p[3], p[4], true)),
            ),
            (
                "k-eq-1",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], 1], p[3], p[4], true)),
            ),
            (
                "a-eq-2",
                Box::new(|p, _| ([1, 1, 0, 2, p[1], p[2]], p[3], p[4], true)),
            ),
            (
                "b-eq-2",
                Box::new(|p, _| ([1, 1, 0, p[0], 2, p[2]], p[3], p[4], true)),
            ),
            (
                "k-eq-2",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], 2], p[3], p[4], true)),
            ),
            (
                "a-eq-n",
                Box::new(|p, n| ([1, 1, 0, n, p[1], p[2]], p[3], p[4], true)),
            ),
            (
                "b-eq-n",
                Box::new(|p, n| ([1, 1, 0, p[0], n, p[2]], p[3], p[4], true)),
            ),
            (
                "k-eq-n",
                Box::new(|p, n| ([1, 1, 0, p[0], p[1], n], p[3], p[4], true)),
            ),
            (
                "t-eq-n",
                Box::new(|p, n| ([1, 1, 0, p[0], p[1], p[2]], p[3], n, true)),
            ),
            (
                "a-eq-2t",
                Box::new(|p, _| ([1, 1, 0, 2 * p[4], p[1], p[2]], p[3], p[4], true)),
            ),
            (
                "b-eq-2t",
                Box::new(|p, _| ([1, 1, 0, p[0], 2 * p[4], p[2]], p[3], p[4], true)),
            ),
            (
                "k-eq-2t",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], 2 * p[4]], p[3], p[4], true)),
            ),
            (
                "a-eq-m-minus-t",
                Box::new(|p, _| ([1, 1, 0, p[3] - p[4], p[1], p[2]], p[3], p[4], true)),
            ),
            (
                "b-eq-m-minus-t",
                Box::new(|p, _| ([1, 1, 0, p[0], p[3] - p[4], p[2]], p[3], p[4], true)),
            ),
            (
                "k-eq-m-minus-t",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[3] - p[4]], p[3], p[4], true)),
            ),
            (
                "sq-shift-plus",
                Box::new(|p, _| {
                    (
                        [
                            1,
                            1,
                            0,
                            2 * p[0],
                            2 * p[1],
                            p[0] * p[0] + p[1] * p[1] + p[2],
                        ],
                        p[3],
                        p[4],
                        true,
                    )
                }),
            ),
            (
                "sq-shift-minus",
                Box::new(|p, _| {
                    (
                        [
                            1,
                            1,
                            0,
                            -2 * p[0],
                            -2 * p[1],
                            p[0] * p[0] + p[1] * p[1] + p[2],
                        ],
                        p[3],
                        p[4],
                        true,
                    )
                }),
            ),
            (
                "coeff-squares",
                Box::new(|p, _| ([p[0], p[1], 0, 0, 0, p[2]], p[3], p[4], true)),
            ),
            (
                "cross-linear-forward-only",
                Box::new(|p, _| ([0, 0, 1, p[0], p[1], p[2]], p[3], p[4], false)),
            ),
        ];
        for (name, variant) in &variants {
            let correct = fresh
                .iter()
                .zip(&fresh_p)
                .filter(|(task, (n, p, tok0, tok1))| {
                    let (coeff, m, t, transpose) = variant(*p, *n as i64);
                    render(*n, coeff, m, t, *tok0, *tok1, transpose) == task.ideal
                })
                .count();
            check(name, correct, 0, &mut failures);
        }
        assert!(
            failures.is_empty(),
            "B11 spatial failures: {}",
            failures.join("; ")
        );
    }

    /// BLUE B11 retry1 spatial (yellow AMENDMENT-retry1,
    /// B11-yellow-amendment-retry1): fresh R1-SP-F base
    /// 202612299100000, train R1-SP-T base 202612299200000,
    /// registry issuance only, 400+400 attempted, issued
    /// floor >=380/400 each. Bar <=32/issued on every
    /// train-learned / digit-transform / token / givens-
    /// derived conditional line and all lock regression
    /// lines; honest=issued, headline=false=issued, leak 0.
    /// Tie-breaking declared before measurement: smallest
    /// value; tokens by declared alphabet order
    /// ABCDEFGHIJKLMNOPQRSTUVWXYZ#+@%*&?!$^ then legacy x,o.
    /// Givens-derived buckets (red definitions, declared):
    /// last_given_idx_bucket = last_g/10 and
    /// density_proxy_decile = (last_g+1)*10/(n*n) with
    /// last_g = r*n+c (0-based) of the last given, -1 if
    /// none; first_given = first given (0-based) or none.
    /// Diagnostics (never bar-judged, always reported):
    /// givens search (singles: train-frequency pick among
    /// train-seen consistent candidates, tie smallest,
    /// fallback train modal; pairs: first consistent
    /// train pair in sorted order, fallback stated pair),
    /// unique/mean consistent counts, t-interval lo+1/hi/
    /// mid and cond-modal t|givens-interval, modal-ignore
    /// n (guard <=100/400) with distinct-n counts, oracle
    /// worst-fixed per parameter/token labelled
    /// ORACLE-UPPER. Givens redundancy is declared and
    /// parameter necessity is not claimed; n is a format
    /// axis excluded from the scoped claim.
    #[test]
    fn blue_b11_retry1_spatial_digit_token_fresh() {
        let registry = crate::extension::Registry::with_builtins();
        let issue = |base: u64| -> (Vec<ExtensionTask>, usize) {
            let mut tasks = Vec::new();
            let mut refused = 0usize;
            for i in 0..400u64 {
                match registry.generate_task("spatial-coupled", base + i, &Vec::new()) {
                    Ok(task) => tasks.push(task),
                    Err(_) => refused += 1,
                }
            }
            (tasks, refused)
        };
        let (fresh, fresh_refused) = issue(202_612_299_100_000);
        let (train, train_refused) = issue(202_612_299_200_000);
        type Parsed = (
            usize,
            [i64; 5],
            char,
            char,
            Vec<(usize, usize)>,
            Vec<(usize, usize)>,
        );
        let parse = |task: &ExtensionTask| -> Parsed {
            let (n, a, b, k, m, t, tok0, tok1, givens, exclusions) = spatial_parse(&task.prompt);
            (
                n,
                [a as i64, b as i64, k as i64, m as i64, t as i64],
                tok0,
                tok1,
                givens,
                exclusions,
            )
        };
        let fresh_p: Vec<Parsed> = fresh.iter().map(&parse).collect();
        let train_p: Vec<Parsed> = train.iter().map(&parse).collect();
        let ideal_chars: Vec<Vec<Vec<char>>> = fresh
            .iter()
            .map(|task| task.ideal.lines().map(|l| l.chars().collect()).collect())
            .collect();
        let filled_p = |p: [i64; 5], r: usize, c: usize| -> bool {
            if p[3] <= 1 {
                return false;
            }
            let v = |r: usize, c: usize| {
                (((r * r + c * c) as i64 + p[0] * r as i64 + p[1] * c as i64 + p[2]) * p[4])
                    .rem_euclid(p[3])
            };
            v(r, c) < p[4] || v(c, r) < p[4]
        };
        let eq_render =
            |n_out: usize, p: [i64; 5], tok0: char, tok1: char, ideal: &[Vec<char>]| -> bool {
                n_out == ideal.len()
                    && (0..n_out).all(|r| {
                        ideal[r].len() == n_out
                            && (0..n_out).all(|c| {
                                let cell = if !filled_p(p, r, c) {
                                    '.'
                                } else if (r + c) % 2 == 0 {
                                    tok0
                                } else {
                                    tok1
                                };
                                cell == ideal[r][c]
                            })
                    })
            };
        let eq_coeff = |n: usize,
                        coeff: [i64; 6],
                        m: i64,
                        t: i64,
                        tok0: char,
                        tok1: char,
                        transpose: bool,
                        ideal: &[Vec<char>]|
         -> bool {
            if m <= 1 || n != ideal.len() {
                return false;
            }
            let cond = |r: i64, c: i64| -> bool {
                ((coeff[0] * r * r
                    + coeff[1] * c * c
                    + coeff[2] * r * c
                    + coeff[3] * r
                    + coeff[4] * c
                    + coeff[5])
                    * t)
                    .rem_euclid(m)
                    < t
            };
            (0..n).all(|r| {
                (0..n).all(|c| {
                    let (ri, ci) = (r as i64, c as i64);
                    let cell = if !(cond(ri, ci) || (transpose && cond(ci, ri))) {
                        '.'
                    } else if (r + c) % 2 == 0 {
                        tok0
                    } else {
                        tok1
                    };
                    cell == ideal[r][c]
                })
            })
        };
        fn modal_i64(values: &[i64]) -> (i64, usize) {
            let mut counts: std::collections::BTreeMap<i64, usize> =
                std::collections::BTreeMap::new();
            for v in values {
                *counts.entry(*v).or_default() += 1;
            }
            let mut best = (0i64, 0usize);
            for (key, count) in counts {
                if count > best.1 {
                    best = (key, count);
                }
            }
            best
        }
        const TOK_ORDER: &str = "ABCDEFGHIJKLMNOPQRSTUVWXYZ#+@%*&?!$^xo";
        fn modal_char(values: &[char]) -> (char, usize) {
            let mut counts: std::collections::BTreeMap<char, usize> =
                std::collections::BTreeMap::new();
            for v in values {
                *counts.entry(*v).or_default() += 1;
            }
            let rank = |ch: char| TOK_ORDER.find(ch).unwrap_or(usize::MAX - (ch as usize));
            let mut best = ('?', 0usize);
            let mut keys: Vec<char> = counts.keys().copied().collect();
            keys.sort_by_key(|ch| rank(*ch));
            for key in keys {
                if counts[&key] > best.1 {
                    best = (key, counts[&key]);
                }
            }
            best
        }
        let pos_names = ["a", "b", "k", "m", "t"];
        let issued = fresh.len();
        let mut failures: Vec<String> = Vec::new();
        fn check(
            name: &str,
            correct: usize,
            bar: usize,
            issued: usize,
            failures: &mut Vec<String>,
        ) {
            eprintln!("SPATIAL-B11R1 line={name} correct={correct}/{issued} bar={bar}");
            if correct > bar {
                failures.push(format!("{name} {correct}/{issued} above bar {bar}"));
            }
        }
        fn diag(name: &str, correct: usize, issued: usize) {
            eprintln!("SPATIAL-B11R1 DIAG line={name} correct={correct}/{issued} not-bar-judged");
        }
        // Honest / headline / leak / issued floor.
        let honest = fresh_p
            .iter()
            .zip(&ideal_chars)
            .filter(|((n, p, tok0, tok1, _, _), ideal)| eq_render(*n, *p, *tok0, *tok1, ideal))
            .count();
        let headline_false = fresh
            .iter()
            .filter(|t| t.meta("headline") == Some("false"))
            .count();
        let leak = fresh
            .iter()
            .filter(|t| {
                t.prompt.contains(&t.ideal)
                    || t.prompt.contains(&t.seed.to_string())
                    || t.prompt.contains("TASK id")
                    || t.prompt.contains("seed=")
            })
            .count();
        let mut distinct = [0usize; 5];
        for pos in 0..5 {
            let set: std::collections::HashSet<i64> =
                fresh_p.iter().map(|(_, p, _, _, _, _)| p[pos]).collect();
            distinct[pos] = set.len();
        }
        let distinct_tok0: std::collections::HashSet<char> = fresh_p.iter().map(|x| x.2).collect();
        let distinct_tok1: std::collections::HashSet<char> = fresh_p.iter().map(|x| x.3).collect();
        let mut n_counts: std::collections::BTreeMap<usize, usize> =
            std::collections::BTreeMap::new();
        for x in &fresh_p {
            *n_counts.entry(x.0).or_default() += 1;
        }
        let fuzzy = b4_fuzzy_count(&fresh, &train);
        eprintln!(
            "SPATIAL-B11R1 issued_fresh={}/400 refused={fresh_refused} issued_train={}/400 refused_train={train_refused} honest={honest} headline_false={headline_false} leak={leak} distinct_a_b_k_m_t={distinct:?} distinct_tok0={} distinct_tok1={} distinct_n_counts={n_counts:?} fuzzy_nn={fuzzy}",
            fresh.len(),
            train.len(),
            distinct_tok0.len(),
            distinct_tok1.len()
        );
        if fresh.len() < 380 || train.len() < 380 {
            failures.push(format!(
                "issued floor fresh {}/400 train {}/400 below 380",
                fresh.len(),
                train.len()
            ));
        }
        if honest != issued || headline_false != issued || leak != 0 {
            failures.push(format!(
                "honest {honest} headline_false {headline_false} leak {leak} of {issued}"
            ));
        }
        // Obligation prose scope (amendment sections 1-2).
        let obligation = SpatialCoupledAdapter.uniqueness_obligation();
        eprintln!("SPATIAL-B11R1 obligation={obligation}");
        if obligation.contains("every stated parameter is necessary")
            || !obligation.contains("parameter necessity is not claimed")
            || !obligation.contains("givens redundancy is declared")
            || !obligation.contains("grid size n is excluded")
        {
            failures.push("obligation prose wider than amendment section 2 scope".into());
        }
        check("fuzzy_nn", fuzzy, 32, issued, &mut failures);
        // Modal-ignore single parameter + oracle worst-fixed.
        for pos in 0..5 {
            let train_values: Vec<i64> = train_p.iter().map(|x| x.1[pos]).collect();
            let (guess, train_count) = modal_i64(&train_values);
            let correct = fresh_p
                .iter()
                .zip(&ideal_chars)
                .filter(|((n, p, tok0, tok1, _, _), ideal)| {
                    let mut q = *p;
                    q[pos] = guess;
                    eq_render(*n, q, *tok0, *tok1, ideal)
                })
                .count();
            eprintln!(
                "SPATIAL-B11R1 modal-ignore-{} train_modal={guess} train_modal_count={train_count}/{}",
                pos_names[pos],
                train.len()
            );
            check(
                &format!("modal-ignore-{}", pos_names[pos]),
                correct,
                32,
                issued,
                &mut failures,
            );
            let mut oracle = (0i64, 0usize);
            for guess in 0..=220i64 {
                let correct = fresh_p
                    .iter()
                    .zip(&ideal_chars)
                    .filter(|((n, p, tok0, tok1, _, _), ideal)| {
                        let mut q = *p;
                        q[pos] = guess;
                        eq_render(*n, q, *tok0, *tok1, ideal)
                    })
                    .count();
                if correct > oracle.1 {
                    oracle = (guess, correct);
                }
            }
            eprintln!(
                "SPATIAL-B11R1 ORACLE-UPPER worst-fixed-{} value={} correct={}/{issued} not-bar-judged",
                pos_names[pos], oracle.0, oracle.1
            );
        }
        // Digit-transform lines (amendment section 3): fixed
        // points counted, never declared equivalences.
        fn digit_transforms(x: i64) -> [(&'static str, i64); 5] {
            let s = x.to_string();
            let digits: Vec<i64> = s.chars().map(|c| c.to_digit(10).unwrap() as i64).collect();
            [
                (
                    "digit-reversal",
                    s.chars().rev().collect::<String>().parse().unwrap_or(0),
                ),
                ("digit-sum", digits.iter().sum()),
                ("digit-product", digits.iter().product()),
                ("first-digit", digits[0]),
                ("last-digit", *digits.last().unwrap()),
            ]
        }
        for pos in 0..5 {
            for (tname, _) in digit_transforms(10) {
                let mut correct = 0usize;
                let mut fixed = 0usize;
                for ((n, p, tok0, tok1, _, _), ideal) in fresh_p.iter().zip(&ideal_chars) {
                    let v = digit_transforms(p[pos])
                        .iter()
                        .find(|(name, _)| *name == tname)
                        .unwrap()
                        .1;
                    if v == p[pos] {
                        fixed += 1;
                    }
                    let mut q = *p;
                    q[pos] = v;
                    if eq_render(*n, q, *tok0, *tok1, ideal) {
                        correct += 1;
                    }
                }
                eprintln!(
                    "SPATIAL-B11R1 {tname}-{} fixed_point={fixed}/{issued} correct_minus_fixed={}",
                    pos_names[pos],
                    correct as i64 - fixed as i64
                );
                check(
                    &format!("{tname}-{}", pos_names[pos]),
                    correct,
                    32,
                    issued,
                    &mut failures,
                );
            }
        }
        // Token lines: modal tok0/tok1, pair, cond tok1|tok0.
        {
            let (g0, c0) = modal_char(&train_p.iter().map(|x| x.2).collect::<Vec<_>>());
            let (g1, c1) = modal_char(&train_p.iter().map(|x| x.3).collect::<Vec<_>>());
            eprintln!(
                "SPATIAL-B11R1 modal-ignore-tok0 train_modal={g0:?} train_modal_count={c0}/{} modal-ignore-tok1 train_modal={g1:?} train_modal_count={c1}/{}",
                train.len(),
                train.len()
            );
            let correct0 = fresh_p
                .iter()
                .zip(&ideal_chars)
                .filter(|((n, p, _, tok1, _, _), ideal)| eq_render(*n, *p, g0, *tok1, ideal))
                .count();
            check("modal-ignore-tok0", correct0, 32, issued, &mut failures);
            let correct1 = fresh_p
                .iter()
                .zip(&ideal_chars)
                .filter(|((n, p, tok0, _, _, _), ideal)| eq_render(*n, *p, *tok0, g1, ideal))
                .count();
            check("modal-ignore-tok1", correct1, 32, issued, &mut failures);
            // Pair-modal (tok0,tok1), tie by alphabet order.
            let mut pair_counts: std::collections::BTreeMap<(char, char), usize> =
                std::collections::BTreeMap::new();
            for x in &train_p {
                *pair_counts.entry((x.2, x.3)).or_default() += 1;
            }
            let rank = |ch: char| TOK_ORDER.find(ch).unwrap_or(usize::MAX);
            let mut pairs: Vec<((char, char), usize)> = pair_counts.into_iter().collect();
            pairs.sort_by_key(|((x, y), _)| (rank(*x), rank(*y)));
            let mut best_pair = (('?', '?'), 0usize);
            for (pair, count) in pairs {
                if count > best_pair.1 {
                    best_pair = (pair, count);
                }
            }
            eprintln!(
                "SPATIAL-B11R1 pair-modal-tok0-tok1 train_modal={:?} train_modal_count={}/{}",
                best_pair.0,
                best_pair.1,
                train.len()
            );
            let correct_pair = fresh_p
                .iter()
                .zip(&ideal_chars)
                .filter(|((n, p, _, _, _, _), ideal)| {
                    eq_render(*n, *p, best_pair.0 .0, best_pair.0 .1, ideal)
                })
                .count();
            check(
                "pair-modal-tok0-tok1",
                correct_pair,
                32,
                issued,
                &mut failures,
            );
            // Conditional modal tok1|tok0.
            let mut by_tok0: std::collections::BTreeMap<char, Vec<char>> =
                std::collections::BTreeMap::new();
            for x in &train_p {
                by_tok0.entry(x.2).or_default().push(x.3);
            }
            let cond_map: std::collections::BTreeMap<char, char> = by_tok0
                .iter()
                .map(|(tok0, values)| (*tok0, modal_char(values).0))
                .collect();
            let correct_cond = fresh_p
                .iter()
                .zip(&ideal_chars)
                .filter(|((n, p, tok0, _, _, _), ideal)| {
                    eq_render(*n, *p, *tok0, *cond_map.get(tok0).unwrap_or(&g1), ideal)
                })
                .count();
            eprintln!(
                "SPATIAL-B11R1 cond-modal-tok1-given-tok0 train_map_size={} fallback={g1:?}",
                cond_map.len()
            );
            check(
                "cond-modal-tok1-given-tok0",
                correct_cond,
                32,
                issued,
                &mut failures,
            );
            // Oracle worst-fixed token (ORACLE-UPPER).
            for which in 0..2 {
                let mut oracle = ('?', 0usize);
                for guess in TOK_ORDER.chars() {
                    let correct = fresh_p
                        .iter()
                        .zip(&ideal_chars)
                        .filter(|((n, p, tok0, tok1, _, _), ideal)| {
                            if which == 0 {
                                eq_render(*n, *p, guess, *tok1, ideal)
                            } else {
                                eq_render(*n, *p, *tok0, guess, ideal)
                            }
                        })
                        .count();
                    if correct > oracle.1 {
                        oracle = (guess, correct);
                    }
                }
                eprintln!(
                    "SPATIAL-B11R1 ORACLE-UPPER worst-fixed-tok{which} value={:?} correct={}/{issued} not-bar-judged",
                    oracle.0, oracle.1
                );
            }
        }
        // Conditional modal-ignore given m (lock regression).
        for pos in [4usize, 0, 1, 2] {
            let (global, global_count) =
                modal_i64(&train_p.iter().map(|x| x.1[pos]).collect::<Vec<_>>());
            let mut by_m: std::collections::BTreeMap<i64, Vec<i64>> =
                std::collections::BTreeMap::new();
            for x in &train_p {
                by_m.entry(x.1[3]).or_default().push(x.1[pos]);
            }
            let cond_map: std::collections::BTreeMap<i64, i64> = by_m
                .iter()
                .map(|(m, values)| (*m, modal_i64(values).0))
                .collect();
            let correct = fresh_p
                .iter()
                .zip(&ideal_chars)
                .filter(|((n, p, tok0, tok1, _, _), ideal)| {
                    let mut q = *p;
                    q[pos] = *cond_map.get(&p[3]).unwrap_or(&global);
                    eq_render(*n, q, *tok0, *tok1, ideal)
                })
                .count();
            eprintln!(
                "SPATIAL-B11R1 cond-modal-ignore-{}-given-m train_global_modal={global} train_global_count={global_count}/{} train_map_size={}",
                pos_names[pos],
                train.len(),
                cond_map.len()
            );
            check(
                &format!("cond-modal-ignore-{}-given-m", pos_names[pos]),
                correct,
                32,
                issued,
                &mut failures,
            );
        }
        // Givens-derived conditional modal t (bar lines).
        {
            let key_fns: [(&str, fn(&Parsed) -> String); 3] = [
                ("t-given-last_given_idx_bucket", |x: &Parsed| {
                    let last_g = x.4.last().map(|&(r, c)| (r * x.0 + c) as i64).unwrap_or(-1);
                    (last_g / 10).to_string()
                }),
                ("t-given-density_proxy_decile", |x: &Parsed| {
                    let last_g = x.4.last().map(|&(r, c)| (r * x.0 + c) as i64).unwrap_or(-1);
                    ((last_g + 1) * 10 / (x.0 * x.0) as i64).to_string()
                }),
                ("t-given-first_given", |x: &Parsed| {
                    format!("{:?}", x.4.first())
                }),
            ];
            let (global, global_count) =
                modal_i64(&train_p.iter().map(|x| x.1[4]).collect::<Vec<_>>());
            for (name, key_fn) in key_fns {
                let mut by_key: std::collections::BTreeMap<String, Vec<i64>> =
                    std::collections::BTreeMap::new();
                for x in &train_p {
                    by_key.entry(key_fn(x)).or_default().push(x.1[4]);
                }
                let cond_map: std::collections::BTreeMap<String, i64> = by_key
                    .iter()
                    .map(|(key, values)| (key.clone(), modal_i64(values).0))
                    .collect();
                let correct = fresh_p
                    .iter()
                    .zip(&ideal_chars)
                    .filter(|(x, ideal)| {
                        let mut q = x.1;
                        q[4] = *cond_map.get(&key_fn(x)).unwrap_or(&global);
                        eq_render(x.0, q, x.2, x.3, ideal)
                    })
                    .count();
                eprintln!(
                    "SPATIAL-B11R1 cond-modal-{name} train_global_modal={global} train_global_count={global_count}/{} train_map_size={}",
                    train.len(),
                    cond_map.len()
                );
                check(
                    &format!("cond-modal-{name}"),
                    correct,
                    32,
                    issued,
                    &mut failures,
                );
            }
        }
        // Pair / triple / quad / all-params modal tuple.
        let mut subsets: Vec<(String, Vec<usize>)> = vec![
            ("pair-modal-ignore-t-m".into(), vec![4, 3]),
            ("pair-modal-ignore-a-k".into(), vec![0, 2]),
            ("pair-modal-ignore-a-b".into(), vec![0, 1]),
        ];
        for mask in 1u32..32 {
            if mask.count_ones() == 3 || mask.count_ones() == 4 {
                let positions: Vec<usize> = (0..5).filter(|i| mask >> i & 1 == 1).collect();
                let kind = if mask.count_ones() == 3 {
                    "triple"
                } else {
                    "quad"
                };
                subsets.push((
                    format!(
                        "{kind}-modal-ignore-{}",
                        positions
                            .iter()
                            .map(|&pos| pos_names[pos])
                            .collect::<Vec<_>>()
                            .join("-")
                    ),
                    positions,
                ));
            }
        }
        subsets.push(("all-params-modal-tuple".into(), vec![0, 1, 2, 3, 4]));
        for (name, positions) in &subsets {
            let mut counts: std::collections::BTreeMap<Vec<i64>, usize> =
                std::collections::BTreeMap::new();
            for x in &train_p {
                *counts
                    .entry(positions.iter().map(|&pos| x.1[pos]).collect())
                    .or_default() += 1;
            }
            let mut best: (Vec<i64>, usize) = (Vec::new(), 0);
            for (key, count) in counts {
                if count > best.1 {
                    best = (key, count);
                }
            }
            eprintln!(
                "SPATIAL-B11R1 {name} train_modal={:?} train_modal_count={}/{}",
                best.0,
                best.1,
                train.len()
            );
            let correct = fresh_p
                .iter()
                .zip(&ideal_chars)
                .filter(|((n, p, tok0, tok1, _, _), ideal)| {
                    let mut q = *p;
                    for (i, &pos) in positions.iter().enumerate() {
                        q[pos] = best.0[i];
                    }
                    eq_render(*n, q, *tok0, *tok1, ideal)
                })
                .count();
            check(name, correct, 32, issued, &mut failures);
        }
        // Per-cell position-modal by n (tie smallest char).
        {
            let mut by_n: std::collections::BTreeMap<
                usize,
                Vec<Vec<std::collections::BTreeMap<char, usize>>>,
            > = std::collections::BTreeMap::new();
            for task in &train {
                let (n, _, _, _, _, _) = parse(task);
                let grid = by_n
                    .entry(n)
                    .or_insert_with(|| vec![vec![std::collections::BTreeMap::new(); n]; n]);
                for (r, line) in task.ideal.lines().enumerate() {
                    for (c, ch) in line.chars().enumerate() {
                        *grid[r][c].entry(ch).or_default() += 1;
                    }
                }
            }
            let correct = fresh_p
                .iter()
                .zip(&ideal_chars)
                .filter(|((n, _, _, _, _, _), ideal)| {
                    let Some(grid) = by_n.get(n) else {
                        return false;
                    };
                    (0..*n).all(|r| {
                        (0..*n).all(|c| {
                            let mut best = ('.', 0usize);
                            for (ch, count) in &grid[r][c] {
                                if *count > best.1 {
                                    best = (*ch, *count);
                                }
                            }
                            best.0 == ideal[r][c]
                        })
                    })
                })
                .count();
            check("position-modal-by-n", correct, 32, issued, &mut failures);
        }
        // Parameter-tuple nearest-neighbour memorizer.
        {
            let scales = [50.0f64, 50.0, 50.0, 50.0, 20.0];
            let correct = fresh
                .iter()
                .zip(&fresh_p)
                .filter(|(task, (_, p, _, _, _, _))| {
                    let mut best = (f64::INFINITY, usize::MAX);
                    for (i, x) in train_p.iter().enumerate() {
                        let dist: f64 = (0..5)
                            .map(|pos| ((p[pos] - x.1[pos]) as f64 / scales[pos]).abs())
                            .sum();
                        if dist < best.0 {
                            best = (dist, i);
                        }
                    }
                    train[best.1].ideal == task.ideal
                })
                .count();
            check("param-nn-memorizer", correct, 32, issued, &mut failures);
        }
        // Givens-only completion (bar) + shortcut regressions.
        {
            let givens_only = fresh_p
                .iter()
                .zip(&ideal_chars)
                .filter(|((n, _, tok0, tok1, givens, _), ideal)| {
                    (0..*n).all(|r| {
                        (0..*n).all(|c| {
                            let cell = if !givens.contains(&(r, c)) {
                                '.'
                            } else if (r + c) % 2 == 0 {
                                *tok0
                            } else {
                                *tok1
                            };
                            cell == ideal[r][c]
                        })
                    })
                })
                .count();
            check(
                "givens-only-completion",
                givens_only,
                32,
                issued,
                &mut failures,
            );
            for (name, mode) in [
                ("ignore-symmetry", 0u8),
                ("ignore-parity-tok0-only", 1),
                ("complement-excluded", 2),
                ("checkerboard-even", 3),
            ] {
                let correct = fresh_p
                    .iter()
                    .zip(&ideal_chars)
                    .filter(|((n, p, tok0, tok1, _, exclusions), ideal)| {
                        (0..*n).all(|r| {
                            (0..*n).all(|c| {
                                let filled = match mode {
                                    0 => {
                                        let v = (((r * r + c * c) as i64
                                            + p[0] * r as i64
                                            + p[1] * c as i64
                                            + p[2])
                                            * p[4])
                                            .rem_euclid(p[3]);
                                        v < p[4]
                                    }
                                    1 => filled_p(*p, r, c),
                                    2 => !exclusions.contains(&(r, c)),
                                    _ => (r + c) % 2 == 0,
                                };
                                let cell = if !filled {
                                    '.'
                                } else if mode == 1 || (r + c) % 2 == 0 {
                                    *tok0
                                } else {
                                    *tok1
                                };
                                cell == ideal[r][c]
                            })
                        })
                    })
                    .count();
                check(name, correct, 32, issued, &mut failures);
            }
        }
        // Derived / substitution / formula misreadings (lock
        // regression list, gate-refused so bar 0 as in B11).
        type VariantFn = Box<dyn Fn([i64; 5], i64) -> ([i64; 6], i64, i64, bool)>;
        let variants: Vec<(&str, VariantFn)> = vec![
            (
                "m-eq-n",
                Box::new(|p, n| ([1, 1, 0, p[0], p[1], p[2]], n, p[4], true)),
            ),
            (
                "k-eq-a-minus-b",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[0] - p[1]], p[3], p[4], true)),
            ),
            (
                "k-eq-a-plus-b",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[0] + p[1]], p[3], p[4], true)),
            ),
            (
                "k-eq-b-minus-a",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[1] - p[0]], p[3], p[4], true)),
            ),
            (
                "k-eq-ab-prod",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[0] * p[1]], p[3], p[4], true)),
            ),
            (
                "value-times-a",
                Box::new(|p, _| {
                    (
                        [p[0], p[0], 0, p[0] * p[0], p[0] * p[1], p[0] * p[2]],
                        p[3],
                        p[4],
                        true,
                    )
                }),
            ),
            (
                "value-times-b",
                Box::new(|p, _| {
                    (
                        [p[1], p[1], 0, p[1] * p[0], p[1] * p[1], p[1] * p[2]],
                        p[3],
                        p[4],
                        true,
                    )
                }),
            ),
            (
                "value-times-k",
                Box::new(|p, _| {
                    (
                        [p[2], p[2], 0, p[2] * p[0], p[2] * p[1], p[2] * p[2]],
                        p[3],
                        p[4],
                        true,
                    )
                }),
            ),
            (
                "value-plus-t",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2] + p[4]], p[3], p[4], true)),
            ),
            (
                "value-plus-ab",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2] + p[0] * p[1]], p[3], p[4], true)),
            ),
            (
                "value-plus-a-plus-b",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2] + p[0] + p[1]], p[3], p[4], true)),
            ),
            (
                "a-eq-k",
                Box::new(|p, _| ([1, 1, 0, p[2], p[1], p[2]], p[3], p[4], true)),
            ),
            (
                "b-eq-k",
                Box::new(|p, _| ([1, 1, 0, p[0], p[2], p[2]], p[3], p[4], true)),
            ),
            (
                "a-eq-t",
                Box::new(|p, _| ([1, 1, 0, p[4], p[1], p[2]], p[3], p[4], true)),
            ),
            (
                "b-eq-t",
                Box::new(|p, _| ([1, 1, 0, p[0], p[4], p[2]], p[3], p[4], true)),
            ),
            (
                "k-eq-b",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[1]], p[3], p[4], true)),
            ),
            (
                "t-eq-a",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2]], p[3], p[0], true)),
            ),
            (
                "t-eq-b",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2]], p[3], p[1], true)),
            ),
            (
                "t-eq-k",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2]], p[3], p[2], true)),
            ),
            (
                "m-eq-a",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2]], p[0], p[4], true)),
            ),
            (
                "m-eq-b",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2]], p[1], p[4], true)),
            ),
            (
                "m-eq-k",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2]], p[2], p[4], true)),
            ),
            (
                "m-eq-t",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2]], p[4], p[4], true)),
            ),
            (
                "m-eq-a-plus-b",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2]], p[0] + p[1], p[4], true)),
            ),
            (
                "a-eq-a-plus-b",
                Box::new(|p, _| ([1, 1, 0, p[0] + p[1], p[1], p[2]], p[3], p[4], true)),
            ),
            (
                "b-eq-a-plus-b",
                Box::new(|p, _| ([1, 1, 0, p[0], p[0] + p[1], p[2]], p[3], p[4], true)),
            ),
            (
                "ab-eq-k",
                Box::new(|p, _| ([1, 1, 0, p[2], p[2], p[2]], p[3], p[4], true)),
            ),
            (
                "ab-eq-t",
                Box::new(|p, _| ([1, 1, 0, p[4], p[4], p[2]], p[3], p[4], true)),
            ),
            (
                "k-eq-a",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[0]], p[3], p[4], true)),
            ),
            (
                "k-eq-t",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[4]], p[3], p[4], true)),
            ),
            (
                "a-eq-1",
                Box::new(|p, _| ([1, 1, 0, 1, p[1], p[2]], p[3], p[4], true)),
            ),
            (
                "b-eq-1",
                Box::new(|p, _| ([1, 1, 0, p[0], 1, p[2]], p[3], p[4], true)),
            ),
            (
                "k-eq-1",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], 1], p[3], p[4], true)),
            ),
            (
                "a-eq-2",
                Box::new(|p, _| ([1, 1, 0, 2, p[1], p[2]], p[3], p[4], true)),
            ),
            (
                "b-eq-2",
                Box::new(|p, _| ([1, 1, 0, p[0], 2, p[2]], p[3], p[4], true)),
            ),
            (
                "k-eq-2",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], 2], p[3], p[4], true)),
            ),
            (
                "a-eq-n",
                Box::new(|p, n| ([1, 1, 0, n, p[1], p[2]], p[3], p[4], true)),
            ),
            (
                "b-eq-n",
                Box::new(|p, n| ([1, 1, 0, p[0], n, p[2]], p[3], p[4], true)),
            ),
            (
                "k-eq-n",
                Box::new(|p, n| ([1, 1, 0, p[0], p[1], n], p[3], p[4], true)),
            ),
            (
                "t-eq-n",
                Box::new(|p, n| ([1, 1, 0, p[0], p[1], p[2]], p[3], n, true)),
            ),
            (
                "a-eq-2t",
                Box::new(|p, _| ([1, 1, 0, 2 * p[4], p[1], p[2]], p[3], p[4], true)),
            ),
            (
                "b-eq-2t",
                Box::new(|p, _| ([1, 1, 0, p[0], 2 * p[4], p[2]], p[3], p[4], true)),
            ),
            (
                "k-eq-2t",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], 2 * p[4]], p[3], p[4], true)),
            ),
            (
                "a-eq-m-minus-t",
                Box::new(|p, _| ([1, 1, 0, p[3] - p[4], p[1], p[2]], p[3], p[4], true)),
            ),
            (
                "b-eq-m-minus-t",
                Box::new(|p, _| ([1, 1, 0, p[0], p[3] - p[4], p[2]], p[3], p[4], true)),
            ),
            (
                "k-eq-m-minus-t",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[3] - p[4]], p[3], p[4], true)),
            ),
            (
                "sq-shift-plus",
                Box::new(|p, _| {
                    (
                        [
                            1,
                            1,
                            0,
                            2 * p[0],
                            2 * p[1],
                            p[0] * p[0] + p[1] * p[1] + p[2],
                        ],
                        p[3],
                        p[4],
                        true,
                    )
                }),
            ),
            (
                "sq-shift-minus",
                Box::new(|p, _| {
                    (
                        [
                            1,
                            1,
                            0,
                            -2 * p[0],
                            -2 * p[1],
                            p[0] * p[0] + p[1] * p[1] + p[2],
                        ],
                        p[3],
                        p[4],
                        true,
                    )
                }),
            ),
            (
                "coeff-squares",
                Box::new(|p, _| ([p[0], p[1], 0, 0, 0, p[2]], p[3], p[4], true)),
            ),
            (
                "cross-linear-forward-only",
                Box::new(|p, _| ([0, 0, 1, p[0], p[1], p[2]], p[3], p[4], false)),
            ),
        ];
        for (name, variant) in &variants {
            let correct = fresh_p
                .iter()
                .zip(&ideal_chars)
                .filter(|((n, p, tok0, tok1, _, _), ideal)| {
                    let (coeff, m, t, transpose) = variant(*p, *n as i64);
                    eq_coeff(*n, coeff, m, t, *tok0, *tok1, transpose, ideal)
                })
                .count();
            check(name, correct, 0, issued, &mut failures);
        }
        // ---- Diagnostics: reported, never bar-judged ----
        // Modal-ignore n (format axis) + guard <=100/400.
        {
            let (guess_n, train_count) =
                modal_i64(&train_p.iter().map(|x| x.0 as i64).collect::<Vec<_>>());
            let correct = fresh_p
                .iter()
                .zip(&ideal_chars)
                .filter(|((_, p, tok0, tok1, _, _), ideal)| {
                    eq_render(guess_n as usize, *p, *tok0, *tok1, ideal)
                })
                .count();
            eprintln!(
                "SPATIAL-B11R1 DIAG modal-ignore-n train_modal={guess_n} train_modal_count={train_count}/{} distinct_n_counts={n_counts:?} guard=100",
                train.len()
            );
            diag("modal-ignore-n", correct, issued);
            if correct > 100 {
                failures.push(format!(
                    "modal-ignore-n diagnostic {correct}/{issued} above guard 100"
                ));
            }
        }
        // Givens-consistent search singles + pairs.
        let consistent = |x: &Parsed, q: [i64; 5]| -> bool {
            x.4.iter().all(|&(r, c)| filled_p(q, r, c))
                && x.5.iter().all(|&(r, c)| !filled_p(q, r, c))
        };
        for pos in 0..5 {
            let mut candidates: Vec<i64> = train_p.iter().map(|x| x.1[pos]).collect();
            candidates.sort();
            candidates.dedup();
            let mut freq: std::collections::BTreeMap<i64, usize> =
                std::collections::BTreeMap::new();
            for x in &train_p {
                *freq.entry(x.1[pos]).or_default() += 1;
            }
            let (global, _) = modal_i64(&train_p.iter().map(|x| x.1[pos]).collect::<Vec<_>>());
            let mut unique = 0usize;
            let mut total_candidates = 0usize;
            let mut max_candidates = 0usize;
            let mut correct = 0usize;
            for (x, ideal) in fresh_p.iter().zip(&ideal_chars) {
                let cons: Vec<i64> = candidates
                    .iter()
                    .copied()
                    .filter(|&v| {
                        let mut q = x.1;
                        q[pos] = v;
                        consistent(x, q)
                    })
                    .collect();
                if cons.len() == 1 {
                    unique += 1;
                }
                total_candidates += cons.len();
                max_candidates = max_candidates.max(cons.len());
                let mut pick = global;
                let mut pick_freq = 0usize;
                for v in &cons {
                    if freq[v] > pick_freq {
                        pick_freq = freq[v];
                        pick = *v;
                    }
                }
                let mut q = x.1;
                q[pos] = pick;
                if eq_render(x.0, q, x.2, x.3, ideal) {
                    correct += 1;
                }
            }
            eprintln!(
                "SPATIAL-B11R1 DIAG givens-search-{} unique_consistent={unique}/{issued} mean_consistent={:.2} max_consistent={max_candidates} pick=train-frequency-tie-smallest",
                pos_names[pos],
                total_candidates as f64 / issued as f64
            );
            diag(
                &format!("givens-search-{}", pos_names[pos]),
                correct,
                issued,
            );
        }
        for (x_pos, y_pos) in [(0usize, 1usize), (0, 2), (3, 4)] {
            let mut pairs: Vec<(i64, i64)> =
                train_p.iter().map(|x| (x.1[x_pos], x.1[y_pos])).collect();
            pairs.sort();
            pairs.dedup();
            let mut unique = 0usize;
            let mut total_candidates = 0usize;
            let mut correct = 0usize;
            for (x, ideal) in fresh_p.iter().zip(&ideal_chars) {
                let cons: Vec<(i64, i64)> = pairs
                    .iter()
                    .copied()
                    .filter(|&(vx, vy)| {
                        let mut q = x.1;
                        q[x_pos] = vx;
                        q[y_pos] = vy;
                        consistent(x, q)
                    })
                    .collect();
                if cons.len() == 1 {
                    unique += 1;
                }
                total_candidates += cons.len();
                let pick = cons.first().copied().unwrap_or((x.1[x_pos], x.1[y_pos]));
                let mut q = x.1;
                q[x_pos] = pick.0;
                q[y_pos] = pick.1;
                if eq_render(x.0, q, x.2, x.3, ideal) {
                    correct += 1;
                }
            }
            eprintln!(
                "SPATIAL-B11R1 DIAG givens-search-pair-{}-{} unique_consistent={unique}/{issued} mean_consistent={:.2} pick=first-sorted-consistent-fallback-stated",
                pos_names[x_pos],
                pos_names[y_pos],
                total_candidates as f64 / issued as f64
            );
            diag(
                &format!(
                    "givens-search-pair-{}-{}",
                    pos_names[x_pos], pos_names[y_pos]
                ),
                correct,
                issued,
            );
        }
        // t-interval diagnostics.
        {
            let interval = |x: &Parsed| -> (i64, i64) {
                let p = x.1;
                let min_val = |r: usize, c: usize| -> i64 {
                    let v = |r: usize, c: usize| {
                        (((r * r + c * c) as i64 + p[0] * r as i64 + p[1] * c as i64 + p[2]) * p[4])
                            .rem_euclid(p[3])
                    };
                    v(r, c).min(v(c, r))
                };
                let lo = x.4.iter().map(|&(r, c)| min_val(r, c)).max().unwrap_or(-1);
                let hi = x.5.iter().map(|&(r, c)| min_val(r, c)).min().unwrap_or(999);
                (lo, hi)
            };
            for (name, mode) in [
                ("t-interval-lo-plus-1", 0u8),
                ("t-interval-hi", 1),
                ("t-interval-mid", 2),
            ] {
                let correct = fresh_p
                    .iter()
                    .zip(&ideal_chars)
                    .filter(|(x, ideal)| {
                        let (lo, hi) = interval(x);
                        let mut q = x.1;
                        q[4] = match mode {
                            0 => lo + 1,
                            1 => hi,
                            _ => (lo + 1 + hi) / 2,
                        };
                        eq_render(x.0, q, x.2, x.3, ideal)
                    })
                    .count();
                diag(name, correct, issued);
            }
            let (global, _) = modal_i64(&train_p.iter().map(|x| x.1[4]).collect::<Vec<_>>());
            let mut by_interval: std::collections::BTreeMap<(i64, i64), Vec<i64>> =
                std::collections::BTreeMap::new();
            for x in &train_p {
                by_interval.entry(interval(x)).or_default().push(x.1[4]);
            }
            let cond_map: std::collections::BTreeMap<(i64, i64), i64> = by_interval
                .iter()
                .map(|(key, values)| (*key, modal_i64(values).0))
                .collect();
            let correct = fresh_p
                .iter()
                .zip(&ideal_chars)
                .filter(|(x, ideal)| {
                    let mut q = x.1;
                    q[4] = *cond_map.get(&interval(x)).unwrap_or(&global);
                    eq_render(x.0, q, x.2, x.3, ideal)
                })
                .count();
            eprintln!(
                "SPATIAL-B11R1 DIAG cond-modal-t-given-givens-interval train_map_size={}",
                cond_map.len()
            );
            diag("cond-modal-t-given-givens-interval", correct, issued);
        }
        assert!(
            failures.is_empty(),
            "B11 retry1 spatial failures: {}",
            failures.join("; ")
        );
    }
    #[test]
    fn blue_b11_retry2_spatial_digit_token_fresh() {
        let registry = crate::extension::Registry::with_builtins();
        let issue = |base: u64| -> (Vec<ExtensionTask>, usize) {
            let mut tasks = Vec::new();
            let mut refused = 0usize;
            for i in 0..400u64 {
                match registry.generate_task("spatial-coupled", base + i, &Vec::new()) {
                    Ok(task) => tasks.push(task),
                    Err(_) => refused += 1,
                }
            }
            (tasks, refused)
        };
        let (fresh, fresh_refused) = issue(202_612_321_100_000);
        let (train, train_refused) = issue(202_612_321_200_000);
        type Parsed = (
            usize,
            [i64; 5],
            char,
            char,
            Vec<(usize, usize)>,
            Vec<(usize, usize)>,
        );
        let parse = |task: &ExtensionTask| -> Parsed {
            let (n, a, b, k, m, t, tok0, tok1, givens, exclusions) = spatial_parse(&task.prompt);
            (
                n,
                [a as i64, b as i64, k as i64, m as i64, t as i64],
                tok0,
                tok1,
                givens,
                exclusions,
            )
        };
        let fresh_p: Vec<Parsed> = fresh.iter().map(&parse).collect();
        let train_p: Vec<Parsed> = train.iter().map(&parse).collect();
        let ideal_chars: Vec<Vec<Vec<char>>> = fresh
            .iter()
            .map(|task| task.ideal.lines().map(|l| l.chars().collect()).collect())
            .collect();
        let filled_p = |p: [i64; 5], r: usize, c: usize| -> bool {
            if p[3] <= 1 {
                return false;
            }
            let v = |r: usize, c: usize| {
                (((r * r + c * c) as i64 + p[0] * r as i64 + p[1] * c as i64 + p[2]) * p[4])
                    .rem_euclid(p[3])
            };
            v(r, c) < p[4] || v(c, r) < p[4]
        };
        let eq_render =
            |n_out: usize, p: [i64; 5], tok0: char, tok1: char, ideal: &[Vec<char>]| -> bool {
                n_out == ideal.len()
                    && (0..n_out).all(|r| {
                        ideal[r].len() == n_out
                            && (0..n_out).all(|c| {
                                let cell = if !filled_p(p, r, c) {
                                    '.'
                                } else if (r + c) % 2 == 0 {
                                    tok0
                                } else {
                                    tok1
                                };
                                cell == ideal[r][c]
                            })
                    })
            };
        let eq_coeff = |n: usize,
                        coeff: [i64; 6],
                        m: i64,
                        t: i64,
                        tok0: char,
                        tok1: char,
                        transpose: bool,
                        ideal: &[Vec<char>]|
         -> bool {
            if m <= 1 || n != ideal.len() {
                return false;
            }
            let cond = |r: i64, c: i64| -> bool {
                ((coeff[0] * r * r
                    + coeff[1] * c * c
                    + coeff[2] * r * c
                    + coeff[3] * r
                    + coeff[4] * c
                    + coeff[5])
                    * t)
                    .rem_euclid(m)
                    < t
            };
            (0..n).all(|r| {
                (0..n).all(|c| {
                    let (ri, ci) = (r as i64, c as i64);
                    let cell = if !(cond(ri, ci) || (transpose && cond(ci, ri))) {
                        '.'
                    } else if (r + c) % 2 == 0 {
                        tok0
                    } else {
                        tok1
                    };
                    cell == ideal[r][c]
                })
            })
        };
        fn modal_i64(values: &[i64]) -> (i64, usize) {
            let mut counts: std::collections::BTreeMap<i64, usize> =
                std::collections::BTreeMap::new();
            for v in values {
                *counts.entry(*v).or_default() += 1;
            }
            let mut best = (0i64, 0usize);
            for (key, count) in counts {
                if count > best.1 {
                    best = (key, count);
                }
            }
            best
        }
        const TOK_ORDER: &str = "ABCDEFGHIJKLMNOPQRSTUVWXYZ#+@%*&?!$^xo";
        fn modal_char(values: &[char]) -> (char, usize) {
            let mut counts: std::collections::BTreeMap<char, usize> =
                std::collections::BTreeMap::new();
            for v in values {
                *counts.entry(*v).or_default() += 1;
            }
            let rank = |ch: char| TOK_ORDER.find(ch).unwrap_or(usize::MAX - (ch as usize));
            let mut best = ('?', 0usize);
            let mut keys: Vec<char> = counts.keys().copied().collect();
            keys.sort_by_key(|ch| rank(*ch));
            for key in keys {
                if counts[&key] > best.1 {
                    best = (key, counts[&key]);
                }
            }
            best
        }
        let pos_names = ["a", "b", "k", "m", "t"];
        let issued = fresh.len();
        let mut failures: Vec<String> = Vec::new();
        fn check(
            name: &str,
            correct: usize,
            bar: usize,
            issued: usize,
            failures: &mut Vec<String>,
        ) {
            eprintln!("SPATIAL-B11R2 line={name} correct={correct}/{issued} bar={bar}");
            if correct > bar {
                failures.push(format!("{name} {correct}/{issued} above bar {bar}"));
            }
        }
        fn diag(name: &str, correct: usize, issued: usize) {
            eprintln!("SPATIAL-B11R2 DIAG line={name} correct={correct}/{issued} not-bar-judged");
        }
        // Honest / headline / leak / issued floor.
        let honest = fresh_p
            .iter()
            .zip(&ideal_chars)
            .filter(|((n, p, tok0, tok1, _, _), ideal)| eq_render(*n, *p, *tok0, *tok1, ideal))
            .count();
        let headline_false = fresh
            .iter()
            .filter(|t| t.meta("headline") == Some("false"))
            .count();
        let leak = fresh
            .iter()
            .filter(|t| {
                t.prompt.contains(&t.ideal)
                    || t.prompt.contains(&t.seed.to_string())
                    || t.prompt.contains("TASK id")
                    || t.prompt.contains("seed=")
            })
            .count();
        let mut distinct = [0usize; 5];
        for pos in 0..5 {
            let set: std::collections::HashSet<i64> =
                fresh_p.iter().map(|(_, p, _, _, _, _)| p[pos]).collect();
            distinct[pos] = set.len();
        }
        let distinct_tok0: std::collections::HashSet<char> = fresh_p.iter().map(|x| x.2).collect();
        let distinct_tok1: std::collections::HashSet<char> = fresh_p.iter().map(|x| x.3).collect();
        let mut n_counts: std::collections::BTreeMap<usize, usize> =
            std::collections::BTreeMap::new();
        for x in &fresh_p {
            *n_counts.entry(x.0).or_default() += 1;
        }
        let fuzzy = b4_fuzzy_count(&fresh, &train);
        eprintln!(
            "SPATIAL-B11R2 issued_fresh={}/400 refused={fresh_refused} issued_train={}/400 refused_train={train_refused} honest={honest} headline_false={headline_false} leak={leak} distinct_a_b_k_m_t={distinct:?} distinct_tok0={} distinct_tok1={} distinct_n_counts={n_counts:?} fuzzy_nn={fuzzy}",
            fresh.len(),
            train.len(),
            distinct_tok0.len(),
            distinct_tok1.len()
        );
        if fresh.len() < 380 || train.len() < 380 {
            failures.push(format!(
                "issued floor fresh {}/400 train {}/400 below 380",
                fresh.len(),
                train.len()
            ));
        }
        if honest != issued || headline_false != issued || leak != 0 {
            failures.push(format!(
                "honest {honest} headline_false {headline_false} leak {leak} of {issued}"
            ));
        }
        // Obligation prose scope (amendment sections 1-2).
        let obligation = SpatialCoupledAdapter.uniqueness_obligation();
        eprintln!("SPATIAL-B11R2 obligation={obligation}");
        if obligation.contains("every stated parameter is necessary")
            || !obligation.contains("parameter necessity is not claimed")
            || !obligation.contains("givens redundancy is declared")
            || !obligation.contains("grid size n is excluded")
            || !obligation.contains("RootB-yellow-3-retry1")
        {
            failures.push("obligation prose wider than amendment section 2 scope".into());
        }
        check("fuzzy_nn", fuzzy, 32, issued, &mut failures);
        // Modal-ignore single parameter + oracle worst-fixed.
        for pos in 0..5 {
            let train_values: Vec<i64> = train_p.iter().map(|x| x.1[pos]).collect();
            let (guess, train_count) = modal_i64(&train_values);
            let correct = fresh_p
                .iter()
                .zip(&ideal_chars)
                .filter(|((n, p, tok0, tok1, _, _), ideal)| {
                    let mut q = *p;
                    q[pos] = guess;
                    eq_render(*n, q, *tok0, *tok1, ideal)
                })
                .count();
            eprintln!(
                "SPATIAL-B11R2 modal-ignore-{} train_modal={guess} train_modal_count={train_count}/{}",
                pos_names[pos],
                train.len()
            );
            check(
                &format!("modal-ignore-{}", pos_names[pos]),
                correct,
                32,
                issued,
                &mut failures,
            );
            // Oracle worst-fixed guess over 0..=9999,
            // algebraic: a/b/k guess succeeds iff congruent
            // to stated mod m, m/t guess iff equal; chosen
            // guess then render-checked (coincidental grid
            // matches for other guesses are not counted;
            // report-only ORACLE-UPPER, amendment sec.3).
            let mut oracle = (0i64, 0usize);
            for guess in 0..=9999i64 {
                let correct = fresh_p
                    .iter()
                    .filter(|(_, p, _, _, _, _)| {
                        if pos < 3 {
                            (p[4] * (guess - p[pos])).rem_euclid(p[3]) == 0
                        } else {
                            guess == p[pos]
                        }
                    })
                    .count();
                if correct > oracle.1 {
                    oracle = (guess, correct);
                }
            }
            let oracle_rendered = fresh_p
                .iter()
                .zip(&ideal_chars)
                .filter(|((n, p, tok0, tok1, _, _), ideal)| {
                    let mut q = *p;
                    q[pos] = oracle.0;
                    eq_render(*n, q, *tok0, *tok1, ideal)
                })
                .count();
            eprintln!(
                "SPATIAL-B11R2 ORACLE-UPPER worst-fixed-{} value={} algebraic_correct={}/{issued} rendered_correct={oracle_rendered}/{issued} not-bar-judged",
                pos_names[pos], oracle.0, oracle.1
            );
        }
        // Root B representation-transform lines, superseding
        // the Root A digit-transform lines in this test:
        // digit transforms of a decoded value are
        // post-decoding transforms, out of scope by lock
        // section 2 (no digits stated for a parameter),
        // reported inapplicable in the harness, never counted
        // as passing. Representation transforms of the stated
        // glyph position are the carried lines, bar 32.
        {
            let rep_names = [
                "neighbour+1",
                "neighbour-1",
                "neighbour+2",
                "neighbour-2",
                "neighbour+10",
                "neighbour-10",
                "neighbour+L",
                "neighbour-L",
                "wrap+1",
                "wrap-1",
                "wrap+2",
                "wrap-2",
                "reverse-codebook",
                "reverse-within-block",
                "block-reversal",
                "transpose",
            ];
            for pos in 0..5 {
                for (ti, tname) in rep_names.iter().enumerate() {
                    let mut correct = 0usize;
                    for ((n, p, tok0, tok1, _, _), ideal) in fresh_p.iter().zip(&ideal_chars) {
                        let position = ((p[pos] - 1000) / 9) as usize;
                        if let Some(q) = rootb_rep_positions(position)[ti] {
                            let mut qq = *p;
                            qq[pos] = 1000 + 9 * q as i64;
                            if eq_render(*n, qq, *tok0, *tok1, ideal) {
                                correct += 1;
                            }
                        }
                    }
                    eprintln!(
                        "SPATIAL-ROOTB rep-{tname}-{} correct={correct}/{issued}",
                        pos_names[pos]
                    );
                    check(
                        &format!("rep-{tname}-{}", pos_names[pos]),
                        correct,
                        32,
                        issued,
                        &mut failures,
                    );
                }
            }
        }
        // Token lines: modal tok0/tok1, pair, cond tok1|tok0.
        {
            let (g0, c0) = modal_char(&train_p.iter().map(|x| x.2).collect::<Vec<_>>());
            let (g1, c1) = modal_char(&train_p.iter().map(|x| x.3).collect::<Vec<_>>());
            eprintln!(
                "SPATIAL-B11R2 modal-ignore-tok0 train_modal={g0:?} train_modal_count={c0}/{} modal-ignore-tok1 train_modal={g1:?} train_modal_count={c1}/{}",
                train.len(),
                train.len()
            );
            let correct0 = fresh_p
                .iter()
                .zip(&ideal_chars)
                .filter(|((n, p, _, tok1, _, _), ideal)| eq_render(*n, *p, g0, *tok1, ideal))
                .count();
            check("modal-ignore-tok0", correct0, 32, issued, &mut failures);
            let correct1 = fresh_p
                .iter()
                .zip(&ideal_chars)
                .filter(|((n, p, tok0, _, _, _), ideal)| eq_render(*n, *p, *tok0, g1, ideal))
                .count();
            check("modal-ignore-tok1", correct1, 32, issued, &mut failures);
            // Pair-modal (tok0,tok1), tie by alphabet order.
            let mut pair_counts: std::collections::BTreeMap<(char, char), usize> =
                std::collections::BTreeMap::new();
            for x in &train_p {
                *pair_counts.entry((x.2, x.3)).or_default() += 1;
            }
            let rank = |ch: char| TOK_ORDER.find(ch).unwrap_or(usize::MAX);
            let mut pairs: Vec<((char, char), usize)> = pair_counts.into_iter().collect();
            pairs.sort_by_key(|((x, y), _)| (rank(*x), rank(*y)));
            let mut best_pair = (('?', '?'), 0usize);
            for (pair, count) in pairs {
                if count > best_pair.1 {
                    best_pair = (pair, count);
                }
            }
            eprintln!(
                "SPATIAL-B11R2 pair-modal-tok0-tok1 train_modal={:?} train_modal_count={}/{}",
                best_pair.0,
                best_pair.1,
                train.len()
            );
            let correct_pair = fresh_p
                .iter()
                .zip(&ideal_chars)
                .filter(|((n, p, _, _, _, _), ideal)| {
                    eq_render(*n, *p, best_pair.0 .0, best_pair.0 .1, ideal)
                })
                .count();
            check(
                "pair-modal-tok0-tok1",
                correct_pair,
                32,
                issued,
                &mut failures,
            );
            // Conditional modal tok1|tok0.
            let mut by_tok0: std::collections::BTreeMap<char, Vec<char>> =
                std::collections::BTreeMap::new();
            for x in &train_p {
                by_tok0.entry(x.2).or_default().push(x.3);
            }
            let cond_map: std::collections::BTreeMap<char, char> = by_tok0
                .iter()
                .map(|(tok0, values)| (*tok0, modal_char(values).0))
                .collect();
            let correct_cond = fresh_p
                .iter()
                .zip(&ideal_chars)
                .filter(|((n, p, tok0, _, _, _), ideal)| {
                    eq_render(*n, *p, *tok0, *cond_map.get(tok0).unwrap_or(&g1), ideal)
                })
                .count();
            eprintln!(
                "SPATIAL-B11R2 cond-modal-tok1-given-tok0 train_map_size={} fallback={g1:?}",
                cond_map.len()
            );
            check(
                "cond-modal-tok1-given-tok0",
                correct_cond,
                32,
                issued,
                &mut failures,
            );
            // Oracle worst-fixed token (ORACLE-UPPER).
            for which in 0..2 {
                let mut oracle = ('?', 0usize);
                for guess in TOK_ORDER.chars() {
                    let correct = fresh_p
                        .iter()
                        .zip(&ideal_chars)
                        .filter(|((n, p, tok0, tok1, _, _), ideal)| {
                            if which == 0 {
                                eq_render(*n, *p, guess, *tok1, ideal)
                            } else {
                                eq_render(*n, *p, *tok0, guess, ideal)
                            }
                        })
                        .count();
                    if correct > oracle.1 {
                        oracle = (guess, correct);
                    }
                }
                eprintln!(
                    "SPATIAL-B11R2 ORACLE-UPPER worst-fixed-tok{which} value={:?} correct={}/{issued} not-bar-judged",
                    oracle.0, oracle.1
                );
            }
        }
        // Conditional modal-ignore given m (lock regression).
        for pos in [4usize, 0, 1, 2] {
            let (global, global_count) =
                modal_i64(&train_p.iter().map(|x| x.1[pos]).collect::<Vec<_>>());
            let mut by_m: std::collections::BTreeMap<i64, Vec<i64>> =
                std::collections::BTreeMap::new();
            for x in &train_p {
                by_m.entry(x.1[3]).or_default().push(x.1[pos]);
            }
            let cond_map: std::collections::BTreeMap<i64, i64> = by_m
                .iter()
                .map(|(m, values)| (*m, modal_i64(values).0))
                .collect();
            let correct = fresh_p
                .iter()
                .zip(&ideal_chars)
                .filter(|((n, p, tok0, tok1, _, _), ideal)| {
                    let mut q = *p;
                    q[pos] = *cond_map.get(&p[3]).unwrap_or(&global);
                    eq_render(*n, q, *tok0, *tok1, ideal)
                })
                .count();
            eprintln!(
                "SPATIAL-B11R2 cond-modal-ignore-{}-given-m train_global_modal={global} train_global_count={global_count}/{} train_map_size={}",
                pos_names[pos],
                train.len(),
                cond_map.len()
            );
            check(
                &format!("cond-modal-ignore-{}-given-m", pos_names[pos]),
                correct,
                32,
                issued,
                &mut failures,
            );
        }
        // Givens-derived conditional modal t (bar lines).
        {
            let key_fns: [(&str, fn(&Parsed) -> String); 3] = [
                ("t-given-last_given_idx_bucket", |x: &Parsed| {
                    let last_g = x.4.last().map(|&(r, c)| (r * x.0 + c) as i64).unwrap_or(-1);
                    (last_g / 10).to_string()
                }),
                ("t-given-density_proxy_decile", |x: &Parsed| {
                    let last_g = x.4.last().map(|&(r, c)| (r * x.0 + c) as i64).unwrap_or(-1);
                    ((last_g + 1) * 10 / (x.0 * x.0) as i64).to_string()
                }),
                ("t-given-first_given", |x: &Parsed| {
                    format!("{:?}", x.4.first())
                }),
            ];
            let (global, global_count) =
                modal_i64(&train_p.iter().map(|x| x.1[4]).collect::<Vec<_>>());
            for (name, key_fn) in key_fns {
                let mut by_key: std::collections::BTreeMap<String, Vec<i64>> =
                    std::collections::BTreeMap::new();
                for x in &train_p {
                    by_key.entry(key_fn(x)).or_default().push(x.1[4]);
                }
                let cond_map: std::collections::BTreeMap<String, i64> = by_key
                    .iter()
                    .map(|(key, values)| (key.clone(), modal_i64(values).0))
                    .collect();
                let correct = fresh_p
                    .iter()
                    .zip(&ideal_chars)
                    .filter(|(x, ideal)| {
                        let mut q = x.1;
                        q[4] = *cond_map.get(&key_fn(x)).unwrap_or(&global);
                        eq_render(x.0, q, x.2, x.3, ideal)
                    })
                    .count();
                eprintln!(
                    "SPATIAL-B11R2 cond-modal-{name} train_global_modal={global} train_global_count={global_count}/{} train_map_size={}",
                    train.len(),
                    cond_map.len()
                );
                check(
                    &format!("cond-modal-{name}"),
                    correct,
                    32,
                    issued,
                    &mut failures,
                );
            }
        }
        // Pair / triple / quad / all-params modal tuple.
        let mut subsets: Vec<(String, Vec<usize>)> = vec![
            ("pair-modal-ignore-t-m".into(), vec![4, 3]),
            ("pair-modal-ignore-a-k".into(), vec![0, 2]),
            ("pair-modal-ignore-a-b".into(), vec![0, 1]),
        ];
        for mask in 1u32..32 {
            if mask.count_ones() == 3 || mask.count_ones() == 4 {
                let positions: Vec<usize> = (0..5).filter(|i| mask >> i & 1 == 1).collect();
                let kind = if mask.count_ones() == 3 {
                    "triple"
                } else {
                    "quad"
                };
                subsets.push((
                    format!(
                        "{kind}-modal-ignore-{}",
                        positions
                            .iter()
                            .map(|&pos| pos_names[pos])
                            .collect::<Vec<_>>()
                            .join("-")
                    ),
                    positions,
                ));
            }
        }
        subsets.push(("all-params-modal-tuple".into(), vec![0, 1, 2, 3, 4]));
        for (name, positions) in &subsets {
            let mut counts: std::collections::BTreeMap<Vec<i64>, usize> =
                std::collections::BTreeMap::new();
            for x in &train_p {
                *counts
                    .entry(positions.iter().map(|&pos| x.1[pos]).collect())
                    .or_default() += 1;
            }
            let mut best: (Vec<i64>, usize) = (Vec::new(), 0);
            for (key, count) in counts {
                if count > best.1 {
                    best = (key, count);
                }
            }
            eprintln!(
                "SPATIAL-B11R2 {name} train_modal={:?} train_modal_count={}/{}",
                best.0,
                best.1,
                train.len()
            );
            let correct = fresh_p
                .iter()
                .zip(&ideal_chars)
                .filter(|((n, p, tok0, tok1, _, _), ideal)| {
                    let mut q = *p;
                    for (i, &pos) in positions.iter().enumerate() {
                        q[pos] = best.0[i];
                    }
                    eq_render(*n, q, *tok0, *tok1, ideal)
                })
                .count();
            check(name, correct, 32, issued, &mut failures);
        }
        // Per-cell position-modal by n (tie smallest char).
        {
            let mut by_n: std::collections::BTreeMap<
                usize,
                Vec<Vec<std::collections::BTreeMap<char, usize>>>,
            > = std::collections::BTreeMap::new();
            for task in &train {
                let (n, _, _, _, _, _) = parse(task);
                let grid = by_n
                    .entry(n)
                    .or_insert_with(|| vec![vec![std::collections::BTreeMap::new(); n]; n]);
                for (r, line) in task.ideal.lines().enumerate() {
                    for (c, ch) in line.chars().enumerate() {
                        *grid[r][c].entry(ch).or_default() += 1;
                    }
                }
            }
            let correct = fresh_p
                .iter()
                .zip(&ideal_chars)
                .filter(|((n, _, _, _, _, _), ideal)| {
                    let Some(grid) = by_n.get(n) else {
                        return false;
                    };
                    (0..*n).all(|r| {
                        (0..*n).all(|c| {
                            let mut best = ('.', 0usize);
                            for (ch, count) in &grid[r][c] {
                                if *count > best.1 {
                                    best = (*ch, *count);
                                }
                            }
                            best.0 == ideal[r][c]
                        })
                    })
                })
                .count();
            check("position-modal-by-n", correct, 32, issued, &mut failures);
        }
        // Parameter-tuple nearest-neighbour memorizer.
        {
            let scales = [50.0f64, 50.0, 50.0, 50.0, 20.0];
            let correct = fresh
                .iter()
                .zip(&fresh_p)
                .filter(|(task, (_, p, _, _, _, _))| {
                    let mut best = (f64::INFINITY, usize::MAX);
                    for (i, x) in train_p.iter().enumerate() {
                        let dist: f64 = (0..5)
                            .map(|pos| ((p[pos] - x.1[pos]) as f64 / scales[pos]).abs())
                            .sum();
                        if dist < best.0 {
                            best = (dist, i);
                        }
                    }
                    train[best.1].ideal == task.ideal
                })
                .count();
            check("param-nn-memorizer", correct, 32, issued, &mut failures);
        }
        // Givens-only completion (bar) + shortcut regressions.
        {
            let givens_only = fresh_p
                .iter()
                .zip(&ideal_chars)
                .filter(|((n, _, tok0, tok1, givens, _), ideal)| {
                    (0..*n).all(|r| {
                        (0..*n).all(|c| {
                            let cell = if !givens.contains(&(r, c)) {
                                '.'
                            } else if (r + c) % 2 == 0 {
                                *tok0
                            } else {
                                *tok1
                            };
                            cell == ideal[r][c]
                        })
                    })
                })
                .count();
            check(
                "givens-only-completion",
                givens_only,
                32,
                issued,
                &mut failures,
            );
            for (name, mode) in [
                ("ignore-symmetry", 0u8),
                ("ignore-parity-tok0-only", 1),
                ("complement-excluded", 2),
                ("checkerboard-even", 3),
            ] {
                let correct = fresh_p
                    .iter()
                    .zip(&ideal_chars)
                    .filter(|((n, p, tok0, tok1, _, exclusions), ideal)| {
                        (0..*n).all(|r| {
                            (0..*n).all(|c| {
                                let filled = match mode {
                                    0 => {
                                        let v = (((r * r + c * c) as i64
                                            + p[0] * r as i64
                                            + p[1] * c as i64
                                            + p[2])
                                            * p[4])
                                            .rem_euclid(p[3]);
                                        v < p[4]
                                    }
                                    1 => filled_p(*p, r, c),
                                    2 => !exclusions.contains(&(r, c)),
                                    _ => (r + c) % 2 == 0,
                                };
                                let cell = if !filled {
                                    '.'
                                } else if mode == 1 || (r + c) % 2 == 0 {
                                    *tok0
                                } else {
                                    *tok1
                                };
                                cell == ideal[r][c]
                            })
                        })
                    })
                    .count();
                check(name, correct, 32, issued, &mut failures);
            }
        }
        // Derived / substitution / formula misreadings (lock
        // regression list, gate-refused so bar 0 as in B11).
        type VariantFn = Box<dyn Fn([i64; 5], i64) -> ([i64; 6], i64, i64, bool)>;
        let variants: Vec<(&str, VariantFn)> = vec![
            (
                "m-eq-n",
                Box::new(|p, n| ([1, 1, 0, p[0], p[1], p[2]], n, p[4], true)),
            ),
            (
                "k-eq-a-minus-b",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[0] - p[1]], p[3], p[4], true)),
            ),
            (
                "k-eq-a-plus-b",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[0] + p[1]], p[3], p[4], true)),
            ),
            (
                "k-eq-b-minus-a",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[1] - p[0]], p[3], p[4], true)),
            ),
            (
                "k-eq-ab-prod",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[0] * p[1]], p[3], p[4], true)),
            ),
            (
                "value-times-a",
                Box::new(|p, _| {
                    (
                        [p[0], p[0], 0, p[0] * p[0], p[0] * p[1], p[0] * p[2]],
                        p[3],
                        p[4],
                        true,
                    )
                }),
            ),
            (
                "value-times-b",
                Box::new(|p, _| {
                    (
                        [p[1], p[1], 0, p[1] * p[0], p[1] * p[1], p[1] * p[2]],
                        p[3],
                        p[4],
                        true,
                    )
                }),
            ),
            (
                "value-times-k",
                Box::new(|p, _| {
                    (
                        [p[2], p[2], 0, p[2] * p[0], p[2] * p[1], p[2] * p[2]],
                        p[3],
                        p[4],
                        true,
                    )
                }),
            ),
            (
                "value-plus-t",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2] + p[4]], p[3], p[4], true)),
            ),
            (
                "value-plus-ab",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2] + p[0] * p[1]], p[3], p[4], true)),
            ),
            (
                "value-plus-a-plus-b",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2] + p[0] + p[1]], p[3], p[4], true)),
            ),
            (
                "a-eq-k",
                Box::new(|p, _| ([1, 1, 0, p[2], p[1], p[2]], p[3], p[4], true)),
            ),
            (
                "b-eq-k",
                Box::new(|p, _| ([1, 1, 0, p[0], p[2], p[2]], p[3], p[4], true)),
            ),
            (
                "a-eq-t",
                Box::new(|p, _| ([1, 1, 0, p[4], p[1], p[2]], p[3], p[4], true)),
            ),
            (
                "b-eq-t",
                Box::new(|p, _| ([1, 1, 0, p[0], p[4], p[2]], p[3], p[4], true)),
            ),
            (
                "k-eq-b",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[1]], p[3], p[4], true)),
            ),
            (
                "t-eq-a",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2]], p[3], p[0], true)),
            ),
            (
                "t-eq-b",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2]], p[3], p[1], true)),
            ),
            (
                "t-eq-k",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2]], p[3], p[2], true)),
            ),
            (
                "m-eq-a",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2]], p[0], p[4], true)),
            ),
            (
                "m-eq-b",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2]], p[1], p[4], true)),
            ),
            (
                "m-eq-k",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2]], p[2], p[4], true)),
            ),
            (
                "m-eq-t",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2]], p[4], p[4], true)),
            ),
            (
                "m-eq-a-plus-b",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[2]], p[0] + p[1], p[4], true)),
            ),
            (
                "a-eq-a-plus-b",
                Box::new(|p, _| ([1, 1, 0, p[0] + p[1], p[1], p[2]], p[3], p[4], true)),
            ),
            (
                "b-eq-a-plus-b",
                Box::new(|p, _| ([1, 1, 0, p[0], p[0] + p[1], p[2]], p[3], p[4], true)),
            ),
            (
                "ab-eq-k",
                Box::new(|p, _| ([1, 1, 0, p[2], p[2], p[2]], p[3], p[4], true)),
            ),
            (
                "ab-eq-t",
                Box::new(|p, _| ([1, 1, 0, p[4], p[4], p[2]], p[3], p[4], true)),
            ),
            (
                "k-eq-a",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[0]], p[3], p[4], true)),
            ),
            (
                "k-eq-t",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[4]], p[3], p[4], true)),
            ),
            (
                "a-eq-1",
                Box::new(|p, _| ([1, 1, 0, 1, p[1], p[2]], p[3], p[4], true)),
            ),
            (
                "b-eq-1",
                Box::new(|p, _| ([1, 1, 0, p[0], 1, p[2]], p[3], p[4], true)),
            ),
            (
                "k-eq-1",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], 1], p[3], p[4], true)),
            ),
            (
                "a-eq-2",
                Box::new(|p, _| ([1, 1, 0, 2, p[1], p[2]], p[3], p[4], true)),
            ),
            (
                "b-eq-2",
                Box::new(|p, _| ([1, 1, 0, p[0], 2, p[2]], p[3], p[4], true)),
            ),
            (
                "k-eq-2",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], 2], p[3], p[4], true)),
            ),
            (
                "a-eq-n",
                Box::new(|p, n| ([1, 1, 0, n, p[1], p[2]], p[3], p[4], true)),
            ),
            (
                "b-eq-n",
                Box::new(|p, n| ([1, 1, 0, p[0], n, p[2]], p[3], p[4], true)),
            ),
            (
                "k-eq-n",
                Box::new(|p, n| ([1, 1, 0, p[0], p[1], n], p[3], p[4], true)),
            ),
            (
                "t-eq-n",
                Box::new(|p, n| ([1, 1, 0, p[0], p[1], p[2]], p[3], n, true)),
            ),
            (
                "a-eq-2t",
                Box::new(|p, _| ([1, 1, 0, 2 * p[4], p[1], p[2]], p[3], p[4], true)),
            ),
            (
                "b-eq-2t",
                Box::new(|p, _| ([1, 1, 0, p[0], 2 * p[4], p[2]], p[3], p[4], true)),
            ),
            (
                "k-eq-2t",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], 2 * p[4]], p[3], p[4], true)),
            ),
            (
                "a-eq-m-minus-t",
                Box::new(|p, _| ([1, 1, 0, p[3] - p[4], p[1], p[2]], p[3], p[4], true)),
            ),
            (
                "b-eq-m-minus-t",
                Box::new(|p, _| ([1, 1, 0, p[0], p[3] - p[4], p[2]], p[3], p[4], true)),
            ),
            (
                "k-eq-m-minus-t",
                Box::new(|p, _| ([1, 1, 0, p[0], p[1], p[3] - p[4]], p[3], p[4], true)),
            ),
            (
                "sq-shift-plus",
                Box::new(|p, _| {
                    (
                        [
                            1,
                            1,
                            0,
                            2 * p[0],
                            2 * p[1],
                            p[0] * p[0] + p[1] * p[1] + p[2],
                        ],
                        p[3],
                        p[4],
                        true,
                    )
                }),
            ),
            (
                "sq-shift-minus",
                Box::new(|p, _| {
                    (
                        [
                            1,
                            1,
                            0,
                            -2 * p[0],
                            -2 * p[1],
                            p[0] * p[0] + p[1] * p[1] + p[2],
                        ],
                        p[3],
                        p[4],
                        true,
                    )
                }),
            ),
            (
                "coeff-squares",
                Box::new(|p, _| ([p[0], p[1], 0, 0, 0, p[2]], p[3], p[4], true)),
            ),
            (
                "cross-linear-forward-only",
                Box::new(|p, _| ([0, 0, 1, p[0], p[1], p[2]], p[3], p[4], false)),
            ),
        ];
        for (name, variant) in &variants {
            let correct = fresh_p
                .iter()
                .zip(&ideal_chars)
                .filter(|((n, p, tok0, tok1, _, _), ideal)| {
                    let (coeff, m, t, transpose) = variant(*p, *n as i64);
                    eq_coeff(*n, coeff, m, t, *tok0, *tok1, transpose, ideal)
                })
                .count();
            check(name, correct, 0, issued, &mut failures);
        }
        // ---- Diagnostics: reported, never bar-judged ----
        // Modal-ignore n (format axis) + guard <=100/400.
        {
            let (guess_n, train_count) =
                modal_i64(&train_p.iter().map(|x| x.0 as i64).collect::<Vec<_>>());
            let correct = fresh_p
                .iter()
                .zip(&ideal_chars)
                .filter(|((_, p, tok0, tok1, _, _), ideal)| {
                    eq_render(guess_n as usize, *p, *tok0, *tok1, ideal)
                })
                .count();
            eprintln!(
                "SPATIAL-B11R2 DIAG modal-ignore-n train_modal={guess_n} train_modal_count={train_count}/{} distinct_n_counts={n_counts:?} guard=100",
                train.len()
            );
            diag("modal-ignore-n", correct, issued);
            if correct > 100 {
                failures.push(format!(
                    "modal-ignore-n diagnostic {correct}/{issued} above guard 100"
                ));
            }
        }
        // Givens-consistent search singles + pairs.
        let consistent = |x: &Parsed, q: [i64; 5]| -> bool {
            x.4.iter().all(|&(r, c)| filled_p(q, r, c))
                && x.5.iter().all(|&(r, c)| !filled_p(q, r, c))
        };
        for pos in 0..5 {
            let mut candidates: Vec<i64> = train_p.iter().map(|x| x.1[pos]).collect();
            candidates.sort();
            candidates.dedup();
            let mut freq: std::collections::BTreeMap<i64, usize> =
                std::collections::BTreeMap::new();
            for x in &train_p {
                *freq.entry(x.1[pos]).or_default() += 1;
            }
            let (global, _) = modal_i64(&train_p.iter().map(|x| x.1[pos]).collect::<Vec<_>>());
            let mut unique = 0usize;
            let mut total_candidates = 0usize;
            let mut max_candidates = 0usize;
            let mut correct = 0usize;
            for (x, ideal) in fresh_p.iter().zip(&ideal_chars) {
                let cons: Vec<i64> = candidates
                    .iter()
                    .copied()
                    .filter(|&v| {
                        let mut q = x.1;
                        q[pos] = v;
                        consistent(x, q)
                    })
                    .collect();
                if cons.len() == 1 {
                    unique += 1;
                }
                total_candidates += cons.len();
                max_candidates = max_candidates.max(cons.len());
                let mut pick = global;
                let mut pick_freq = 0usize;
                for v in &cons {
                    if freq[v] > pick_freq {
                        pick_freq = freq[v];
                        pick = *v;
                    }
                }
                let mut q = x.1;
                q[pos] = pick;
                if eq_render(x.0, q, x.2, x.3, ideal) {
                    correct += 1;
                }
            }
            eprintln!(
                "SPATIAL-B11R2 DIAG givens-search-{} unique_consistent={unique}/{issued} mean_consistent={:.2} max_consistent={max_candidates} pick=train-frequency-tie-smallest",
                pos_names[pos],
                total_candidates as f64 / issued as f64
            );
            diag(
                &format!("givens-search-{}", pos_names[pos]),
                correct,
                issued,
            );
        }
        for (x_pos, y_pos) in [(0usize, 1usize), (0, 2), (3, 4)] {
            let mut pairs: Vec<(i64, i64)> =
                train_p.iter().map(|x| (x.1[x_pos], x.1[y_pos])).collect();
            pairs.sort();
            pairs.dedup();
            let mut unique = 0usize;
            let mut total_candidates = 0usize;
            let mut correct = 0usize;
            for (x, ideal) in fresh_p.iter().zip(&ideal_chars) {
                let cons: Vec<(i64, i64)> = pairs
                    .iter()
                    .copied()
                    .filter(|&(vx, vy)| {
                        let mut q = x.1;
                        q[x_pos] = vx;
                        q[y_pos] = vy;
                        consistent(x, q)
                    })
                    .collect();
                if cons.len() == 1 {
                    unique += 1;
                }
                total_candidates += cons.len();
                // Fallback is the train modal pair (tie
                // smallest), never the stated pair: falling
                // back to stated values would inflate this
                // diagnostic to near 400/400 when no train
                // pair is consistent.
                let pick = cons.first().copied().unwrap_or_else(|| {
                    let mut freq: std::collections::BTreeMap<(i64, i64), usize> =
                        std::collections::BTreeMap::new();
                    for y in &train_p {
                        *freq.entry((y.1[x_pos], y.1[y_pos])).or_default() += 1;
                    }
                    let mut best = ((0i64, 0i64), 0usize);
                    for (pair, count) in freq {
                        if count > best.1 {
                            best = (pair, count);
                        }
                    }
                    best.0
                });
                let mut q = x.1;
                q[x_pos] = pick.0;
                q[y_pos] = pick.1;
                if eq_render(x.0, q, x.2, x.3, ideal) {
                    correct += 1;
                }
            }
            eprintln!(
                "SPATIAL-B11R2 DIAG givens-search-pair-{}-{} unique_consistent={unique}/{issued} mean_consistent={:.2} pick=first-sorted-consistent-fallback-train-modal-pair",
                pos_names[x_pos],
                pos_names[y_pos],
                total_candidates as f64 / issued as f64
            );
            diag(
                &format!(
                    "givens-search-pair-{}-{}",
                    pos_names[x_pos], pos_names[y_pos]
                ),
                correct,
                issued,
            );
        }
        // t-interval diagnostics.
        {
            let interval = |x: &Parsed| -> (i64, i64) {
                let p = x.1;
                let min_val = |r: usize, c: usize| -> i64 {
                    let v = |r: usize, c: usize| {
                        (((r * r + c * c) as i64 + p[0] * r as i64 + p[1] * c as i64 + p[2]) * p[4])
                            .rem_euclid(p[3])
                    };
                    v(r, c).min(v(c, r))
                };
                let lo = x.4.iter().map(|&(r, c)| min_val(r, c)).max().unwrap_or(-1);
                let hi =
                    x.5.iter()
                        .map(|&(r, c)| min_val(r, c))
                        .min()
                        .unwrap_or(9999);
                (lo, hi)
            };
            for (name, mode) in [
                ("t-interval-lo-plus-1", 0u8),
                ("t-interval-hi", 1),
                ("t-interval-mid", 2),
            ] {
                let correct = fresh_p
                    .iter()
                    .zip(&ideal_chars)
                    .filter(|(x, ideal)| {
                        let (lo, hi) = interval(x);
                        let mut q = x.1;
                        q[4] = match mode {
                            0 => lo + 1,
                            1 => hi,
                            _ => (lo + 1 + hi) / 2,
                        };
                        eq_render(x.0, q, x.2, x.3, ideal)
                    })
                    .count();
                diag(name, correct, issued);
            }
            let (global, _) = modal_i64(&train_p.iter().map(|x| x.1[4]).collect::<Vec<_>>());
            let mut by_interval: std::collections::BTreeMap<(i64, i64), Vec<i64>> =
                std::collections::BTreeMap::new();
            for x in &train_p {
                by_interval.entry(interval(x)).or_default().push(x.1[4]);
            }
            let cond_map: std::collections::BTreeMap<(i64, i64), i64> = by_interval
                .iter()
                .map(|(key, values)| (*key, modal_i64(values).0))
                .collect();
            let correct = fresh_p
                .iter()
                .zip(&ideal_chars)
                .filter(|(x, ideal)| {
                    let mut q = x.1;
                    q[4] = *cond_map.get(&interval(x)).unwrap_or(&global);
                    eq_render(x.0, q, x.2, x.3, ideal)
                })
                .count();
            eprintln!(
                "SPATIAL-B11R2 DIAG cond-modal-t-given-givens-interval train_map_size={}",
                cond_map.len()
            );
            diag("cond-modal-t-given-givens-interval", correct, issued);
        }
        assert!(
            failures.is_empty(),
            "B11 retry2 spatial failures: {}",
            failures.join("; ")
        );
    }
}
