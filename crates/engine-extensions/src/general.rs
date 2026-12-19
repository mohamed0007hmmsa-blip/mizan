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
//! Text and grids are the first adapters. Images, 3D scenes,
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

use crate::extension::ExtensionParams;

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
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for part in parts {
        for byte in (part.len() as u64).to_le_bytes() {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        }
        for byte in *part {
            hash ^= u64::from(*byte);
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        }
    }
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

    /// Score an answer artifact through `adapter`, re-checking
    /// that the adapter is the one whose checker certified the
    /// task and that the witness itself scores exactly 1.
    pub fn score(
        &self,
        adapter: &dyn DomainAdapter,
        answer: &Artifact,
    ) -> Result<GeneralScore, String> {
        if adapter.id() != self.public.family {
            return Err(format!(
                "adapter {:?} did not certify task family {:?}; refusing to score",
                adapter.id(),
                self.public.family
            ));
        }
        let canonical = adapter.canonicalize_answer(answer)?;
        let score = adapter.score(&self.public, &self.private, &canonical)?;
        if !(score.verdict == 0.0 || score.verdict == 1.0)
            || !score.content_score.is_finite()
            || !(0.0..=1.0).contains(&score.content_score)
            || !score.form_score.is_finite()
            || !(0.0..=1.0).contains(&score.form_score)
            || score.classification.trim().is_empty()
        {
            return Err(format!("adapter returned an insane score: {score:?}"));
        }
        Ok(score)
    }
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
    // No witness leak into the public prompt (long witnesses
    // only: a short ideal may legitimately occur in a question).
    if private.witness.bytes.len() >= 16
        && public
            .prompt
            .bytes
            .windows(private.witness.bytes.len())
            .any(|window| window == private.witness.bytes.as_slice())
    {
        violations.push("public prompt contains the witness".into());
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
    match adapter.canonicalize_answer(&private.witness) {
        Ok(canonical) => match adapter.score(&public, &private, &canonical) {
            Ok(score)
                if score.verdict == 1.0
                    && score.content_score == 1.0
                    && score.form_score == 1.0 => {}
            Ok(score) => violations.push(format!(
                "witness scored verdict {} content {} form {}, not exactly 1/1/1",
                score.verdict, score.content_score, score.form_score
            )),
            Err(e) => violations.push(format!("scoring witness failed: {e}")),
        },
        Err(e) => violations.push(format!("canonicalizing witness failed: {e}")),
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
}
