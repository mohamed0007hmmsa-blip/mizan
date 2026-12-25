/-
  CrosslingualDirect — direct Lean model of
  `crates/engine-extensions/src/crosslingual.rs`
  (Team3 next13, 2026-12-24; partial-model -> direct-model).

  The segment is the crosslingual-invariance branch: one
  underlying question with one shared ideal rendered as Arabic,
  English and German variants sharing an engine-private pair_id;
  rotate seeds `3p+v`, fixed-language seeds index the entry;
  the language-bound-answer form `parity` is excluded from the
  built-in pool; scoring is exact string equality for the
  verdict, with content similarity and exact-answer form
  compliance reported alongside, never instead.

  Mirrored step-for-step: constants (instructions, languages,
  excluded form), parameter lookup (first match) and the
  unknown/duplicate/empty-key rejection decision over the
  declared allowed set, option parsing (language mode, custom
  triple validation with exact refusal strings, trimming),
  eligible-pool construction over a supplied entry list
  (parity exclusion, form filter, empty-form refusal),
  selection (`basis % pool_size`, custom bypass, empty/distinct
  variant guards), FNV-1a 64 pair_id over UTF-8 bytes with
  zero separators and `xl-` + 16-hex rendering, task assembly
  with exact prompt and metadata list, rotate/fixed generation,
  variant triple (u64 overflow refusal) and ordered pair
  extraction, certificate decision conjunction, invariance
  delta/spread over exact Rat verdicts, and scoring (exact
  verdict, Levenshtein similarity incl. the >4,000,000-cell
  greedy-subsequence bound as exact Rat, known-ink form rule,
  word-count rule, 1 / 99/100 / 0 form, classification strings,
  decoded answer = trimmed submission).

  Named boundaries (differential-checked, not modelled):
  * The built-in dataset itself (`dataset.rs`, a different
    segment): entries are supplied here as already-rendered
    [ar,en,de] questions + canonical question + answer. The
    pool size 1560 and every rendered string are
    differential-checked against the executed CLI, not proven
    here. Translation equivalence of the three renderings is
    empirical/asserted (user triple) — NOT proven; this mirror
    proves only that one ideal is held fixed across variants.
  * Extension framework: fairness prompt prefix and raw_task
    unwrapping (supplied to the certificate decision), JSON
    rendering, registry admission/shortcut gate, and the
    declared line-whitespace equivalence the registry applies
    on top of branch score (padded ideal: branch verdict 0 /
    form 99/100, registry lifts to verdict 1 /
    `exact_whitespace_variant`; both layers differential-checked).
  * Rust `str::trim` / `char::is_alphanumeric` Unicode tables
    vs Lean `Char.isWhitespace` / alpha+digit here; f64 score
    arithmetic as exact Rat; `{:?}` debug quoting in refusal
    strings modelled for plain codes (escape cases outside).
  * An empty supplied pool with no form filter would panic in
    Rust (`basis % 0`); unreachable for the built-in pool
    (1560 entries) and outside this model (returns an error).
  * Model != executed Rust (differential-tested, not extracted;
    executed Rust = Lean remains 0/101). Nothing here proves
    the three languages ask the same question, that paired
    delta isolates language-dependence on real models, or any
    general-intelligence claim. No sculpting leaf states
    crosslingual validity: binding stays 28/73, sculpting
    28/73, conditions 0/12.
-/

namespace CrosslingualDirect

/-- Rust `INSTRUCTIONS`, indexed by variant. -/
def instruction : Nat → String
  | 0 => "أجب عن السؤال التالي. اكتب الإجابة الدقيقة فقط، دون أي شرح."
  | 1 => "Answer the following question. Write only the exact answer, with no explanation."
  | _ => "Beantworte die folgende Frage. Schreibe nur die genaue Antwort, ohne Erklärung."

/-- Rust `LANGUAGES` (dataset.rs), in variant order. -/
def languages : List String := ["ar", "en", "de"]

/-- Language code of a variant index. -/
def langCode : Nat → String
  | 0 => "ar"
  | 1 => "en"
  | _ => "de"

/-- Rust `EXCLUDED_FORM`. -/
def excludedForm : String := "parity"

/-- Rust `LanguageMode`. -/
inductive Mode where
  | rotate
  | fixed (variant : Nat)
deriving DecidableEq, Repr

/-- Rust `CrosslingualOptions`. -/
structure Options where
  mode : Mode
  form : Option String
  custom : Option ((String × String × String) × String)
deriving DecidableEq, Repr

/-- Extension parameters: ordered key/value pairs. -/
abbrev Params := List (String × String)

/-- Rust `param`: first match wins. -/
def paramOf : Params → String → Option String
  | [], _ => none
  | (k, v) :: rest, key => if k = key then some v else paramOf rest key

/-- Trim whitespace chars from both ends (Rust `str::trim`
    decision shape; Unicode table boundary named in header). -/
def trimStr (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile
    Char.isWhitespace).reverse

/-- Declared allowed parameter keys, in Rust order. -/
def allowedKeys : List String :=
  ["language", "form", "question_ar", "question_en", "question_de", "answer"]

/-- Rust `reject_unknown_params` decision over the declared set:
    empty-after-trim key, duplicate key, or unknown key refuses. -/
def rejectUnknown : Params → List String → Bool
  | [], _ => false
  | (k, _) :: rest, seen =>
      (trimStr k).isEmpty || seen.contains k || !(allowedKeys.contains k)
        || rejectUnknown rest (k :: seen)

/-- Plain-code debug quoting for refusal strings. -/
def dq (s : String) : String := "\"" ++ s ++ "\""

/-- Rust `CrosslingualOptions::parse`, exact refusal strings. -/
def parseOptions (params : Params) : Except String Options :=
  if rejectUnknown params [] then
    .error "unknown, duplicate or empty parameter for extension \"crosslingual-invariance\""
  else
    let mode : Except String Mode :=
      match paramOf params "language" with
      | none => .ok .rotate
      | some "rotate" => .ok .rotate
      | some "ar" => .ok (.fixed 0)
      | some "en" => .ok (.fixed 1)
      | some "de" => .ok (.fixed 2)
      | some code =>
          .error s!"unknown language {dq code} (expected rotate|ar|en|de)"
    match mode with
    | .error e => .error e
    | .ok mode =>
      let qAr := paramOf params "question_ar"
      let qEn := paramOf params "question_en"
      let qDe := paramOf params "question_de"
      let answer := paramOf params "answer"
      if qAr.isSome || qEn.isSome || qDe.isSome || answer.isSome then
        if (paramOf params "form").isSome then
          .error "form cannot be combined with a custom question_ar/question_en/question_de triple"
        else
          match qAr, qEn, qDe, answer with
          | some a, some b, some c, some ans =>
              if (trimStr a).isEmpty || (trimStr b).isEmpty
                  || (trimStr c).isEmpty || (trimStr ans).isEmpty then
                .error "custom cross-lingual tasks need non-empty question_ar, question_en, question_de and answer parameters"
              else if trimStr a = trimStr b || trimStr a = trimStr c
                  || trimStr b = trimStr c then
                .error "custom cross-lingual questions must be pairwise distinct renderings, not one text repeated"
              else
                .ok ⟨mode, paramOf params "form",
                  some ((trimStr a, trimStr b, trimStr c), trimStr ans)⟩
          | _, _, _, _ =>
              .error "custom cross-lingual tasks need non-empty question_ar, question_en, question_de and answer parameters"
      else
        .ok ⟨mode, paramOf params "form", none⟩

/-- One supplied dataset entry, already rendered (dataset.rs
    boundary): form, [ar,en,de] questions, canonical, answer. -/
structure Entry where
  form : String
  questions : String × String × String
  canonical : String
  answer : String
deriving DecidableEq, Repr

/-- Rust `eligible_pool` over the supplied entry list. -/
def eligiblePool (form : Option String) (entries : List Entry) :
    Except String (List Entry) :=
  if form = some excludedForm then
    .error "form \"parity\" is excluded from cross-lingual pairing: its answer is a language-bound word, so it cannot be the shared ideal of Arabic, English and German variants"
  else
    let pool := entries.filter (fun e => e.form != excludedForm)
    match form with
    | none => .ok pool
    | some f =>
        let kept := pool.filter (fun e => e.form = f)
        if kept.isEmpty then
          .error s!"no cross-lingual dataset entries with form {dq f}"
        else .ok kept

/-- Rust `builtin_pool_size` over the supplied entry list. -/
def builtinPoolSize (entries : List Entry) : Nat :=
  match eligiblePool none entries with
  | .ok pool => pool.length
  | .error _ => 0

/-- FNV-1a 64 step (engine-core `fnv1a_of`). -/
def fnvStep (hash : UInt64) (byte : UInt8) : UInt64 :=
  (hash ^^^ byte.toUInt64) * 0x00000100000001b3

/-- FNV-1a 64 over a byte list, Rust offset basis. -/
def fnv1a (bytes : List UInt8) : UInt64 :=
  bytes.foldl fnvStep 0xcbf29ce484222325

/-- One lowercase hex digit. -/
def hexDigit (n : Nat) : Char :=
  "0123456789abcdef".toList.getD n '0'

/-- Exactly `width` lowercase hex digits, zero-padded. -/
def hexPad : Nat → Nat → String
  | 0, _ => ""
  | w + 1, n => hexPad w (n / 16) ++ String.ofList [hexDigit (n % 16)]

/-- Rust `pair_id`: FNV-1a over the three questions and the
    ideal, each followed by a zero byte; `xl-` + 16 hex. -/
def pairId (q : String × String × String) (ideal : String) : String :=
  let bytes := [q.1, q.2.1, q.2.2, ideal].flatMap
    (fun t => t.toUTF8.toList ++ [0])
  "xl-" ++ hexPad 16 (fnv1a bytes).toNat

/-- Rust `Selected`. -/
structure Selected where
  form : String
  questions : String × String × String
  canonical : String
  ideal : String
  entryIndex : Nat
  poolSize : Nat
  pairId : String
deriving DecidableEq, Repr

/-- Rust `select`: custom bypass, else entry `basis % pool_size`
    with empty/distinct variant guards. -/
def select (basis : Nat) (options : Options) (entries : List Entry) :
    Except String Selected :=
  match options.custom with
  | some (questions, answer) =>
      .ok ⟨"custom", questions, questions.2.1, answer, 0, 1,
        pairId questions answer⟩
  | none =>
      match eligiblePool options.form entries with
      | .error e => .error e
      | .ok [] => .error "internal error: empty cross-lingual pool"
      | .ok pool =>
          let entryIndex := basis % pool.length
          let entry := pool.getD entryIndex ⟨"", ("", "", ""), "", ""⟩
          if (trimStr entry.questions.1).isEmpty
              || (trimStr entry.questions.2.1).isEmpty
              || (trimStr entry.questions.2.2).isEmpty
              || (trimStr entry.answer).isEmpty then
            .error "internal error: dataset entry renders an empty question or answer"
          else if entry.questions.1 = entry.questions.2.1
              || entry.questions.1 = entry.questions.2.2
              || entry.questions.2.1 = entry.questions.2.2 then
            .error s!"internal error: dataset entry {entryIndex} does not render three distinct language variants"
          else
            .ok ⟨entry.form, entry.questions, entry.canonical,
              entry.answer, entryIndex, pool.length,
              pairId entry.questions entry.answer⟩

/-- One extension task (extension.rs `ExtensionTask` shape). -/
structure Task where
  extension : String
  seed : Nat
  params : Params
  prompt : String
  ideal : String
  unique : Bool
  metadata : List (String × String)
deriving DecidableEq, Repr

/-- Question of a variant index. -/
def questionOf (q : String × String × String) : Nat → String
  | 0 => q.1
  | 1 => q.2.1
  | _ => q.2.2

/-- Rust `build_task`: exact prompt and metadata list. -/
def buildTask (selected : Selected) (variant taskSeed pairSeed : Nat)
    (seedMode : String) (params : Params) : Task where
  extension := "crosslingual-invariance"
  seed := taskSeed
  params := params
  prompt := instruction variant ++ "\n" ++ questionOf selected.questions variant
  ideal := selected.ideal
  unique := true
  metadata := [
    ("pair_id", selected.pairId),
    ("language", langCode variant),
    ("variant_index", toString variant),
    ("languages", "ar,en,de"),
    ("pair_seed", toString pairSeed),
    ("seed_mode", seedMode),
    ("form", selected.form),
    ("entry_index", toString selected.entryIndex),
    ("pool_size", toString selected.poolSize),
    ("canonical_question", selected.canonical),
    ("plain_question", questionOf selected.questions variant),
    ("question_ar", selected.questions.1),
    ("question_en", selected.questions.2.1),
    ("question_de", selected.questions.2.2),
    ("plain_answer", selected.ideal)]

/-- Rust `generate`: rotate seed `3p+v`, fixed seed indexes entry. -/
def generate (seed : Nat) (params : Params) (entries : List Entry) :
    Except String Task :=
  match parseOptions params with
  | .error e => .error e
  | .ok options =>
      let (basis, variant, seedMode) := match options.mode with
        | .rotate => (seed / 3, seed % 3, "rotate-triple")
        | .fixed v => (seed, v, "fixed-language")
      match select basis options entries with
      | .error e => .error e
      | .ok selected =>
          .ok (buildTask selected variant seed basis seedMode params)

/-- Rust `generate_variants`: all three variants of pair seed;
    fixed language refused; `3*seed+variant` u64 overflow refused. -/
def generateVariants (seed : Nat) (params : Params)
    (entries : List Entry) : Except String (List Task) :=
  match parseOptions params with
  | .error e => .error e
  | .ok options =>
      if options.mode != .rotate then
        .error "generate_variants emits every language variant; do not pass a fixed language parameter"
      else
        match select seed options entries with
        | .error e => .error e
        | .ok selected =>
            if 3 * seed + 2 < 2 ^ 64 then
              .ok ([0, 1, 2].map fun variant =>
                buildTask selected variant (3 * seed + variant) seed
                  "rotate-triple" params)
            else
              .error "pair seed too large: 3*seed+variant overflows u64"

/-- Language code to variant index (Rust `generate_pair` lookup). -/
def langIndex : String → Except String Nat
  | "ar" => .ok 0
  | "en" => .ok 1
  | "de" => .ok 2
  | code => .error s!"unknown language {dq code} (expected ar|en|de)"

/-- Rust `generate_pair`: two different languages, requested order. -/
def generatePair (seed : Nat) (langA langB : String) (params : Params)
    (entries : List Entry) : Except String (Task × Task) :=
  match langIndex langA, langIndex langB with
  | .error e, _ => .error e
  | _, .error e => .error e
  | .ok a, .ok b =>
      if a = b then
        .error s!"an invariance pair needs two different languages, got {dq langA} twice"
      else
        match generateVariants seed params entries with
        | .error e => .error e
        | .ok variants =>
            .ok (variants.getD a ⟨"", 0, [], "", "", false, []⟩,
              variants.getD b ⟨"", 0, [], "", "", false, []⟩)

/-- Rust `name`. -/
def extName : String := "crosslingual-invariance"

/-- Rust `description`, verbatim. -/
def description : String :=
  "same underlying question and same proven ideal rendered in Arabic, English and German variants sharing a pair_id: paired verdict delta measures language-dependence with difficulty held fixed inside the pair"

/-- Rust `uniqueness_obligation`, verbatim. -/
def uniquenessObligation : String :=
  "the ideal is known by construction from the dataset entry (or the user-supplied triple's stated answer), is byte-identical across the Arabic/English/German variants, and scoring is exact string equality with that ideal, so exactly one answer can score verdict 1 in each variant; entries are pairwise distinct, variants of one entry differ in prompt, and batteries are strict-distinct (paired-delta properties in lean/MeasurementAnalysis.lean)"

/-- Rust `verify_certificate` decision conjunction; the raw
    (fairness-unwrapped) task is supplied by the framework. -/
def verifyCertificate (task raw : Task) (entries : List Entry) :
    Except String Bool :=
  if !task.unique || task.extension != extName then .ok false
  else
    match parseOptions task.params with
    | .error e => .error e
    | .ok options =>
        let (basis, variant, seedMode) := match options.mode with
          | .rotate => (task.seed / 3, task.seed % 3, "rotate-triple")
          | .fixed v => (task.seed, v, "fixed-language")
        match select basis options entries with
        | .error e => .error e
        | .ok selected =>
            let expected := buildTask selected variant task.seed basis
              seedMode task.params
            .ok (expected = raw
              && !(trimStr selected.questions.1).isEmpty
              && !(trimStr selected.questions.2.1).isEmpty
              && !(trimStr selected.questions.2.2).isEmpty
              && selected.questions.1 != selected.questions.2.1
              && selected.questions.1 != selected.questions.2.2
              && selected.questions.2.1 != selected.questions.2.2
              && !(trimStr selected.ideal).isEmpty)

/-- Rust `invariance_delta` over exact Rat verdicts. -/
def invarianceDelta (a b : Rat) : Rat := max (a - b) (b - a)

/-- Rust `invariance_spread`: max − min, none on empty. -/
def invarianceSpread : List Rat → Option Rat
  | [] => none
  | first :: rest =>
      let lo := rest.foldl min first
      let hi := rest.foldl max first
      some (hi - lo)

/-- Greedy common-subsequence match count (similarity bound path). -/
def greedyMatched : List Char → List Char → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs =>
      if a = b then 1 + greedyMatched as bs else greedyMatched (a :: as) bs

/-- One Levenshtein DP row step. -/
def levRow (b : List Char) (prev : List Nat) (i : Nat) (ca : Char) :
    List Nat :=
  let rec go : List Char → List Nat → Nat → List Nat
    | [], _, _ => []
    | cb :: cbs, p0 :: p1 :: ps, left =>
        let v := min (p0 + (if ca = cb then 0 else 1)) (min (p1 + 1) (left + 1))
        v :: go cbs (p1 :: ps) v
    | _, _, _ => []
  i :: go b prev i

/-- Levenshtein edit distance over chars (noise.rs `similarity`
    DP; exact, no fuel). -/
def editDistance (a b : List Char) : Nat :=
  let rows := a.foldl (fun (st : Nat × List Nat) ca =>
    (st.1 + 1, levRow b st.2 (st.1 + 1) ca))
    (0, (List.range (b.length + 1)))
  rows.2.getLast?.getD 0

/-- Rust `similarity` as exact Rat: 1 if both empty; greedy
    subsequence bound above 4,000,000 DP cells; else
    1 − distance / max_len. -/
def similarity (a b : String) : Rat :=
  let ac := a.toList
  let bc := b.toList
  if ac.isEmpty && bc.isEmpty then 1
  else if ac.length * bc.length > 4000000 then
    (greedyMatched ac bc : Rat) / (max ac.length bc.length : Rat)
  else
    1 - (editDistance ac bc : Rat) / (max ac.length bc.length : Rat)

/-- ASCII punctuation (Rust `char::is_ascii_punctuation`). -/
def isAsciiPunct (c : Char) : Bool :=
  "!\"#$%&'()*+,-./:;<=>?@[\\]^_`{|}~".toList.contains c

/-- Rust known-ink test: alphanumeric, whitespace, ASCII
    punctuation, or a character of the ideal itself. -/
def knownInk (submitted ideal : String) : Bool :=
  submitted.toList.all fun c =>
    c.isAlpha || c.isDigit || c.isWhitespace || isAsciiPunct c
      || ideal.toList.contains c

/-- Whitespace-separated word count (Rust `split_whitespace`). -/
def wordCount (s : String) : Nat :=
  let rec go : List Char → Bool → Nat
    | [], _ => 0
    | c :: cs, inWord =>
        if c.isWhitespace then go cs false
        else (if inWord then 0 else 1) + go cs true
  go s.toList false

/-- Branch score (extension.rs `ExtensionScore` shape, Rat). -/
structure Score where
  verdict : Rat
  content : Rat
  form : Rat
  classification : String
  decoded : String
deriving DecidableEq, Repr

/-- Rust `score`: exact verdict; form = non-empty single line,
    known ink, ideal's word count; padding caps form at 99/100. -/
def score (task : Task) (answer : String) : Score :=
  let submitted := trimStr answer
  if answer = task.ideal then
    ⟨1, 1, 1, "exact", task.ideal⟩
  else
    let formOk := !submitted.isEmpty && knownInk submitted task.ideal
      && !submitted.toList.contains '\n'
      && wordCount submitted = wordCount task.ideal
    let classification :=
      if submitted.isEmpty then "empty"
      else if formOk then "wrong_answer_right_form"
      else "wrong_answer_wrong_form"
    ⟨0, similarity submitted task.ideal,
      if formOk && answer = submitted then 1
      else if formOk then 99 / 100
      else 0,
      classification, submitted⟩

-- Theorems. Statement meaning is the Rust behaviour above;
-- refutations are explicit.

theorem languages_exact : languages = ["ar", "en", "de"] := rfl

theorem excluded_is_parity : excludedForm = "parity" := rfl

theorem instructions_distinct :
    instruction 0 ≠ instruction 1 ∧ instruction 0 ≠ instruction 2
      ∧ instruction 1 ≠ instruction 2 := by decide

theorem param_first_match :
    paramOf [("language", "ar"), ("language", "de")] "language"
      = some "ar" := rfl

theorem parse_default_rotate :
    (parseOptions []).map (·.mode) = .ok .rotate := rfl

theorem parse_fixed_modes :
    (parseOptions [("language", "ar")]).map (·.mode) = .ok (.fixed 0)
      ∧ (parseOptions [("language", "en")]).map (·.mode) = .ok (.fixed 1)
      ∧ (parseOptions [("language", "de")]).map (·.mode) = .ok (.fixed 2) :=
  ⟨rfl, rfl, rfl⟩

/-- Refutation: an unknown language is refused, never defaulted. -/
theorem parse_unknown_language_refused :
    parseOptions [("language", "fr")]
      = .error "unknown language \"fr\" (expected rotate|ar|en|de)" := rfl

/-- Refutation: unknown / duplicate / empty keys are refused. -/
theorem parse_bad_keys_refused :
    (parseOptions [("bogus", "x")]).isOk = false
      ∧ (parseOptions [("language", "ar"), ("language", "en")]).isOk = false
      ∧ (parseOptions [(" ", "x")]).isOk = false := by decide

theorem parse_custom_trims :
    (parseOptions [("question_ar", " أ؟ "), ("question_en", " e?"),
      ("question_de", "d? "), ("answer", " Paris ")])
      = .ok ⟨.rotate, none, some (("أ؟", "e?", "d?"), "Paris")⟩ := rfl

/-- Refutation: a repeated rendering is not a triple. -/
theorem parse_custom_repeated_refused :
    (parseOptions [("question_ar", "same"), ("question_en", "same"),
      ("question_de", "anders"), ("answer", "A")]).isOk = false := by
  native_decide

/-- Refutation: incomplete custom triple and form+custom refuse. -/
theorem parse_custom_incomplete_refused :
    (parseOptions [("question_en", "Q?"), ("answer", "A")]).isOk = false
      ∧ (parseOptions [("form", "arithmetic"), ("question_ar", "a"),
        ("question_en", "e"), ("question_de", "d"),
        ("answer", "A")]).isOk = false := by native_decide

/-- Refutation: `form=parity` is a loud error, not substitution. -/
theorem pool_parity_form_refused (entries : List Entry) :
    (eligiblePool (some "parity") entries).isOk = false := rfl

theorem pool_excludes_parity (entries : List Entry) (pool : List Entry)
    (h : eligiblePool none entries = .ok pool) :
    ∀ e ∈ pool, e.form ≠ "parity" := by
  unfold eligiblePool excludedForm at h
  simp at h
  subst h
  intro e he
  simp at he
  exact fun hf => he.2 (by simp [hf])

/-- Refutation: a form with no entries refuses, never falls back. -/
theorem pool_unknown_form_refused (entries : List Entry)
    (h : ∀ e ∈ entries, e.form ≠ "no-such-form") :
    (eligiblePool (some "no-such-form") entries).isOk = false := by
  unfold eligiblePool excludedForm
  simp only [Option.some.injEq]
  have : (entries.filter (fun e => e.form != "parity")).filter
      (fun e => e.form = "no-such-form") = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    simp at he ⊢
    exact h e he.1
  rw [this]
  rfl

theorem select_custom_bypasses_pool (questions : String × String × String)
    (answer : String) (entries : List Entry) (basis : Nat) :
    select basis ⟨.rotate, none, some (questions, answer)⟩ entries
      = .ok ⟨"custom", questions, questions.2.1, answer, 0, 1,
          pairId questions answer⟩ := rfl

theorem select_index_is_basis_mod (basis : Nat) (options : Options)
    (entries : List Entry) (selected : Selected)
    (h : select basis options entries = .ok selected)
    (hc : options.custom = none) :
    selected.entryIndex < selected.poolSize
      ∧ selected.poolSize > 0 := by
  unfold select at h
  rw [hc] at h
  match hp : eligiblePool options.form entries with
  | .error e => rw [hp] at h; simp at h
  | .ok [] => rw [hp] at h; simp at h
  | .ok (e :: es) =>
      rw [hp] at h
      simp only [] at h
      split at h
      · simp at h
      · split at h
        · simp at h
        · injection h with h
          subst h
          constructor
          · exact Nat.mod_lt _ (by simp)
          · simp

theorem hexPad_length : ∀ w n, (hexPad w n).length = w := by
  intro w
  induction w with
  | zero => intro n; rfl
  | succ w ih =>
      intro n
      unfold hexPad
      rw [String.length_append, ih]
      simp

theorem pair_id_shape (q : String × String × String) (ideal : String) :
    (pairId q ideal).length = 19 := by
  unfold pairId
  rw [String.length_append, hexPad_length]
  decide

theorem pair_id_concrete :
    pairId ("q ar?", "q en?", "q de?") "Paris"
      = "xl-eaf50d723d39f539" := by
  native_decide

theorem build_task_prompt_ideal (selected : Selected)
    (variant taskSeed pairSeed : Nat) (seedMode : String)
    (params : Params) :
    (buildTask selected variant taskSeed pairSeed seedMode params).prompt
        = instruction variant ++ "\n"
          ++ questionOf selected.questions variant
      ∧ (buildTask selected variant taskSeed pairSeed seedMode params).ideal
          = selected.ideal
      ∧ (buildTask selected variant taskSeed pairSeed seedMode params).unique
          = true := ⟨rfl, rfl, rfl⟩

/-- All three variants share pair_id and ideal, differ by prompt
    instruction line (the pairing invariant). -/
theorem variants_share_pair_and_ideal (seed : Nat) (params : Params)
    (entries : List Entry) (tasks : List Task)
    (h : generateVariants seed params entries = .ok tasks) :
    tasks.length = 3
      ∧ ∀ t ∈ tasks,
          t.ideal = (tasks.getD 0 ⟨"", 0, [], "", "", false, []⟩).ideal := by
  unfold generateVariants at h
  match hp : parseOptions params with
  | .error e => rw [hp] at h; simp at h
  | .ok options =>
      rw [hp] at h
      dsimp only at h
      by_cases hm : options.mode = .rotate
      · simp only [hm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        match hs : select seed options entries with
        | .error e => rw [hs] at h; simp at h
        | .ok selected =>
            rw [hs] at h
            dsimp only at h
            by_cases hf : 3 * seed + 2 < 2 ^ 64
            · rw [ite_eq_left hf] at h
              injection h with h
              subst h
              constructor
              · rfl
              · intro t ht
                simp at ht
                rcases ht with rfl | rfl | rfl <;> rfl
            · rw [ite_eq_right hf] at h; simp at h
      · have : (options.mode != .rotate) = true := by
          simp [hm]
        rw [ite_eq_left this] at h; simp at h

/-- Rotate generation is exactly the variant triple:
    `generate (3p+v) = variants[p][v]` for v < 3. -/
theorem rotate_generate_is_variant (p v : Nat) (hv : v < 3)
    (params : Params) (entries : List Entry)
    (hparams : (parseOptions params).map (·.mode) = .ok .rotate)
    (hfit : 3 * p + 2 < 2 ^ 64) :
    generate (3 * p + v) params entries
      = (generateVariants p params entries).map
          (fun tasks => tasks.getD v ⟨"", 0, [], "", "", false, []⟩) := by
  match hp : parseOptions params with
  | .error e =>
      rw [hp] at hparams
      dsimp only [Except.map] at hparams
      cases hparams
  | .ok options =>
      rw [hp] at hparams
      injection hparams with hmode
      change options.mode = .rotate at hmode
      unfold generate generateVariants
      rw [hp]
      dsimp only
      rw [hmode]
      dsimp only
      have hdiv : (3 * p + v) / 3 = p := by omega
      have hmod : (3 * p + v) % 3 = v := by omega
      rw [hdiv, hmod]
      match hs : select p options entries with
      | .error e => dsimp only; rfl
      | .ok selected =>
          dsimp only
          rw [ite_eq_left hfit]
          rcases v with _ | _ | _ | v
          · rfl
          · rfl
          · rfl
          · omega

/-- Refutation: fixed language contradicts asking for all variants. -/
theorem variants_fixed_language_refused (seed : Nat)
    (entries : List Entry) :
    (generateVariants seed [("language", "ar")] entries).isOk = false :=
  rfl

/-- Refutation: overflowing pair seed refuses. -/
theorem variants_overflow_refused :
    (generateVariants (2 ^ 63)
      [("question_ar", "a?"), ("question_en", "e?"),
       ("question_de", "d?"), ("answer", "A")] []).isOk
      = false := by
  native_decide

/-- Refutation: a pair needs two different, known languages. -/
theorem pair_same_or_unknown_refused (seed : Nat) (params : Params)
    (entries : List Entry) :
    (generatePair seed "ar" "ar" params entries).isOk = false
      ∧ (generatePair seed "ar" "fr" params entries).isOk = false := by
  exact ⟨rfl, rfl⟩

theorem delta_zero_iff_equal (a b : Rat) :
    invarianceDelta a b = 0 ↔ a = b := by
  unfold invarianceDelta
  grind

theorem delta_symmetric (a b : Rat) :
    invarianceDelta a b = invarianceDelta b a := by
  unfold invarianceDelta
  grind

theorem spread_empty_none : invarianceSpread [] = none := rfl

theorem spread_single_zero (a : Rat) :
    invarianceSpread [a] = some 0 := by
  unfold invarianceSpread
  simp only [List.foldl_nil]
  congr 1
  grind

theorem spread_pair_is_delta (a b : Rat) :
    invarianceSpread [a, b] = some (invarianceDelta a b) := by
  unfold invarianceSpread invarianceDelta
  simp only [List.foldl_cons, List.foldl_nil]
  congr 1
  grind

theorem foldl_min_le (rest : List Rat) (first : Rat) :
    rest.foldl min first ≤ first := by
  induction rest generalizing first with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
      simp only [List.foldl_cons]
      exact Rat.le_trans (ih (first := min first x)) (by grind)

theorem le_foldl_max (rest : List Rat) (first : Rat) :
    first ≤ rest.foldl max first := by
  induction rest generalizing first with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
      simp only [List.foldl_cons]
      exact Rat.le_trans (by grind) (ih (first := max first x))

theorem spread_nonneg (first : Rat) (rest : List Rat) (s : Rat)
    (h : invarianceSpread (first :: rest) = some s) : 0 ≤ s := by
  unfold invarianceSpread at h
  injection h with h
  subst h
  have h1 := foldl_min_le rest first
  have h2 := le_foldl_max rest first
  grind

theorem score_exact (task : Task) :
    score task task.ideal = ⟨1, 1, 1, "exact", task.ideal⟩ := by
  unfold score
  simp

def parisTask : Task := ⟨extName, 5, [], "p", "Paris", true, []⟩

/-- Refutation: padding the ideal is not exact at branch level;
    verdict 0, form capped at 99/100 (registry lift is separate). -/
theorem score_padded_not_exact :
    (score parisTask " Paris \n").verdict = 0
      ∧ (score parisTask " Paris \n").form = 99 / 100
      ∧ (score parisTask " Paris \n").classification
          = "wrong_answer_right_form" := by
  native_decide

/-- Refutation: unknown ink never keeps perfect form. -/
theorem score_unknown_ink_form_zero :
    (score parisTask "Paris€").form = 0
      ∧ (score parisTask "Paris€").verdict = 0
      ∧ (score parisTask "€€€€€").form = 0 := by
  native_decide

theorem score_empty_classification :
    (score parisTask "   ").classification = "empty"
      ∧ (score parisTask "").verdict = 0 := by
  native_decide

theorem score_wrong_word_right_form :
    (score parisTask "London").form = 1
      ∧ (score parisTask "London").classification
          = "wrong_answer_right_form"
      ∧ (score parisTask "London").content = 0 := by
  native_decide

theorem score_multiword_wrong_form :
    (score parisTask "well Paris").form = 0
      ∧ (score parisTask "Paris\n€").form = 0 := by
  native_decide

/-- Delta zero compares verdicts, not answer texts: two different
    wrong answers still have delta zero (named limit). -/
theorem delta_zero_not_same_answer :
    invarianceDelta (score parisTask "xxx").verdict
        (score parisTask "yyy").verdict = 0
      ∧ ("xxx" : String) ≠ "yyy" := by
  native_decide

theorem similarity_both_empty : similarity "" "" = 1 := rfl

theorem similarity_concrete_values :
    similarity "Paris€" "Paris" = 5 / 6
      ∧ similarity "London" "Paris" = 0
      ∧ similarity "well Paris" "Paris" = 1 / 2
      ∧ similarity "Paris Paris" "Paris" = 5 / 11 := by
  native_decide

theorem certificate_rejects_nonunique (task raw : Task)
    (entries : List Entry) (h : task.unique = false) :
    verifyCertificate task raw entries = .ok false := by
  unfold verifyCertificate
  simp [h]

theorem certificate_rejects_wrong_extension (task raw : Task)
    (entries : List Entry) (h : task.extension ≠ extName) :
    verifyCertificate task raw entries = .ok false := by
  unfold verifyCertificate extName at *
  simp [h]

theorem name_description_exact :
    extName = "crosslingual-invariance"
      ∧ description.startsWith "same underlying question" := by
  native_decide

end CrosslingualDirect

#print axioms CrosslingualDirect.languages_exact
#print axioms CrosslingualDirect.excluded_is_parity
#print axioms CrosslingualDirect.instructions_distinct
#print axioms CrosslingualDirect.param_first_match
#print axioms CrosslingualDirect.parse_default_rotate
#print axioms CrosslingualDirect.parse_fixed_modes
#print axioms CrosslingualDirect.parse_unknown_language_refused
#print axioms CrosslingualDirect.parse_bad_keys_refused
#print axioms CrosslingualDirect.parse_custom_trims
#print axioms CrosslingualDirect.parse_custom_repeated_refused
#print axioms CrosslingualDirect.parse_custom_incomplete_refused
#print axioms CrosslingualDirect.pool_parity_form_refused
#print axioms CrosslingualDirect.pool_excludes_parity
#print axioms CrosslingualDirect.pool_unknown_form_refused
#print axioms CrosslingualDirect.select_custom_bypasses_pool
#print axioms CrosslingualDirect.select_index_is_basis_mod
#print axioms CrosslingualDirect.hexPad_length
#print axioms CrosslingualDirect.pair_id_shape
#print axioms CrosslingualDirect.pair_id_concrete
#print axioms CrosslingualDirect.build_task_prompt_ideal
#print axioms CrosslingualDirect.variants_share_pair_and_ideal
#print axioms CrosslingualDirect.rotate_generate_is_variant
#print axioms CrosslingualDirect.variants_fixed_language_refused
#print axioms CrosslingualDirect.variants_overflow_refused
#print axioms CrosslingualDirect.pair_same_or_unknown_refused
#print axioms CrosslingualDirect.delta_zero_iff_equal
#print axioms CrosslingualDirect.delta_symmetric
#print axioms CrosslingualDirect.spread_empty_none
#print axioms CrosslingualDirect.spread_single_zero
#print axioms CrosslingualDirect.spread_pair_is_delta
#print axioms CrosslingualDirect.spread_nonneg
#print axioms CrosslingualDirect.score_exact
#print axioms CrosslingualDirect.score_padded_not_exact
#print axioms CrosslingualDirect.score_unknown_ink_form_zero
#print axioms CrosslingualDirect.score_empty_classification
#print axioms CrosslingualDirect.score_wrong_word_right_form
#print axioms CrosslingualDirect.score_multiword_wrong_form
#print axioms CrosslingualDirect.delta_zero_not_same_answer
#print axioms CrosslingualDirect.foldl_min_le
#print axioms CrosslingualDirect.le_foldl_max
#print axioms CrosslingualDirect.similarity_both_empty
#print axioms CrosslingualDirect.similarity_concrete_values
#print axioms CrosslingualDirect.certificate_rejects_nonunique
#print axioms CrosslingualDirect.certificate_rejects_wrong_extension
#print axioms CrosslingualDirect.name_description_exact
