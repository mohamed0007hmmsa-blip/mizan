/-
  FairnessDirect.lean — direct (step-for-step) Lean model of the pure
  logic of `crates/engine-extensions/src/fairness.rs` (782 lines,
  partial-model) plus the whitespace-equivalence core it depends on in
  `crates/engine-extensions/src/extension.rs`
  (`normalize_line_whitespace`, `WhitespaceEquivalence::normalize`,
  `score_is_sane` shape).

  WHAT IS MIRRORED, function by function:
    is_header_line            -> isHeaderLine
    derive_format_spec        -> deriveFormatSpec (all 5 fields)
    strip_answer_form         -> stripAnswerForm (3 languages, tri loop,
                                 earliest-terminator cut, legacy fallback)
    ANSWER_FORM_HEADERS       -> answerFormHeaders
    prompt_spec_complete      -> promptSpecComplete (exact equality)
    fingerprint (FNV-1a)      -> fingerprintBytes / fingerprintParts
                                 (over bytes; UTF-8 encoding of the
                                 parts is the stated boundary)
    score_with_equivalence    -> scoreWithEquivalence (decision logic;
                                 scorer outcomes abstracted to milliunits)
    whitespace_variants       -> whitespaceVariants
    whitespace_variants_declared -> whitespaceVariantsDeclared
    rule_mutations            -> ruleMutations
    fairness_gate             -> fairnessGateDecision (check/violation
                                 assembly; scorer outcomes abstracted,
                                 every branch of the Rust assembly kept)
    normalize (3 declarations)-> normalizeDecl
    TaskSpec::render_prompt   -> renderPrompt = block ++ rules
                                 (the three natural-language block texts
                                 are NOT mirrored char-for-char; the
                                 block is an opaque parameter.  This is
                                 the one named non-mirrored part.)

  Strings are `List Char`.  Rust `char::is_whitespace` is Unicode
  Pattern_White_Space; the model lists that exact set (25 codepoints).
  Rust `str::lines`, `trim`, `split_whitespace`, `replace`, `replacen`,
  `Vec::dedup` (consecutive only) are mirrored with their exact
  semantics, including the corners (final-newline line dropping,
  `\r` stripping, consecutive-only dedup).

  Correspondence to executed Rust is by exhaustive/differential
  checking (see Check.lean + harness/), NOT extraction: the
  executed-program gap (0/90) is attacked separately in
  CorrespondenceGap.lean.  Refutations are mandatory and included.
-/

namespace FairnessDirect

abbrev Str := List Char

def s (x : String) : Str := x.toList

/-! ## Rust string primitives -/

/-- Unicode Pattern_White_Space, exactly Rust `char::is_whitespace`. -/
def isWs (c : Char) : Bool :=
  [0x0009, 0x000A, 0x000B, 0x000C, 0x000D, 0x0020, 0x0085, 0x00A0,
   0x1680, 0x2000, 0x2001, 0x2002, 0x2003, 0x2004, 0x2005, 0x2006,
   0x2007, 0x2008, 0x2009, 0x200A, 0x2028, 0x2029, 0x202F, 0x205F,
   0x3000].contains c.toNat

def trim (x : Str) : Str :=
  ((x.dropWhile isWs).reverse.dropWhile isWs).reverse

def splitBy : Char → Str → List Str
  | _, [] => [[]]
  | sep, c :: cs =>
      match splitBy sep cs with
      | [] => [[]] -- unreachable
      | part :: rest => if c == sep then [] :: part :: rest else (c :: part) :: rest

def stripTrailingCR (x : Str) : Str :=
  match x.reverse with
  | '\r' :: rest => rest.reverse
  | _ => x

/-- Rust `str::lines`: splits on `\n`, strips a trailing `\r` per line,
    a final newline does not create a last empty line, `""` has no lines. -/
def rustLines (x : Str) : List Str :=
  if x.isEmpty then []
  else
    let parts := splitBy '\n' x
    let parts := if x.getLast? == some '\n' then parts.dropLast else parts
    parts.map stripTrailingCR

/-- Rust `split_whitespace().count()`. -/
def tokenCount (x : Str) : Nat :=
  (x.foldl (fun (st : Nat × Bool) c =>
    if isWs c then (st.1, false)
    else if st.2 then st else (st.1 + 1, true)) (0, false)).1

def joinStr (sep : Str) : List Str → Str
  | [] => []
  | [x] => x
  | x :: xs => x ++ sep ++ joinStr sep xs

def prefixOf : Str → Str → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && prefixOf as bs

/-- Index of first occurrence of `pat`, Rust `str::find`. -/
def findSub (pat : Str) : Str → Option Nat
  | [] => if pat.isEmpty then some 0 else none
  | c :: cs => if prefixOf pat (c :: cs) then some 0
               else (findSub pat cs).map (· + 1)

def replacePatFuel : Nat → Str → Str → Str → Str
  | 0, _, _, x => x
  | _ + 1, _, _, [] => []
  | fuel + 1, pat, rep, x =>
      if prefixOf pat x then rep ++ replacePatFuel fuel pat rep (x.drop pat.length)
      else match x with
           | [] => []
           | c :: cs => c :: replacePatFuel fuel pat rep cs

/-- Rust `str::replace` (non-overlapping, left to right). -/
def replacePat (pat rep x : Str) : Str :=
  replacePatFuel (x.length + 1) pat rep x

def replaceFirstFuel : Nat → Str → Str → Str → Str
  | 0, _, _, x => x
  | _ + 1, _, _, [] => []
  | fuel + 1, pat, rep, x =>
      if prefixOf pat x then rep ++ x.drop pat.length
      else match x with
           | [] => []
           | c :: cs => c :: replaceFirstFuel fuel pat rep cs

/-- Rust `str::replacen(pat, rep, 1)`. -/
def replaceFirst (pat rep x : Str) : Str :=
  replaceFirstFuel (x.length + 1) pat rep x

/-- Rust `Vec::dedup`: removes *consecutive* duplicates only. -/
def dedupConsec : List Str → List Str
  | [] => []
  | [x] => [x]
  | x :: y :: ys => if x == y then dedupConsec (y :: ys) else x :: dedupConsec (y :: ys)

def dropTrailingBlank : List Str → List Str
  | [] => []
  | x :: xs =>
      let rest := dropTrailingBlank xs
      if rest.isEmpty && (trim x).isEmpty then [] else x :: rest

/-! ## derive_format_spec -/

/-- Declared structural headers only: `BOARD` or `LAYER <digits>`.
    All-caps content lines are NOT headers (gap-2 leak fix). -/
def isHeaderLine (line : Str) : Bool :=
  let t := trim line
  if t == s "BOARD" then true
  else if prefixOf (s "LAYER ") t then
    let rest := t.drop 6
    !rest.isEmpty && rest.all (fun c => '0' ≤ c && c ≤ '9')
  else false

structure FormatSpec where
  lineCount : Nat
  headers : List Str
  tokensPerLine : List Nat
  singleSpaceSeparators : Bool
  skeletonLines : List Str
deriving DecidableEq, Repr

def skeletonLine (line : Str) : Str :=
  if (trim line).isEmpty then []
  else if isHeaderLine line then trim line
  else s "<line: " ++ s (toString (tokenCount line)) ++ s " token(s)>"

def deriveFormatSpec (ideal : Str) : FormatSpec :=
  let lines := dropTrailingBlank (rustLines ideal)
  { lineCount := lines.length
    headers := (lines.filter isHeaderLine).map trim
    tokensPerLine := lines.map tokenCount
    singleSpaceSeparators := lines.any (fun l => l.contains ' ')
    skeletonLines := lines.map skeletonLine }

def skeleton (ideal : Str) : Str :=
  joinStr ['\n'] (deriveFormatSpec ideal).skeletonLines

theorem derive_lineCount_eq_tokens_length (ideal : Str) :
    (deriveFormatSpec ideal).lineCount =
      (deriveFormatSpec ideal).tokensPerLine.length := by
  simp [deriveFormatSpec]

theorem derive_skeletonLines_length (ideal : Str) :
    (deriveFormatSpec ideal).skeletonLines.length =
      (deriveFormatSpec ideal).lineCount := by
  simp [deriveFormatSpec]

theorem derive_headers_length_le (ideal : Str) :
    (deriveFormatSpec ideal).headers.length ≤
      (deriveFormatSpec ideal).lineCount := by
  simp only [deriveFormatSpec, List.length_map]
  exact List.length_filter_le _ _

/-- The skeleton never prints a content line literally: every skeleton
    line is blank, a declared header, or the placeholder shape.  This
    is the gap-2 no-leak property, by construction. -/
theorem skeletonLine_shape (line : Str) :
    skeletonLine line = [] ∨ isHeaderLine line = true ∨
      (prefixOf (s "<line: ") (skeletonLine line) = true) := by
  unfold skeletonLine
  by_cases h1 : (trim line).isEmpty = true
  · simp [h1]
  · by_cases h2 : isHeaderLine line = true
    · simp [h1, h2]
    · right; right
      simp only [h1, h2]
      rfl

/-- Refutation of the OLD header rule (any all-caps line): plan lines
    are content, not headers; printing them leaked the ideal. -/
theorem refute_old_header_rule :
    isHeaderLine (s "R 1 2") = false ∧ isHeaderLine (s "ABC DEF") = false ∧
    isHeaderLine (s "BOARD") = true ∧ isHeaderLine (s "LAYER 12") = true ∧
    isHeaderLine (s "LAYER x") = false ∧ isHeaderLine (s "LAYER ") = false ∧
    isHeaderLine (s "BOARDX") = false ∧ isHeaderLine (s " BOARD ") = true := by
  decide

theorem refute_skeleton_leak_example :
    (deriveFormatSpec (s "LAYER 1\nR 1 2\nBOARD")).headers =
      [s "LAYER 1", s "BOARD"] ∧
    findSub (s "R 1 2") (skeleton (s "LAYER 1\nR 1 2\nBOARD")) = none := by
  decide

/-! ## strip_answer_form -/

def answerFormHeaders : List Str :=
  [s "ANSWER FORM (exact):", s "شكل الإجابة (بالضبط):", s "ANTWORTFORM (genau):"]

def answerFormTerminators : List Str :=
  [s "END ANSWER FORM\n\n", s "نهاية شكل الإجابة\n\n", s "ENDE ANTWORTFORM\n\n"]

def stripFuel : Nat → Str → Str
  | 0, prompt => prompt
  | fuel + 1, prompt =>
      if !(answerFormHeaders.any (fun h => prefixOf h prompt)) then prompt
      else
        let cuts := answerFormTerminators.filterMap (fun term =>
          (findSub term prompt).map (fun idx => idx + term.length))
        match cuts with
        | _ :: _ => stripFuel fuel (prompt.drop (cuts.foldl Nat.min (cuts.headD 0)))
        | [] =>
            match findSub (s "\n\n") prompt with
            | some idx => prompt.drop (idx + 2)
            | none => prompt

/-- Rust `strip_answer_form`: strips one block per language in a row
    (`tri`), cutting at the *earliest* terminator.  Fuel is the prompt
    length; each cut strictly shortens, so fuel never binds on real
    inputs (differentially checked). -/
def stripAnswerForm (prompt : Str) : Str :=
  stripFuel (prompt.length + 1) prompt

theorem strip_no_header_identity (prompt : Str)
    (h : answerFormHeaders.any (fun hd => prefixOf hd prompt) = false) :
    stripAnswerForm prompt = prompt := by
  unfold stripAnswerForm
  simp [stripFuel, h]

theorem strip_rendered_en :
    stripAnswerForm (s "ANSWER FORM (exact): blah\nEND ANSWER FORM\n\nRULES") =
      s "RULES" := by decide

set_option maxRecDepth 8192 in
theorem strip_tri_three_blocks :
    stripAnswerForm
      (s "شكل الإجابة (بالضبط): x\nنهاية شكل الإجابة\n\nANSWER FORM (exact): y\nEND ANSWER FORM\n\nANTWORTFORM (genau): z\nENDE ANTWORTFORM\n\nRULES") =
      s "RULES" := by decide

/-- Refutation: a header with no terminator and no blank line is NOT
    stripped (the legacy fallback returns the prompt unchanged) — so
    "starts with header" alone does not imply strippable. -/
theorem refute_strip_always :
    stripAnswerForm (s "ANSWER FORM (exact): no terminator here") =
      s "ANSWER FORM (exact): no terminator here" := by decide

/-- Refutation: earliest terminator wins, so a rules text containing a
    terminator string inside the block truncates early.  Named limit
    of the mechanism, mirrored faithfully. -/
theorem refute_strip_earliest_terminator :
    stripAnswerForm
      (s "ANSWER FORM (exact): END ANSWER FORM\n\nINJECTED\nEND ANSWER FORM\n\nRULES") =
      s "INJECTED\nEND ANSWER FORM\n\nRULES" := by decide

/-! ## Whitespace equivalence (extension.rs core) -/

inductive WhitespaceDecl where
  | dropBlankLines | collapseBlankLines | exactStated
deriving DecidableEq, Repr

/-- Rust `normalize_line_whitespace`. -/
def normalizeLineWhitespace (text : Str) : Str :=
  joinStr ['\n'] ((rustLines text).map trim |>.filter (fun l => !l.isEmpty))

def collapseStep : List Str → Str → List Str
  | out, line =>
      let t := trim line
      if t.isEmpty then
        if !out.isEmpty && out.getLast? != some [] then out ++ [[]] else out
      else out ++ [t]

/-- Rust `WhitespaceEquivalence::normalize`. -/
def normalizeDecl : WhitespaceDecl → Str → Str
  | .dropBlankLines, text => normalizeLineWhitespace text
  | .exactStated, text => text
  | .collapseBlankLines, text =>
      let out := (rustLines text).foldl collapseStep []
      joinStr ['\n'] (dropTrailingBlank out)

def equivalentDecl (decl : WhitespaceDecl) (a b : Str) : Bool :=
  normalizeDecl decl a == normalizeDecl decl b

theorem equivalentDecl_refl (decl : WhitespaceDecl) (a : Str) :
    equivalentDecl decl a a = true := by simp [equivalentDecl]

theorem equivalentDecl_symm (decl : WhitespaceDecl) {a b : Str}
    (h : equivalentDecl decl a b = true) : equivalentDecl decl b a = true := by
  simp [equivalentDecl] at h ⊢; exact h.symm

theorem equivalentDecl_trans (decl : WhitespaceDecl) {a b c : Str}
    (h1 : equivalentDecl decl a b = true)
    (h2 : equivalentDecl decl b c = true) :
    equivalentDecl decl a c = true := by
  simp [equivalentDecl] at h1 h2 ⊢; exact h1.trans h2

/-- Exact-stated equivalence is literal equality: no whitespace
    variant is absorbed. -/
theorem exactStated_is_equality (a b : Str) :
    equivalentDecl .exactStated a b = (a == b) := rfl

theorem refute_exact_absorbs_nothing :
    equivalentDecl .exactStated (s "a\n") (s "a") = false ∧
    equivalentDecl .dropBlankLines (s "a\n") (s "a") = true ∧
    equivalentDecl .collapseBlankLines (s "a\n\n\nb") (s "a\n\nb") = true ∧
    equivalentDecl .collapseBlankLines (s "a\nb") (s "a\n\nb") = false := by
  decide

/-- Collapse keeps a missing separator an error (above), drop does
    not: the two declarations genuinely differ. -/
theorem refute_decls_coincide :
    equivalentDecl .dropBlankLines (s "a\nb") (s "a\n\nb") = true ∧
    equivalentDecl .collapseBlankLines (s "a\nb") (s "a\n\nb") = false := by
  decide

/-! ## whitespace_variants / rule_mutations -/

def whitespaceVariants (ideal : Str) : List Str :=
  let lines := rustLines ideal
  let base := [ideal ++ ['\n'], '\n' :: ideal, ' ' :: ideal, ideal ++ [' '],
               replacePat ['\n'] (s "\r\n") ideal]
  let extra := if lines.length > 1 then
      [joinStr (s "\n\n") lines,
       joinStr ['\n'] ((lines.map (fun l => ' ' :: l ++ [' '])).set 0
         (s "  " ++ (lines.headD [])))]
    else []
  dedupConsec ((base ++ extra).filter (fun v => v != ideal))

def whitespaceVariantsDeclared (ideal : Str) (decl : WhitespaceDecl) :
    List Str :=
  match decl with
  | .collapseBlankLines =>
      dedupConsec ([ideal ++ ['\n'], '\n' :: ideal, ' ' :: ideal,
        ideal ++ [' '], replacePat ['\n'] (s "\r\n") ideal,
        replacePat (s "\n\n") (s "\n\n\n") ideal].filter (fun v => v != ideal))
  | _ => whitespaceVariants ideal

theorem dedupConsec_subset {x : Str} {xs : List Str}
    (h : x ∈ dedupConsec xs) : x ∈ xs := by
  induction xs with
  | nil => simp [dedupConsec] at h
  | cons a as ih =>
      match as with
      | [] => simp [dedupConsec] at h; simp [h]
      | b :: bs =>
          by_cases hab : a == b
          · have : dedupConsec (a :: b :: bs) = dedupConsec (b :: bs) := by
              simp [dedupConsec, hab]
            rw [this] at h
            have hmem := ih h
            simp only [List.mem_cons] at hmem ⊢
            rcases hmem with hmem | hmem
            · exact Or.inl (by rw [hmem]; exact (eq_of_beq hab).symm)
            · exact Or.inr (Or.inr hmem)
          · have : dedupConsec (a :: b :: bs) = a :: dedupConsec (b :: bs) := by
              simp [dedupConsec, hab]
            rw [this] at h
            simp only [List.mem_cons] at h ⊢
            rcases h with rfl | h
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons.mp (ih h))

/-- Every generated whitespace variant differs from the ideal
    (the retain step), for every ideal. -/
theorem variants_differ (ideal : Str) :
    ∀ v ∈ whitespaceVariants ideal, v ≠ ideal := by
  intro v hv
  unfold whitespaceVariants at hv
  have hmem := dedupConsec_subset hv
  have hne := (List.mem_filter.mp hmem).2
  simp at hne
  exact hne

def ruleMutations (ideal : Str) : List (Str × Str) :=
  let extra := [(s "extra-explanation",
                 ideal ++ s "\nExplanation: because the rule says so.")]
  let lines := dropTrailingBlank (rustLines ideal)
  let distinct := (lines.foldl (fun acc l =>
    if acc.contains l then acc else acc ++ [l]) []).length
  let reordered := if lines.length > 1 && distinct > 1 &&
        lines.reverse != lines then
      [(s "reordered-lines", joinStr ['\n'] lines.reverse)] else []
  let headerMut := match lines.findIdx? isHeaderLine with
    | some i => [(s "mutated-header",
        joinStr ['\n'] (lines.set i (trim (lines.getD i []) ++ ['X'])))]
    | none => []
  let doubled := if ideal.contains ' ' then
      [(s "doubled-separator", replaceFirst [' '] (s "  ") ideal)] else []
  extra ++ reordered ++ headerMut ++ doubled

theorem mutations_always_extra (ideal : Str) :
    (ruleMutations ideal).head?.map (fun p => p.1) = some (s "extra-explanation") := by
  simp [ruleMutations]

theorem refute_mutations_always_reorder :
    (ruleMutations (s "a\na")).map (fun p => p.1) = [s "extra-explanation"] ∧
    (ruleMutations (s "a b")).map (fun p => p.1) =
      [s "extra-explanation", s "doubled-separator"] := by decide

/-! ## fingerprint (FNV-1a over bytes, 0xff part separator) -/

def fnvStep (h b : Nat) : Nat :=
  ((h ^^^ b) * 0x00000100000001b3) % 18446744073709551616

def fingerprintBytes (parts : List (List Nat)) : Nat :=
  parts.foldl (fun h part =>
    (part ++ [0xff]).foldl fnvStep h) 0xcbf29ce484222325

def hexDigit (n : Nat) : Char :=
  "0123456789abcdef".toList.getD (n % 16) '0'

def fingerprintHex (parts : List (List Nat)) : Str :=
  (List.range 16).map (fun i =>
    hexDigit (fingerprintBytes parts / 16 ^ (15 - i)))

theorem fingerprint_empty_parts :
    fingerprintBytes [] = 0xcbf29ce484222325 ∧
    (fingerprintHex []).length = 16 := ⟨rfl, rfl⟩

/-- Refutation: FNV-1a here is a fingerprint, not a MAC — distinct
    part splits with the separator byte can collide in principle;
    concretely the empty part list and a part list whose bytes fold
    back are different inputs the certificate cannot distinguish by
    construction alone.  (Collision existence is not claimed for a
    named pair; what is refuted is injectivity of the *encoding*:
    parts are joined with 0xff, which a part may itself contain.) -/
theorem refute_fingerprint_encoding_injective :
    fingerprintBytes [[0xff]] = fingerprintBytes [[], []] ∨
    fingerprintBytes [[0xff, 0xff]] = fingerprintBytes [[0xff], []] := by
  decide

/-! ## score_with_equivalence decision logic -/

/-- Scorer outcome in milliunits (1000 = 1.0); `none` = Err. -/
structure ScoreOutcome where
  verdict : Nat
  content : Nat
  form : Nat
deriving DecidableEq, Repr

/-- Mirror of `score_with_equivalence`: on verdict 0, retry the
    normalized answer; a normalized verdict-1 becomes verdict 1,
    content 1, form capped at 0.99 (min with original form). -/
def scoreWithEquivalence (decl : WhitespaceDecl)
    (score : Str → Option ScoreOutcome) (answer : Str) :
    Option (ScoreOutcome × Bool) :=
  match score answer with
  | none => none
  | some sc =>
      if sc.verdict == 0 then
        let normalized := normalizeDecl decl answer
        if normalized != answer then
          match score normalized with
          | some nsc =>
              if nsc.verdict == 1000 then
                some ({ verdict := 1000, content := 1000,
                        form := Nat.min sc.form 990 }, true)
              else some (sc, false)
          | none => some (sc, false)
        else some (sc, false)
      else some (sc, false)

theorem score_equiv_form_capped (decl : WhitespaceDecl)
    (score : Str → Option ScoreOutcome) (answer : Str)
    (r : ScoreOutcome) (h : scoreWithEquivalence decl score answer = some (r, true)) :
    r.verdict = 1000 ∧ r.content = 1000 ∧ r.form ≤ 990 := by
  unfold scoreWithEquivalence at h
  cases hs : score answer with
  | none => simp [hs] at h
  | some sc =>
      by_cases hv : sc.verdict == 0
      · by_cases hn : normalizeDecl decl answer != answer
        · cases hns : score (normalizeDecl decl answer) with
          | none => simp [hs, hv, hn, hns] at h
          | some nsc =>
              by_cases hnv : nsc.verdict == 1000
              · simp [hs, hv, hn, hns, hnv] at h
                obtain ⟨rfl, -⟩ := h
                exact ⟨rfl, rfl, Nat.min_le_right _ _⟩
              · simp [hs, hv, hn, hns, hnv] at h
        · simp [hs, hv, hn] at h
      · simp [hs, hv] at h

/-- Refutation: normalization rescue cannot fire when the answer is
    already normalized, even if the scorer would pass it — the
    `normalized != answer` guard is load-bearing. -/
theorem refute_rescue_always :
    scoreWithEquivalence .dropBlankLines
      (fun _ => some { verdict := 0, content := 0, form := 1000 }) (s "a") =
      some ({ verdict := 0, content := 0, form := 1000 }, false) := by decide

/-! ## fairness_gate decision assembly -/

structure GateInputs where
  lang : Str
  promptCompleteRendered : Bool
  promptCompleteWithoutBlock : Bool
  idealScore : Option ScoreOutcome
  variantScores : List (Option ScoreOutcome)
  mutationScores : List (Option ScoreOutcome × Bool) -- score, legitimate
  declaration : WhitespaceDecl
deriving Repr

structure GateDecision where
  checks : List Str
  violations : Nat
deriving DecidableEq, Repr

/-- Violation components, in Rust order: unknown language,
    rendered prompt incomplete, removal undetected, ideal not exact,
    whitespace variants broken, mutations kept verdict. -/
def gateViolationParts (inp : GateInputs) : List Nat :=
  let langKnown := [s "en", s "ar", s "de", s "tri"].contains inp.lang
  let variantOk := fun (o : Option ScoreOutcome) => match o with
    | some sc => if inp.declaration == .exactStated then sc.verdict == 0
                 else sc.verdict == 1000 && sc.content == 1000 && sc.form < 1000
    | none => false
  [ if langKnown then 0 else 1,
    if inp.promptCompleteRendered then 0 else 1,
    if inp.promptCompleteWithoutBlock then 1 else 0,
    match inp.idealScore with
    | some sc => if sc.verdict == 1000 && sc.content == 1000 && sc.form == 1000
                 then 0 else 1
    | none => 1,
    (inp.variantScores.filter (fun o => !variantOk o)).length,
    (inp.mutationScores.filter (fun p =>
      !p.2 && !(match p.1 with | some sc => sc.verdict == 0 | none => false))).length ]

/-- Mirror of the check/violation assembly in `fairness_gate`.
    Violation *messages* are abstracted to a count (sum of the parts
    above, which is exactly the Rust `violations.len()`); every
    branch, order and condition is the Rust one. -/
def fairnessGateDecision (inp : GateInputs) : GateDecision :=
  let langKnown := [s "en", s "ar", s "de", s "tri"].contains inp.lang
  let checks0 := if langKnown && inp.lang != s "en"
                 then [s "answer-form-language-" ++ inp.lang] else []
  let checks1 := if inp.promptCompleteRendered
    then checks0 ++ [s "prompt-states-format"] else checks0
  let checks2 := if inp.promptCompleteWithoutBlock
    then checks1 else checks1 ++ [s "format-removal-detected"]
  let checks3 := match inp.idealScore with
    | some sc => if sc.verdict == 1000 && sc.content == 1000 && sc.form == 1000
                 then checks2 ++ [s "ideal-scores-exact"] else checks2
    | none => checks2
  let variantOk := fun (o : Option ScoreOutcome) => match o with
    | some sc => if inp.declaration == .exactStated then sc.verdict == 0
                 else sc.verdict == 1000 && sc.content == 1000 && sc.form < 1000
    | none => false
  let wsViol := (inp.variantScores.filter (fun o => !variantOk o)).length
  let checks4 := if wsViol == 0
    then checks3 ++ [if inp.declaration == .exactStated
                       then s "exact-whitespace-stated-and-enforced"
                       else s "whitespace-equivalence"]
    else checks3
  let mutViol := (inp.mutationScores.filter (fun p =>
    !p.2 && !(match p.1 with | some sc => sc.verdict == 0 | none => false))).length
  let checks5 := if mutViol == 0
    then checks4 ++ [s "rule-mutations-rejected"] else checks4
  { checks := checks5, violations := (gateViolationParts inp).sum }

/-- Certificate issued iff zero violations (Rust: `Ok` iff
    `violations.is_empty()`). -/
def gateCertifies (inp : GateInputs) : Bool :=
  (fairnessGateDecision inp).violations == 0

theorem gate_unknown_language_never_certifies (inp : GateInputs)
    (h : ¬ [s "en", s "ar", s "de", s "tri"].contains inp.lang) :
    gateCertifies inp = false := by
  have hc : [s "en", s "ar", s "de", s "tri"].contains inp.lang = false := by
    cases hcc : [s "en", s "ar", s "de", s "tri"].contains inp.lang with
    | false => rfl
    | true => exact absurd hcc h
  unfold gateCertifies fairnessGateDecision gateViolationParts
  simp only [hc, Bool.false_eq_true, List.sum_cons]
  simp

theorem gate_ideal_must_score_exact (inp : GateInputs)
    (h : gateCertifies inp = true) :
    inp.idealScore = some { verdict := 1000, content := 1000, form := 1000 } := by
  unfold gateCertifies fairnessGateDecision gateViolationParts at h
  match hi : inp.idealScore with
  | none => simp [hi] at h
  | some sc =>
      by_cases hc : sc.verdict == 1000 && sc.content == 1000 && sc.form == 1000
      · simp at hc
        obtain ⟨⟨hv, hco⟩, hf⟩ := hc
        cases sc
        simp at hv hco hf
        simp [hv, hco, hf]
      · simp [hi, hc] at h

/-- Refutation: the gate does NOT certify semantic determination —
    a scorer that passes everything except the attacked mutations
    certifies, whatever the rules mean.  The gate is correspondence
    of declared spec/prompt/scorer on attacked variants only. -/
theorem refute_gate_proves_semantics :
    gateCertifies ⟨s "en", true, false, some ⟨1000, 1000, 1000⟩,
      [some ⟨1000, 1000, 990⟩], [(some ⟨0, 0, 0⟩, false)],
      WhitespaceDecl.dropBlankLines⟩ = true := by decide

/-- prompt_spec_complete is exact equality: a middle insertion is
    detected (the 257/257 starts/ends hole). -/
def promptSpecComplete (rendered prompt : Str) : Bool := prompt == rendered

theorem refute_prompt_complete_prefix :
    promptSpecComplete (s "BLOCK\n\nRULES") (s "BLOCK\n\nINSERTED\nRULES") = false ∧
    promptSpecComplete (s "BLOCK\n\nRULES") (s "BLOCK\n\nRULES") = true := by decide

end FairnessDirect

#print axioms FairnessDirect.derive_lineCount_eq_tokens_length
#print axioms FairnessDirect.skeletonLine_shape
#print axioms FairnessDirect.refute_old_header_rule
#print axioms FairnessDirect.strip_no_header_identity
#print axioms FairnessDirect.equivalentDecl_trans
#print axioms FairnessDirect.score_equiv_form_capped
#print axioms FairnessDirect.gate_unknown_language_never_certifies
#print axioms FairnessDirect.gate_ideal_must_score_exact

-- full axiom audit (every theorem)
#print axioms FairnessDirect.derive_skeletonLines_length
#print axioms FairnessDirect.derive_headers_length_le
#print axioms FairnessDirect.refute_skeleton_leak_example
#print axioms FairnessDirect.strip_rendered_en
#print axioms FairnessDirect.strip_tri_three_blocks
#print axioms FairnessDirect.refute_strip_always
#print axioms FairnessDirect.refute_strip_earliest_terminator
#print axioms FairnessDirect.equivalentDecl_refl
#print axioms FairnessDirect.equivalentDecl_symm
#print axioms FairnessDirect.exactStated_is_equality
#print axioms FairnessDirect.refute_exact_absorbs_nothing
#print axioms FairnessDirect.refute_decls_coincide
#print axioms FairnessDirect.dedupConsec_subset
#print axioms FairnessDirect.variants_differ
#print axioms FairnessDirect.mutations_always_extra
#print axioms FairnessDirect.refute_mutations_always_reorder
#print axioms FairnessDirect.fingerprint_empty_parts
#print axioms FairnessDirect.refute_fingerprint_encoding_injective
#print axioms FairnessDirect.refute_rescue_always
#print axioms FairnessDirect.refute_gate_proves_semantics
#print axioms FairnessDirect.refute_prompt_complete_prefix
