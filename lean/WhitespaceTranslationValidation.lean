/-
Translation validation for ONE critical Mizan segment:
  `WhitespaceEquivalence::normalize` / `equivalent`,
  `normalize_line_whitespace`, `line_whitespace_equivalent`
  (crates/engine-extensions/src/extension.rs:282-343, 62 lines),
the fairness-gate verdict-rescue core used by
`score_with_equivalence` (crates/engine-extensions/src/fairness.rs).

Integrated into the product 2026-12-23 from the isolated
modern-math extraction pilot (19 theorems, differential fuzz
120,420 Rust-vs-spec comparisons with 0 mismatches in the pilot;
the product differential test in
`crates/engine-extensions/tests/correspondence.rs` re-runs that
corpus against the executed product API).

What is proven here (Lean 4.36.0, core only, no Mathlib):
  For EVERY input `cs : List Char` and every declaration, the
  Rust-model step machine (a fold mirroring the Rust loop /
  iterator pipeline line by line, state = output Vec modelled
  reversed) produces exactly the declarative Lean spec
  (trim each line, drop / collapse blank lines, join with '\n').
  Corollaries: model/spec equivalence verdicts agree; each
  declaration's equivalence is reflexive/symmetric/transitive.
  Refutations are kept as theorems: a naive translation using
  Lean's `Char.isWhitespace` is wrong (NBSP/VT/FF/U+3000 are
  whitespace for Rust `trim`, content for Lean); U+200B/U+FEFF
  are content; intra-line spacing, line order and Unicode
  normalisation variants are content; Drop differs from Collapse;
  ExactStated absorbs nothing; a lone CR is not a line break.

Declared boundary (NOT proven here, fuzz-validated instead):
  * `specLines` / `trimRust` as models of Rust std `str::lines`
    and `str::trim` (incl. the exact Pattern_White_Space set of
    25 codepoints, encoded explicitly below -- Lean's own
    `Char.isWhitespace` is a DIFFERENT, smaller set).
  * UTF-8 encoding, allocation/OOM, and the executed product
    binary. Executed Rust = Lean remains 0/92 Rust files; this
    file covers one 62-line segment of one file at model level
    only -- not the rest of `extension.rs`, not
    `score_with_equivalence`'s verdict/form float logic, and
    not any other segment. Differential fuzzing is finite
    evidence for the std-semantics premises, never a proof
    that the compiled binary equals this model.
-/

namespace WhitespaceTV

/-- Rust `char::is_whitespace` = Unicode Pattern_White_Space.
    Exactly 25 codepoints; verified exhaustively against the
    extracted Rust segment's runtime over all scalar values
    (see fuzz log). Lean `Char.isWhitespace` recognises only
    {9,10,13,32} of these — a naive translation is refuted below. -/
def isRustWS (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 133 || n == 160 ||
  n == 5760 || (8192 ≤ n && n ≤ 8202) ||
  n == 8232 || n == 8233 || n == 8239 || n == 8287 || n == 12288

/-- Rust `str::trim` model: strip Pattern_White_Space at both edges.
    Interior whitespace is untouched. -/
def trimL : List Char → List Char
  | [] => []
  | c :: cs => if isRustWS c then trimL cs else c :: cs

def trimRust (cs : List Char) : List Char :=
  (trimL cs.reverse).reverse |> trimL

/-- One line split at the first '\n': (line, some rest) or (whole, none). -/
def takeLine : List Char → List Char × Option (List Char)
  | [] => ([], none)
  | '\n' :: cs => ([], some cs)
  | c :: cs => let (l, r) := takeLine cs; (c :: l, r)

/-- Drop a single trailing '\r' (the CR of a CRLF terminator). -/
def stripCR (l : List Char) : List Char :=
  match l.reverse with
  | '\r' :: rest => rest.reverse
  | _ => l

/-- Rust `str::lines` model: split at '\n' or "\r\n"; a final
    terminator does not create an extra empty line; "" has no
    lines; a lone '\r' is ordinary content (trim may remove it
    at an edge, lines() does not split on it). -/
def specLinesAux : Nat → List Char → List (List Char)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, cs =>
      let (l, r) := takeLine cs
      match r with
      | none => [l]
      | some rest => stripCR l :: specLinesAux fuel rest

def specLines (cs : List Char) : List (List Char) :=
  specLinesAux (cs.length + 1) cs

/-- Rust `Vec::join("\n")` model. -/
def joinLines : List (List Char) → List Char
  | [] => []
  | [l] => l
  | l :: ls => l ++ '\n' :: joinLines ls

inductive Decl where
  | drop | collapse | exact
deriving DecidableEq, Repr

/-! ## Declarative Lean spec -/

/-- DropBlankLines spec: trim every line, drop blank lines. -/
def specDrop (lines : List (List Char)) : List (List Char) :=
  (lines.map trimRust).filter (fun t => !t.isEmpty)

/-- CollapseBlankLines spec, declarative pending-separator form:
    leading blanks vanish, a run of blanks between content lines
    becomes exactly one blank separator, trailing blanks vanish. -/
def specCollapseFrom (started pending : Bool) :
    List (List Char) → List (List Char)
  | [] => []
  | t :: ts =>
      if t.isEmpty then
        specCollapseFrom started started ts
      else
        (if pending then [[]] else []) ++ t ::
          specCollapseFrom true false ts

def specCollapse (lines : List (List Char)) : List (List Char) :=
  specCollapseFrom false false (lines.map trimRust)

def specNormalize (d : Decl) (cs : List Char) : List Char :=
  match d with
  | .drop => joinLines (specDrop (specLines cs))
  | .collapse => joinLines (specCollapse (specLines cs))
  | .exact => cs

def specEquivalent (d : Decl) (a b : List Char) : Bool :=
  specNormalize d a == specNormalize d b

/-! ## Rust-model step machines (mirror the Rust code)

State = output `Vec` modelled reversed (head = last pushed),
so Rust `push` / `out.last()` / final `pop` are O(1) steps. -/

/-- DropBlankLines Rust pipeline step:
    `.map(trim).filter(!is_empty).collect()` as a fold. -/
def rustDropStep (out : List (List Char)) (line : List Char) :
    List (List Char) :=
  let t := trimRust line
  if t.isEmpty then out else t :: out

/-- CollapseBlankLines Rust loop body, transcribed:
    ```
    let t = line.trim();
    if t.is_empty() {
        if !out.is_empty() && out.last() != Some(&"") { out.push(""); }
    } else { out.push(t); }
    ``` -/
def rustCollapseStep (out : List (List Char)) (line : List Char) :
    List (List Char) :=
  let t := trimRust line
  if t.isEmpty then
    if out.isEmpty || (out.head? == some []) then out else [] :: out
  else
    t :: out

/-- Rust final `while out.last() == Some(&"") { out.pop(); }`.
    Invariant (proved implicitly by the bisimulation): at most
    one trailing blank can exist, so one conditional pop in the
    model equals the Rust while-loop on reachable states; the
    model function below pops repeatedly, exactly like Rust. -/
def rustPopBlanks : List (List Char) → List (List Char)
  | [] :: rest => rustPopBlanks rest
  | out => out

def rustModelNormalize (d : Decl) (cs : List Char) : List Char :=
  match d with
  | .drop =>
      joinLines ((specLines cs).foldl rustDropStep []).reverse
  | .collapse =>
      joinLines (rustPopBlanks ((specLines cs).foldl rustCollapseStep [])).reverse
  | .exact => cs

/-! ## Bisimulation: Rust-model step fold = declarative spec -/

theorem drop_fold (out : List (List Char)) (lines : List (List Char)) :
    (lines.foldl rustDropStep out).reverse
      = out.reverse ++ specDrop lines := by
  induction lines generalizing out with
  | nil => simp [specDrop]
  | cons line rest ih =>
      simp only [List.foldl_cons, specDrop, List.map_cons, List.filter_cons]
      by_cases h : (trimRust line).isEmpty
      · simp only [specDrop] at ih; simp [rustDropStep, h, ih]
      · simp only [specDrop] at ih; simp [rustDropStep, h, ih, List.reverse_cons]

/-- Popping does nothing when the last pushed line is content
    (head of the reversed Vec is a non-blank line, or Vec empty). -/
theorem popBlanks_of_head_ne {out : List (List Char)}
    (h : out.head? ≠ some []) : rustPopBlanks out = out := by
  cases out with
  | nil => rfl
  | cons o os =>
      cases o with
      | nil => simp at h
      | cons c cs => rfl

/-- Collapse invariant: after processing a prefix, the Rust
    output Vec (reversed, after the final blank-pop) is the spec
    output for that prefix. Before the pop, one already-pushed
    blank separator sits on top iff `pending`. `started` records
    whether any content has been emitted; emitted output never
    ends in a blank line. -/
theorem collapse_fold
    (emitted : List (List Char)) (started pending : Bool)
    (lines : List (List Char))
    (hstarted : started = !emitted.isEmpty)
    (hpend : pending = true → started = true)
    (hlast : emitted.reverse.head? ≠ some []) :
    (rustPopBlanks (lines.foldl rustCollapseStep
        ((if pending then [[]] else []) ++ emitted.reverse))).reverse
      = emitted ++ specCollapseFrom started pending
          (lines.map trimRust) := by
  induction lines generalizing emitted started pending with
  -- hstarted/hpend/hlast are re-supplied to ih at each step
  | nil =>
      cases pending with
      | true =>
          simp [specCollapseFrom, rustPopBlanks,
            popBlanks_of_head_ne hlast]
      | false =>
          simp [specCollapseFrom, popBlanks_of_head_ne hlast]
  | cons line rest ih =>
      simp only [List.foldl_cons, List.map_cons]
      by_cases h : (trimRust line).isEmpty
      · have ht : trimRust line = [] := by
          cases h' : trimRust line with
          | nil => rfl
          | cons c cs => simp [h'] at h
        simp only [specCollapseFrom, ht, List.isEmpty_nil, ↓reduceIte]
        cases pending with
        | true =>
            have hstep : rustCollapseStep ([] :: emitted.reverse) line
                = [] :: emitted.reverse := by
              simp [rustCollapseStep, ht]
            rw [show ((if true then [[]] else []) ++ emitted.reverse)
                  = [] :: emitted.reverse from rfl, hstep]
            have hstarted' : started = true := hpend rfl
            subst hstarted'
            exact ih emitted true true hstarted (fun _ => rfl) hlast
        | false =>
            cases started with
            | false =>
                have hempty : emitted = [] := by
                  cases emitted with
                  | nil => rfl
                  | cons e es => simp at hstarted
                subst hempty
                have hstep : rustCollapseStep ([] : List (List Char)) line
                    = [] := by simp [rustCollapseStep, ht]
                rw [show ((if false then [[]] else [])
                      ++ ([] : List (List Char)).reverse)
                    = ([] : List (List Char)) from rfl, hstep]
                exact ih [] false false rfl (fun h => by simp at h) (by simp)
            | true =>
                have hne : emitted.reverse ≠ [] := by
                  intro he
                  have : emitted = [] := by
                    have := congrArg List.reverse he
                    simpa using this
                  subst this; simp at hstarted
                have hempty : emitted ≠ [] := by
                  intro he; subst he; simp at hstarted
                have hget : emitted.getLast? ≠ some [] := by
                  simpa [List.head?_reverse] using hlast
                have hstep : rustCollapseStep emitted.reverse line
                    = [] :: emitted.reverse := by
                  simp [rustCollapseStep, ht, hempty, hget]
                rw [show ((if false then [[]] else []) ++ emitted.reverse)
                      = emitted.reverse from by simp, hstep]
                exact ih emitted true true hstarted (fun _ => rfl) hlast
      · have ht : (trimRust line).isEmpty = false := by
          cases h' : trimRust line with
          | nil => simp [h'] at h
          | cons c cs => rfl
        have hstep : rustCollapseStep
            ((if pending then [[]] else []) ++ emitted.reverse) line
            = trimRust line ::
                ((if pending then [[]] else []) ++ emitted.reverse) := by
          simp [rustCollapseStep, ht]
        rw [hstep]
        have hlast' :
            ((emitted ++ (if pending then [[]] else [])
              ++ [trimRust line]).reverse).head? ≠ some [] := by
          simp [List.reverse_append]
          cases h' : trimRust line with
          | nil => simp [h'] at ht
          | cons c cs => simp
        have := ih (emitted ++ (if pending then [[]] else [])
                      ++ [trimRust line]) true false (by simp)
                      (fun h => by simp at h) hlast'
        have hstate : trimRust line ::
              ((if pending then [[]] else []) ++ emitted.reverse)
            = (if false then [[]] else []) ++
              (emitted ++ (if pending then [[]] else [])
                ++ [trimRust line]).reverse := by
          cases pending <;> simp [List.reverse_append, List.append_assoc]
        rw [hstate, this]
        simp [specCollapseFrom, ht, List.append_assoc]

theorem collapse_bisim (lines : List (List Char)) :
    (rustPopBlanks (lines.foldl rustCollapseStep [])).reverse
      = specCollapse lines := by
  have h := collapse_fold [] false false lines rfl (fun h => by simp at h) (by simp)
  simpa [specCollapse] using h

/-- MAIN THEOREM (all inputs, all declarations):
    Rust-model step machine = declarative Lean spec. -/
theorem rustModel_eq_spec (d : Decl) (cs : List Char) :
    rustModelNormalize d cs = specNormalize d cs := by
  cases d with
  | drop =>
      simp [rustModelNormalize, specNormalize, drop_fold]
  | collapse =>
      simp [rustModelNormalize, specNormalize, collapse_bisim]
  | exact => rfl

/-- Equivalence verdict agrees between model and spec. -/
theorem equivalent_agrees (d : Decl) (a b : List Char) :
    (rustModelNormalize d a == rustModelNormalize d b)
      = specEquivalent d a b := by
  simp [specEquivalent, rustModel_eq_spec]

/-- The declared equivalence is an equivalence relation
    (for each declaration separately). -/
theorem equivalent_refl (d : Decl) (a : List Char) :
    specEquivalent d a a = true := by simp [specEquivalent]

theorem equivalent_symm (d : Decl) (a b : List Char)
    (h : specEquivalent d a b = true) :
    specEquivalent d b a = true := by
  simp [specEquivalent] at h ⊢; exact h.symm

theorem equivalent_trans (d : Decl) (a b c : List Char)
    (h₁ : specEquivalent d a b = true)
    (h₂ : specEquivalent d b c = true) :
    specEquivalent d a c = true := by
  simp [specEquivalent] at h₁ h₂ ⊢; exact h₁.trans h₂

/-! ## Refutations: where naive / stronger equivalence breaks -/

/-- Naive translation using Lean's `Char.isWhitespace` is WRONG:
    NBSP (U+00A0) is whitespace for Rust trim, not for Lean. -/
theorem refute_naive_lean_ws :
    isRustWS '\u00A0' = true ∧ Char.isWhitespace '\u00A0' = false := by
  decide

theorem refute_naive_lean_ws_vt_ff :
    isRustWS '\u000B' = true ∧ Char.isWhitespace '\u000B' = false ∧
    isRustWS '\u000C' = true ∧ Char.isWhitespace '\u000C' = false ∧
    isRustWS '\u3000' = true ∧ Char.isWhitespace '\u3000' = false := by
  decide

/-- Zero-width space U+200B and BOM U+FEFF are CONTENT, not
    whitespace, in Rust (and in this spec). -/
theorem refute_zwsp_is_ws :
    isRustWS '\u200B' = false ∧ isRustWS '\uFEFF' = false := by decide

/-- Intra-line spacing is content: "a  b" ≢ "a b" under every decl. -/
theorem refute_intraline_collapse (d : Decl) :
    specEquivalent d ['a', ' ', ' ', 'b'] ['a', ' ', 'b'] = false := by
  cases d <;> decide

/-- Drop and Collapse are different equivalences:
    "a\n\nb" keeps its separator under Collapse only. -/
theorem refute_drop_eq_collapse :
    specNormalize .collapse ['a', '\n', '\n', 'b'] = ['a', '\n', '\n', 'b'] ∧
    specNormalize .drop ['a', '\n', '\n', 'b'] = ['a', '\n', 'b'] := by
  decide

/-- ExactStated does not absorb a trailing newline; Drop does. -/
theorem refute_exact_absorbs :
    specEquivalent .exact ['a', '\n'] ['a'] = false ∧
    specEquivalent .drop ['a', '\n'] ['a'] = true := by decide

/-- A lone CR is not a line break: "a\rb" ≢ "a\nb" (Drop).
    But trailing CR is trimmed: "a\r" ≡ "a" (Drop). -/
theorem refute_cr_is_linebreak :
    specEquivalent .drop ['a', '\r', 'b'] ['a', '\n', 'b'] = false ∧
    specEquivalent .drop ['a', '\r'] ['a'] = true := by decide

/-- No Unicode normalisation: composed é (U+00E9) ≢ decomposed
    e + combining acute (U+0301) under every declaration. -/
theorem refute_unicode_normalisation (d : Decl) :
    specEquivalent d ['\u00E9'] ['e', '\u0301'] = false := by
  cases d <;> decide

/-- Line order is content. -/
theorem refute_order_irrelevant (d : Decl) :
    specEquivalent d ['a', '\n', 'b'] ['b', '\n', 'a'] = false := by
  cases d <;> decide

/-- NBSP-only line is blank for Rust Drop (form defect only),
    which a Lean-isWhitespace trim would have kept as content. -/
theorem nbsp_line_is_blank :
    specNormalize .drop ['a', '\n', '\u00A0', '\n', 'b']
      = ['a', '\n', 'b'] := by decide

end WhitespaceTV

#print axioms WhitespaceTV.drop_fold
#print axioms WhitespaceTV.popBlanks_of_head_ne
#print axioms WhitespaceTV.collapse_fold
#print axioms WhitespaceTV.collapse_bisim
#print axioms WhitespaceTV.rustModel_eq_spec
#print axioms WhitespaceTV.equivalent_agrees
#print axioms WhitespaceTV.equivalent_refl
#print axioms WhitespaceTV.equivalent_symm
#print axioms WhitespaceTV.equivalent_trans
#print axioms WhitespaceTV.refute_naive_lean_ws
#print axioms WhitespaceTV.refute_naive_lean_ws_vt_ff
#print axioms WhitespaceTV.refute_zwsp_is_ws
#print axioms WhitespaceTV.refute_intraline_collapse
#print axioms WhitespaceTV.refute_drop_eq_collapse
#print axioms WhitespaceTV.refute_exact_absorbs
#print axioms WhitespaceTV.refute_cr_is_linebreak
#print axioms WhitespaceTV.refute_unicode_normalisation
#print axioms WhitespaceTV.refute_order_irrelevant
#print axioms WhitespaceTV.nbsp_line_is_blank

/-! ## Fuzz driver (same protocol as the Rust harness) -/
open WhitespaceTV in
def fuzzMain : IO Unit := do
  let stdin ← IO.getStdin
  let content ← stdin.readToEnd
  let rawLines := content.splitOn "\n"
  let lines := if content.endsWith "\n" then rawLines.dropLast else rawLines
  for line in lines do
    if line == "WS" then
      let ws := (List.range 0x110000).filter
        (fun n => !(0xD800 ≤ n && n ≤ 0xDFFF) && isRustWS (Char.ofNat n))
      IO.println (String.intercalate "," (ws.map toString))
    else
      let cs : List Char := if line.isEmpty then []
        else (line.splitOn ",").map (fun p => Char.ofNat p.toNat!)
      let enc : List Char → String := fun xs =>
        if xs.isEmpty then "-"
        else String.intercalate "," (xs.map (fun c => toString c.toNat))
      IO.println (enc (specNormalize .drop cs) ++ "|" ++
        enc (specNormalize .collapse cs) ++ "|" ++
        enc (specNormalize .exact cs))

def main : IO Unit := fuzzMain
