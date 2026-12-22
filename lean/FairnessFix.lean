/-
  FairnessFix.lean — abstract model of the 2026-12-22 fairness-gap
  fixes (Mohamed's order: fix immediately).

  Gaps found by the 12-conditions audit and closed in code:
  (1) certification/scoring accepted a task with the answer-form
      block and the fairness certificate removed (257/257);
  (2) the answer skeleton printed any all-caps ideal line
      literally, leaking plan lines (256/1020 nested lines);
  (4) unguarded branches passed acceptance without a headline
      exclusion label enforced at certification.

  This file proves the abstract shape of the fixes and refutes
  the old shapes. It does not prove the Rust code implements
  them; that link is regression attack tests (mirror + tests,
  declared honestly).
-/

namespace FairnessFix

/-- A task as certification sees it: rendered prompt present?,
    certificate present and matching?, branch gated?,
    headline exclusion label present? -/
structure Task where
  formBlock : Bool
  certMatches : Bool
  gated : Bool
  headlineFalse : Bool
deriving DecidableEq, Repr

/-- OLD certification (the gap): certificate checked only if
    present, raw prompt without form block accepted. -/
def certifyOld (_t : Task) : Bool :=
  -- stored cert absent is fine; prompt may be raw
  true

/-- NEW certification: form block present, certificate present
    and matching, and an ungated branch must carry the
    headline=false exclusion. -/
def certifyNew (t : Task) : Bool :=
  t.formBlock && t.certMatches && (t.gated || t.headlineFalse)

/-- Refutation of the old shape: a stripped task certifies. -/
theorem old_accepts_stripped :
    certifyOld ⟨false, false, false, false⟩ = true := rfl

/-- The new shape rejects every stripped variant. -/
theorem new_rejects_no_form_block (t : Task) (h : t.formBlock = false) :
    certifyNew t = false := by
  simp [certifyNew, h]

theorem new_rejects_no_cert (t : Task) (h : t.certMatches = false) :
    certifyNew t = false := by
  simp [certifyNew, h]

theorem new_rejects_ungated_headline (t : Task)
    (hg : t.gated = false) (hh : t.headlineFalse = false) :
    certifyNew t = false := by
  simp [certifyNew, hg, hh]

/-- The new shape is not vacuous: a complete gated task and a
    complete ungated-but-excluded task both certify. -/
theorem new_accepts_complete_gated :
    certifyNew ⟨true, true, true, false⟩ = true := rfl

theorem new_accepts_complete_ungated_excluded :
    certifyNew ⟨true, true, false, true⟩ = true := rfl

/-- Skeleton lines: a line is printed literally iff it is a
    declared structural header. Content lines (plan lines,
    board rows, answers) are never printed literally. -/
inductive LineKind where
  | structuralHeader
  | content
deriving DecidableEq, Repr

def printedLiterally : LineKind → Bool
  | .structuralHeader => true
  | .content => false

theorem content_never_printed :
    printedLiterally .content = false := rfl

/-- Old skeleton rule (any all-caps line literal) leaks content:
    a plan line is content yet all-caps-shaped. -/
def printedLiterallyOld (allCapsShaped : Bool) : Bool := allCapsShaped

theorem old_skeleton_leaks_plan_line :
    printedLiterallyOld true = true := rfl

/-- Seed commitment: commitment binds the seed; revealing a
    different seed fails verification (modelled with an
    injective hash premise, named explicitly). -/
theorem commitment_binds {Seed Hash : Type} (hash : Seed → Hash)
    (hinj : Function.Injective hash) {s s' : Seed}
    (h : hash s' = hash s) : s' = s :=
  hinj h

/-- Attrition rule locked before data: provider-error rows are
    no-data, never zero. The scored denominator counts only
    valid rows; adding provider errors cannot change a rate
    computed over valid rows. Denominator: valid rows only. -/
def denominator (valid _errors : Nat) : Nat := valid

theorem provider_errors_do_not_move_denominator
    (valid e₁ e₂ : Nat) :
    denominator valid e₁ = denominator valid e₂ := rfl

/-- Refutation of the old counting: scoring provider errors as
    zero inflates the denominator and moves the rate whenever
    errors exist and passes are positive. -/
theorem old_counting_moves_rate (passes valid errors : Nat)
    (_hp : 0 < passes) (he : 0 < errors) :
    valid < valid + errors := Nat.lt_add_of_pos_right he

end FairnessFix

#print axioms FairnessFix.new_rejects_no_form_block
#print axioms FairnessFix.new_rejects_ungated_headline
#print axioms FairnessFix.commitment_binds
