/- GTheory.lean — next16 team5-lit. Standalone, no Mathlib.
   Compile: ~/.elan/bin/lean GTheory.lean (zero sorryAx checked).
   Cross-multiplied Nat formulation (house style): components are
   scaled naturals, B branches, I seeds. Multiplying coefficients
   through by B*I:
     G      = vp*B*I / (vp*B*I + vpb*I + ve)
     Phi    = vp*B*I / (vp*B*I + vpb*I + ve + vb*I + vi)
     Gfixed = (vp*B*I + vpb*I) / (vp*B*I + vpb*I + ve)
   "x/y ≤ u/v" stated as x*v ≤ u*y. Mirrors gtheory.rs coefficients. -/

def gNum (vp B I : Nat) : Nat := vp * B * I
def gDen (vp vpb ve B I : Nat) : Nat := vp * B * I + vpb * I + ve
def phiDen (vp vb vi vpb ve B I : Nat) : Nat :=
  gDen vp vpb ve B I + vb * I + vi
def gfixNum (vp vpb B I : Nat) : Nat := vp * B * I + vpb * I
def gfixDen (vp vpb ve B I : Nat) : Nat := vp * B * I + vpb * I + ve

/-- Phi ≤ G: same numerator, Phi denominator dominates. -/
theorem phi_le_g (vp vb vi vpb ve B I : Nat) :
    gNum vp B I * gDen vp vpb ve B I ≤
    gNum vp B I * phiDen vp vb vi vpb ve B I := by
  unfold phiDen
  exact Nat.mul_le_mul_left _ (by omega)

/-- G ≤ G_fixed: fixing branches moves profile variance from error
    into universe variance; cross-multiplied form. -/
theorem g_le_gfixed (vp vpb ve B I : Nat) :
    gNum vp B I * gfixDen vp vpb ve B I ≤
    gfixNum vp vpb B I * gDen vp vpb ve B I := by
  unfold gNum gDen gfixNum gfixDen
  exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

/-- Coefficient ≤ 1 (numerator ≤ denominator) for all three. -/
theorem coeff_le_one (vp vb vi vpb ve B I : Nat) :
    gNum vp B I ≤ gDen vp vpb ve B I ∧
    gNum vp B I ≤ phiDen vp vb vi vpb ve B I ∧
    gfixNum vp vpb B I ≤ gfixDen vp vpb ve B I := by
  simp only [gNum, gDen, phiDen, gfixNum, gfixDen]
  omega

/-- D-study: at fixed total calls (B₁*I₁ = B₂*I₂), more branches
    (B₁ ≤ B₂, positive) never lowers G: numerator vp*B*I is equal,
    denominator's profile term vpb*I shrinks. -/
theorem dstudy_mono_branches (vp vpb ve B₁ I₁ B₂ I₂ : Nat)
    (hB : 0 < B₁) (_hI : 0 < I₂) (hle : B₁ ≤ B₂)
    (hN : B₁ * I₁ = B₂ * I₂) :
    gNum vp B₁ I₁ * gDen vp vpb ve B₂ I₂ ≤
    gNum vp B₂ I₂ * gDen vp vpb ve B₁ I₁ := by
  have hI_le : I₂ ≤ I₁ := by
    apply Nat.le_of_mul_le_mul_left _ hB
    calc B₁ * I₂ ≤ B₂ * I₂ := Nat.mul_le_mul_right _ hle
    _ = B₁ * I₁ := hN.symm
  have hnum : gNum vp B₁ I₁ = gNum vp B₂ I₂ := by
    unfold gNum
    rw [Nat.mul_assoc, Nat.mul_assoc, hN]
  have hden : gDen vp vpb ve B₂ I₂ ≤ gDen vp vpb ve B₁ I₁ := by
    unfold gDen
    have h1 : vp * B₂ * I₂ = vp * B₁ * I₁ := by
      rw [Nat.mul_assoc, Nat.mul_assoc, hN]
    rw [h1]
    exact Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hI_le) _) _
  rw [hnum]
  exact Nat.mul_le_mul_left _ hden

/-- Refutation (mandatory): fixed-facet dependability can strictly
    exceed Phi, so quoting alpha/G_fixed for an absolute claim
    overstates. Witness = next15 illustrative components scaled x2:
    vp=2 vb=1 vi=1 vpb=1 ve=2, B=9, I=12. -/
theorem refute_gfixed_le_phi :
    ¬ gfixNum 2 1 9 12 * phiDen 2 1 1 1 2 9 12 ≤
      gNum 2 9 12 * gfixDen 2 1 2 9 12 := by decide

/-- Refutation: seed-doubling does not reach the branch-doubling
    gain at fixed components (profile floor), concrete witness:
    G(B=9,I=24) < G(B=18,I=12) cross-multiplied. -/
theorem refute_seeds_match_branches :
    gNum 2 9 24 * gDen 2 1 2 18 12 < gNum 2 18 12 * gDen 2 1 2 9 24 := by
  decide

#print axioms phi_le_g
#print axioms g_le_gfixed
#print axioms dstudy_mono_branches
#print axioms refute_gfixed_le_phi
