/-
  SyndromeWitness.lean — Syndrome-Coded Witness Generation
  (SCWG) + Proof-Carrying Adversarial Synthesis with Locked
  Confirmation (PCAS-LC), 2026-12-19.

  SCWG design. Variables x_0..x_{n-1}. Two layers of checks,
  both derived from a witness w chosen WITH the task:

  * Triangular pinning checks (the uniqueness layer):
        x_i - sum_{j<i} a_ij x_j = b_i,
    with b_i computed from w. The diagonal coefficient is 1,
    so forward substitution forces x = w: exactly one
    solution, at any size, for arbitrary coefficients a.

  * r redundant syndrome checks (the diagnosis layer):
        sum_i alpha_i^k x_i = d_k,   k = 0..r-1,
    with alpha_i = i+1 (distinct, nonzero) and d_k computed
    from w. For a wrong answer y the syndrome of the error
    e = y - w is s_k = sum_i alpha_i^k e_i: it depends only
    on the error, not on w. This is Reed-Solomon / Vandermonde
    parity. The kernel lemma below (induction on the support,
    shifting moments by one position) proves over the
    integers, unconditionally: a nonzero error supported on
    at most r positions cannot have all r moments zero.
    Hence two error patterns of weight at most t with
    2t <= r and the same syndrome are equal (unique decoding
    from the syndrome alone), and erasures+errors with
    2t + f <= r are likewise forced. Sharpness is shown by
    concrete ambiguous pairs at (r,t) = (1,1) and (3,2);
    a general Singleton necessity proof for every (r,t) is
    NOT claimed — only the abstract counting (pigeonhole)
    form: more patterns than syndrome values forces a
    collision.

  Puncturing: deleting one pin from the pin system alone
  leaves exactly one free value: solutions are parametrized
  bijectively by x_p, so over an alphabet of size q there
  are exactly q solutions (abstract form). Scope note: this
  counts the pin system alone; if syndrome checks are also
  retained they may re-pin the free value, and no claim is
  made either way about that combined system.

  Generation space: coefficients a_ij (j<i) contribute
  q^(triCount n) choices and the witness q^n, and the map
  (a,w) -> (a, b, d) is injective because w is the unique
  solution; so there are q^(triCount n + n) distinct tasks,
  unbounded in n. The syndrome values d are determined by
  w and do not multiply the count. If the coefficients a
  were hidden and only b shown, distinct witnesses can give
  the same b (refuted by counterexample): injectivity needs
  a to be part of the shown spec.

  PCAS-LC design. A discovery hypothesis H is locked
  (committed) before confirmation seeds are drawn;
  confirmation seeds are disjoint from discovery seeds;
  kill criteria reject H if its confirmation pass count is
  below a threshold fixed in advance. Formalized: a locked
  hypothesis cannot be swapped after seeing confirmation
  data if the commitment is binding (injective) — and a
  non-binding "hash" does not give even that; an adaptive
  hypothesis can always fit any outcome, a locked one can
  always be defeated by some outcome; counting form of the
  selection-bias bound: a family of fewer than 2^m patterns
  cannot cover all m-bit confirmation outcomes, so some
  outcome defeats every hypothesis in the family. Locking
  does NOT prove truth or generalization: a hypothesis can
  pass all discovery seeds, be locked, and fail a fresh
  confirmation seed (counterexample). Hash commitment is
  not validity.

  Scope and limits, stated plainly:
  * Arithmetic is over Int, not over F_q. The intended
    reading is: indices alpha_i = i+1 must stay distinct and
    nonzero mod q, i.e. n < q, and error magnitudes are
    field elements. Transfer of these theorems to F_q is
    NOT formalized here; over Int the kernel/decoding
    results are unconditional, which is stronger in one
    direction (no n<q needed) and different in another
    (Int magnitudes are unbounded, so counting statements
    are abstract/alphabet-list forms, not F_q cardinalities).
  * Syndrome distance is not difficulty, and a zero or
    decodable syndrome proves nothing about cognition:
    both overclaims are refuted with countermodels below.
    Uniqueness is also not difficulty: with a = 0 the pins
    read x_i = b_i directly.
  * No theorem here says engine performance is general
    intelligence (hH stays an explicit unproven premise,
    see Identification.lean). SCWG is a generation +
    diagnosis mechanism; PCAS-LC is a selection-discipline
    mechanism. Neither is a validity proof.
  * Standalone: no imports beyond Lean core, no Mathlib.
    Rust counterparts now exist
    (`engine-complexity::{syndrome_witness,pcas_lc}`), but
    correspondence is by construction + tests, not proven:
    Rust arithmetic is over the prime field F_q with
    n < q and explicit caps (MAX_N/MAX_R/decode-subset cap),
    while this file is over Int with no caps, and the
    Int-to-F_q transfer is not formalized (see above).
-/

namespace SyndromeWitness

/-! ## 1. Finite sums and support lists (core-only helpers) -/

/-- `sumBelow f n = f 0 + ... + f (n-1)`. -/
def sumBelow (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumBelow f n + f n

/-- Sum of `f` over a list of positions. -/
def sumList (f : Nat → Int) : List Nat → Int
  | [] => 0
  | a :: l => f a + sumList f l

/-- No duplicate entries (own definition; core has no Finset). -/
def NoDup {α : Type} : List α → Prop
  | [] => True
  | a :: l => a ∉ l ∧ NoDup l

theorem sumBelow_congr {f g : Nat → Int} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : sumBelow f n = sumBelow g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumBelow]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumBelow_zero {f : Nat → Int} {n : Nat}
    (h : ∀ i, i < n → f i = 0) : sumBelow f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumBelow]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]
    omega

theorem sumBelow_sub (f g : Nat → Int) (n : Nat) :
    sumBelow (fun i => f i - g i) n = sumBelow f n - sumBelow g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumBelow]; omega

theorem sumList_congr {f g : Nat → Int} {l : List Nat}
    (h : ∀ i, i ∈ l → f i = g i) : sumList f l = sumList g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [sumList]
    rw [h a (by simp), ih (fun i hi => h i (by simp [hi]))]

theorem sumList_zero {f : Nat → Int} {l : List Nat}
    (h : ∀ i, i ∈ l → f i = 0) : sumList f l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [sumList]
    rw [h a (by simp), ih (fun i hi => h i (by simp [hi]))]
    omega

theorem sumList_sub (f g : Nat → Int) (l : List Nat) :
    sumList (fun i => f i - g i) l = sumList f l - sumList g l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sumList]; omega

theorem sumList_const_mul (c : Int) (f : Nat → Int) (l : List Nat) :
    sumList (fun i => c * f i) l = c * sumList f l := by
  induction l with
  | nil => simp [sumList]
  | cons a l ih => simp only [sumList]; rw [ih]; grind

/-- Extracting one position from a range sum. -/
theorem sumBelow_extract {f : Nat → Int} {n p : Nat} (hp : p < n) :
    sumBelow f n
      = f p + sumBelow (fun i => if i = p then 0 else f i) n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumBelow]
    by_cases hpn : p < n
    · rw [ih hpn]
      by_cases hn : n = p
      · omega
      · simp [hn]; omega
    · have hpe : p = n := by omega
      subst hpe
      have hzero : sumBelow (fun i => if i = p then (0:Int) else f i) p
          = sumBelow f p :=
        sumBelow_congr (fun i hi => by simp [show i ≠ p by omega])
      rw [hzero]
      simp
      omega

/-- A range sum of a function supported on a duplicate-free
list of positions inside the range equals the list sum. -/
theorem sumBelow_eq_sumList {f : Nat → Int} {n : Nat} {l : List Nat}
    (hnd : NoDup l) (hlt : ∀ i, i ∈ l → i < n)
    (hsupp : ∀ i, i < n → i ∉ l → f i = 0) :
    sumBelow f n = sumList f l := by
  induction l generalizing f with
  | nil =>
    simp only [sumList]
    exact sumBelow_zero (fun i hi => hsupp i hi (by simp))
  | cons p l ih =>
    obtain ⟨hpl, hndl⟩ := hnd
    have hp : p < n := hlt p (by simp)
    rw [sumBelow_extract hp]
    have hih := ih (f := fun i => if i = p then 0 else f i) hndl
      (fun i hi => hlt i (by simp [hi]))
      (fun i hi hil => by
        by_cases hip : i = p
        · simp [hip]
        · simp [hip]
          exact hsupp i hi (by
            simp only [List.mem_cons, not_or]
            exact ⟨hip, hil⟩))
    rw [hih]
    simp only [sumList]
    congr 1
    exact sumList_congr (fun i hi => by
      simp [show i ≠ p from fun h => hpl (h ▸ hi)])

theorem nodup_filter {α : Type} {p : α → Bool} {l : List α}
    (h : NoDup l) : NoDup (l.filter p) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := h
    by_cases hpa : p a = true
    · simp only [List.filter, hpa]
      refine ⟨?_, ih hl⟩
      intro hmem
      exact ha (List.mem_filter.mp hmem).1
    · have : p a = false := by cases h' : p a with
        | true => exact absurd h' hpa
        | false => rfl
      simp only [List.filter, this]
      exact ih hl

theorem nodup_append {α : Type} {l₁ l₂ : List α}
    (h₁ : NoDup l₁) (h₂ : NoDup l₂)
    (hdisj : ∀ i, i ∈ l₁ → i ∉ l₂) : NoDup (l₁ ++ l₂) := by
  induction l₁ with
  | nil => simpa using h₂
  | cons a l₁ ih =>
    obtain ⟨ha, hl₁⟩ := h₁
    simp only [List.cons_append]
    refine ⟨?_, ih hl₁ (fun i hi => hdisj i (by simp [hi]))⟩
    intro hmem
    rw [List.mem_append] at hmem
    rcases hmem with h | h
    · exact ha h
    · exact hdisj a (by simp) h

/-- Filtering out one present value strictly shortens a list. -/
theorem length_filter_ne_lt {β : Type} [DecidableEq β]
    {l : List β} {x : β} (hx : x ∈ l) :
    (l.filter (fun y => decide (y ≠ x))).length < l.length := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    by_cases hax : a = x
    · subst hax
      have h1 : ((a :: l).filter (fun y => decide (y ≠ a))).length
          = (l.filter (fun y => decide (y ≠ a))).length := by simp
      rw [h1]
      simp only [List.length_cons]
      have := List.length_filter_le (fun y => decide (y ≠ a)) l
      omega
    · have hx' : x ∈ l := by
        cases hx with
        | head => exact absurd rfl hax
        | tail _ h => exact h
      have h1 : ((a :: l).filter (fun y => decide (y ≠ x))).length
          = (l.filter (fun y => decide (y ≠ x))).length + 1 := by
        simp [hax]
      rw [h1]
      have := ih hx'
      simp only [List.length_cons]
      omega

/-- Pigeonhole: a duplicate-free list longer than the list of
available values, mapped into those values, has a collision.
This is the abstract counting core of the Singleton-style
bound and of the PCAS-LC selection-bias bound. -/
theorem pigeonhole_collision {α β : Type} [DecidableEq β]
    {patterns : List α} {values : List β} {f : α → β}
    (hnd : NoDup patterns)
    (hmem : ∀ a, a ∈ patterns → f a ∈ values)
    (hlen : values.length < patterns.length) :
    ∃ a ∈ patterns, ∃ b ∈ patterns, a ≠ b ∧ f a = f b := by
  induction patterns generalizing values with
  | nil => simp at hlen
  | cons a ps ih =>
    obtain ⟨ha, hps⟩ := hnd
    by_cases hcoll : ∃ b ∈ ps, f b = f a
    · obtain ⟨b, hb, hfb⟩ := hcoll
      exact ⟨a, by simp, b, by simp [hb],
        fun h => ha (h ▸ hb), hfb.symm⟩
    · have hcoll : ∀ b, b ∈ ps → f b ≠ f a :=
        fun b hb hfb => hcoll ⟨b, hb, hfb⟩
      have hmem' : ∀ b, b ∈ ps →
          f b ∈ values.filter (fun y => decide (y ≠ f a)) := by
        intro b hb
        rw [List.mem_filter]
        exact ⟨hmem b (by simp [hb]), by
          simp [show f b ≠ f a from hcoll b hb]⟩
      have hlt := length_filter_ne_lt (hmem a (by simp))
      simp only [List.length_cons] at hlen
      obtain ⟨x, hx, y, hy, hxy, hfxy⟩ :=
        ih hps hmem' (by omega)
      exact ⟨x, by simp [hx], y, by simp [hy], hxy, hfxy⟩

/-! ## 2. Triangular pinning: uniqueness by forward substitution -/

/-- Right-hand sides of the pinning checks, derived from the
witness `w`: `b_i = w_i - sum_{j<i} a_ij w_j`. -/
def pinB (a : Nat → Nat → Int) (w : Nat → Int) (i : Nat) : Int :=
  w i - sumBelow (fun j => a i j * w j) i

/-- `x` satisfies the first `n` pinning checks for `a, b`. -/
def SatisfiesPins (a : Nat → Nat → Int) (b : Nat → Int)
    (n : Nat) (x : Nat → Int) : Prop :=
  ∀ i, i < n → x i - sumBelow (fun j => a i j * x j) i = b i

theorem witness_satisfies_pins (a : Nat → Nat → Int)
    (w : Nat → Int) (n : Nat) :
    SatisfiesPins a (pinB a w) n w :=
  fun _i _ => rfl

/-- Forward-substitution formula: each variable is its pin
value plus a combination of strictly earlier variables. -/
theorem pin_determines (a : Nat → Nat → Int) (b : Nat → Int)
    (n : Nat) (x : Nat → Int) (hx : SatisfiesPins a b n x)
    (i : Nat) (hi : i < n) :
    x i = b i + sumBelow (fun j => a i j * x j) i := by
  have h := hx i hi
  omega

/-- Triangular pinning has at most one solution on the range,
for arbitrary coefficients and arbitrary right-hand sides.
Induction on the position bound: position `i` is forced by
positions `< i`, which are already forced. -/
theorem pins_unique (a : Nat → Nat → Int) (b : Nat → Int)
    (n : Nat) (x y : Nat → Int)
    (hx : SatisfiesPins a b n x) (hy : SatisfiesPins a b n y) :
    ∀ i, i < n → x i = y i := by
  have key : ∀ m, ∀ i, i < m → i < n → x i = y i := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i him hin
      by_cases him' : i < m
      · exact ih i him' hin
      · have hie : i = m := by omega
        subst hie
        have hsum : sumBelow (fun j => a i j * x j) i
            = sumBelow (fun j => a i j * y j) i :=
          sumBelow_congr (fun j hj => by
            rw [ih j (by omega) (by omega)])
        have hxi := hx i hin
        have hyi := hy i hin
        omega
  exact fun i hi => key n i hi hi

/-- The witness is the unique solution of its own pin system:
SCWG never asks a question without its ideal answer, and the
ideal is the only answer. -/
theorem pins_unique_solution (a : Nat → Nat → Int)
    (w : Nat → Int) (n : Nat) (x : Nat → Int)
    (hx : SatisfiesPins a (pinB a w) n x) :
    ∀ i, i < n → x i = w i :=
  pins_unique a (pinB a w) n x w hx (witness_satisfies_pins a w n)

theorem pins_exists_unique (a : Nat → Nat → Int)
    (w : Nat → Int) (n : Nat) :
    ∃ x, SatisfiesPins a (pinB a w) n x ∧
      ∀ y, SatisfiesPins a (pinB a w) n y → ∀ i, i < n → y i = x i :=
  ⟨w, witness_satisfies_pins a w n,
    fun y hy => pins_unique_solution a w n y hy⟩

/-- Refutation: the diagonal coefficient matters. A "pin"
with diagonal 0 (`0 * x = 0`) does not pin anything. -/
theorem refute_zero_diagonal_pins :
    ∃ x y : Int, x ≠ y ∧ 0 * x = 0 ∧ 0 * y = 0 :=
  ⟨0, 1, by decide, by decide, by decide⟩

/-- Refutation: uniqueness is not difficulty. With all
coefficients zero the pins read `x_i = b_i` directly — unique
solution, no work. -/
theorem zero_coeffs_trivial (b : Nat → Int) (n : Nat)
    (x : Nat → Int) (hx : SatisfiesPins (fun _ _ => 0) b n x)
    (i : Nat) (hi : i < n) : x i = b i := by
  have h := hx i hi
  rw [sumBelow_zero (fun j _ => by simp)] at h
  omega

/-! ## 3. Syndrome checks: the error is all the syndrome sees -/

/-- Syndrome of an error pattern `e` at moment `k`:
`s_k = sum_{i<n} (i+1)^k e_i`. Indices `i+1` are distinct
and nonzero; over `F_q` this needs `n < q` (see header). -/
def syn (n k : Nat) (e : Nat → Int) : Int :=
  sumBelow (fun i => ((i : Int) + 1) ^ k * e i) n

/-- The `k`-th syndrome check value of an answer `x`. -/
def checkVal (n k : Nat) (x : Nat → Int) : Int :=
  sumBelow (fun i => ((i : Int) + 1) ^ k * x i) n

theorem syn_sub (n k : Nat) (e e' : Nat → Int) :
    syn n k (fun i => e i - e' i) = syn n k e - syn n k e' := by
  unfold syn
  rw [← sumBelow_sub]
  exact sumBelow_congr (fun i _ => by grind)

/-- The syndrome of a wrong answer `y` against witness `w`
is the difference of check values, i.e. the syndrome of the
error `y - w` alone. -/
theorem syndrome_eq_check_diff (n k : Nat) (w y : Nat → Int) :
    syn n k (fun i => y i - w i) = checkVal n k y - checkVal n k w :=
  syn_sub n k y w

/-- The syndrome depends only on the error pattern: two
(task, answer) pairs with the same error have the same
syndrome, whatever the witnesses were. -/
theorem syndrome_depends_only_on_error (n k : Nat)
    (w₁ y₁ w₂ y₂ : Nat → Int)
    (h : ∀ i, i < n → y₁ i - w₁ i = y₂ i - w₂ i) :
    syn n k (fun i => y₁ i - w₁ i)
      = syn n k (fun i => y₂ i - w₂ i) :=
  sumBelow_congr (fun i hi => by dsimp only; rw [h i hi])

theorem syndrome_zero_of_correct (n k : Nat) (w y : Nat → Int)
    (h : ∀ i, i < n → y i = w i) :
    syn n k (fun i => y i - w i) = 0 :=
  sumBelow_zero (fun i hi => by dsimp only; rw [h i hi]; simp)

/-- `e` is supported on the position list `l` (zero elsewhere).
Weight of `e` is at most `l.length` in this representation. -/
def SupportedOn (e : Nat → Int) (l : List Nat) : Prop :=
  ∀ i, i ∉ l → e i = 0

theorem syn_singleton_support {n k p : Nat} {e : Nat → Int}
    (hp : p < n) (hsupp : SupportedOn e [p]) :
    syn n k e = ((p : Int) + 1) ^ k * e p := by
  unfold syn
  rw [sumBelow_eq_sumList (l := [p]) ⟨by simp, trivial⟩
    (fun i hi => by simp at hi; omega)
    (fun i _ hi => by rw [hsupp i hi]; simp)]
  simp [sumList]

/-- A single nonzero error is detected already by `s_0`. -/
theorem single_error_detected {n p : Nat} {e : Nat → Int}
    (hp : p < n) (hsupp : SupportedOn e [p]) (he : e p ≠ 0) :
    syn n 0 e ≠ 0 := by
  rw [syn_singleton_support hp hsupp]
  simp [he]

/-- Refutation: zero syndrome (with only `r = 1` check) does
not imply a correct answer. Error `(1, -1)` has `s_0 = 0`.
Converse of `syndrome_zero_of_correct` needs a support bound
(`syndrome_zero_forces_zero` below). -/
theorem refute_zero_syndrome_implies_correct :
    ∃ e : Nat → Int, syn 2 0 e = 0 ∧ e 0 ≠ 0 :=
  ⟨fun i => if i = 0 then 1 else if i = 1 then -1 else 0,
    by decide, by decide⟩

/-! ## 4. Vandermonde kernel and unique decoding -/

/-- Moment `k` of `d` over a support list. -/
def moment (l : List Nat) (k : Nat) (d : Nat → Int) : Int :=
  sumList (fun i => ((i : Int) + 1) ^ k * d i) l

/-- Shifting moments: multiplying the pattern at position `i`
by `(alpha_i - alpha_p)` shifts its moment sequence by one. -/
theorem moment_shift (l : List Nat) (p k : Nat) (d : Nat → Int) :
    moment l k (fun i => (((i : Int) + 1) - ((p : Int) + 1)) * d i)
      = moment l (k + 1) d - ((p : Int) + 1) * moment l k d := by
  unfold moment
  rw [sumList_congr (l := l) (g :=
    fun i => ((i : Int) + 1) ^ (k + 1) * d i
      - ((p : Int) + 1) * (((i : Int) + 1) ^ k * d i))
    (fun i _ => by grind)]
  rw [sumList_sub, sumList_const_mul]

/-- Vandermonde kernel, unconditional over `Int`: a pattern
supported on at most `r` distinct positions whose first `r`
moments all vanish is zero on its support. Proof by
induction on the support: shift by the head position to
kill it, apply the induction hypothesis with `r - 1`
moments to the tail, then moment 0 kills the head. -/
theorem vandermonde_kernel :
    ∀ (l : List Nat) (r : Nat) (d : Nat → Int),
      NoDup l → l.length ≤ r →
      (∀ k, k < r → moment l k d = 0) →
      ∀ i, i ∈ l → d i = 0 := by
  intro l
  induction l with
  | nil => intro r d _ _ _ i hi; simp at hi
  | cons p l ih =>
    intro r d hnd hlen hmom i hi
    obtain ⟨hpl, hndl⟩ := hnd
    simp only [List.length_cons] at hlen
    have hdl : ∀ j, j ∈ l → d j = 0 := by
      have hmom' : ∀ k, k < r - 1 →
          moment l k
            (fun j => (((j : Int) + 1) - ((p : Int) + 1)) * d j)
            = 0 := by
        intro k hk
        rw [moment_shift]
        have h1 := hmom (k + 1) (by omega)
        have h0 := hmom k (by omega)
        simp only [moment, sumList] at h1 h0
        unfold moment
        grind
      have hd' := ih (r - 1)
        (fun j => (((j : Int) + 1) - ((p : Int) + 1)) * d j)
        hndl (by omega) hmom'
      intro j hj
      have hjp : j ≠ p := fun h => hpl (h ▸ hj)
      have h := hd' j hj
      rcases Int.mul_eq_zero.mp h with h1 | h1
      · exfalso; apply hjp; omega
      · exact h1
    cases hi with
    | head =>
      have h0 := hmom 0 (by omega)
      simp only [moment, sumList] at h0
      have hsum : sumList (fun j => ((j : Int) + 1) ^ 0 * d j) l
          = 0 :=
        sumList_zero (fun j hj => by rw [hdl j hj]; simp)
      rw [hsum] at h0
      simp at h0
      omega
    | tail _ hj => exact hdl i hj

/-- If the difference of two patterns is supported on at most
`r` positions inside the range and all `r` syndromes agree,
the patterns are equal everywhere. This is the common core
of error decoding and erasure+error decoding. -/
theorem equal_of_syn_eq_supported_diff {n r : Nat}
    {e e' : Nat → Int} {l : List Nat}
    (hnd : NoDup l) (hlen : l.length ≤ r)
    (hlt : ∀ i, i ∈ l → i < n)
    (hsupp : SupportedOn (fun i => e i - e' i) l)
    (hsyn : ∀ k, k < r → syn n k e = syn n k e') :
    ∀ i, e i = e' i := by
  have hkernel : ∀ i, i ∈ l → e i - e' i = 0 := by
    apply vandermonde_kernel l r (fun i => e i - e' i) hnd hlen
    intro k hk
    have h1 : syn n k (fun i => e i - e' i)
        = moment l k (fun i => e i - e' i) := by
      unfold syn moment
      exact sumBelow_eq_sumList hnd hlt
        (fun i _ hi => by rw [hsupp i hi]; simp)
    rw [syn_sub, hsyn k hk] at h1
    omega
  intro i
  by_cases hi : i ∈ l
  · have h : e i - e' i = 0 := hkernel i hi; omega
  · have h : e i - e' i = 0 := hsupp i hi; omega

/-- Unique decoding: two error patterns of weight at most
`t` with `2t ≤ r` and identical syndromes `s_0..s_{r-1}`
are the same pattern. The syndrome alone determines any
error of weight at most `floor(r/2)`. -/
theorem decoding_unique {n r t : Nat} {e e' : Nat → Int}
    {l₁ l₂ : List Nat}
    (hnd₁ : NoDup l₁) (hnd₂ : NoDup l₂)
    (hlen₁ : l₁.length ≤ t) (hlen₂ : l₂.length ≤ t)
    (hlt₁ : ∀ i, i ∈ l₁ → i < n) (hlt₂ : ∀ i, i ∈ l₂ → i < n)
    (hsupp₁ : SupportedOn e l₁) (hsupp₂ : SupportedOn e' l₂)
    (hrt : 2 * t ≤ r)
    (hsyn : ∀ k, k < r → syn n k e = syn n k e') :
    ∀ i, e i = e' i := by
  -- Union of the two supports, duplicates removed.
  refine equal_of_syn_eq_supported_diff
    (l := l₁ ++ l₂.filter (fun i => decide (i ∉ l₁)))
    ?_ ?_ ?_ ?_ hsyn
  · exact nodup_append hnd₁ (nodup_filter hnd₂) (fun i hi₁ hi₂ => by
      have h := (List.mem_filter.mp hi₂).2
      simp at h
      exact h hi₁)
  · rw [List.length_append]
    have h := List.length_filter_le
      (fun i => decide (i ∉ l₁)) l₂
    omega
  · intro i hi
    rw [List.mem_append] at hi
    rcases hi with h | h
    · exact hlt₁ i h
    · exact hlt₂ i (List.mem_filter.mp h).1
  · intro i hi
    have hi₁ : i ∉ l₁ := fun h => hi (by
      rw [List.mem_append]; exact Or.inl h)
    have hi₂ : i ∉ l₂ := fun h => hi (by
      rw [List.mem_append]
      refine Or.inr ?_
      rw [List.mem_filter]
      exact ⟨h, by simp [hi₁]⟩)
    show e i - e' i = 0
    rw [hsupp₁ i hi₁, hsupp₂ i hi₂]
    simp

/-- Same, stated with `t ≤ r / 2` (floor). -/
theorem decoding_unique_of_le_half {n r t : Nat} {e e' : Nat → Int}
    {l₁ l₂ : List Nat}
    (hnd₁ : NoDup l₁) (hnd₂ : NoDup l₂)
    (hlen₁ : l₁.length ≤ t) (hlen₂ : l₂.length ≤ t)
    (hlt₁ : ∀ i, i ∈ l₁ → i < n) (hlt₂ : ∀ i, i ∈ l₂ → i < n)
    (hsupp₁ : SupportedOn e l₁) (hsupp₂ : SupportedOn e' l₂)
    (hrt : t ≤ r / 2)
    (hsyn : ∀ k, k < r → syn n k e = syn n k e') :
    ∀ i, e i = e' i :=
  decoding_unique hnd₁ hnd₂ hlen₁ hlen₂ hlt₁ hlt₂ hsupp₁ hsupp₂
    (by omega) hsyn

/-- Single-error decoding (`t = 1`, needs `r ≥ 2`): position
and magnitude are both recovered from the syndrome. -/
theorem single_error_decoding {n r p p' : Nat} {v v' : Int}
    (hp : p < n) (hp' : p' < n) (hr : 2 ≤ r) (hv : v ≠ 0)
    (hsyn : ∀ k, k < r →
      syn n k (fun i => if i = p then v else 0)
        = syn n k (fun i => if i = p' then v' else 0)) :
    p = p' ∧ v = v' := by
  have h := decoding_unique (t := 1) (l₁ := [p]) (l₂ := [p'])
    ⟨by simp, trivial⟩ ⟨by simp, trivial⟩
    (by simp) (by simp)
    (fun i hi => by simp at hi; omega)
    (fun i hi => by simp at hi; omega)
    (fun i hi => by
      have hne : i ≠ p := by simpa using hi
      simp [hne])
    (fun i hi => by
      have hne : i ≠ p' := by simpa using hi
      simp [hne])
    (by omega) hsyn
  have hp_eq : v = (if p = p' then v' else 0) := by
    have h' := h p
    simpa using h'
  by_cases hpp : p = p'
  · subst hpp
    simp at hp_eq
    exact ⟨rfl, hp_eq⟩
  · simp [hpp] at hp_eq
    exact absurd hp_eq hv

/-- Double-error decoding (`t = 2`, needs `r ≥ 4`). -/
theorem double_error_decoding {n r : Nat} {e e' : Nat → Int}
    {l₁ l₂ : List Nat}
    (hnd₁ : NoDup l₁) (hnd₂ : NoDup l₂)
    (hlen₁ : l₁.length ≤ 2) (hlen₂ : l₂.length ≤ 2)
    (hlt₁ : ∀ i, i ∈ l₁ → i < n) (hlt₂ : ∀ i, i ∈ l₂ → i < n)
    (hsupp₁ : SupportedOn e l₁) (hsupp₂ : SupportedOn e' l₂)
    (hr : 4 ≤ r)
    (hsyn : ∀ k, k < r → syn n k e = syn n k e') :
    ∀ i, e i = e' i :=
  decoding_unique hnd₁ hnd₂ hlen₁ hlen₂ hlt₁ hlt₂ hsupp₁ hsupp₂
    (by omega) hsyn

/-- Erasures + errors: if the difference of two candidates is
supported on a list of at most `2t + f` positions (the `f`
erasure positions plus the two error supports of size `≤ t`)
and `2t + f ≤ r`, equal syndromes force equal candidates.
The support-size bound is the explicit premise. -/
theorem erasure_error_decoding {n r t f : Nat} {e e' : Nat → Int}
    {l : List Nat}
    (hnd : NoDup l) (hlen : l.length ≤ 2 * t + f)
    (hlt : ∀ i, i ∈ l → i < n)
    (hsupp : SupportedOn (fun i => e i - e' i) l)
    (hrt : 2 * t + f ≤ r)
    (hsyn : ∀ k, k < r → syn n k e = syn n k e') :
    ∀ i, e i = e' i :=
  equal_of_syn_eq_supported_diff hnd (by omega) hlt hsupp hsyn

/-- Zero syndrome plus a support bound of size `≤ r` does
force the zero error (contrast the `r = 1` refutation). -/
theorem syndrome_zero_forces_zero {n r : Nat} {e : Nat → Int}
    {l : List Nat}
    (hnd : NoDup l) (hlen : l.length ≤ r)
    (hlt : ∀ i, i ∈ l → i < n)
    (hsupp : SupportedOn e l)
    (hsyn : ∀ k, k < r → syn n k e = 0) :
    ∀ i, e i = 0 := by
  have h := equal_of_syn_eq_supported_diff (e := e)
    (e' := fun _ => 0)
    hnd hlen hlt
    (fun i hi => by
      show e i - 0 = 0
      rw [hsupp i hi]; simp)
    (fun k hk => by
      rw [hsyn k hk]
      unfold syn
      exact (sumBelow_zero (fun i _ => by simp)).symm)
  exact fun i => by have h' := h i; simpa using h'

/-- Refutation / sharpness at `(r,t) = (1,1)`: one check
cannot decode single errors — error `1` at position 0 and
error `1` at position 1 have the same `s_0`. So `r ≥ 2t`
cannot be relaxed in general. -/
theorem refute_r1_decodes_single :
    ∃ e e' : Nat → Int,
      SupportedOn e [0] ∧ SupportedOn e' [1] ∧
      (∃ i, e i ≠ e' i) ∧
      ∀ k, k < 1 → syn 2 k e = syn 2 k e' := by
  refine ⟨fun i => if i = 0 then 1 else 0,
    fun i => if i = 1 then 1 else 0, ?_, ?_, ⟨0, by decide⟩, ?_⟩
  · intro i hi
    have hne : i ≠ 0 := by simpa using hi
    simp [hne]
  · intro i hi
    have hne : i ≠ 1 := by simpa using hi
    simp [hne]
  · intro k hk
    have : k = 0 := by omega
    subst this; decide

/-- Refutation / sharpness at `(r,t) = (3,2)`: weight-2 errors
`(0,3,0,1)` and `(1,0,3,0)` have identical syndromes
`s_0, s_1, s_2` (their difference `(-1,3,-3,1)` is the
binomial kernel vector). Weight above `r/2` is ambiguous:
decoding uniqueness fails exactly past the bound. -/
theorem refute_weight_above_half_ambiguous :
    ∃ e e' : Nat → Int,
      SupportedOn e [1, 3] ∧ SupportedOn e' [0, 2] ∧
      (∃ i, e i ≠ e' i) ∧
      ∀ k, k < 3 → syn 4 k e = syn 4 k e' := by
  refine ⟨fun i => if i = 1 then 3 else if i = 3 then 1 else 0,
    fun i => if i = 0 then 1 else if i = 2 then 3 else 0,
    ?_, ?_, ⟨0, by decide⟩, ?_⟩
  · intro i hi
    simp at hi
    simp [hi.1, hi.2]
  · intro i hi
    simp at hi
    simp [hi.1, hi.2]
  · intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide

/-- Singleton-style bound, counting form: if there are more
candidate error patterns than available syndrome values,
two distinct patterns share a syndrome, so decoding from
the syndrome alone is impossible. (With `q^r` syndrome
values this says the pattern count must be `≤ q^r`; a
general necessity proof `r ≥ 2t` for every `t` is not
claimed — sharpness is shown concretely above.) -/
theorem singleton_counting_bound {α β : Type} [DecidableEq β]
    {patterns : List α} {syndromes : List β} {f : α → β}
    (hnd : NoDup patterns)
    (hmem : ∀ a, a ∈ patterns → f a ∈ syndromes)
    (hlen : syndromes.length < patterns.length) :
    ∃ a ∈ patterns, ∃ b ∈ patterns, a ≠ b ∧ f a = f b :=
  pigeonhole_collision hnd hmem hlen

/-! ## 5. Puncturing one pin: exactly one free value

Scope: the pin system alone. If syndrome checks are retained
after puncturing, they may re-pin the free value; that
combined system is not analyzed here. -/

/-- All pinning checks except position `p`. -/
def SatisfiesPinsExcept (a : Nat → Nat → Int) (b : Nat → Int)
    (n p : Nat) (x : Nat → Int) : Prop :=
  ∀ i, i < n → i ≠ p →
    x i - sumBelow (fun j => a i j * x j) i = b i

/-- For every prescribed value `c` at the punctured position
there is a solution of the punctured system with `x_p = c`.
Construction by induction on the prefix length: positions
before `p` are forced, `p` is set to `c`, later positions
are forced by the earlier ones including `c`. -/
theorem puncture_exists (a : Nat → Nat → Int) (b : Nat → Int)
    (n p : Nat) (hp : p < n) (c : Int) :
    ∃ x, x p = c ∧ SatisfiesPinsExcept a b n p x := by
  have key : ∀ m, ∃ x : Nat → Int,
      (∀ i, i < m → i ≠ p →
        x i - sumBelow (fun j => a i j * x j) i = b i) ∧
      (p < m → x p = c) := by
    intro m
    induction m with
    | zero =>
      exact ⟨fun _ => 0, fun i hi => by omega, fun h => by omega⟩
    | succ m ih =>
      obtain ⟨x, hx, hpc⟩ := ih
      refine ⟨fun i => if i = m then
          (if m = p then c
           else b m + sumBelow (fun j => a m j * x j) m)
        else x i, ?_, ?_⟩
      · intro i him hip
        by_cases him' : i < m
        · have hxi : (fun i => if i = m then
                (if m = p then c
                 else b m + sumBelow (fun j => a m j * x j) m)
              else x i) i = x i := by
            simp [show i ≠ m by omega]
          have hsum : sumBelow (fun j => a i j *
                (fun i => if i = m then
                  (if m = p then c
                   else b m + sumBelow (fun j => a m j * x j) m)
                else x i) j) i
              = sumBelow (fun j => a i j * x j) i :=
            sumBelow_congr (fun j hj => by
              simp [show j ≠ m by omega])
          rw [hxi, hsum]
          exact hx i him' hip
        · have hie : i = m := by omega
          subst hie
          have hmp : i ≠ p := hip
          have hsum : sumBelow (fun j => a i j *
                (fun t => if t = i then
                  (if i = p then c
                   else b i + sumBelow (fun j => a i j * x j) i)
                else x t) j) i
              = sumBelow (fun j => a i j * x j) i :=
            sumBelow_congr (fun j hj => by
              simp [show j ≠ i by omega])
          rw [hsum]
          simp [hmp]
      · intro hpm
        by_cases hpm' : p = m
        · subst hpm'
          simp
        · have : p < m := by omega
          simp [hpm', hpc this]
  obtain ⟨x, hx, hpc⟩ := key n
  exact ⟨x, hpc hp, hx⟩

/-- A punctured solution is determined by its value at `p`:
two punctured solutions agreeing at `p` agree everywhere on
the range (same forward-substitution induction, with the
`p` step supplied by the agreement). -/
theorem puncture_unique_given_value (a : Nat → Nat → Int)
    (b : Nat → Int) (n p : Nat) (x y : Nat → Int)
    (hx : SatisfiesPinsExcept a b n p x)
    (hy : SatisfiesPinsExcept a b n p y)
    (hp : x p = y p) :
    ∀ i, i < n → x i = y i := by
  have key : ∀ m, ∀ i, i < m → i < n → x i = y i := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i him hin
      by_cases him' : i < m
      · exact ih i him' hin
      · have hie : i = m := by omega
        subst hie
        by_cases hip : i = p
        · subst hip; exact hp
        · have hsum : sumBelow (fun j => a i j * x j) i
              = sumBelow (fun j => a i j * y j) i :=
            sumBelow_congr (fun j hj => by
              rw [ih j (by omega) (by omega)])
          have hxi := hx i hin hip
          have hyi := hy i hin hip
          omega
  exact fun i hi => key n i hi hi

/-- Punctured solutions are parametrized bijectively by the
free value: a family `F` with `F c` the solution with
`x_p = c`, and every punctured solution is `F (x_p)`. -/
theorem puncture_parametrized (a : Nat → Nat → Int)
    (b : Nat → Int) (n p : Nat) (hp : p < n) :
    ∃ F : Int → Nat → Int,
      (∀ c, F c p = c ∧ SatisfiesPinsExcept a b n p (F c)) ∧
      ∀ x, SatisfiesPinsExcept a b n p x →
        ∀ i, i < n → x i = F (x p) i := by
  have hex : ∀ c, ∃ x : Nat → Int, x p = c ∧ SatisfiesPinsExcept a b n p x :=
    fun c => puncture_exists a b n p hp c
  refine ⟨fun c => Classical.choose (hex c),
    fun c => Classical.choose_spec (hex c), ?_⟩
  intro x hx
  exact puncture_unique_given_value a b n p x
    (Classical.choose (hex (x p))) hx
    (Classical.choose_spec (hex (x p))).2
    (Classical.choose_spec (hex (x p))).1.symm

/-- Exactly `q` solutions, abstract form: over an alphabet
list `A` of length `q`, punctured solutions with `x_p ∈ A`
are in bijection with `A` — distinct alphabet values give
solutions differing at `p`, and every such solution arises
from its own `x_p` value. Over `F_q` this is "exactly `q`
solutions"; the alphabet-list form is what is proved. -/
theorem puncture_exactly_q (a : Nat → Nat → Int)
    (b : Nat → Int) (n p q : Nat) (hp : p < n)
    (A : List Int) (_hA : A.length = q) :
    ∃ F : Int → Nat → Int,
      (∀ c, F c p = c ∧ SatisfiesPinsExcept a b n p (F c)) ∧
      (∀ c ∈ A, ∀ c' ∈ A, c ≠ c' → F c p ≠ F c' p) ∧
      ∀ x, SatisfiesPinsExcept a b n p x → x p ∈ A →
        ∃ c ∈ A, ∀ i, i < n → x i = F c i := by
  obtain ⟨F, hF, hsurj⟩ := puncture_parametrized a b n p hp
  refine ⟨F, hF, ?_, ?_⟩
  · intro c _ c' _ hcc
    rw [(hF c).1, (hF c').1]
    exact hcc
  · intro x hx hxA
    exact ⟨x p, hxA, hsurj x hx⟩

/-- Over `Int` the punctured ambiguity is infinite: an
injective family of punctured solutions indexed by `Int`. -/
theorem puncture_infinite_ambiguity (a : Nat → Nat → Int)
    (b : Nat → Int) (n p : Nat) (hp : p < n) :
    ∃ F : Int → Nat → Int,
      (∀ c, F c p = c ∧ SatisfiesPinsExcept a b n p (F c)) ∧
      ∀ c c', F c = F c' → c = c' := by
  obtain ⟨F, hF, _⟩ := puncture_parametrized a b n p hp
  refine ⟨F, hF, fun c c' h => ?_⟩
  have h' := congrFun h p
  rw [(hF c).1, (hF c').1] at h'
  exact h'

/-- Refutation: puncturing does not preserve uniqueness. -/
theorem refute_puncture_still_unique (a : Nat → Nat → Int)
    (b : Nat → Int) (n p : Nat) (hp : p < n) :
    ∃ x y, SatisfiesPinsExcept a b n p x ∧
      SatisfiesPinsExcept a b n p y ∧ x p ≠ y p := by
  obtain ⟨x, hx0, hx⟩ := puncture_exists a b n p hp 0
  obtain ⟨y, hy1, hy⟩ := puncture_exists a b n p hp 1
  exact ⟨x, y, hx, hy, by rw [hx0, hy1]; decide⟩

/-! ## 6. Generation space: explosion, and its limits -/

/-- Number of strictly-lower-triangular coefficient positions
in size `n`: `0 + 1 + ... + (n-1)`. -/
def triCount : Nat → Nat
  | 0 => 0
  | n + 1 => triCount n + n

theorem two_mul_triCount_succ (n : Nat) :
    2 * triCount (n + 1) = (n + 1) * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [triCount] at ih ⊢
    have hexp : (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) := by
      grind
    omega

/-- Parameter count: `q^(triCount n)` coefficient choices
times `q^n` witness choices is `q^(triCount n + n)`. The
syndrome values are determined by the witness
(`syndrome_determined_by_witness`) and contribute no extra
factor. -/
theorem parameter_count (q n : Nat) :
    q ^ triCount n * q ^ n = q ^ (triCount n + n) :=
  (Nat.pow_add q (triCount n) n).symm

/-- Distinct witnesses give distinct pin right-hand sides
(for fixed shown coefficients): the witness is recoverable
as the unique solution, so `(a, w) ↦ (a, b, d)` is
injective in `w`. -/
theorem witness_injective {a : Nat → Nat → Int} {n : Nat}
    {w w' : Nat → Int}
    (h : ∀ i, i < n → pinB a w i = pinB a w' i) :
    ∀ i, i < n → w i = w' i := by
  have hsat : SatisfiesPins a (pinB a w) n w' := by
    intro i hi
    have h' := h i hi
    unfold pinB at h' ⊢
    omega
  intro i hi
  exact (pins_unique_solution a w n w' hsat i hi).symm

/-- The full shown spec `(a, b, d)` determines the witness:
equal coefficients, pin values, and syndrome check values
force equal witnesses. (The syndrome values are redundant
for this; the pins already determine `w`.) -/
theorem spec_determines_witness {a a' : Nat → Nat → Int}
    {n r : Nat} {w w' : Nat → Int}
    (ha : a = a')
    (hb : ∀ i, i < n → pinB a w i = pinB a' w' i)
    (_hd : ∀ k, k < r → checkVal n k w = checkVal n k w') :
    ∀ i, i < n → w i = w' i := by
  subst ha
  exact witness_injective hb

/-- Syndrome check values are a function of the witness
alone: equal witnesses on the range have equal syndromes,
so `d` cannot multiply the task count. -/
theorem syndrome_determined_by_witness {n : Nat}
    {w w' : Nat → Int} (h : ∀ i, i < n → w i = w' i) (k : Nat) :
    checkVal n k w = checkVal n k w' :=
  sumBelow_congr (fun i hi => by rw [h i hi])

/-- Refutation: if coefficients were hidden and only `b`
shown, distinct witnesses can produce the same `b`
(`w = (1,0), a = 0` and `w' = (1,1), a'₁₀ = 1` both give
`b = (1,0)`). Injectivity needs `a` in the shown spec. -/
theorem refute_hidden_coeffs_injective :
    ∃ (a a' : Nat → Nat → Int) (w w' : Nat → Int),
      (∀ i, i < 2 → pinB a w i = pinB a' w' i) ∧ w 1 ≠ w' 1 := by
  refine ⟨fun _ _ => 0,
    fun i j => if i = 1 then (if j = 0 then 1 else 0) else 0,
    fun i => if i = 0 then 1 else 0,
    fun _ => 1, ?_, by decide⟩
  intro i hi
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;> decide

theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

/-- Explosion: for any alphabet size `q ≥ 2` and any bound
`B`, some size `n` has more than `B` parameter choices
`q^(triCount n + n)`. Memorization of the task space is
impossible in the counting sense; this says nothing about
difficulty (see refutation below). -/
theorem generation_explosion (q : Nat) (hq : 2 ≤ q) (B : Nat) :
    ∃ n, B < q ^ (triCount n + n) := by
  refine ⟨B + 1, ?_⟩
  have h1 : q ^ (B + 1) ≤ q ^ (triCount (B + 1) + (B + 1)) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ (B + 1) ≤ q ^ (B + 1) :=
    Nat.pow_le_pow_left hq (B + 1)
  have h3 := nat_lt_two_pow (B + 1)
  omega

/-- Refutation: explosion is not difficulty. A difficulty
measure can be constant (here identically 0) while the
generation space explodes; any link from counting to
cognitive difficulty needs an extra premise connecting
the two. -/
theorem refute_explosion_implies_difficulty :
    ∃ D : Nat → Nat, (∀ n, D n = 0) ∧
      ∀ B, ∃ n, B < 2 ^ (triCount n + n) :=
  ⟨fun _ => 0, fun _ => rfl,
    fun B => generation_explosion 2 (by omega) B⟩

/-- Refutation: syndrome distance (weight) is not difficulty.
Two weight-1 error patterns can carry different values of
an arbitrary difficulty measure; weight alone does not
determine it. -/
theorem refute_weight_determines_difficulty :
    ∃ (D : (Nat → Int) → Nat) (e e' : Nat → Int),
      SupportedOn e [0] ∧ SupportedOn e' [0] ∧ D e ≠ D e' := by
  refine ⟨fun e => if e 0 = 1 then 100 else 1,
    fun i => if i = 0 then 1 else 0,
    fun i => if i = 0 then 2 else 0, ?_, ?_, by decide⟩
  · intro i hi
    have hne : i ≠ 0 := by simpa using hi
    simp [hne]
  · intro i hi
    have hne : i ≠ 0 := by simpa using hi
    simp [hne]

/-- Refutation: a correct answer with zero syndrome on one
task does not prove general capability. A solver can be
right on task 0 and wrong on task 1; identifying score
with general intelligence is the separate premise hH,
not a consequence of syndrome correctness. -/
theorem refute_single_success_proves_general :
    ∃ S : Nat → Int,
      S 0 = 0 ∧ syn 1 0 (fun _i => S 0 - 0) = 0 ∧ S 1 ≠ 1 :=
  ⟨fun _ => 0, rfl, by decide, by decide⟩

/-! ## 7. PCAS-LC: locked confirmation discipline

Discovery produces a hypothesis `H`; `H` is locked
(committed) before confirmation seeds are drawn;
confirmation seeds are disjoint from discovery seeds;
pre-registered kill criteria reject `H` if its confirmation
pass count falls below a threshold. What this buys, and
what it does not, is formalized below. -/

/-- Two seed lists are disjoint. -/
def DisjointLists {α : Type} (D S : List α) : Prop :=
  ∀ s, s ∈ D → s ∉ S

/-- Number of seeds in `S` on which `H` passes. -/
def passCount {Seed : Type} (H : Seed → Bool) (S : List Seed) :
    Nat :=
  (S.filter H).length

/-- Kill criterion: reject if confirmation passes are below
the pre-registered threshold. -/
def Reject {Seed : Type} (H : Seed → Bool) (S : List Seed)
    (threshold : Nat) : Prop :=
  passCount H S < threshold

/-- Accept if confirmation passes reach the threshold. -/
def Accept {Seed : Type} (H : Seed → Bool) (S : List Seed)
    (threshold : Nat) : Prop :=
  threshold ≤ passCount H S

/-- Confirmation seeds are fresh: none was seen in discovery. -/
theorem confirmation_fresh {Seed : Type} {D S : List Seed}
    (h : DisjointLists D S) {s : Seed} (hs : s ∈ S) : s ∉ D :=
  fun hsD => h s hsD hs

theorem kill_criteria_exclusive {Seed : Type} {H : Seed → Bool}
    {S : List Seed} {threshold : Nat}
    (ha : Accept H S threshold) (hr : Reject H S threshold) :
    False := by
  unfold Accept at ha
  unfold Reject at hr
  omega

theorem kill_criteria_exhaustive {Seed : Type} {H : Seed → Bool}
    {S : List Seed} {threshold : Nat} :
    Accept H S threshold ∨ Reject H S threshold := by
  unfold Accept Reject
  omega

/-- Kill criteria are formal and overriding: falling below
the threshold on confirmation rejects the hypothesis
regardless of how well it did on discovery. -/
theorem confirmation_failure_rejects {Seed : Type}
    {H : Seed → Bool} {D S : List Seed} {threshold : Nat}
    (_hD : ∀ s, s ∈ D → H s = true)
    (hfail : passCount H S < threshold) :
    Reject H S threshold :=
  hfail

/-- Raising the pre-registered threshold can only reject
more, never rescue a rejected hypothesis. -/
theorem reject_threshold_monotone {Seed : Type}
    {H : Seed → Bool} {S : List Seed} {t t' : Nat}
    (h : Reject H S t) (htt : t ≤ t') : Reject H S t' := by
  unfold Reject at h ⊢
  omega

theorem passCount_le_length {Seed : Type} (H : Seed → Bool)
    (S : List Seed) : passCount H S ≤ S.length :=
  List.length_filter_le H S

theorem passCount_all_pass {Seed : Type} {H : Seed → Bool}
    {S : List Seed} (h : ∀ s, s ∈ S → H s = true) :
    passCount H S = S.length := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    unfold passCount at ih ⊢
    simp only [List.filter, h a (by simp), List.length_cons]
    rw [ih (fun s hs => h s (by simp [hs]))]

/-- No adaptation after locking, binding-commitment form: if
the commitment function is injective (binding), any
hypothesis matching the locked commitment is the locked
hypothesis — it cannot be swapped after seeing confirmation
data. Injectivity is an explicit premise, not a property of
"hash" in the abstract (see refutation). -/
theorem locked_cannot_swap {Hyp Hash : Type}
    {commit : Hyp → Hash}
    (hbind : ∀ x y, commit x = commit y → x = y)
    {H H' : Hyp} (h : commit H' = commit H) : H' = H :=
  hbind H' H h

/-- Refutation: a commitment function need not bind. A
constant "hash" commits to everything and therefore to
nothing; hash commitment alone does not prove the locked
hypothesis is the evaluated one. -/
theorem refute_hash_commitment_binds :
    ∃ (commit : Nat → Nat) (H H' : Nat),
      H ≠ H' ∧ commit H = commit H' :=
  ⟨fun _ => 0, 0, 1, by decide, rfl⟩

/-- Refutation: hash commitment is not validity. A committed
hypothesis can be false everywhere. -/
theorem refute_hash_is_validity :
    ∃ (commit : (Nat → Bool) → Nat) (H : Nat → Bool),
      commit H = 0 ∧ ∀ s, H s = false :=
  ⟨fun _ => 0, fun _ => false, rfl, fun _ => rfl⟩

/-- A selector that takes only discovery data as input cannot
adapt to confirmation data: equal discovery input gives the
same locked hypothesis, whatever the confirmation set is.
This is the type-level content of "locked before
confirmation"; the discipline is in refusing selectors of
any other shape. -/
theorem locked_selector_ignores_confirmation
    {Discovery Hyp Seed : Type} (choose : Discovery → Hyp)
    {D D' : Discovery} (h : D = D')
    (_S _S' : List Seed) : choose D = choose D' := by
  rw [h]

/-- An adaptive hypothesis can always fit any outcome
exactly: choose `H` to be the outcome. This is what locking
forbids, and why adaptive confirmation success is vacuous. -/
theorem adaptive_can_always_fit (O : Nat → Bool) :
    ∃ H : Nat → Bool, ∀ s, H s = O s :=
  ⟨O, fun _ => rfl⟩

/-- A locked hypothesis can always be defeated by some
outcome: locking removes the guarantee of fitting, which is
exactly what makes confirmation informative. -/
theorem locked_can_be_defeated (H : Nat → Bool) :
    ∃ (O : Nat → Bool) (s : Nat), H s ≠ O s := by
  refine ⟨fun s => !(H s), 0, ?_⟩
  cases h : H 0 <;> simp [h]

/-- Refutation: locking does not prove truth or
generalization. `H s = (s < 3)` passes every discovery seed
in `[0,1,2]`, can be locked, and fails fresh confirmation
seeds `[3,4]` disjoint from discovery. -/
theorem refute_locking_proves_generalization :
    ∃ (H : Nat → Bool) (D S : List Nat),
      DisjointLists D S ∧
      (∀ s, s ∈ D → H s = true) ∧
      ∃ s, s ∈ S ∧ H s = false := by
  refine ⟨fun s => decide (s < 3), [0, 1, 2], [3, 4], ?_, ?_,
    ⟨3, by simp, by decide⟩⟩
  · intro s hs
    simp at hs ⊢
    omega
  · intro s hs
    simp at hs
    rcases hs with rfl | rfl | rfl <;> decide

/-- All `m`-bit outcome patterns. -/
def allBool : Nat → List (List Bool)
  | 0 => [[]]
  | m + 1 => (allBool m).map (fun l => true :: l)
      ++ (allBool m).map (fun l => false :: l)

theorem allBool_length (m : Nat) :
    (allBool m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [allBool, List.length_append, List.length_map, ih]
    rw [Nat.pow_succ]
    omega

theorem mem_allBool {m : Nat} {l : List Bool} :
    l ∈ allBool m ↔ l.length = m := by
  induction m generalizing l with
  | zero =>
    simp only [allBool, List.mem_cons, List.mem_nil_iff, or_false]
    constructor
    · intro h; rw [h]; rfl
    · intro h
      cases l with
      | nil => rfl
      | cons a l => simp at h
  | succ m ih =>
    constructor
    · intro h
      simp only [allBool, List.mem_append, List.mem_map] at h
      rcases h with ⟨l', hl', rfl⟩ | ⟨l', hl', rfl⟩ <;>
        simp [ih.mp hl']
    · intro h
      cases l with
      | nil => simp at h
      | cons a l =>
        have hl : l.length = m := by
          simp only [List.length_cons] at h; omega
        simp only [allBool, List.mem_append, List.mem_map]
        cases a with
        | true => exact Or.inl ⟨l, ih.mpr hl, rfl⟩
        | false => exact Or.inr ⟨l, ih.mpr hl, rfl⟩

theorem nodup_map_injective {α β : Type} {f : α → β}
    {l : List α} (hnd : NoDup l)
    (hinj : ∀ a b, f a = f b → a = b) : NoDup (l.map f) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := hnd
    simp only [List.map_cons]
    refine ⟨?_, ih hl⟩
    intro hmem
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
    exact ha (hinj b a hfb ▸ hb)

theorem allBool_nodup (m : Nat) : NoDup (allBool m) := by
  induction m with
  | zero => exact ⟨by simp, trivial⟩
  | succ m ih =>
    simp only [allBool]
    apply nodup_append
    · exact nodup_map_injective ih
        (fun a b h => by injection h)
    · exact nodup_map_injective ih
        (fun a b h => by injection h)
    · intro x hx hx'
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨l', _, h⟩ := List.mem_map.mp hx'
      simp at h

/-- Selection-bias bound, counting form: a family of fewer
than `2^m` hypothesis patterns cannot cover all `m`-bit
confirmation outcomes — some outcome defeats every pattern
in the family. Adaptive selection after seeing the outcome
escapes this only by enlarging the family to all `2^m`
patterns (`adaptive_family_covers`), which is precisely the
adaptation locking forbids. No probability is claimed; this
is the exact counting statement underneath any
`M / 2^m`-style bound. -/
theorem selection_bias_bound {patterns : List (List Bool)}
    {m : Nat} (h : patterns.length < 2 ^ m) :
    ∃ outcome, outcome.length = m ∧ outcome ∉ patterns := by
  by_cases hex : ∃ outcome, outcome.length = m ∧
      outcome ∉ patterns
  · exact hex
  · exfalso
    have hall : ∀ o, o ∈ allBool m → o ∈ patterns := by
      intro o ho
      by_cases ho2 : o ∈ patterns
      · exact ho2
      · exact absurd ⟨o, mem_allBool.mp ho, ho2⟩ hex
    obtain ⟨x, _hx, y, _hy, hxy, hid⟩ :=
      pigeonhole_collision (patterns := allBool m)
        (values := patterns) (f := fun o => o)
        (allBool_nodup m) hall
        (by rw [allBool_length]; exact h)
    exact hxy hid

/-- A locked family of size at most `M < 2^m` cannot
guarantee confirmation success. -/
theorem locked_family_cannot_guarantee
    {patterns : List (List Bool)} {M m : Nat}
    (hM : patterns.length ≤ M) (h : M < 2 ^ m) :
    ∃ outcome, outcome.length = m ∧ outcome ∉ patterns :=
  selection_bias_bound (by omega)

/-- A single locked pattern is defeatable as soon as there
is at least one confirmation bit. -/
theorem single_locked_pattern_defeatable {pattern : List Bool}
    {m : Nat} (hm : 1 ≤ m) :
    ∃ outcome, outcome.length = m ∧ outcome ≠ pattern := by
  obtain ⟨o, ho, hnot⟩ := selection_bias_bound
    (patterns := [pattern]) (m := m) (by
      simp only [List.length_cons, List.length_nil]
      have h1 : (2 : Nat) ^ 1 ≤ 2 ^ m :=
        Nat.pow_le_pow_right (by omega) hm
      simp at h1
      omega)
  exact ⟨o, ho, fun h => hnot (by simp [h])⟩

/-- The adaptive family of all patterns covers every outcome:
adaptation trivializes confirmation. -/
theorem adaptive_family_covers (outcome : List Bool) :
    outcome ∈ allBool outcome.length :=
  mem_allBool.mpr rfl

/-- PCAS-LC assembled: fresh confirmation seeds, binding
lock, and overriding kill criteria, with every premise
visible. Truth/generalization is not among the conclusions. -/
theorem pcas_locked_confirmation {Seed Hyp Hash : Type}
    {commit : Hyp → Hash}
    (hbind : ∀ x y, commit x = commit y → x = y)
    {D S : List Seed} (hdisj : DisjointLists D S)
    {H : Seed → Bool} {threshold : Nat} :
    (∀ s, s ∈ S → s ∉ D) ∧
    (∀ H' : Hyp, ∀ H₀ : Hyp, commit H' = commit H₀ → H' = H₀) ∧
    (passCount H S < threshold → Reject H S threshold) :=
  ⟨fun _s hs => confirmation_fresh hdisj hs,
   fun _ _ h => locked_cannot_swap hbind h,
   fun h => h⟩

/-! ## 8. Master assembly -/

/-- SCWG + PCAS-LC master statement: pinning uniqueness,
syndrome decoding at `2t ≤ r`, puncture parametrization,
and the selection-bias counting bound, in one conjunction.
Not included, deliberately: any claim that distance is
difficulty, that syndrome success is cognition, that
locking proves generalization, or that the `Int` results
transfer to `F_q` without the `n < q` distinctness check. -/
theorem scwg_pcas_master :
    (∀ (a : Nat → Nat → Int) (w : Nat → Int) (n : Nat)
      (x : Nat → Int),
      SatisfiesPins a (pinB a w) n x → ∀ i, i < n → x i = w i) ∧
    (∀ (n r t : Nat) (e e' : Nat → Int)
      (l₁ l₂ : List Nat),
      NoDup l₁ → NoDup l₂ →
      l₁.length ≤ t → l₂.length ≤ t →
      (∀ i, i ∈ l₁ → i < n) → (∀ i, i ∈ l₂ → i < n) →
      SupportedOn e l₁ → SupportedOn e' l₂ →
      2 * t ≤ r →
      (∀ k, k < r → syn n k e = syn n k e') →
      ∀ i, e i = e' i) ∧
    (∀ (a : Nat → Nat → Int) (b : Nat → Int) (n p : Nat),
      p < n → ∃ F : Int → Nat → Int,
        ∀ c, F c p = c ∧ SatisfiesPinsExcept a b n p (F c)) ∧
    (∀ (patterns : List (List Bool)) (m : Nat),
      patterns.length < 2 ^ m →
      ∃ outcome, outcome.length = m ∧ outcome ∉ patterns) := by
  refine ⟨fun a w n x hx => pins_unique_solution a w n x hx,
    fun n r t e e' l₁ l₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      decoding_unique h1 h2 h3 h4 h5 h6 h7 h8 h9 h10,
    fun a b n p hp => ?_,
    fun patterns m h => selection_bias_bound h⟩
  obtain ⟨F, hF, _⟩ := puncture_parametrized a b n p hp
  exact ⟨F, hF⟩

/-! Axiom audit: every theorem in this file. Only the
standard axioms (`propext`, `Classical.choice`, `Quot.sound`)
or none may appear; `sorryAx` must not. -/
#print axioms sumBelow_congr
#print axioms sumBelow_zero
#print axioms sumBelow_sub
#print axioms sumList_congr
#print axioms sumList_zero
#print axioms sumList_sub
#print axioms sumList_const_mul
#print axioms sumBelow_extract
#print axioms sumBelow_eq_sumList
#print axioms nodup_filter
#print axioms nodup_append
#print axioms length_filter_ne_lt
#print axioms pigeonhole_collision
#print axioms witness_satisfies_pins
#print axioms pin_determines
#print axioms pins_unique
#print axioms pins_unique_solution
#print axioms pins_exists_unique
#print axioms refute_zero_diagonal_pins
#print axioms zero_coeffs_trivial
#print axioms syn_sub
#print axioms syndrome_eq_check_diff
#print axioms syndrome_depends_only_on_error
#print axioms syndrome_zero_of_correct
#print axioms syn_singleton_support
#print axioms single_error_detected
#print axioms refute_zero_syndrome_implies_correct
#print axioms moment_shift
#print axioms vandermonde_kernel
#print axioms equal_of_syn_eq_supported_diff
#print axioms decoding_unique
#print axioms decoding_unique_of_le_half
#print axioms single_error_decoding
#print axioms double_error_decoding
#print axioms erasure_error_decoding
#print axioms syndrome_zero_forces_zero
#print axioms refute_r1_decodes_single
#print axioms refute_weight_above_half_ambiguous
#print axioms singleton_counting_bound
#print axioms puncture_exists
#print axioms puncture_unique_given_value
#print axioms puncture_parametrized
#print axioms puncture_exactly_q
#print axioms puncture_infinite_ambiguity
#print axioms refute_puncture_still_unique
#print axioms two_mul_triCount_succ
#print axioms parameter_count
#print axioms witness_injective
#print axioms spec_determines_witness
#print axioms syndrome_determined_by_witness
#print axioms refute_hidden_coeffs_injective
#print axioms nat_lt_two_pow
#print axioms generation_explosion
#print axioms refute_explosion_implies_difficulty
#print axioms refute_weight_determines_difficulty
#print axioms refute_single_success_proves_general
#print axioms confirmation_fresh
#print axioms kill_criteria_exclusive
#print axioms kill_criteria_exhaustive
#print axioms confirmation_failure_rejects
#print axioms reject_threshold_monotone
#print axioms passCount_le_length
#print axioms passCount_all_pass
#print axioms locked_cannot_swap
#print axioms refute_hash_commitment_binds
#print axioms refute_hash_is_validity
#print axioms locked_selector_ignores_confirmation
#print axioms adaptive_can_always_fit
#print axioms locked_can_be_defeated
#print axioms refute_locking_proves_generalization
#print axioms allBool_length
#print axioms mem_allBool
#print axioms nodup_map_injective
#print axioms allBool_nodup
#print axioms selection_bias_bound
#print axioms locked_family_cannot_guarantee
#print axioms single_locked_pattern_defeatable
#print axioms adaptive_family_covers
#print axioms pcas_locked_confirmation
#print axioms scwg_pcas_master

end SyndromeWitness
