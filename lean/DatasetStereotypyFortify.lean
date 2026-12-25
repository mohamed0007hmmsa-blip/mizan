/-
  DatasetStereotypyFortify.lean — fortify segment
  dataset.rs (engine-extensions, 712 lines) + stereotypy.rs
  core metrics (engine-audit), 2026-12-22. Isolated: no
  product file is edited by this segment; the Rust patch
  lives beside this file and correspondence vectors tie the
  numbers below to the patched Rust behaviour.

  Core Lean only (no Mathlib, no empirical axioms): every
  theorem is about the abstract mechanism the Rust code
  implements, and every refutation is a concrete
  counterexample, not a claim about real models. Entropy
  itself (real logarithms) is NOT formalised here; what is
  proved is the counting / signature / sampling skeleton
  the metrics stand on. That limit is stated, not hidden.
-/

namespace DatasetStereotypyFortify

/-! ## §1 Built-in dataset counting (dataset.rs)

The enumerated forms and their counts, as measured from the
Rust enumeration (correspondence vector V1): arithmetic 332
(add/sub grid 13×9×2 = 234, multiplication 14×7 = 98),
translation 288, four word tasks 144 each, sequence 160,
comparison 87, parity 78, double 78, half 39. -/

def formCounts : List (String × Nat) :=
  [("arithmetic", 332), ("translation", 288), ("reverse", 144),
   ("letter-count", 144), ("first-letter", 144), ("last-letter", 144),
   ("sequence", 160), ("comparison", 87), ("parity", 78),
   ("double", 78), ("half", 39)]

theorem builtin_total_1638 :
    (formCounts.map Prod.snd).foldl (· + ·) 0 = 1638 := by decide

theorem arithmetic_grid_count : 13 * 9 * 2 + 14 * 7 = 332 := by decide

/-- Translation: 48 vocabulary words × 3 sources × 2 targets
    (source ≠ target). -/
theorem translation_count : 48 * 3 * 2 = 288 := by decide

/-- Word tasks: 48 words × 3 languages, per task kind. -/
theorem word_task_count : 48 * 3 = 144 := by decide

/-- Sequence: 20 starts × 8 steps. Comparison: 11×8 pairs
    minus the single a = b collision (79). -/
theorem sequence_comparison_counts : 20 * 8 = 160 ∧ 11 * 8 - 1 = 87 := by
  decide

/-- The English vocabulary column (dataset.rs `VOCAB`), in
    order. Pairwise distinctness is what makes a translation
    answer unambiguous within the column. -/
def vocabEn : List String :=
  ["sun", "moon", "sea", "river", "mountain", "tree", "flower",
   "book", "door", "window", "house", "city", "village", "road",
   "bridge", "garden", "market", "school", "library", "hospital",
   "train", "ship", "plane", "car", "horse", "dog", "cat", "bird",
   "fish", "bread", "water", "milk", "coffee", "tea", "sugar",
   "salt", "apple", "orange", "grapes", "lemon", "hand", "eye",
   "heart", "head", "time", "day", "night", "star"]

theorem vocab_en_length : vocabEn.length = 48 := by decide

theorem vocab_en_nodup : vocabEn.Nodup := by decide

/-- Distinct count never exceeds the entry count, and equals
    it exactly under pairwise distinctness: the two facts
    `distinct_count` reporting rests on. (The Rust side
    measures distinct = total = 1638; the equality for the
    real enumeration is empirical, the bound is proved.)
    Distinct entries, first occurrence kept: the set the
    Rust `HashSet` in `distinct_count` builds. -/
def dedup : List String → List String
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

theorem distinct_le_total (entries : List String) :
    (dedup entries).length ≤ entries.length := by
  induction entries with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      simp only [dedup, List.length_cons]
      by_cases hx : x ∈ xs <;> simp [hx] <;> omega

theorem distinct_eq_total_of_nodup (entries : List String)
    (h : entries.Nodup) :
    (dedup entries).length = entries.length := by
  induction entries with
  | nil => rfl
  | cons x xs ih =>
      rw [List.nodup_cons] at h
      simp only [dedup, List.length_cons, h.1, ↓reduceIte]
      rw [ih h.2]

/-! ## §2 Answer-whitespace collapse is not injective
(dataset.rs fortify fix)

The separator encoding joins whitespace-separated words, so
it factors through whitespace normalisation. Modelled here
as squeezing space runs in a character list: distinct plain
answers share one normal form, hence one encoded ideal,
unless the parser rejects non-single-space answers — which
the patch now does, exactly as it already did for questions. -/

/-- Collapse runs of spaces to one space (the word-join
    normalisation, on characters). -/
def squeeze : List Char → List Char
  | [] => []
  | ' ' :: ' ' :: rest => squeeze (' ' :: rest)
  | c :: rest => c :: squeeze rest

theorem squeeze_double_space :
    squeeze ['a', ' ', ' ', 'b'] = squeeze ['a', ' ', 'b'] := rfl

/-- REFUTATION: whitespace normalisation is not injective,
    so "distinct plain answers ⇒ distinct encoded ideals"
    is false without the parser gate. -/
theorem squeeze_not_injective : ¬ Function.Injective squeeze := by
  intro h
  have := h squeeze_double_space
  simp at this

/-- A padded form label is a different label: storing
    `" geo "` verbatim splits one branch into two. -/
theorem padded_form_label_differs : (" geo " : String) ≠ "geo" := by decide

/-! ## §3 Bounded load (dataset.rs fortify fix)

Reading at most `bound + 1` bytes caps allocation by
construction, whatever the source (file, device, race). -/

theorem bounded_read_length (bound : Nat) (source : List UInt8) :
    (source.take (bound + 1)).length ≤ bound + 1 := by
  rw [List.length_take]
  exact Nat.min_le_left _ _

/-- If the capped read still exceeds the bound, the source
    was oversized: the error branch is reachable exactly
    then, and no unbounded allocation preceded it. -/
theorem capped_read_detects_oversize (bound : Nat) (source : List UInt8)
    (h : bound < source.length) :
    (source.take (bound + 1)).length = bound + 1 := by
  rw [List.length_take]
  exact Nat.min_eq_left (by omega)

/-! ## §4 Length-prefixed signatures are injective
(stereotypy.rs fortify fix)

Parts modelled as lists of naturals; the encoding prefixes
each part with its length. A decoder exists, hence the
encoding is injective: delimiter-bearing parts cannot forge
a different part list. The old delimiter joins could —
template fields `("m", "x|y")` vs `("m|x", "y")`, a rule
value embedding `;RULE ...`, ideal cells `("a=b","c")` vs
`("a","b=c")` (correspondence vectors V6–V8). -/

def encParts : List (List Nat) → List Nat
  | [] => []
  | p :: ps => p.length :: (p ++ encParts ps)

/-- Fuel-bounded decoder (fuel = input length at the top
    call), so the equations unfold definitionally. -/
def decFuel : Nat → List Nat → Option (List (List Nat))
  | 0, [] => some []
  | 0, _ :: _ => none
  | _ + 1, [] => some []
  | fuel + 1, l :: xs =>
      let p := xs.take l
      if p.length = l then (p :: ·) <$> decFuel fuel (xs.drop l)
      else none

theorem decFuel_enc (ps : List (List Nat)) (fuel : Nat)
    (h : (encParts ps).length ≤ fuel) :
    decFuel fuel (encParts ps) = some ps := by
  induction ps generalizing fuel with
  | nil =>
      cases fuel <;> rfl
  | cons p ps ih =>
      cases fuel with
      | zero => simp [encParts] at h
      | succ fuel =>
          have hlen : (encParts ps).length ≤ fuel := by
            simp only [encParts, List.length_cons, List.length_append] at h
            omega
          simp [encParts, decFuel, ih fuel hlen]

theorem encParts_injective : Function.Injective encParts := by
  intro a b h
  have ha := decFuel_enc a (encParts a).length (Nat.le_refl _)
  have hlen : (encParts b).length ≤ (encParts a).length := by
    have := congrArg List.length h; omega
  have hb := decFuel_enc b (encParts a).length hlen
  have key : decFuel (encParts a).length (encParts a)
      = decFuel (encParts a).length (encParts b) := by rw [h]
  rw [ha, hb] at key
  exact Option.some.inj key

/-- REFUTATION of the old scheme in miniature: joining parts
    with a separator that parts may contain is not injective. -/
def joinSep : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "|" ++ joinSep xs

theorem joinSep_not_injective : ¬ Function.Injective joinSep := by
  intro h
  have h1 : joinSep ["m", "x|y"] = joinSep ["m|x", "y"] := rfl
  have := h h1
  simp at this

/-! ## §5 Pair sampling (stereotypy.rs fortify fix)

Total pairs, the multiplicative-step ordinal staying inside
the pair space, and the concrete refutation of the old
lexicographic cap: one special task among 999 identical
ones has true mean rule-kind Jaccard 998/1000, while the
old cap reported 1001/2000 (special first) and 1998/2000
(special last) — same multiset, different metric, so the
old capped mean was not a function of the battery. -/

def totalPairs (n : Nat) : Nat := n * (n - 1) / 2

theorem totalPairs_1000 : totalPairs 1000 = 499500 := by decide

theorem sampled_ordinal_in_range (k step total : Nat) (h : 0 < total) :
    (k * step) % total < total :=
  Nat.mod_lt _ h

/-- Star-battery arithmetic (correspondence vector V5). -/
theorem star_true_mean : totalPairs 999 * 1000 = 998 * totalPairs 1000 := by
  decide

theorem star_old_cap_order_dependent :
    (1001 : Nat) * 2000 ≠ 1998 * 2000 ∧
    (1001 : Nat) * 1000 < 998 * 2000 ∧
    998 * 2000 < (1998 : Nat) * 1000 := by decide

/-- Jaccard numerator never exceeds its denominator, so a
    mean of Jaccard values over a named denominator is a
    proportion — provided the denominator is not zero,
    which is the empty-evidence rule's whole point. -/
theorem jaccard_le_one (inter union : Nat) (h : inter ≤ union) :
    inter / union ≤ 1 := by
  rcases Nat.eq_zero_or_pos union with rfl | hpos
  · simp
  · exact Nat.div_le_of_le_mul (by omega)

/-- REFUTATION: an empty-empty pair has union 0, so its
    Jaccard value is a convention, not a measurement;
    counting it as 1 manufactures similarity evidence.
    The patch excludes such pairs from the denominator. -/
theorem empty_union_is_no_evidence : (0 : Nat) / 0 = 0 ∧ ¬ (0 < 0) := by
  decide

/-! ## §6 Distribution counting skeleton (stereotypy.rs)

What is proved without real logarithms: distinct ≤ total,
max count ≤ total, and the single-category case. Entropy
values themselves are empirical/float, labelled
`diagnostic-metric` in Rust, and are not claimed proved. -/

theorem max_count_le_total (counts : List Nat) (c : Nat)
    (hc : c ∈ counts) : c ≤ counts.foldl (· + ·) 0 := by
  induction counts with
  | nil => simp at hc
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add] at *
      rcases List.mem_cons.1 hc with rfl | hc
      · have : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl (· + ·) a := by
          intro l
          induction l with
          | nil => intro a; exact Nat.le_refl a
          | cons y ys ihy =>
              intro a
              exact Nat.le_trans (Nat.le_add_right a y) (ihy (a + y))
        exact this xs c
      · exact Nat.le_trans (ih hc) (by
          have hgen : ∀ (l : List Nat) (a b : Nat), a ≤ b →
              l.foldl (· + ·) a ≤ l.foldl (· + ·) b := by
            intro l
            induction l with
            | nil => intro a b hab; exact hab
            | cons y ys ihy =>
                intro a b hab
                exact ihy (a + y) (b + y) (by omega)
          exact hgen xs 0 x (Nat.zero_le x))

/-- Fill ratio above 1 is possible exactly when the ideal
    outgrows the grid (16 filled cells on a 2×2 task = 4):
    the value is honest arithmetic, the degeneracy must be
    flagged — which the patch now does. -/
theorem overfilled_ratio : 16 / (2 * 2) = 4 ∧ 1 < 16 / (2 * 2) := by decide

/-- Skeleton digit runs: collapsing a numeric run to one
    marker is many-to-one by design (12 and 34 share `#`),
    so skeleton distinctness is a lower bound on prompt
    distinctness, never an equality claim. -/
def skelAux (inRun : Bool) : List Char → List Char
  | [] => []
  | c :: rest =>
      if c.isDigit then
        if inRun then skelAux true rest else '#' :: skelAux true rest
      else c :: skelAux false rest

theorem skeleton_collapse_many_to_one :
    skelAux false ['1', '2'] = skelAux false ['3', '4'] ∧
    skelAux false ['a', '1', '2', 'x', '3'] = ['a', '#', 'x', '#'] := by
  decide

end DatasetStereotypyFortify

-- Axiom audit: every theorem above must depend only on the
-- standard Lean axioms (propext / Classical.choice /
-- Quot.sound at most), never on sorryAx or an empirical axiom.
#print axioms DatasetStereotypyFortify.builtin_total_1638
#print axioms DatasetStereotypyFortify.vocab_en_nodup
#print axioms DatasetStereotypyFortify.squeeze_not_injective
#print axioms DatasetStereotypyFortify.bounded_read_length
#print axioms DatasetStereotypyFortify.encParts_injective
#print axioms DatasetStereotypyFortify.joinSep_not_injective
#print axioms DatasetStereotypyFortify.star_old_cap_order_dependent
#print axioms DatasetStereotypyFortify.max_count_le_total
