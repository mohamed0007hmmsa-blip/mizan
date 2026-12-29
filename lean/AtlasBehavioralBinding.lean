/-
Atlas behavioral binding v1 — executable Lean models for the four foundation
segments hash / globmatch / json / py (obligations ABB-01..ABB-12, locked
2026-12-28 in the expert-grade round LOCK). Plain Lean, no Mathlib.
Toolchain: leanprover/lean4:v4.36.0.

Explicit assumptions (not proved here): SHA-256/SHA-1 collision resistance;
NIST known-answer vectors correct; Python fnmatch/repr/splitlines/lower
semantics as locked in the Rust differential oracle are the intended spec;
the Lean kernel/toolchain. Passing these obligations proves the obligations
as stated, NOT Rust = Lean for all inputs, NOT the other 21 Atlas segments,
NOT the headline (anti-cheat/memorization pass 0/11, headline refused).

Declared subsets: JSON decode below is the canonical subset (no whitespace;
escapes \" \\ \/ \b \f \n \r \t; integer numbers with no
leading zero (`01`/`-01` rejected, as in shipped json/Python); depth cap 128).
It is NOT a model of shipped `json::parse` in full: it rejects floats,
whitespace and `\u` escapes that shipped accepts, and accepts raw control
chars inside strings that shipped/Python reject. Lean `encode` is its own
encoding (stored key order, no spaces, no ensure_ascii, unbounded Int),
NOT Rust canonical dumps; `decode_encode` binds encode/decode to each
other, not to Rust dumps. The Lean<->Rust tie is the shared glob vector
table (`sharedGlobVectors`, proved here, asserted against shipped Rust
in the Rust test) plus the Rust differentials; no Rust = Lean claim.
repr model covers printable chars plus \n \r \t \\ quotes and controls
< 0x20 / 0x7f (Python-equivalent denominator ~13% of codepoints, red
2026-12-28). lower model is the ASCII codepoint law plus the
final-sigma condition; the Unicode differential is in Rust
(Unicode-version skew vs Python declared there).
`py_float` Python-string equality is bound in Rust only on its table
(65/199,890 divergence in [1e13,1e16) declared in the Rust test).
Scope: 11/33 public functions/methods in the 4 segment files are
bound by ABB-01..12; 22/33 are explicitly unbound (red re-attack
2026-12-28 corrected the earlier 21/32 denominator). Retry 2 widens
by spec class: glob newline/control names, `**`/`./` literal,
POSIX-looking classes, full class-range endpoint matrix; json
nested sort, codepoint key order, indent widths, JSON5 rejection,
long-mantissa parse, U+2028 ensure_ascii, escaped NUL; splitlines
Zs/format non-boundaries; lower final-sigma contexts. The Lean
tie is the shared glob + splitlines vector tables below (proved
here, asserted against shipped Rust) plus spec-decision theorems
for sort order / escape threshold / sigma condition; the shipped
behavior itself is bound by the Rust differentials and Python
known-answer tables there. No Rust = Lean claim.
-/

namespace AtlasBehavioralBinding

/-! ## ABB-01 / ABB-02 — hash padding and hex shape -/

/-- Zero bytes inserted after the 0x80 byte so that
    n + 1 + zeros + 8 ≡ 0 (mod 64) with the length field last. -/
def padZeros (n : Nat) : Nat := (56 + 64 - (n + 1) % 64) % 64

def paddedLen (n : Nat) : Nat := n + 1 + padZeros n + 8

/-- The 64-bit big-endian length field stores the bit length 8·n. -/
def lengthField (n : Nat) : Nat := 8 * n

theorem paddedLen_mod64 (n : Nat) : paddedLen n % 64 = 0 := by
  unfold paddedLen padZeros
  omega

theorem paddedLen_bounds (n : Nat) :
    n + 9 ≤ paddedLen n ∧ paddedLen n < n + 9 + 64 := by
  unfold paddedLen padZeros
  omega

theorem lengthField_eq (n : Nat) : lengthField n = 8 * n := rfl

/-- Hex digit code (ASCII) for a nibble value. -/
def hexDigitCode (d : Nat) : Nat := if d < 10 then 48 + d else 87 + d

theorem hexDigitCode_range (d : Nat) (h : d < 16) :
    (48 ≤ hexDigitCode d ∧ hexDigitCode d ≤ 57) ∨
    (97 ≤ hexDigitCode d ∧ hexDigitCode d ≤ 102) := by
  unfold hexDigitCode
  split <;> omega

/-- Lowercase hex encoding of a byte list, as ASCII codes. -/
def hexCodes : List Nat → List Nat
  | [] => []
  | b :: bs => hexDigitCode (b / 16) :: hexDigitCode (b % 16) :: hexCodes bs

theorem hexCodes_length (bs : List Nat) :
    (hexCodes bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [hexCodes, ih]; omega

theorem hexCodes_all_hex (bs : List Nat) (h : ∀ b ∈ bs, b < 256)
    (c : Nat) (hc : c ∈ hexCodes bs) :
    (48 ≤ c ∧ c ≤ 57) ∨ (97 ≤ c ∧ c ≤ 102) := by
  induction bs with
  | nil => simp [hexCodes] at hc
  | cons b bs ih =>
    have hb : b < 256 := h b (by simp)
    have hbs : ∀ x ∈ bs, x < 256 := fun x hx => h x (by simp [hx])
    simp only [hexCodes, List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · exact hexDigitCode_range _ (by omega)
    · exact hexDigitCode_range _ (by omega)
    · exact ih hbs hc

/-- Refutation (hash): padding is not the naive n + 9 at the 56-byte
    boundary — a second block is forced. -/
theorem refute_hash_padding_naive : paddedLen 56 ≠ 56 + 9 := by decide

/-- Refutation (hash): a 32-byte digest is 64 hex chars, never 63. -/
theorem refute_hash_hex_len :
    (hexCodes (List.replicate 32 0)).length ≠ 63 := by
  rw [hexCodes_length]; simp

/-! ## ABB-03 / ABB-04 / ABB-05 — globmatch (fnmatchcase) model -/

/-- All suffixes of a name, longest first, ending with []. -/
def suffixes : List Char → List (List Char)
  | [] => [[]]
  | c :: t => (c :: t) :: suffixes t

theorem suffixes_mem_append {s n : List Char} (h : s ∈ suffixes n) :
    ∃ pre, n = pre ++ s := by
  induction n with
  | nil =>
    simp [suffixes] at h
    exact ⟨[], by simp [h]⟩
  | cons c t ih =>
    simp only [suffixes, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨[], rfl⟩
    · obtain ⟨pre, hpre⟩ := ih h
      exact ⟨c :: pre, by simp [hpre]⟩

theorem suffixes_append_mem (pre s : List Char) :
    s ∈ suffixes (pre ++ s) := by
  induction pre with
  | nil =>
    cases s with
    | nil => simp [suffixes]
    | cons c t => simp [suffixes]
  | cons c pre ih => simp [suffixes, ih]

inductive Tok where
  | lit (c : Char)
  | anyOne
  | star
  | cls (neg : Bool) (ranges : List (Nat × Nat))
deriving DecidableEq, Repr

def classContains (ranges : List (Nat × Nat)) (c : Char) : Bool :=
  ranges.any fun r => r.1 ≤ c.toNat && c.toNat ≤ r.2

/-- Collect a character class body. `first` makes a leading `]` literal.
    Returns ranges and the unconsumed rest; none = unterminated. -/
def collectClass : List Char → Bool → List (Nat × Nat) →
    Option (List (Nat × Nat) × List Char)
  | [], _, _ => none
  | c :: rest, first, acc =>
      if c = ']' && !first then
        some (acc, rest)
      else
        match rest with
        | '-' :: d :: r =>
            if d = ']' then
              collectClass ('-' :: d :: r) false ((c.toNat, c.toNat) :: acc)
            else
              collectClass r false ((c.toNat, d.toNat) :: acc)
        | [] => collectClass [] false ((c.toNat, c.toNat) :: acc)
        | x :: xs => collectClass (x :: xs) false ((c.toNat, c.toNat) :: acc)
termination_by p _ _ => p.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

theorem collectClass_rest_le :
    ∀ (fuel : Nat) (p : List Char), p.length ≤ fuel →
      ∀ (first : Bool) (acc ranges : List (Nat × Nat)) (rest : List Char),
        collectClass p first acc = some (ranges, rest) →
        rest.length ≤ p.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro p hlen first acc ranges rest h
    have : p = [] := by
      cases p with
      | nil => rfl
      | cons c p => simp at hlen
    subst this
    simp [collectClass] at h
  | succ fuel ih =>
    intro p hlen first acc ranges rest h
    cases p with
    | nil => simp [collectClass] at h
    | cons c p =>
      have hlen' : p.length ≤ fuel := by simp at hlen; omega
      unfold collectClass at h
      split at h
      · simp at h
        obtain ⟨_, rfl⟩ := h
        simp
      · cases p with
        | nil => simp [collectClass] at h
        | cons d p =>
          cases p with
          | nil =>
            simp only [] at h
            have := ih [d] (by simp at hlen' ⊢; omega) false _ _ _ h
            simp at this ⊢; omega
          | cons e r =>
            by_cases hd : d = '-'
            · subst hd
              simp only [] at h
              split at h
              · have := ih ('-' :: e :: r) (by simp at hlen' ⊢; omega)
                  false _ _ _ h
                simp at this ⊢; omega
              · have := ih r (by simp at hlen' ⊢; omega) false _ _ _ h
                simp at this ⊢; omega
            · split at h
              · rename_i d' r' hmatch
                simp at hmatch
                exact absurd hmatch.1 hd
              · rename_i heq
                simp at heq
              · rename_i x xs _ heq
                rw [← heq] at h
                have := ih (d :: e :: r) hlen' false _ _ _ h
                simp at this ⊢; omega

/-- Parse a class after `[`: optional `!` negation, then the body. -/
def parseClass : List Char → Option (Bool × List (Nat × Nat) × List Char)
  | '!' :: rest =>
      (collectClass rest true []).map fun x => (true, x.1, x.2)
  | [] => none
  | c :: rest =>
      (collectClass (c :: rest) true []).map fun x => (false, x.1, x.2)

theorem parseClass_rest_le {p rest : List Char} {neg : Bool}
    {ranges : List (Nat × Nat)}
    (h : parseClass p = some (neg, ranges, rest)) :
    rest.length ≤ p.length := by
  cases p with
  | nil => simp [parseClass] at h
  | cons c p =>
    by_cases hc : c = '!'
    · subst hc
      simp only [parseClass] at h
      cases hcol : collectClass p true [] with
      | none => simp [hcol] at h
      | some x =>
        obtain ⟨r, rest'⟩ := x
        simp [hcol] at h
        obtain ⟨_, _, rfl⟩ := h
        have := collectClass_rest_le p.length p (Nat.le_refl _)
          true [] r rest' hcol
        simp at this ⊢; omega
    · simp only [parseClass] at h
      cases hcol : collectClass (c :: p) true [] with
      | none => simp [hcol] at h
      | some x =>
        obtain ⟨r, rest'⟩ := x
        simp [hcol] at h
        obtain ⟨_, _, rfl⟩ := h
        exact collectClass_rest_le (c :: p).length (c :: p) (Nat.le_refl _)
          true [] r rest' hcol

/-- Tokenize a pattern; fuel = pattern length suffices because a class
    body never returns a rest longer than its input (lemma above). -/
def tokenizeF : Nat → List Char → List Tok
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, c :: p =>
      if c = '*' then Tok.star :: tokenizeF fuel p
      else if c = '?' then Tok.anyOne :: tokenizeF fuel p
      else if c = '[' then
        match parseClass p with
        | some (neg, ranges, rest) => Tok.cls neg ranges :: tokenizeF fuel rest
        | none => Tok.lit '[' :: tokenizeF fuel p
      else Tok.lit c :: tokenizeF fuel p

def tokenize (p : List Char) : List Tok := tokenizeF p.length p

/-- The recursive matcher model. `*` tries every suffix. -/
def matchToks : List Tok → List Char → Bool
  | [], [] => true
  | [], _ :: _ => false
  | Tok.star :: t, n => (suffixes n).any (matchToks t)
  | Tok.anyOne :: _, [] => false
  | Tok.anyOne :: t, _ :: n => matchToks t n
  | Tok.cls _ _ :: _, [] => false
  | Tok.cls neg ranges :: t, c :: n =>
      (classContains ranges c != neg) && matchToks t n
  | Tok.lit _ :: _, [] => false
  | Tok.lit c :: t, d :: n => decide (c = d) && matchToks t n

def glob (pat name : List Char) : Bool := matchToks (tokenize pat) name

theorem matchToks_nil (n : List Char) :
    matchToks [] n = decide (n = []) := by
  cases n <;> rfl

/-- ABB-03: a literal-only token list matches iff the name is equal. -/
theorem matchToks_literal (p n : List Char) :
    matchToks (p.map Tok.lit) n = decide (p = n) := by
  induction p generalizing n with
  | nil => simp [matchToks_nil]
  | cons c p ih =>
    cases n with
    | nil => simp [matchToks]
    | cons d n =>
      simp only [List.map_cons, matchToks]
      by_cases h : c = d
      · subst h; simp [ih]
      · simp [h]

/-- ABB-03: tokenizing a no-magic pattern yields exactly its literals. -/
theorem tokenizeF_literal :
    ∀ (fuel : Nat) (p : List Char), p.length ≤ fuel →
      (∀ c ∈ p, c ≠ '*' ∧ c ≠ '?' ∧ c ≠ '[') →
      tokenizeF fuel p = p.map Tok.lit := by
  intro fuel
  induction fuel with
  | zero =>
    intro p hlen _
    have : p = [] := by
      cases p with
      | nil => rfl
      | cons c p => simp at hlen
    simp [this, tokenizeF]
  | succ fuel ih =>
    intro p hlen hmagic
    cases p with
    | nil => rfl
    | cons c p =>
      have hc := hmagic c (by simp)
      have hp : ∀ x ∈ p, x ≠ '*' ∧ x ≠ '?' ∧ x ≠ '[' :=
        fun x hx => hmagic x (by simp [hx])
      have hlen' : p.length ≤ fuel := by simp at hlen; omega
      have hstep : tokenizeF (fuel + 1) (c :: p)
          = Tok.lit c :: tokenizeF fuel p := by
        simp [tokenizeF, hc.1, hc.2.1, hc.2.2]
      rw [hstep, ih p hlen' hp]
      rfl

theorem glob_no_magic (p n : List Char)
    (hmagic : ∀ c ∈ p, c ≠ '*' ∧ c ≠ '?' ∧ c ≠ '[') :
    glob p n = decide (p = n) := by
  unfold glob tokenize
  rw [tokenizeF_literal p.length p (Nat.le_refl _) hmagic]
  exact matchToks_literal p n

/-- ABB-03: `?` consumes exactly one character. -/
theorem matchToks_anyOne_cons (t : List Tok) (c : Char) (n : List Char) :
    matchToks (Tok.anyOne :: t) (c :: n) = matchToks t n := rfl

theorem matchToks_anyOne_nil (t : List Tok) :
    matchToks (Tok.anyOne :: t) [] = false := rfl

/-- ABB-04: `*` alone matches everything. -/
theorem matchToks_star_all (n : List Char) :
    matchToks [Tok.star] n = true := by
  simp only [matchToks]
  rw [List.any_eq_true]
  exact ⟨[], by simpa using suffixes_append_mem n [], by rfl⟩

/-- ABB-04: `a*b` matches `a` ++ middle ++ `b` for every middle. -/
theorem matchToks_a_star_b (middle : List Char) :
    matchToks [Tok.lit 'a', Tok.star, Tok.lit 'b']
      ('a' :: middle ++ ['b']) = true := by
  have hstep : matchToks [Tok.lit 'a', Tok.star, Tok.lit 'b']
        ('a' :: middle ++ ['b'])
      = (suffixes (middle ++ ['b'])).any (matchToks [Tok.lit 'b']) := rfl
  rw [hstep, List.any_eq_true]
  exact ⟨['b'], suffixes_append_mem middle ['b'], by rfl⟩

/-- ABB-04 necessity: `*b` matching forces the name to end in `b`. -/
theorem matchToks_star_b_ends {n : List Char}
    (h : matchToks [Tok.star, Tok.lit 'b'] n = true) :
    ∃ middle, n = middle ++ ['b'] := by
  simp only [matchToks, List.any_eq_true] at h
  obtain ⟨s, hsuf, hs⟩ := h
  have hs' : s = ['b'] := by
    cases s with
    | nil => simp [matchToks] at hs
    | cons c s =>
      cases s with
      | nil =>
        simp [matchToks] at hs
        simp [hs.symm]
      | cons d s => simp [matchToks] at hs
  obtain ⟨pre, hpre⟩ := suffixes_mem_append hsuf
  exact ⟨pre, by rw [hpre, hs']⟩

/-- ABB-05: class step law. -/
theorem matchToks_cls_cons (neg : Bool) (ranges : List (Nat × Nat))
    (t : List Tok) (c : Char) (n : List Char) :
    matchToks (Tok.cls neg ranges :: t) (c :: n)
      = ((classContains ranges c != neg) && matchToks t n) := rfl

theorem classContains_singleton (c : Char) :
    classContains [(c.toNat, c.toNat)] c = true := by
  simp [classContains]

/-- Refutation (globmatch): `[!a]` does NOT match `a`. -/
theorem refute_glob_class_neg : glob ['[', '!', 'a', ']'] ['a'] = false := by
  simp [glob, tokenize, tokenizeF, parseClass, collectClass, matchToks,
    classContains]

/-- Refutation (globmatch): unterminated `[` is a literal bracket. -/
theorem refute_glob_unterminated :
    glob ['[', 'a'] ['[', 'a'] = true ∧ glob ['['] ['a'] = false := by
  constructor <;>
    simp [glob, tokenize, tokenizeF, parseClass, collectClass, matchToks]

/-- Refutation (globmatch): `?` does not match the empty name, and `a*b`
    does not match `ac`. -/
theorem refute_glob_question_empty :
    glob ['?'] [] = false ∧
    matchToks [Tok.lit 'a', Tok.star, Tok.lit 'b'] ['a', 'c'] = false := by
  constructor
  · simp [glob, tokenize, tokenizeF, matchToks]
  · decide

/-- Closing a class: a non-first `]` terminates, rest unconsumed. -/
theorem collectClass_close (acc : List (Nat × Nat)) (rest : List Char) :
    collectClass (']' :: rest) false acc = some (acc, rest) := by
  unfold collectClass; simp

/-- ABB-05 characterization (blind-review repair): a leading `]` is a
    literal class member, not the terminator. `[]a]`-shaped classes parse
    to exactly the ranges for `a` and `]`, in both negated and plain form
    (the negated branch already passed `first = true`; the plain branch
    now does too). `a = '-'` is included: `[]-]` is the set {`]`, `-`}. -/
theorem parseClass_leading_bracket (a : Char) (ha : a ≠ ']')
    (rest : List Char) :
    parseClass (']' :: a :: ']' :: rest)
      = some (false, [(a.toNat, a.toNat), (93, 93)], rest) := by
  by_cases h2 : a = '-'
  · subst h2; simp [parseClass, collectClass, collectClass_close]
  · simp [parseClass, collectClass, collectClass_close, ha, h2]

theorem parseClass_neg_leading_bracket (a : Char) (ha : a ≠ ']')
    (rest : List Char) :
    parseClass ('!' :: ']' :: a :: ']' :: rest)
      = some (true, [(a.toNat, a.toNat), (93, 93)], rest) := by
  by_cases h2 : a = '-'
  · subst h2; simp [parseClass, collectClass, collectClass_close]
  · simp [parseClass, collectClass, collectClass_close, ha, h2]

/-- ABB-05 characterization: leading `]` as a range start, `[]-a]`
    is the codepoint range 93..97 (so backtick, 96, matches). -/
theorem parseClass_leading_bracket_range (a : Char) (ha : a ≠ ']')
    (rest : List Char) :
    parseClass (']' :: '-' :: a :: ']' :: rest)
      = some (false, [(93, a.toNat)], rest) := by
  simp [parseClass, collectClass, collectClass_close, ha]

/-- ABB-05: `[]a]` matches exactly `]` and `a` (codepoints 93, 97). -/
theorem glob_leading_bracket_a (c : Char) :
    glob ['[', ']', 'a', ']'] [c]
      = decide (c.toNat = 93 ∨ c.toNat = 97) := by
  simp [glob, tokenize, tokenizeF, parseClass, collectClass,
    collectClass_close, matchToks, classContains]
  by_cases h93 : c.toNat = 93 <;> by_cases h97 : c.toNat = 97 <;>
    simp [h93, h97] <;> omega

/-- ABB-05: `[!]a]` matches exactly the complement of {`]`, `a`}. -/
theorem glob_neg_leading_bracket_a (c : Char) :
    glob ['[', '!', ']', 'a', ']'] [c]
      = decide (c.toNat ≠ 93 ∧ c.toNat ≠ 97) := by
  simp [glob, tokenize, tokenizeF, parseClass, collectClass,
    collectClass_close, matchToks, classContains]
  by_cases h93 : c.toNat = 93 <;> by_cases h97 : c.toNat = 97 <;>
    simp [h93, h97] <;> omega

/-- ABB-05: `[]-a]` matches exactly codepoints 93..97. -/
theorem glob_leading_bracket_range_a (c : Char) :
    glob ['[', ']', '-', 'a', ']'] [c]
      = decide (93 ≤ c.toNat ∧ c.toNat ≤ 97) := by
  simp [glob, tokenize, tokenizeF, parseClass, collectClass,
    collectClass_close, matchToks, classContains]

/-- Refutation (globmatch, blind review 2026-12-28): the leading-`]` class
    is NOT empty/terminated at the first `]`. Every equality here was
    false in the pre-repair Lean model and true in shipped Rust/Python
    (or the reverse for the last two). -/
theorem refute_glob_leading_bracket :
    glob ['[', ']', 'a', ']'] [']'] = true ∧
    glob ['[', ']', 'a', ']'] ['a'] = true ∧
    glob ['[', ']', 'a', ']'] ['b'] = false ∧
    glob ['[', ']'] ['[', ']'] = true ∧
    glob ['[', ']', '-', 'a', ']'] ['`'] = true ∧
    glob ['[', '!', ']', 'a', ']'] [']'] = false := by
  simp [glob, tokenize, tokenizeF, parseClass, collectClass,
    collectClass_close, matchToks, classContains]

/-- ABB-03: `?` matches ANY single character, newline and NUL
    included (fnmatchcase is `(?s:.)`, not a bare regex dot). -/
theorem glob_question_any (c : Char) : glob ['?'] [c] = true := by
  simp [glob, tokenize, tokenizeF, matchToks]

/-- ABB-04: `**` is two stars, nothing more (no pathlib
    zero-component semantics in fnmatch). -/
theorem matchToks_double_star (n : List Char) :
    matchToks [Tok.star, Tok.star] n = true := by
  unfold matchToks
  apply List.any_eq_true.mpr
  refine ⟨n, ?_, matchToks_star_all n⟩
  cases n with
  | nil => simp [suffixes]
  | cons c t => simp [suffixes]

/-- ABB-05: `[A-z]` is the full codepoint range 65..122, including
    the gap characters `[ \ ] ^ _ \`` between `Z` and `a`. -/
theorem glob_range_A_z (c : Char) :
    glob ['[', 'A', '-', 'z', ']'] [c]
      = decide (65 ≤ c.toNat ∧ c.toNat ≤ 122) := by
  simp [glob, tokenize, tokenizeF, parseClass, collectClass,
    collectClass_close, matchToks, classContains]

/-- ABB-05: non-ASCII ranges are codepoint ranges: `[à-ÿ]` is
    exactly 224..255. -/
theorem glob_range_latin (c : Char) :
    glob ['[', 'à', '-', 'ÿ', ']'] [c]
      = decide (224 ≤ c.toNat ∧ c.toNat ≤ 255) := by
  simp [glob, tokenize, tokenizeF, parseClass, collectClass,
    collectClass_close, matchToks, classContains]

/-- Refutation (globmatch, red re-attack 2026-12-28): newline is
    matched by `?`, `*` and classes; `**/x` does not match `x`
    (no pathlib zero-component); `./` is literal, not normalized;
    POSIX classes do not exist in fnmatch (`[[:alpha:]]` is an
    ordinary class followed by a literal `]`). -/
theorem refute_glob_newline_star_posix :
    glob "?".toList "\n".toList = true ∧
    glob "a*b".toList "a\nb".toList = true ∧
    glob "[!a]".toList "\n".toList = true ∧
    glob "**/x".toList "x".toList = false ∧
    glob "**/x".toList "/x".toList = true ∧
    glob "a/**/b".toList "a/b".toList = false ∧
    glob "./a".toList "a".toList = false ∧
    glob "./a".toList "./a".toList = true ∧
    glob "[[:alpha:]]".toList "a".toList = false ∧
    glob "[[:alpha:]]".toList "a]".toList = true ∧
    glob "[A-z]".toList "]".toList = true ∧
    glob "[à-ÿ]".toList "é".toList = true := by
  simp [glob, tokenize, tokenizeF, parseClass, collectClass,
    collectClass_close, matchToks, classContains, suffixes]

/-- Shared Lean↔Rust glob vectors (blind-review repair): (name, pattern,
    expected). This table is embedded verbatim, with identical expected
    values, as `SHARED_GLOB_VECTORS` in
    `crates/mizan-atlas-tools/tests/atlas_behavioral_binding.rs`, where the
    shipped Rust `fnmatch` and the independent DP oracle are both asserted
    against it. Expected values were generated from Python
    `fnmatch.fnmatchcase`, not from either implementation. This is the
    permanent model-vs-product cross-check whose absence let the
    leading-`]` divergence survive. -/
def sharedGlobVectors : List (String × String × Bool) := [
    ("]", "[]a]", true),
    ("a", "[]a]", true),
    ("b", "[]a]", false),
    ("`", "[]a]", false),
    ("-", "[]a]", false),
    ("", "[]a]", false),
    ("]", "[!]a]", false),
    ("a", "[!]a]", false),
    ("b", "[!]a]", true),
    ("`", "[!]a]", true),
    ("-", "[!]a]", true),
    ("", "[!]a]", false),
    ("]", "[]-a]", true),
    ("a", "[]-a]", true),
    ("b", "[]-a]", false),
    ("`", "[]-a]", true),
    ("-", "[]-a]", false),
    ("", "[]-a]", false),
    ("]", "[]", false),
    ("a", "[]", false),
    ("b", "[]", false),
    ("`", "[]", false),
    ("-", "[]", false),
    ("", "[]", false),
    ("]", "[[]", false),
    ("a", "[[]", false),
    ("b", "[[]", false),
    ("`", "[[]", false),
    ("-", "[[]", false),
    ("", "[[]", false),
    ("]", "[]]", true),
    ("a", "[]]", false),
    ("b", "[]]", false),
    ("`", "[]]", false),
    ("-", "[]]", false),
    ("", "[]]", false),
    ("]", "[!]]", false),
    ("a", "[!]]", true),
    ("b", "[!]]", true),
    ("`", "[!]]", true),
    ("-", "[!]]", true),
    ("", "[!]]", false),
    ("]", "[a-c]", false),
    ("a", "[a-c]", true),
    ("b", "[a-c]", true),
    ("`", "[a-c]", false),
    ("-", "[a-c]", false),
    ("", "[a-c]", false),
    ("]", "[]a-c]", true),
    ("a", "[]a-c]", true),
    ("b", "[]a-c]", true),
    ("`", "[]a-c]", false),
    ("-", "[]a-c]", false),
    ("", "[]a-c]", false),
    ("]", "[!]a-c]", false),
    ("a", "[!]a-c]", false),
    ("b", "[!]a-c]", false),
    ("`", "[!]a-c]", true),
    ("-", "[!]a-c]", true),
    ("", "[!]a-c]", false),
    ("]", "[]-]", true),
    ("a", "[]-]", false),
    ("b", "[]-]", false),
    ("`", "[]-]", false),
    ("-", "[]-]", true),
    ("", "[]-]", false),
    ("]", "[-a]", false),
    ("a", "[-a]", true),
    ("b", "[-a]", false),
    ("`", "[-a]", false),
    ("-", "[-a]", true),
    ("", "[-a]", false),
    ("]", "[a-]", false),
    ("a", "[a-]", true),
    ("b", "[a-]", false),
    ("`", "[a-]", false),
    ("-", "[a-]", true),
    ("", "[a-]", false),
    ("]", "[]a]*", true),
    ("a", "[]a]*", true),
    ("b", "[]a]*", false),
    ("`", "[]a]*", false),
    ("-", "[]a]*", false),
    ("", "[]a]*", false),
    ("]", "*[]a]", true),
    ("a", "*[]a]", true),
    ("b", "*[]a]", false),
    ("`", "*[]a]", false),
    ("-", "*[]a]", false),
    ("", "*[]a]", false),
    ("]", "[]a][!b]", false),
    ("a", "[]a][!b]", false),
    ("b", "[]a][!b]", false),
    ("`", "[]a][!b]", false),
    ("-", "[]a][!b]", false),
    ("", "[]a][!b]", false),
    ("]a", "[]a]*", true),
    ("ba", "[]a]*", false),
    ("a]", "*[]a]", true),
    ("ab", "*[]a]", false),
    ("]c", "[]a][!b]", true),
    ("]b", "[]a][!b]", false),
    ("x]", "?[]a]", true),
    ("[]", "[]", true),
    ("[]", "[[]]", true),
    ("]]", "[]]]", true),
    ("]x", "[]]]", false),
    ("c", "[]a-c]", true),
    ("^", "[]-a]", true),
    ("_", "[]-a]", true),
    ("!", "[!]a]", true),
    ("[", "[[]", true),
    -- Retry 2 extension (57 rows, Python fnmatchcase): newline and
    -- control names vs ?/* /class, `**` and `./` literal (no pathlib
    -- semantics), [A-z] gap, non-ASCII range, POSIX-looking classes
    -- as ordinary classes, astral range, reversed range, [^..]
    -- literal caret, composed vs decomposed accents.
    ("\n", "?", true),
    ("\r", "?", true),
    ("\x00", "?", true),
    ("a\nb", "a*b", true),
    ("\n\n", "*", true),
    ("\n", "[!a]", true),
    ("\n", "[\n]", true),
    ("a", "[\n]", false),
    ("x", "**/x", false),
    ("/x", "**/x", true),
    ("a/x", "**/x", true),
    ("a/b", "a/**/b", false),
    ("a//b", "a/**/b", true),
    ("ab", "a**b", true),
    ("", "**", true),
    ("a/b/c", "**", true),
    ("./a", "a", false),
    ("./a", "./a", true),
    ("./a", "*a", true),
    ("a", "./a", false),
    ("../a", "../a", true),
    ("a/./b", "a/b", false),
    ("a/./b", "a/*/b", true),
    ("]", "[A-z]", true),
    ("[", "[A-z]", true),
    ("\\", "[A-z]", true),
    ("^", "[A-z]", true),
    ("_", "[A-z]", true),
    ("`", "[A-z]", true),
    ("{", "[A-z]", false),
    ("@", "[A-z]", false),
    ("é", "[à-ÿ]", true),
    ("à", "[à-ÿ]", true),
    ("ÿ", "[à-ÿ]", true),
    ("Ā", "[à-ÿ]", false),
    ("é", "[!à-ÿ]", false),
    ("Ā", "[!à-ÿ]", true),
    ("a", "[[:alpha:]]", false),
    ("a]", "[[:alpha:]]", true),
    (":]", "[[:alpha:]]", true),
    ("b]", "[[:alpha:]]", false),
    ("5]", "[[:digit:]]", false),
    (":]", "[[:digit:]]", true),
    ("😁", "[😀-😃]", true),
    ("😄", "[😀-😃]", false),
    ("a", "[z-a]", false),
    ("\n", "[!z-a]", true),
    ("", "[!z-a]", false),
    ("^", "[^a]", true),
    ("a", "[^a]", true),
    ("b", "[^a]", false),
    ("e\u0301", "é", false),
    ("é", "e\u0301", false),
    ("e\u0301", "??", true),
    ("\n", "**", true),
    ("a\n", "a?", true),
    ("\ta", "?a", true),
  ]

set_option maxRecDepth 8192 in
theorem sharedGlobVectors_ok :
    (sharedGlobVectors.all fun v => glob v.2.1.toList v.1.toList == v.2.2)
      = true := by
  simp [sharedGlobVectors, glob, tokenize, tokenizeF, parseClass,
    collectClass, collectClass_close, matchToks, classContains, suffixes]

set_option maxRecDepth 8192 in
theorem sharedGlobVectors_length : sharedGlobVectors.length = 169 := by
  simp [sharedGlobVectors]

-- Executable cross-check evidence in the compile log (the theorem
-- above is the proof; these #evals show the model actually runs).
#eval sharedGlobVectors.all fun v => glob v.2.1.toList v.1.toList == v.2.2
#eval (glob "[]a]".toList "]".toList, glob "[]-a]".toList "`".toList)

/-! ## ABB-06 / ABB-07 / ABB-08 — json model, canonical encode/decode -/

/-- Decimal digits of a natural, most significant first. -/
def digitsList : Nat → List Nat
  | n => if n < 10 then [n] else digitsList (n / 10) ++ [n % 10]
termination_by n => n
decreasing_by omega

theorem digitsList_length_pos (n : Nat) : 0 < (digitsList n).length := by
  rw [digitsList]
  split <;> simp

theorem digitsList_all_lt10 :
    ∀ (n d : Nat), d ∈ digitsList n → d < 10 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro d hd
    rw [digitsList] at hd
    split at hd
    · simp at hd; omega
    · simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | hd
      · exact ih (n / 10) (by omega) d hd
      · omega

/-- A canonical digit list starts with 0 only for 0 itself, alone:
    encoded integers never have a leading zero. -/
theorem digitsList_zero_head :
    ∀ (n : Nat) (ds : List Nat), digitsList n = 0 :: ds → ds = [] ∧ n = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro ds h
    by_cases hn : n < 10
    · rw [digitsList] at h
      simp [hn] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
    · have heq : digitsList n = digitsList (n / 10) ++ [n % 10] := by
        rw [digitsList, ite_eq_right hn]
      rw [heq] at h
      cases hd : digitsList (n / 10) with
      | nil =>
        have hpos := digitsList_length_pos (n / 10)
        rw [hd] at hpos
        simp at hpos
      | cons a as =>
        rw [hd] at h
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, -⟩ := h
        have hrec := ih (n / 10) (by omega) as hd
        omega

/-- ABB-08: folding the digit list back reconstructs the number. -/
theorem foldl_digitsList :
    ∀ (n init : Nat),
      (digitsList n).foldl (fun a d => a * 10 + d) init
        = init * 10 ^ (digitsList n).length + n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro init
    by_cases h : n < 10
    · rw [digitsList]
      simp [h]
    · have heq : digitsList n = digitsList (n / 10) ++ [n % 10] := by
        rw [digitsList, ite_eq_right h]
      rw [heq, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_cons, List.length_nil]
      rw [ih (n / 10) (by omega) init, Nat.pow_succ]
      have hn : n = (n / 10) * 10 + n % 10 := by omega
      rw [Nat.add_mul, Nat.mul_assoc]
      omega

def digitChar : Nat → Char
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | 9 => '9'
  | _ => '0'

theorem digitChar_spec (d : Nat) (h : d < 10) :
    48 ≤ (digitChar d).toNat ∧ (digitChar d).toNat ≤ 57 ∧
    (digitChar d).toNat - 48 = d := by
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨
      d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

def isDigit (c : Char) : Bool := 48 ≤ c.toNat && c.toNat ≤ 57

def digitVal (c : Char) : Nat := c.toNat - 48

def digitsChars (n : Nat) : List Char := (digitsList n).map digitChar

theorem digitsChars_length_pos (n : Nat) : 0 < (digitsChars n).length := by
  unfold digitsChars
  simp [digitsList_length_pos n]

def encodeInt (i : Int) : List Char :=
  if i < 0 then '-' :: digitsChars i.natAbs else digitsChars i.natAbs

theorem encodeInt_neg (i : Int) (h : i < 0) :
    encodeInt i = '-' :: digitsChars i.natAbs := by
  unfold encodeInt; simp [h]

theorem encodeInt_nonneg (i : Int) (h : 0 ≤ i) :
    encodeInt i = digitsChars i.natAbs := by
  unfold encodeInt; simp [show ¬ i < 0 by omega]

/-- Refutation (json numbers): zero has no negative rendering. -/
theorem refute_json_neg_zero : encodeInt 0 ≠ ['-', '0'] := by
  simp [encodeInt, digitsChars, digitsList, digitChar]

inductive JVal where
  | null
  | bool (b : Bool)
  | int (i : Int)
  | str (cs : List Char)
  | list (vs : List JVal)
  | obj (ps : List (List Char × JVal))
mutual
def JVal.depth : JVal → Nat
  | .null => 0
  | .bool _ => 0
  | .int _ => 0
  | .str _ => 0
  | .list vs => 1 + depthList vs
  | .obj ps => 1 + depthPairs ps
def depthList : List JVal → Nat
  | [] => 0
  | v :: vs => max v.depth (depthList vs)
def depthPairs : List (List Char × JVal) → Nat
  | [] => 0
  | (_, v) :: ps => max v.depth (depthPairs ps)
end

mutual
/-- Structural measure for induction (nested inductive: no `induction`). -/
def JVal.measure : JVal → Nat
  | .null => 1
  | .bool _ => 1
  | .int _ => 1
  | .str _ => 1
  | .list vs => 1 + measureList vs
  | .obj ps => 1 + measurePairs ps
def measureList : List JVal → Nat
  | [] => 0
  | v :: vs => v.measure + measureList vs + 1
def measurePairs : List (List Char × JVal) → Nat
  | [] => 0
  | (_, v) :: ps => v.measure + measurePairs ps + 1
end

theorem measureList_lt_of_mem {x : JVal} {vs : List JVal} (h : x ∈ vs) :
    x.measure < measureList vs + 1 := by
  induction vs with
  | nil => simp at h
  | cons v vs ih =>
    simp only [measureList]
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · omega
    · have := ih h
      omega

theorem measurePairs_lt_of_mem {q : List Char × JVal}
    {ps : List (List Char × JVal)} (h : q ∈ ps) :
    q.2.measure < measurePairs ps + 1 := by
  induction ps with
  | nil => simp at h
  | cons p ps ih =>
    obtain ⟨k, v⟩ := p
    simp only [measurePairs]
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · show v.measure < v.measure + measurePairs ps + 1 + 1
      omega
    · have := ih h
      omega

/-- n nested arrays around an empty array: depth n + 1. -/
def nest : Nat → JVal
  | 0 => .list []
  | n + 1 => .list [nest n]

theorem depth_nest (n : Nat) : (nest n).depth = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [nest, JVal.depth, depthList, ih]; omega

def acceptDepth (v : JVal) : Bool := decide (v.depth ≤ 128)

theorem acceptDepth_nest127 : acceptDepth (nest 127) = true := by
  simp [acceptDepth, depth_nest]

/-- Refutation (json): depth 129 is refused (ABB-06 cap). -/
theorem refute_json_depth129 : acceptDepth (nest 128) = false := by
  simp [acceptDepth, depth_nest]

def escapeChars (cs : List Char) : List Char :=
  cs.flatMap fun c =>
    if c = '"' then ['\\', '"']
    else if c = '\\' then ['\\', '\\']
    else if c = '\n' then ['\\', 'n']
    else if c = '\r' then ['\\', 'r']
    else if c = '\t' then ['\\', 't']
    else [c]

mutual
/-- Canonical encoding: no whitespace, object order as stored. -/
def encode : JVal → List Char
  | .null => ['n', 'u', 'l', 'l']
  | .bool true => ['t', 'r', 'u', 'e']
  | .bool false => ['f', 'a', 'l', 's', 'e']
  | .int i => encodeInt i
  | .str cs => '"' :: escapeChars cs ++ ['"']
  | .list vs => '[' :: encodeItems vs ++ [']']
  | .obj ps => '{' :: encodePairs ps ++ ['}']
def encodeItems : List JVal → List Char
  | [] => []
  | [v] => encode v
  | v :: w :: vs => encode v ++ ',' :: encodeItems (w :: vs)
def encodePairs : List (List Char × JVal) → List Char
  | [] => []
  | [(k, v)] => '"' :: escapeChars k ++ '"' :: ':' :: encode v
  | (k, v) :: p :: ps =>
      ('"' :: escapeChars k ++ '"' :: ':' :: encode v) ++
        ',' :: encodePairs (p :: ps)
end

theorem encode_length_pos (v : JVal) : 0 < (encode v).length := by
  cases v with
  | null => simp [encode]
  | bool b => cases b <;> simp [encode]
  | int i =>
    simp only [encode]
    unfold encodeInt
    split
    · simp
    · exact digitsChars_length_pos _
  | str cs => simp [encode]
  | list vs => simp [encode]
  | obj ps => simp [encode]

def parseStringChars : List Char → Option (List Char × List Char)
  | [] => none
  | '"' :: rest => some ([], rest)
  | '\\' :: e :: rest =>
      (if e = '"' then some '"'
       else if e = '\\' then some '\\'
       else if e = '/' then some '/'
       else if e = 'n' then some '\n'
       else if e = 'r' then some '\r'
       else if e = 't' then some '\t'
       else if e = 'b' then some (Char.ofNat 8)
       else if e = 'f' then some (Char.ofNat 12)
       else none).bind fun c =>
        (parseStringChars rest).map fun x => (c :: x.1, x.2)
  | c :: rest => (parseStringChars rest).map fun x => (c :: x.1, x.2)

theorem parseStringChars_escape :
    ∀ (cs rest : List Char),
      parseStringChars (escapeChars cs ++ '"' :: rest) = some (cs, rest) := by
  intro cs
  induction cs with
  | nil => intro rest; simp [escapeChars, parseStringChars]
  | cons c cs ih =>
    intro rest
    have hesc : escapeChars (c :: cs)
        = (if c = '"' then ['\\', '"']
           else if c = '\\' then ['\\', '\\']
           else if c = '\n' then ['\\', 'n']
           else if c = '\r' then ['\\', 'r']
           else if c = '\t' then ['\\', 't']
           else [c]) ++ escapeChars cs := rfl
    rw [hesc]
    by_cases h1 : c = '"'
    · subst h1
      simp only [ite_true, List.cons_append, List.nil_append]
      show parseStringChars ('\\' :: '"' :: (escapeChars cs ++ '"' :: rest))
          = _
      simp [parseStringChars, ih rest]
    · by_cases h2 : c = '\\'
      · subst h2
        simp only [h1, ite_false, ite_true, List.cons_append, List.nil_append]
        show parseStringChars ('\\' :: '\\' :: (escapeChars cs ++ '"' :: rest))
            = _
        simp [parseStringChars, ih rest]
      · by_cases h3 : c = '\n'
        · subst h3
          simp only [h1, h2, ite_false, ite_true, List.cons_append,
            List.nil_append]
          show parseStringChars ('\\' :: 'n' :: (escapeChars cs ++ '"' :: rest))
              = _
          simp [parseStringChars, ih rest]
        · by_cases h4 : c = '\r'
          · subst h4
            simp only [h1, h2, h3, ite_false, ite_true, List.cons_append,
              List.nil_append]
            show parseStringChars
                ('\\' :: 'r' :: (escapeChars cs ++ '"' :: rest)) = _
            simp [parseStringChars, ih rest]
          · by_cases h5 : c = '\t'
            · subst h5
              simp only [h1, h2, h3, h4, ite_false, ite_true, List.cons_append,
                List.nil_append]
              show parseStringChars
                  ('\\' :: 't' :: (escapeChars cs ++ '"' :: rest)) = _
              simp [parseStringChars, ih rest]
            · simp only [h1, h2, h3, h4, h5, ite_false, List.cons_append,
                List.nil_append]
              show parseStringChars (c :: (escapeChars cs ++ '"' :: rest)) = _
              simp [parseStringChars, h2, ih rest]

def parseDigits : Nat → List Char → Nat × List Char
  | acc, [] => (acc, [])
  | acc, c :: rest =>
      if isDigit c then parseDigits (acc * 10 + digitVal c) rest
      else (acc, c :: rest)

theorem parseDigits_digits :
    ∀ (ds : List Nat) (acc : Nat) (rest : List Char),
      (∀ d ∈ ds, d < 10) →
      (rest = [] ∨ ∃ c r, rest = c :: r ∧ isDigit c = false) →
      parseDigits acc ((ds.map digitChar) ++ rest)
        = (ds.foldl (fun a d => a * 10 + d) acc, rest) := by
  intro ds
  induction ds with
  | nil =>
    intro acc rest _ hrest
    rcases hrest with rfl | ⟨c, r, rfl, hc⟩
    · rfl
    · simp [parseDigits, hc]
  | cons d ds ih =>
    intro acc rest hd hrest
    have hd10 : d < 10 := hd d (by simp)
    have hds : ∀ x ∈ ds, x < 10 := fun x hx => hd x (by simp [hx])
    have hspec := digitChar_spec d hd10
    have hdig : isDigit (digitChar d) = true := by
      unfold isDigit
      simp [hspec.1, hspec.2.1]
    have hval : digitVal (digitChar d) = d := hspec.2.2
    simp only [List.map_cons, List.cons_append]
    unfold parseDigits
    rw [ite_eq_left hdig, hval]
    exact ih (acc * 10 + d) rest hds hrest

theorem parseDigits_digitsChars (n : Nat) (rest : List Char)
    (hrest : rest = [] ∨ ∃ c r, rest = c :: r ∧ isDigit c = false) :
    parseDigits 0 (digitsChars n ++ rest) = (n, rest) := by
  unfold digitsChars
  rw [parseDigits_digits _ _ _ (fun d hd => digitsList_all_lt10 n d hd) hrest,
    foldl_digitsList]
  simp

def expectLit : List Char → List Char → Option (List Char)
  | [], rest => some rest
  | c :: cs, d :: rest => if c = d then expectLit cs rest else none
  | _ :: _, [] => none

theorem expectLit_append (cs rest : List Char) :
    expectLit cs (cs ++ rest) = some rest := by
  induction cs generalizing rest with
  | nil => rfl
  | cons c cs ih => simp [expectLit, ih]

/-- Leading-zero number token: `0` immediately followed by another digit
    (`01`, `-01`, nested or not) is outside the JSON number grammar, as
    shipped `json::parse` and Python reject it. -/
def leadingZero (c : Char) (rest : List Char) : Bool :=
  (c == '0') && match rest with
    | e :: _ => isDigit e
    | [] => false

mutual
/-- Canonical-subset decoder with fuel. Depth cap is applied in `decode`. -/
def parseValueF : Nat → List Char → Option (JVal × List Char)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, c :: rest =>
      if c = 'n' then (expectLit ['u', 'l', 'l'] rest).map fun r => (.null, r)
      else if c = 't' then
        (expectLit ['r', 'u', 'e'] rest).map fun r => (.bool true, r)
      else if c = 'f' then
        (expectLit ['a', 'l', 's', 'e'] rest).map fun r => (.bool false, r)
      else if c = '"' then
        (parseStringChars rest).map fun x => (.str x.1, x.2)
      else if c = '[' then
        match rest with
        | ']' :: r => some (.list [], r)
        | _ => (parseItemsF fuel rest).map fun x => (.list x.1, x.2)
      else if c = '{' then
        match rest with
        | '}' :: r => some (.obj [], r)
        | _ => (parsePairsF fuel rest).map fun x => (.obj x.1, x.2)
      else if c = '-' then
        match rest with
        | d :: r =>
            if isDigit d && !leadingZero d r then
              let x := parseDigits (digitVal d) r
              some (.int (-(x.1 : Int)), x.2)
            else none
        | [] => none
      else if isDigit c && !leadingZero c rest then
        let x := parseDigits (digitVal c) rest
        some (.int (x.1 : Int), x.2)
      else none
def parseItemsF : Nat → List Char → Option (List JVal × List Char)
  | 0, _ => none
  | fuel + 1, cs =>
      match parseValueF fuel cs with
      | some (v, ',' :: rest) =>
          (parseItemsF fuel rest).map fun x => (v :: x.1, x.2)
      | some (v, ']' :: rest) => some ([v], rest)
      | _ => none
def parsePairsF : Nat → List Char →
    Option (List (List Char × JVal) × List Char)
  | 0, _ => none
  | fuel + 1, '"' :: rest =>
      match parseStringChars rest with
      | some (k, ':' :: rest) =>
          match parseValueF fuel rest with
          | some (v, ',' :: rest) =>
              (parsePairsF fuel rest).map fun x => ((k, v) :: x.1, x.2)
          | some (v, '}' :: rest) => some ([(k, v)], rest)
          | _ => none
      | _ => none
  | _ + 1, _ => none
end

/-- Full decoder on the canonical subset: exact consumption + depth cap. -/
def decode (cs : List Char) : Option JVal :=
  match parseValueF (cs.length + 1) cs with
  | some (v, []) => if v.depth ≤ 128 then some v else none
  | _ => none

theorem parseValueF_zero (cs : List Char) : parseValueF 0 cs = none := rfl

/-- Refutation (json): NaN is outside the canonical subset decoder.
    (Rust parse/dumps accept and render NaN per the Python json rule;
    that path is differential-tested in Rust, ABB-08.) -/
theorem refute_json_nan_decode : decode ['N', 'a', 'N'] = none := by
  simp [decode, parseValueF, isDigit]

/-- Refutation (json): a trailing comma is not accepted. -/
theorem refute_json_trailing_comma :
    decode ['[', '1', ',', ']'] = none := by
  simp [decode, parseValueF, parseItemsF, parseDigits, leadingZero, isDigit,
    digitVal]

/-- Refutation (json, red re-attack 2026-12-28): JSON5 forms are
    rejected — comments, single-quoted strings, signed NaN — as
    shipped Rust/Python reject them (Rust differential ABB-06
    covers the full JSON5 class; the Lean decoder is the declared
    canonical subset and rejects these too). -/
theorem refute_json_json5 :
    decode "//c\n1".toList = none ∧
    decode "'a'".toList = none ∧
    decode "-NaN".toList = none ∧
    decode "+Infinity".toList = none ∧
    decode "{'a':1}".toList = none := by
  simp [decode, parseValueF, parsePairsF, isDigit, leadingZero]

/-- Spec decision (ABB-07, red N-J2): sort_keys order is codepoint
    order, NOT UTF-16 code-unit order. U+E000 sorts before the
    astral U+1F600 by codepoint, although its UTF-16 lead surrogate
    0xD83D would sort before U+E000. The shipped ordering is bound
    by Python known answers in Rust; this pins the decision. -/
theorem refute_utf16_sort_order :
    0xE000 < 0x1F600 ∧ 0xD83D < 0xE000 ∧ 0xFFFF < 0x10000 := by
  omega

/-- ensure_ascii escape threshold (ABB-07, red N-J9): a codepoint
    is escaped iff it is a control (< 0x20) or above 0x7E — so DEL
    0x7F and U+2028/U+2029 ARE escaped, `~` 0x7E is raw. -/
def escapeAsciiCp (cp : Nat) : Bool := decide (cp < 0x20 ∨ cp > 0x7E)

theorem escapeAsciiCp_boundaries :
    escapeAsciiCp 0x1F = true ∧ escapeAsciiCp 0x20 = false ∧
    escapeAsciiCp 0x7E = false ∧ escapeAsciiCp 0x7F = true ∧
    escapeAsciiCp 0x2028 = true ∧ escapeAsciiCp 0x2029 = true ∧
    escapeAsciiCp 0x00 = true := by
  decide

/-- Indent rendering (ABB-07, red N-J3/N-J4): spaces at a level are
    width × level for EVERY width; width 0 means line breaks with
    no spaces, not "no indent". Shipped widths 0,1,2,3,4,8,16 are
    differential-bound in Rust against a width-parameter oracle
    and Python known answers. -/
def indentSpaces (width level : Nat) : Nat := width * level

theorem indentSpaces_width (width level : Nat) :
    indentSpaces width level = width * level ∧
    indentSpaces 0 level = 0 ∧
    indentSpaces width 0 = 0 := by
  simp [indentSpaces]

/-- Refutation (json, blind review 2026-12-28): leading-zero numbers are
    rejected, at top level, negated, and nested — while plain `0`, `-0`
    and `10` still decode. Pre-repair Lean `decode ['0', '1']` was `some`. -/
theorem refute_json_leading_zero :
    decode ['0', '1'] = none ∧
    decode ['-', '0', '1'] = none ∧
    decode ['[', '0', '1', ']'] = none ∧
    decode ['0'] = some (.int 0) ∧
    decode ['-', '0'] = some (.int 0) ∧
    decode ['1', '0'] = some (.int 10) := by
  simp [decode, parseValueF, parseItemsF, parseDigits, leadingZero,
    isDigit, digitVal, JVal.depth]

/-- ABB-06 characterization: any `0` followed by a digit, with any tail,
    is rejected by the decoder. -/
theorem decode_leading_zero (e : Char) (he : isDigit e = true)
    (rest : List Char) :
    decode ('0' :: e :: rest) = none := by
  have he' : 48 ≤ e.toNat ∧ e.toNat ≤ 57 := by simpa [isDigit] using he
  simp [decode, parseValueF, leadingZero, isDigit, he'.1, he'.2]

theorem decode_neg_leading_zero (e : Char) (he : isDigit e = true)
    (rest : List Char) :
    decode ('-' :: '0' :: e :: rest) = none := by
  have he' : 48 ≤ e.toNat ∧ e.toNat ≤ 57 := by simpa [isDigit] using he
  simp [decode, parseValueF, leadingZero, isDigit, he'.1, he'.2]

#eval ((decode "01".toList).isNone, (decode "-01".toList).isNone,
  (decode "10".toList).isSome, (decode "-0".toList).isSome)

/-- Rest shapes that can follow a value inside a container or at top level. -/
def RestOk (rest : List Char) : Prop :=
  rest = [] ∨ ∃ c r, rest = c :: r ∧ (c = ',' ∨ c = ']' ∨ c = '}')

theorem restOk_digit_free {rest : List Char} (h : RestOk rest) :
    rest = [] ∨ ∃ c r, rest = c :: r ∧ isDigit c = false := by
  rcases h with rfl | ⟨c, r, rfl, hc⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨c, r, rfl, ?_⟩
    rcases hc with rfl | rfl | rfl <;> rfl

/-- Encoded integers never trip the leading-zero guard: either the digit
    list is a singleton followed by a non-digit rest, or its head is
    nonzero (`digitsList_zero_head`). This keeps `decode_encode` true
    under the guard. -/
theorem leadingZero_digitChar_digits {n d : Nat} {ds : List Nat}
    {rest : List Char} (hd : digitsList n = d :: ds) (hrest : RestOk rest) :
    leadingZero (digitChar d) ((ds.map digitChar) ++ rest) = false := by
  cases ds with
  | nil =>
    unfold leadingZero
    rcases restOk_digit_free hrest with rfl | ⟨c, r, rfl, hc⟩
    · simp
    · simp [hc]
  | cons e es =>
    have hd0 : d ≠ 0 := by
      intro h
      subst h
      have hnil := (digitsList_zero_head n (e :: es) hd).1
      simp at hnil
    have hd10 : d < 10 :=
      digitsList_all_lt10 n d (by rw [hd]; simp)
    have hspec := digitChar_spec d hd10
    have hchar : digitChar d ≠ '0' := by
      intro h
      apply hd0
      rw [h] at hspec
      simp at hspec
      omega
    unfold leadingZero
    simp [hchar]

theorem encode_head_ne_close (v : JVal) (c : Char) (cs : List Char)
    (h : encode v = c :: cs) : c ≠ ']' ∧ c ≠ '}' := by
  cases v with
  | null =>
    simp only [encode, List.cons.injEq] at h
    obtain ⟨rfl, _⟩ := h
    exact ⟨by decide, by decide⟩
  | bool b =>
    cases b <;> simp only [encode, List.cons.injEq] at h <;>
      obtain ⟨rfl, _⟩ := h <;> exact ⟨by decide, by decide⟩
  | int i =>
    simp only [encode] at h
    unfold encodeInt at h
    split at h
    · simp only [List.cons.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact ⟨by decide, by decide⟩
    · cases hd : digitsList i.natAbs with
      | nil =>
        have := digitsList_length_pos i.natAbs
        rw [hd] at this; simp at this
      | cons d ds =>
        have hd10 : d < 10 := digitsList_all_lt10 i.natAbs d (by rw [hd]; simp)
        have hspec := digitChar_spec d hd10
        simp [digitsChars, hd] at h
        obtain ⟨rfl, _⟩ := h
        constructor <;> intro hc <;> rw [hc] at hspec <;> simp at hspec
  | str cs' =>
    simp only [encode] at h
    obtain ⟨rfl, _⟩ := h
    exact ⟨by decide, by decide⟩
  | list vs =>
    simp only [encode] at h
    obtain ⟨rfl, _⟩ := h
    exact ⟨by decide, by decide⟩
  | obj ps =>
    simp only [encode] at h
    obtain ⟨rfl, _⟩ := h
    exact ⟨by decide, by decide⟩

theorem encodeItems_length_pos {vs : List JVal} (h : vs ≠ []) :
    0 < (encodeItems vs).length := by
  cases vs with
  | nil => exact absurd rfl h
  | cons v vs =>
    cases vs with
    | nil => simp [encodeItems, encode_length_pos v]
    | cons w vs =>
      have hv := encode_length_pos v
      simp only [encodeItems, List.length_append, List.length_cons]
      omega

theorem encodeItems_head_ne {vs : List JVal} (h : vs ≠ []) :
    ∃ c cs, encodeItems vs = c :: cs ∧ c ≠ ']' := by
  cases vs with
  | nil => exact absurd rfl h
  | cons v vs =>
    cases henc : encode v with
    | nil =>
      have := encode_length_pos v
      rw [henc] at this; simp at this
    | cons c cs =>
      have hc := (encode_head_ne_close v c cs henc).1
      cases vs with
      | nil => exact ⟨c, cs, by simp [encodeItems, henc], hc⟩
      | cons w vs =>
        exact ⟨c, cs ++ ',' :: encodeItems (w :: vs),
          by simp [encodeItems, henc], hc⟩

theorem encodePairs_length_pos {ps : List (List Char × JVal)} (h : ps ≠ []) :
    0 < (encodePairs ps).length := by
  cases ps with
  | nil => exact absurd rfl h
  | cons p ps =>
    obtain ⟨k, v⟩ := p
    cases ps with
    | nil => simp [encodePairs]
    | cons p ps => simp [encodePairs, List.length_append]

theorem parseItemsF_encode :
    ∀ (vs : List JVal), vs ≠ [] →
      (∀ v ∈ vs, ∀ (fuel : Nat) (rest : List Char),
        (encode v).length < fuel → RestOk rest →
        parseValueF fuel (encode v ++ rest) = some (v, rest)) →
      ∀ (fuel : Nat) (rest : List Char),
        (encodeItems vs).length + 1 < fuel → RestOk rest →
        parseItemsF fuel (encodeItems vs ++ ']' :: rest) = some (vs, rest) := by
  intro vs
  induction vs with
  | nil => intro h; exact absurd rfl h
  | cons v vs ih =>
    intro _ hIH fuel rest hlen hrest
    cases fuel with
    | zero => simp at hlen
    | succ f =>
      cases vs with
      | nil =>
        have hv := hIH v (by simp) f (']' :: rest)
          (by simp [encodeItems] at hlen; omega)
          (Or.inr ⟨']', rest, rfl, Or.inr (Or.inl rfl)⟩)
        simp only [encodeItems]
        show parseItemsF (f + 1) (encode v ++ ']' :: rest) = _
        simp only [parseItemsF, hv]
      | cons w vs =>
        have hitems_pos := encodeItems_length_pos (vs := w :: vs) (by simp)
        have hv_len : (encode v).length < f := by
          simp [encodeItems, List.length_append] at hlen
          omega
        have hv := hIH v (by simp) f
          (',' :: (encodeItems (w :: vs) ++ ']' :: rest)) hv_len
          (Or.inr ⟨',', _, rfl, Or.inl rfl⟩)
        have htail := ih (by simp)
          (fun x hx => hIH x (by simp [hx])) f rest
          (by
            simp [encodeItems, List.length_append] at hlen
            have := encode_length_pos v
            omega) hrest
        have hinput : encodeItems (v :: w :: vs) ++ ']' :: rest
            = encode v ++ ',' :: (encodeItems (w :: vs) ++ ']' :: rest) := by
          simp [encodeItems, List.append_assoc]
        rw [hinput]
        simp only [parseItemsF, hv, htail]
        rfl

theorem parsePairsF_encode :
    ∀ (ps : List (List Char × JVal)), ps ≠ [] →
      (∀ p ∈ ps, ∀ (fuel : Nat) (rest : List Char),
        (encode p.2).length < fuel → RestOk rest →
        parseValueF fuel (encode p.2 ++ rest) = some (p.2, rest)) →
      ∀ (fuel : Nat) (rest : List Char),
        (encodePairs ps).length + 1 < fuel → RestOk rest →
        parsePairsF fuel (encodePairs ps ++ '}' :: rest) = some (ps, rest) := by
  intro ps
  induction ps with
  | nil => intro h; exact absurd rfl h
  | cons p ps ih =>
    obtain ⟨k, v⟩ := p
    intro _ hIH fuel rest hlen hrest
    cases fuel with
    | zero => simp at hlen
    | succ f =>
      cases ps with
      | nil =>
        have hv := hIH (k, v) (by simp) f ('}' :: rest)
          (by
            show (encode v).length < f
            simp [encodePairs, List.length_append, List.length_cons] at hlen
            omega)
          (Or.inr ⟨'}', rest, rfl, Or.inr (Or.inr rfl)⟩)
        have hinput : encodePairs [(k, v)] ++ '}' :: rest
            = '"' :: (escapeChars k ++ '"' :: ':' ::
                (encode v ++ '}' :: rest)) := by
          simp [encodePairs, List.append_assoc]
        rw [hinput]
        simp [parsePairsF, parseStringChars_escape, hv]
      | cons p ps =>
        have hv := hIH (k, v) (by simp) f
          (',' :: (encodePairs (p :: ps) ++ '}' :: rest))
          (by
            show (encode v).length < f
            simp [encodePairs, List.length_append, List.length_cons] at hlen
            have := encodePairs_length_pos (ps := p :: ps) (by simp)
            omega)
          (Or.inr ⟨',', _, rfl, Or.inl rfl⟩)
        have htail := ih (by simp)
          (fun x hx => hIH x (by simp [hx])) f rest
          (by
            simp [encodePairs, List.length_append, List.length_cons] at hlen
            have := encode_length_pos v
            omega) hrest
        have hinput : encodePairs ((k, v) :: p :: ps) ++ '}' :: rest
            = '"' :: (escapeChars k ++ '"' :: ':' ::
                (encode v ++ ',' ::
                  (encodePairs (p :: ps) ++ '}' :: rest))) := by
          simp [encodePairs, List.append_assoc]
        rw [hinput]
        simp [parsePairsF, parseStringChars_escape, hv, htail]

theorem parseValueF_encode_aux :
    ∀ (sz : Nat) (v : JVal), v.measure ≤ sz →
      ∀ (fuel : Nat) (rest : List Char),
        (encode v).length < fuel → RestOk rest →
        parseValueF fuel (encode v ++ rest) = some (v, rest) := by
  intro sz
  induction sz with
  | zero =>
    intro v hsz fuel rest _ _
    exfalso
    have hpos : 0 < v.measure := by cases v <;> simp only [JVal.measure] <;> omega
    omega
  | succ sz ih =>
    intro v hsz fuel rest hlen hrest
    cases fuel with
    | zero => simp at hlen
    | succ f =>
      cases v with
      | null => simp [encode, parseValueF, expectLit]
      | bool b => cases b <;> simp [encode, parseValueF, expectLit]
      | str cs =>
        have hinput : encode (.str cs) ++ rest
            = '"' :: (escapeChars cs ++ '"' :: rest) := by
          simp [encode, List.append_assoc]
        rw [hinput]
        simp [parseValueF, parseStringChars_escape]
      | int i =>
        by_cases hi : i < 0
        · cases hd : digitsList i.natAbs with
          | nil =>
            have := digitsList_length_pos i.natAbs
            rw [hd] at this; simp at this
          | cons d ds =>
            have hd10 : d < 10 :=
              digitsList_all_lt10 i.natAbs d (by rw [hd]; simp)
            have hspec := digitChar_spec d hd10
            have hdig : isDigit (digitChar d) = true := by
              unfold isDigit; simp [hspec.1, hspec.2.1]
            have hval : digitVal (digitChar d) = d := hspec.2.2
            have hfold : ds.foldl (fun a x => a * 10 + x) d = i.natAbs := by
              have h := foldl_digitsList i.natAbs 0
              rw [hd] at h
              simp at h
              omega
            have hcast : (-(i.natAbs : Int)) = i := by omega
            have hguard : (isDigit (digitChar d)
                && !leadingZero (digitChar d)
                  ((ds.map digitChar) ++ rest)) = true := by
              simp [hdig, leadingZero_digitChar_digits hd hrest]
            have hinput : encode (.int i) ++ rest
                = '-' :: digitChar d :: ((ds.map digitChar) ++ rest) := by
              simp [encode, encodeInt_neg i hi, digitsChars, hd]
            rw [hinput]
            simp only [parseValueF, show ¬ ('-' : Char) = 'n' by decide,
              show ¬ ('-' : Char) = 't' by decide,
              show ¬ ('-' : Char) = 'f' by decide,
              show ¬ ('-' : Char) = '"' by decide,
              show ¬ ('-' : Char) = '[' by decide,
              show ¬ ('-' : Char) = '{' by decide,
              ite_false, ite_true, hguard, hval,
              parseDigits_digits ds d rest
                (fun x hx => digitsList_all_lt10 i.natAbs x
                  (by rw [hd]; simp [hx]))
                (restOk_digit_free hrest), hfold, hcast]
        · have hi' : 0 ≤ i := by omega
          cases hd : digitsList i.natAbs with
          | nil =>
            have := digitsList_length_pos i.natAbs
            rw [hd] at this; simp at this
          | cons d ds =>
            have hd10 : d < 10 :=
              digitsList_all_lt10 i.natAbs d (by rw [hd]; simp)
            have hspec := digitChar_spec d hd10
            have hdig : isDigit (digitChar d) = true := by
              unfold isDigit; simp [hspec.1, hspec.2.1]
            have hval : digitVal (digitChar d) = d := hspec.2.2
            have hfold : ds.foldl (fun a x => a * 10 + x) d = i.natAbs := by
              have h := foldl_digitsList i.natAbs 0
              rw [hd] at h
              simp at h
              omega
            have hcast : ((i.natAbs : Int)) = i := by omega
            have hguard : (isDigit (digitChar d)
                && !leadingZero (digitChar d)
                  ((ds.map digitChar) ++ rest)) = true := by
              simp [hdig, leadingZero_digitChar_digits hd hrest]
            have hne : digitChar d ≠ 'n' ∧ digitChar d ≠ 't' ∧
                digitChar d ≠ 'f' ∧ digitChar d ≠ '"' ∧
                digitChar d ≠ '[' ∧ digitChar d ≠ '{' ∧
                digitChar d ≠ '-' := by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                intro hc <;> rw [hc] at hspec <;> simp at hspec
            have hinput : encode (.int i) ++ rest
                = digitChar d :: ((ds.map digitChar) ++ rest) := by
              simp [encode, encodeInt_nonneg i hi', digitsChars, hd]
            rw [hinput]
            simp only [parseValueF, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1,
              hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2,
              ite_false, ite_true, hguard, hval,
              parseDigits_digits ds d rest
                (fun x hx => digitsList_all_lt10 i.natAbs x
                  (by rw [hd]; simp [hx]))
                (restOk_digit_free hrest), hfold, hcast]
      | list vs =>
        cases vs with
        | nil =>
          cases f with
          | zero => simp [encode, encodeItems] at hlen
          | succ f => simp [encode, encodeItems, parseValueF]
        | cons v vs =>
          have hIH : ∀ x ∈ v :: vs, ∀ (fuel : Nat) (rest : List Char),
              (encode x).length < fuel → RestOk rest →
              parseValueF fuel (encode x ++ rest) = some (x, rest) := by
            intro x hx
            apply ih
            have h1 := measureList_lt_of_mem hx
            simp only [JVal.measure] at hsz
            omega
          obtain ⟨c, cs, hhead, hc⟩ :=
            encodeItems_head_ne (vs := v :: vs) (by simp)
          have hinput : encode (.list (v :: vs)) ++ rest
              = '[' :: c :: (cs ++ ']' :: rest) := by
            simp [encode, List.append_assoc, hhead]
          rw [hinput]
          cases f with
          | zero =>
            have hpos := encodeItems_length_pos (vs := v :: vs) (by simp)
            simp only [encode, List.length_append, List.length_cons] at hlen
            omega
          | succ f =>
            have hitems := parseItemsF_encode (v :: vs) (by simp) hIH (f + 1)
              rest
              (by
                simp only [encode, List.length_append, List.length_cons]
                  at hlen
                omega) hrest
            have hhead2 : encodeItems (v :: vs) ++ ']' :: rest
                = c :: (cs ++ ']' :: rest) := by
              simp [hhead]
            simp only [parseValueF, show ¬ ('[' : Char) = 'n' by decide,
              show ¬ ('[' : Char) = 't' by decide,
              show ¬ ('[' : Char) = 'f' by decide,
              show ¬ ('[' : Char) = '"' by decide,
              ite_false, ite_true]
            split
            · rename_i r hr
              simp at hr
              exact absurd hr.1 hc
            · rw [← hhead2, hitems]
              rfl
      | obj ps =>
        cases ps with
        | nil =>
          cases f with
          | zero => simp [encode, encodePairs] at hlen
          | succ f => simp [encode, encodePairs, parseValueF]
        | cons p ps =>
          have hIH : ∀ q ∈ p :: ps, ∀ (fuel : Nat) (rest : List Char),
              (encode q.2).length < fuel → RestOk rest →
              parseValueF fuel (encode q.2 ++ rest) = some (q.2, rest) := by
            intro q hq
            apply ih
            have h1 := measurePairs_lt_of_mem hq
            simp only [JVal.measure] at hsz
            omega
          obtain ⟨k, x⟩ := p
          cases f with
          | zero =>
            have hpos := encodePairs_length_pos (ps := (k, x) :: ps) (by simp)
            simp only [encode, List.length_append, List.length_cons] at hlen
            omega
          | succ f =>
            have hpairs := parsePairsF_encode ((k, x) :: ps) (by simp) hIH
              (f + 1) rest
              (by
                simp only [encode, List.length_append, List.length_cons]
                  at hlen
                omega) hrest
            obtain ⟨cs, hhead2⟩ :
                ∃ cs, encodePairs ((k, x) :: ps) ++ '}' :: rest
                  = '"' :: cs := by
              refine ⟨escapeChars k ++ '"' :: ':' :: (encode x ++
                match ps with
                | [] => '}' :: rest
                | p :: ps => ',' :: (encodePairs (p :: ps) ++ '}' :: rest)),
                ?_⟩
              cases ps <;> simp [encodePairs, List.append_assoc]
            have hinput : encode (.obj ((k, x) :: ps)) ++ rest
                = '{' :: '"' :: cs := by
              have h1 : encode (.obj ((k, x) :: ps)) ++ rest
                  = '{' :: (encodePairs ((k, x) :: ps) ++ '}' :: rest) := by
                simp [encode, List.append_assoc]
              rw [h1, hhead2]
            rw [hinput]
            simp only [parseValueF, show ¬ ('{' : Char) = 'n' by decide,
              show ¬ ('{' : Char) = 't' by decide,
              show ¬ ('{' : Char) = 'f' by decide,
              show ¬ ('{' : Char) = '"' by decide,
              show ¬ ('{' : Char) = '[' by decide,
              ite_false, ite_true]
            split
            · rename_i r hr
              injection hr with h1
              exact absurd h1 (by decide)
            · rw [← hhead2, hpairs]
              rfl

/-- ABB-07: decode after encode is the identity on the canonical subset
    (with the depth cap of ABB-06). -/
theorem decode_encode (v : JVal) (hdepth : v.depth ≤ 128) :
    decode (encode v) = some v := by
  unfold decode
  have h := parseValueF_encode_aux v.measure v (Nat.le_refl _)
    ((encode v).length + 1) [] (by omega) (Or.inl rfl)
  simp at h
  rw [h]
  simp [hdepth]

/-- ABB-07 canonical form: re-encoding a decoded canonical text is stable. -/
theorem encode_decode_canonical (v : JVal) (hdepth : v.depth ≤ 128) :
    ∃ w, decode (encode v) = some w ∧ encode w = encode v :=
  ⟨v, decode_encode v hdepth, rfl⟩

/-- ABB-12 (Lean side): canonical dump fingerprint stability across the
    parse/dump/re-parse path, at the hex-shape level. The SHA-256
    composition itself is differential-tested in Rust. -/
theorem canonical_fingerprint_stable (v : JVal) (hdepth : v.depth ≤ 128) :
    ∃ w, decode (encode v) = some w ∧
      hexCodes ((encode w).map Char.toNat)
        = hexCodes ((encode v).map Char.toNat) ∧
      (hexCodes ((encode w).map Char.toNat)).length
        = 2 * (encode v).length := by
  refine ⟨v, decode_encode v hdepth, rfl, ?_⟩
  rw [hexCodes_length]
  simp

/-- Refutation (cross): the string "null" does not encode as null. -/
theorem refute_cross_null_string :
    encode .null ≠ encode (.str ['n', 'u', 'l', 'l']) := by
  simp [encode, escapeChars]

/-! ## ABB-09 / ABB-10 / ABB-11 — py model -/

/-- Python str.splitlines boundary characters. -/
def lineBoundaries : List Char :=
  ['\n', '\r', Char.ofNat 11, Char.ofNat 12, Char.ofNat 28, Char.ofNat 29,
   Char.ofNat 30, Char.ofNat 133, Char.ofNat 8232, Char.ofNat 8233]

def isBoundary (c : Char) : Bool := lineBoundaries.contains c

def splitGo : List Char → List Char → List (List Char)
  | cur, [] => if cur.isEmpty then [] else [cur]
  | cur, c :: rest =>
      if c = '\r' ∧ rest.head? = some '\n' then cur :: splitGo [] rest.tail
      else if isBoundary c then cur :: splitGo [] rest
      else splitGo (cur ++ [c]) rest
termination_by _ cs => cs.length
decreasing_by all_goals (simp only [List.length_cons, List.length_tail]; omega)

def splitLines (cs : List Char) : List (List Char) := splitGo [] cs

theorem splitLines_nil : splitLines [] = [] := by simp [splitLines, splitGo]

theorem splitGo_no_boundary :
    ∀ (cs cur : List Char),
      (∀ c ∈ cs, isBoundary c = false) → cur ++ cs ≠ [] →
      splitGo cur cs = [cur ++ cs] := by
  intro cs
  induction cs with
  | nil =>
    intro cur _ hne
    simp [splitGo] at hne ⊢
    cases cur with
    | nil => exact absurd rfl hne
    | cons c cur => simp
  | cons c cs ih =>
    intro cur hbound hne
    have hc : isBoundary c = false := hbound c (by simp)
    have hcs : ∀ x ∈ cs, isBoundary x = false :=
      fun x hx => hbound x (by simp [hx])
    cases cs with
    | nil =>
      by_cases hcr : c = '\r'
      · subst hcr
        exact absurd hc (by decide)
      · have hstep : splitGo cur [c] = splitGo (cur ++ [c]) [] := by
          simp [splitGo, hc, hcr]
        rw [hstep]
        cases cur <;> simp [splitGo]
    | cons d cs =>
      by_cases hcr : c = '\r' ∧ d = '\n'
      · obtain ⟨rfl, rfl⟩ := hcr
        simp [isBoundary, lineBoundaries] at hc
      · have hstep : splitGo cur (c :: d :: cs)
            = splitGo (cur ++ [c]) (d :: cs) := by
          cases c with
          | mk cval cvalid =>
            simp only [splitGo, hc]
            split
            · rename_i h
              simp at h
              exact absurd ⟨h.1, h.2⟩ hcr
            · rfl
        rw [hstep, ih (cur ++ [c]) hcs]
        · simp [List.append_assoc]
        · simp

/-- ABB-09: text with no boundary is one line (when nonempty). -/
theorem splitLines_no_boundary (cs : List Char)
    (hbound : ∀ c ∈ cs, isBoundary c = false) (hne : cs ≠ []) :
    splitLines cs = [cs] := by
  unfold splitLines
  have := splitGo_no_boundary cs [] hbound (by simpa using hne)
  simpa using this

/-- ABB-09: every locked boundary char splits, CRLF counts once,
    and there is no trailing empty line. -/
theorem splitLines_boundary_each (b : Char) (hb : b ∈ lineBoundaries)
    (hbr : b ≠ '\r') :
    splitLines ['a', b, 'b'] = [['a'], ['b']] := by
  have hbound : isBoundary b = true := by
    unfold isBoundary
    exact List.contains_iff_mem.mpr hb
  simp [splitLines, splitGo, hbound, hbr,
    show isBoundary 'a' = false by decide,
    show isBoundary 'b' = false by decide]

theorem splitLines_crlf :
    splitLines ['a', '\r', '\n', 'b'] = [['a'], ['b']] := by
  simp [splitLines, splitGo, isBoundary, lineBoundaries]

theorem splitLines_no_trailing :
    splitLines ['a', '\n'] = [['a']] := by
  simp [splitLines, splitGo, isBoundary, lineBoundaries]

/-- Refutation (py): splitlines does not produce a trailing empty piece,
    and CRLF is one boundary, not two. -/
theorem refute_py_splitlines_trailing :
    splitLines ['a', '\n'] ≠ [['a'], []] ∧
    splitLines ['a', '\r', '\n', 'b'] ≠ [['a'], [], ['b']] := by
  constructor <;> simp [splitLines, splitGo, isBoundary, lineBoundaries]

/-- Non-boundary spec class (ABB-09, red N-P1): every Zs space
    separator and adjacent format/control char is NOT a splitlines
    boundary. Only the 10 locked chars split. -/
def nonBoundaries : List Char :=
  [' ', Char.ofNat 0xA0, Char.ofNat 0x1680, Char.ofNat 0x2000,
   Char.ofNat 0x2001, Char.ofNat 0x2002, Char.ofNat 0x2003,
   Char.ofNat 0x2004, Char.ofNat 0x2005, Char.ofNat 0x2006,
   Char.ofNat 0x2007, Char.ofNat 0x2008, Char.ofNat 0x2009,
   Char.ofNat 0x200A, Char.ofNat 0x202F, Char.ofNat 0x205F,
   Char.ofNat 0x3000, Char.ofNat 0x200B, Char.ofNat 0x2060,
   Char.ofNat 0xFEFF, Char.ofNat 0x1F, Char.ofNat 0x84, '\t']

theorem isBoundary_nonBoundaries :
    ∀ c ∈ nonBoundaries, isBoundary c = false := by
  decide

theorem lineBoundaries_length : lineBoundaries.length = 10 := by
  decide

/-- Refutation (py, red re-attack 2026-12-28): U+202F narrow NBSP
    and friends do not split, although U+2028/U+2029 do. -/
theorem refute_py_splitlines_zs :
    splitLines "a\u202fb".toList = ["a\u202fb".toList] ∧
    splitLines "a\u2007b".toList = ["a\u2007b".toList] ∧
    splitLines "a\u2028b".toList = ["a".toList, "b".toList] := by
  simp [splitLines, splitGo, isBoundary, lineBoundaries]

/-- Shared Lean↔Rust splitlines vectors (retry 2): (text, lines),
    embedded with identical expected values as
    `SHARED_SPLIT_VECTORS` in the Rust test, where shipped
    `splitlines` and the oracle are asserted against them.
    Expected values from Python str.splitlines. -/
def sharedSplitVectors : List (String × List String) := [
    ("", []),
    ("a", ["a"]),
    ("a\n", ["a"]),
    ("a\nb", ["a", "b"]),
    ("\n", [""]),
    ("\r\n", [""]),
    ("a\r\nb", ["a", "b"]),
    ("a\rb", ["a", "b"]),
    ("a\x0bb", ["a", "b"]),
    ("a\x0cb", ["a", "b"]),
    ("a\x1cb", ["a", "b"]),
    ("a\x1db", ["a", "b"]),
    ("a\x1eb", ["a", "b"]),
    ("a\x85b", ["a", "b"]),
    ("a\u2028b", ["a", "b"]),
    ("a\u2029b", ["a", "b"]),
    ("a\u202fb", ["a\u202fb"]),
    ("a\xa0b", ["a\xa0b"]),
    ("a\u2007b", ["a\u2007b"]),
    ("a\x1fb", ["a\x1fb"]),
    ("a\r\r\nb", ["a", "", "b"]),
    ("a\n\nb", ["a", "", "b"]),
    ("\n\n", ["", ""]),
    ("a\u2028", ["a"]),
  ]

theorem sharedSplitVectors_ok :
    (sharedSplitVectors.all fun v =>
      splitLines v.1.toList == v.2.map String.toList) = true := by
  simp [sharedSplitVectors, splitLines, splitGo, isBoundary,
    lineBoundaries]

theorem sharedSplitVectors_length : sharedSplitVectors.length = 24 := by
  simp [sharedSplitVectors]

/-- ASCII lower law on codepoints (Unicode differential is in Rust). -/
def lowerCode (n : Nat) : Nat := if 65 ≤ n ∧ n ≤ 90 then n + 32 else n

theorem lowerCode_upper (n : Nat) (h : 65 ≤ n ∧ n ≤ 90) :
    lowerCode n = n + 32 ∧ 97 ≤ lowerCode n ∧ lowerCode n ≤ 122 := by
  unfold lowerCode
  split <;> omega

theorem lowerCode_idempotent (n : Nat) :
    lowerCode (lowerCode n) = lowerCode n := by
  by_cases h : 65 ≤ n ∧ n ≤ 90
  · have h1 : lowerCode n = n + 32 := by
      unfold lowerCode
      rw [ite_eq_left h]
    have h2 : lowerCode (n + 32) = n + 32 := by
      unfold lowerCode
      rw [ite_eq_right (by omega)]
    rw [h1, h2]
  · have h1 : lowerCode n = n := by
      unfold lowerCode
      rw [ite_eq_right h]
    rw [h1, h1]

def lowerCodes (cs : List Nat) : List Nat := cs.map lowerCode

theorem lowerCodes_length (cs : List Nat) :
    (lowerCodes cs).length = cs.length := by
  simp [lowerCodes]

theorem lowerCodes_idempotent (cs : List Nat) :
    lowerCodes (lowerCodes cs) = lowerCodes cs := by
  unfold lowerCodes
  rw [List.map_map]
  apply List.map_congr_left
  intro n _
  exact lowerCode_idempotent n

def charLen (cs : List Char) : Nat := cs.length

def charPrefix (n : Nat) (cs : List Char) : List Char := cs.take n

/-- ABB-10: prefix length is min(n, len). -/
theorem charPrefix_length (n : Nat) (cs : List Char) :
    (charPrefix n cs).length = min n cs.length := by
  unfold charPrefix
  exact List.length_take

theorem charPrefix_all (cs : List Char) :
    charPrefix cs.length cs = cs := by
  unfold charPrefix
  exact List.take_length

/-- Refutation (py): lower actually moves 'A', prefix actually cuts. -/
theorem refute_py_lower_prefix :
    lowerCode 65 ≠ 65 ∧ charPrefix 1 ['a', 'b'] ≠ ['a', 'b'] := by
  constructor <;> decide

/-- Final-sigma condition (ABB-10, red N-P2): Σ lowers to ς
    (U+03C2) iff preceded by a cased letter and not followed by
    one (case-ignorable chars skipped on both sides); otherwise σ
    (U+03C3). The context classification itself (punctuation,
    space, digit, apostrophe, combining marks) is bound by Python
    known answers in Rust; this pins the condition, refuting the
    "final only at string end" mutant: punctuation after Σ still
    gives ς, an uncased prefix gives σ. -/
def sigmaCode (prevCased followCased : Bool) : Nat :=
  if prevCased && !followCased then 0x3C2 else 0x3C3

theorem sigmaCode_final : sigmaCode true false = 0x3C2 := rfl

theorem sigmaCode_medial : sigmaCode true true = 0x3C3 := rfl

theorem refute_sigma_string_end_only :
    sigmaCode true false = 0x3C2 ∧
    sigmaCode false false = 0x3C3 ∧
    sigmaCode false true = 0x3C3 := by
  decide

/-- Hex digit char for \xNN escapes in repr. -/
def hexChar (d : Nat) : Char :=
  match d with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | 9 => '9'
  | 10 => 'a' | 11 => 'b' | 12 => 'c' | 13 => 'd' | 14 => 'e'
  | _ => 'f'

/-- Python repr of a string, locked subset (printable + standard escapes
    + controls < 0x20 / 0x7f as \xNN). -/
def reprQuote (cs : List Char) : Char :=
  if cs.contains '\'' && !cs.contains '"' then '"' else '\''

def reprChars (cs : List Char) : List Char :=
  reprQuote cs :: (cs.flatMap fun c =>
    if c = reprQuote cs then ['\\', c]
    else if c = '\\' then ['\\', '\\']
    else if c = '\n' then ['\\', 'n']
    else if c = '\r' then ['\\', 'r']
    else if c = '\t' then ['\\', 't']
    else if c.toNat < 32 ∨ c.toNat = 127 then
      ['\\', 'x', hexChar (c.toNat / 16), hexChar (c.toNat % 16)]
    else [c]) ++ [reprQuote cs]

theorem reprChars_length_ge_two (cs : List Char) :
    2 ≤ (reprChars cs).length := by
  unfold reprChars
  simp [List.length_append]

theorem flatMap_singleton_id {α : Type} (f : α → List α) (cs : List α)
    (h : ∀ c ∈ cs, f c = [c]) : cs.flatMap f = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp [h c (by simp), ih (fun x hx => h x (by simp [hx]))]

/-- ABB-11: on the safe alphabet repr is single-quoted identity content,
    so stripping the quotes (the locked oracle subset) round-trips. -/
theorem reprChars_safe (cs : List Char)
    (h : ∀ c ∈ cs, c ≠ '\'' ∧ c ≠ '"' ∧ c ≠ '\\' ∧ c ≠ '\n' ∧
      c ≠ '\r' ∧ c ≠ '\t' ∧ 32 ≤ c.toNat ∧ c.toNat ≠ 127) :
    reprChars cs = '\'' :: cs ++ ['\''] := by
  have hcontains : (cs.contains '\'' && !cs.contains '"') = false := by
    by_cases h1 : cs.contains '\'' = true
    · have : '\'' ∈ cs := List.contains_iff_mem.mp h1
      exact absurd rfl (h '\'' this).1
    · simp at h1
      simp [h1]
  have hq : reprQuote cs = '\'' := by
    unfold reprQuote
    rw [hcontains]
    rfl
  unfold reprChars
  rw [hq]
  have hflat : cs.flatMap (fun c =>
      if c = '\'' then ['\\', c]
      else if c = '\\' then ['\\', '\\']
      else if c = '\n' then ['\\', 'n']
      else if c = '\r' then ['\\', 'r']
      else if c = '\t' then ['\\', 't']
      else if c.toNat < 32 ∨ c.toNat = 127 then
        ['\\', 'x', hexChar (c.toNat / 16), hexChar (c.toNat % 16)]
      else [c]) = cs := by
    apply flatMap_singleton_id
    intro c hc
    have hc' := h c hc
    simp [hc'.1, hc'.2.2.1, hc'.2.2.2.1, hc'.2.2.2.2.1, hc'.2.2.2.2.2.1,
      show ¬ (c.toNat < 32 ∨ c.toNat = 127) by omega]
  rw [hflat]

/-- Refutation (py repr): a lone single quote is double-quoted, and a
    newline is escaped, never raw. -/
theorem refute_py_repr_quote :
    reprChars ['\''] = ['"', '\'', '"'] ∧
    reprChars ['\n'] ≠ ['\'', '\n', '\''] := by
  constructor <;> decide

end AtlasBehavioralBinding

open AtlasBehavioralBinding
#print axioms paddedLen_mod64
#print axioms paddedLen_bounds
#print axioms lengthField_eq
#print axioms hexDigitCode_range
#print axioms hexCodes_length
#print axioms hexCodes_all_hex
#print axioms refute_hash_padding_naive
#print axioms refute_hash_hex_len
#print axioms suffixes_mem_append
#print axioms suffixes_append_mem
#print axioms collectClass_rest_le
#print axioms parseClass_rest_le
#print axioms matchToks_nil
#print axioms matchToks_literal
#print axioms tokenizeF_literal
#print axioms glob_no_magic
#print axioms matchToks_anyOne_cons
#print axioms matchToks_anyOne_nil
#print axioms matchToks_star_all
#print axioms matchToks_a_star_b
#print axioms matchToks_star_b_ends
#print axioms matchToks_cls_cons
#print axioms classContains_singleton
#print axioms refute_glob_class_neg
#print axioms refute_glob_unterminated
#print axioms refute_glob_question_empty
#print axioms collectClass_close
#print axioms parseClass_leading_bracket
#print axioms parseClass_neg_leading_bracket
#print axioms parseClass_leading_bracket_range
#print axioms glob_leading_bracket_a
#print axioms glob_neg_leading_bracket_a
#print axioms glob_leading_bracket_range_a
#print axioms refute_glob_leading_bracket
#print axioms sharedGlobVectors_ok
#print axioms sharedGlobVectors_length
#print axioms digitsList_length_pos
#print axioms digitsList_all_lt10
#print axioms digitsList_zero_head
#print axioms foldl_digitsList
#print axioms digitChar_spec
#print axioms digitsChars_length_pos
#print axioms encodeInt_neg
#print axioms encodeInt_nonneg
#print axioms refute_json_neg_zero
#print axioms measureList_lt_of_mem
#print axioms measurePairs_lt_of_mem
#print axioms depth_nest
#print axioms acceptDepth_nest127
#print axioms refute_json_depth129
#print axioms encode_length_pos
#print axioms parseStringChars_escape
#print axioms parseDigits_digits
#print axioms parseDigits_digitsChars
#print axioms expectLit_append
#print axioms parseValueF_zero
#print axioms refute_json_nan_decode
#print axioms refute_json_trailing_comma
#print axioms refute_json_leading_zero
#print axioms decode_leading_zero
#print axioms decode_neg_leading_zero
#print axioms restOk_digit_free
#print axioms leadingZero_digitChar_digits
#print axioms encode_head_ne_close
#print axioms encodeItems_length_pos
#print axioms encodeItems_head_ne
#print axioms encodePairs_length_pos
#print axioms parseItemsF_encode
#print axioms parsePairsF_encode
#print axioms parseValueF_encode_aux
#print axioms decode_encode
#print axioms encode_decode_canonical
#print axioms canonical_fingerprint_stable
#print axioms refute_cross_null_string
#print axioms splitLines_nil
#print axioms splitGo_no_boundary
#print axioms splitLines_no_boundary
#print axioms splitLines_boundary_each
#print axioms splitLines_crlf
#print axioms splitLines_no_trailing
#print axioms refute_py_splitlines_trailing
#print axioms lowerCode_upper
#print axioms lowerCode_idempotent
#print axioms lowerCodes_length
#print axioms lowerCodes_idempotent
#print axioms charPrefix_length
#print axioms charPrefix_all
#print axioms refute_py_lower_prefix
#print axioms reprChars_length_ge_two
#print axioms flatMap_singleton_id
#print axioms reprChars_safe
#print axioms refute_py_repr_quote
#print axioms glob_question_any
#print axioms matchToks_double_star
#print axioms glob_range_A_z
#print axioms glob_range_latin
#print axioms refute_glob_newline_star_posix
#print axioms refute_json_json5
#print axioms refute_utf16_sort_order
#print axioms escapeAsciiCp_boundaries
#print axioms indentSpaces_width
#print axioms isBoundary_nonBoundaries
#print axioms lineBoundaries_length
#print axioms refute_py_splitlines_zs
#print axioms sharedSplitVectors_ok
#print axioms sharedSplitVectors_length
#print axioms sigmaCode_final
#print axioms sigmaCode_medial
#print axioms refute_sigma_string_end_only
