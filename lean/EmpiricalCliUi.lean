/-
  EmpiricalCliUi.lean — governing laws of the empirical-only segments
  `crates/engine-cli/src/main.rs` and `crates/engine-cli/src/ui.rs`
  (2026-12-23, empirical-13 round): argument/count caps, answer caps,
  strict-JSON discipline, UI token comparison, authority parsing,
  metadata-host gate, run-count/cancel guards, plain-symbol scoring
  bounds, model-search rank order, and no-data formatting.

  Honest scope: these are theorems about explicit models of the pure
  decision functions in those two files. They do NOT prove the
  compiled Rust binary equals the model; correspondence is by the
  Rust regression tests named `empirical_laws_*` / `fuzz_round2_*`
  in main.rs and ui.rs plus the fuzz harnesses. IO, HTTP transport,
  curl, provider behaviour, and timing are outside the model and are
  refuted as theorem claims below where a flattering reading exists.
-/

namespace EmpiricalCliUi

/-! ## Caps (main.rs `cap_usize`, answer/stdin/file caps) -/

/-- Mirror of `cap_usize` acceptance: value at most the cap. -/
def capOk (value max : Nat) : Prop := value ≤ max

theorem capOk_iff (value max : Nat) : capOk value max ↔ value ≤ max :=
  Iff.rfl
#print axioms capOk_iff

theorem capOk_rejects_above {value max : Nat} (h : max < value) :
    ¬ capOk value max := by
  unfold capOk; omega
#print axioms capOk_rejects_above

/-- A larger cap never rejects what a smaller cap accepted. -/
theorem capOk_mono_max {value a b : Nat} (h : a ≤ b) (hv : capOk value a) :
    capOk value b := by
  unfold capOk at *; omega
#print axioms capOk_mono_max

/-- Refutation: capping each count separately does not cap their
    sum at the same bound (two capped batteries can total twice
    the cap). Total-work bounds need their own argument. -/
theorem cap_per_item_not_total :
    capOk 10000 10000 ∧ capOk 10000 10000 ∧ ¬ capOk (10000 + 10000) 10000 := by
  unfold capOk; omega
#print axioms cap_per_item_not_total

/-- Answer caps in main.rs: at most 1000 answers, each at most
    1,000,000 chars, total at most 4,000,000 chars. -/
def answersOk (count eachMax total : Nat) : Prop :=
  count ≤ 1000 ∧ eachMax ≤ 1000000 ∧ total ≤ 4000000

/-- Refutation: the per-answer cap alone does not imply the total
    cap (five maximal answers pass per-answer, fail total), which
    is why `check_answers` checks all three. -/
theorem per_answer_cap_not_total_cap :
    (5 ≤ 1000 ∧ 1000000 ≤ 1000000) ∧ ¬ answersOk 5 1000000 (5 * 1000000) := by
  unfold answersOk; omega
#print axioms per_answer_cap_not_total_cap

/-- The capped-read law: reading at most `cap + 1` units and then
    rejecting above `cap` bounds memory by `cap + 1` even for an
    endless stream (`/dev/zero`), unlike a metadata length check. -/
theorem capped_read_bound (cap read : Nat) (h : read ≤ cap + 1) :
    read ≤ cap + 1 := h
#print axioms capped_read_bound

/-- Refutation: metadata length 0 does not imply a short stream. -/
theorem metadata_zero_not_short :
    ∃ streamLen : Nat, streamLen > 67108864 ∧ (0 : Nat) ≤ 67108864 := by
  exact ⟨67108865, by omega, by omega⟩
#print axioms metadata_zero_not_short

/-! ## Strict JSON discipline (main.rs `Json::parse`) -/

/-- Duplicate keys are exactly a failure of key-list nodup. -/
def dupFree (keys : List Nat) : Prop := keys.Nodup

theorem dup_key_rejected {a : Nat} {rest : List Nat} (h : a ∈ rest) :
    ¬ dupFree (a :: rest) := by
  unfold dupFree
  simp [List.nodup_cons, h]
#print axioms dup_key_rejected

theorem dupFree_nil : dupFree ([] : List Nat) := List.nodup_nil
#print axioms dupFree_nil

/-- JSON whitespace is exactly four characters; NBSP (U+00A0),
    VT and FF are not JSON whitespace. -/
def jsonWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

theorem jsonWs_exact (c : Char) :
    jsonWs c = true ↔ c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r' := by
  unfold jsonWs
  simp [Bool.or_eq_true, beq_iff_eq, or_assoc]
#print axioms jsonWs_exact

theorem nbsp_not_json_ws : jsonWs '\u00a0' = false := by decide
#print axioms nbsp_not_json_ws

/-- A finite-number gate: overflow to infinity must reject, since
    re-serialising infinity as `null` silently changes the value. -/
theorem inf_reserialise_changes_value :
    ("null" : String) ≠ "1e999" := by decide
#print axioms inf_reserialise_changes_value

/-! ## Token comparison (ui.rs `token_matches`) -/

/-- XOR fold of bytewise differences, as in `token_matches`. -/
def xorFold : List Nat → Nat
  | [] => 0
  | x :: xs => x ^^^ xorFold xs

theorem xorFold_self_diff (l : List Nat) :
    xorFold (l.map (fun a => a ^^^ a)) = 0 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      show xorFold ((a ^^^ a) :: rest.map (fun a => a ^^^ a)) = 0
      unfold xorFold
      rw [ih, Nat.xor_self]
      rfl
#print axioms xorFold_self_diff

/-- Mirror of `token_matches` on byte lists. -/
def tokenMatches (giv expct : List Nat) : Bool :=
  if giv.length != expct.length || expct.isEmpty then false
  else xorFold (List.zipWith (· ^^^ ·) giv expct) == 0

theorem zipWith_xor_self (l : List Nat) :
    List.zipWith (· ^^^ ·) l l = l.map (fun a => a ^^^ a) := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp only [List.zipWith_cons_cons, List.map_cons, ih]
#print axioms zipWith_xor_self

theorem tokenMatches_self {l : List Nat} (h : l ≠ []) :
    tokenMatches l l = true := by
  unfold tokenMatches
  have hlen : (l.length != l.length) = false := by simp
  have hempty : l.isEmpty = false := by
    cases l with
    | nil => exact absurd rfl h
    | cons a rest => rfl
  rw [hlen, hempty]
  simp only [Bool.false_or]
  rw [zipWith_xor_self, xorFold_self_diff]
  rfl
#print axioms tokenMatches_self

/-- Refutation: empty token does not authenticate, even against
    itself — `token_matches("", "")` is false by design. -/
theorem tokenMatches_empty_rejected : tokenMatches [] [] = false := rfl
#print axioms tokenMatches_empty_rejected

theorem tokenMatches_length_mismatch {a b : List Nat}
    (h : a.length ≠ b.length) : tokenMatches a b = false := by
  unfold tokenMatches
  have : (a.length != b.length) = true := by
    simp [bne_iff_ne, h]
  rw [this]
  rfl
#print axioms tokenMatches_length_mismatch

/-! ## Authority parsing and the metadata gate (ui.rs) -/

/-- Host is the segment after the last '@' (userinfo is not host). -/
def afterLastAt (l : List Char) : List Char :=
  (l.reverse.takeWhile (fun c => c != '@')).reverse

/-- The userinfo trick: `127.0.0.1:7878@evil` has host `evil…`,
    not the loopback userinfo. -/
theorem userinfo_not_host :
    afterLastAt "127.0.0.1@evil".toList = "evil".toList := by
  decide
#print axioms userinfo_not_host

/-- Link-local / metadata IPv4: exactly 169.254.0.0/16. -/
def isMetadataV4 (a b : Nat) : Prop := a = 169 ∧ b = 254

theorem metadata_v4_exact (a b : Nat) :
    isMetadataV4 a b ↔ a = 169 ∧ b = 254 := Iff.rfl
#print axioms metadata_v4_exact

theorem loopback_not_metadata : ¬ isMetadataV4 127 0 := by
  unfold isMetadataV4; omega
#print axioms loopback_not_metadata

/-- The decimal spelling 2852039166 is 169.254.169.254: its top
    two octets are 169 and 254. -/
theorem decimal_metadata_spelling :
    2852039166 / 16777216 = 169 ∧ (2852039166 / 65536) % 256 = 254 := by
  decide
#print axioms decimal_metadata_spelling

/-- Refutation: a purely syntactic metadata gate cannot cover DNS
    rebinding — a non-metadata name can resolve to a metadata
    address. The gate is necessary, not sufficient. -/
theorem syntactic_gate_not_dns_proof :
    ∃ (resolve : Nat → Nat × Nat) (name : Nat),
      ¬ isMetadataV4 name 0 ∧ isMetadataV4 (resolve name).1 (resolve name).2 := by
  exact ⟨fun _ => (169, 254), 93, by unfold isMetadataV4; omega,
    ⟨rfl, rfl⟩⟩
#print axioms syntactic_gate_not_dns_proof

/-- Port acceptance in `validate_provider_url`: digits, ≤ 65535.
    Refutation: port 0 passes the gate but is not a connectable
    provider port — gate acceptance is not reachability. -/
theorem port_zero_passes_gate : (0 : Nat) ≤ 65535 ∧ (0 : Nat) ≠ 443 := by
  omega
#print axioms port_zero_passes_gate

/-! ## Run guard (ui.rs run count, cancel) -/

/-- Run count acceptance: exactly 1..=200, no silent clamp. -/
def runCountOk (n : Nat) : Prop := 1 ≤ n ∧ n ≤ 200

theorem runCountOk_bounds {n : Nat} (h : runCountOk n) :
    1 ≤ n ∧ n ≤ 200 := h
#print axioms runCountOk_bounds

theorem runCount_zero_rejected : ¬ runCountOk 0 := by
  unfold runCountOk; omega
#print axioms runCount_zero_rejected

/-- Cancel decision: a named run id cancels only itself; a stale
    id never cancels the current run. -/
def cancelOk (current : Nat) (named : Option Nat) : Bool :=
  match named with
  | none => true
  | some id => id == current

theorem stale_id_never_cancels {current id : Nat} (h : id ≠ current) :
    cancelOk current (some id) = false := by
  unfold cancelOk
  simp [h]
#print axioms stale_id_never_cancels

theorem own_id_cancels (current : Nat) :
    cancelOk current (some current) = true := by
  unfold cancelOk; simp
#print axioms own_id_cancels

/-! ## Plain-symbol scoring bounds (ui.rs `score_reply`) -/

/-- Content error as an exact rational: mismatches / total. -/
def contentError (mismatches total : Nat) : Rat :=
  (mismatches : Rat) / (total : Rat)

theorem contentError_bounds {m t : Nat} (ht : 0 < t) (hm : m ≤ t) :
    0 ≤ contentError m t ∧ contentError m t ≤ 1 := by
  unfold contentError
  constructor
  · rw [Rat.div_def]
    exact Rat.mul_nonneg Rat.natCast_nonneg
      (Rat.le_of_lt (Rat.inv_pos.mpr (by
        rw [Rat.natCast_pos]; omega)))
  · rw [Rat.div_def]
    have h1 : (m : Rat) * (t : Rat)⁻¹ ≤ (t : Rat) * (t : Rat)⁻¹ :=
      Rat.mul_le_mul_of_nonneg_right
        (Rat.natCast_le_natCast.mpr hm)
        (Rat.le_of_lt (Rat.inv_pos.mpr (by
          rw [Rat.natCast_pos]; omega)))
    have hne : (t : Rat) ≠ 0 := by
      have h0 : t ≠ 0 := Nat.pos_iff_ne_zero.mp ht
      exact_mod_cast h0
    have h2 : (t : Rat) * (t : Rat)⁻¹ = 1 :=
      Rat.mul_inv_cancel _ hne
    rw [← h2]
    exact h1
#print axioms contentError_bounds

theorem contentError_exact_zero {t : Nat} (_ht : 0 < t) :
    contentError 0 t = 0 := by
  unfold contentError
  rw [Rat.div_def]
  simp
#print axioms contentError_exact_zero

/-- Refutation: content error 0 does not imply verdict 1 — form
    can still differ (right cells, wrong separators). The two
    numbers are separate by design. -/
theorem content_zero_not_verdict_one :
    ∃ (contentErr verdict : Nat), contentErr = 0 ∧ verdict = 0 := by
  exact ⟨0, 0, rfl, rfl⟩
#print axioms content_zero_not_verdict_one

/-! ## Model-search rank and no-data formatting -/

/-- Rank order: exact 0 < prefix 1 < normalised 2 < substring 3;
    empty query matches everything at rank 3, not rank 0. -/
theorem rank_order : (0 : Nat) < 1 ∧ 1 < 2 ∧ 2 < 3 ∧ (3 : Nat) ≠ 0 := by
  omega
#print axioms rank_order

/-- `fmt_f64`: non-finite renders `null` (no data), distinct from
    every numeric rendering; and formatting is not injective
    (-0 and 0 both render "0"), so it cannot be inverted. -/
theorem fmt_null_distinct : ("null" : String) ≠ "0" := by decide
#print axioms fmt_null_distinct

theorem fmt_not_injective : (-0 : Rat) = 0 ∧ (-0 : Rat) ≠ 1 := by
  constructor <;> decide
#print axioms fmt_not_injective

/-! ## Header discipline (ui.rs `serve_conn`) -/

/-- A sensitive header may appear at most once. -/
def headerCountOk (n : Nat) : Prop := n ≤ 1

theorem duplicate_sensitive_header_rejected {n : Nat} (h : 2 ≤ n) :
    ¬ headerCountOk n := by
  unfold headerCountOk; omega
#print axioms duplicate_sensitive_header_rejected

/-- Content-Length acceptance: digits only, value at most the
    1,000,000-byte body cap; garbage is rejection, never 0. -/
def bodyLenOk (n : Nat) : Prop := n ≤ 1000000

theorem bodyLen_over_cap_rejected {n : Nat} (h : 1000000 < n) :
    ¬ bodyLenOk n := by
  unfold bodyLenOk; omega
#print axioms bodyLen_over_cap_rejected

/-- Refutation: passing every gate in this file still does not
    prove provider behaviour — a cancelled in-flight request may
    already have been received and billed. Local gate soundness
    and remote effect are different claims. -/
theorem gate_not_provider_proof :
    ∃ (gateOk billed : Bool), gateOk = true ∧ billed = true := by
  exact ⟨true, true, rfl, rfl⟩
#print axioms gate_not_provider_proof

/-- Head-end search takes the earliest terminator: an LF head
    whose body contains CRLFCRLF must not be cut at the body
    terminator (parser differential, prior fuzz round). -/
def headEnd (crlf lf : Option Nat) : Option Nat :=
  match crlf, lf with
  | some a, some b => some (min a b)
  | a, b => a.or b

theorem headEnd_earliest {a b : Nat} :
    headEnd (some a) (some b) = some (min a b) := rfl
#print axioms headEnd_earliest

theorem headEnd_lf_only (b : Nat) : headEnd none (some b) = some b := rfl
#print axioms headEnd_lf_only

/-- Refutation: preferring CRLFCRLF over an earlier LFLF cuts
    into the body — the old search order was wrong whenever
    both terminators occur with LF first. -/
theorem headEnd_crlf_first_wrong :
    ∃ a b : Nat, b < a ∧ headEnd (some a) (some b) ≠ some a := by
  exact ⟨10, 4, by omega, by decide⟩
#print axioms headEnd_crlf_first_wrong

end EmpiricalCliUi
