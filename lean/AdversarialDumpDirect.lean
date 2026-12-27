/-
  AdversarialDumpDirect — direct Lean model of
  crates/engine-cli/examples/adversarial_dump.rs (191 lines,
  sha256 24d239fce025d9769e57a9e655317ac4e60c35cc292dd2bc797ebe104351cd88,
  proof-map snapshot 2026-12-24: partial-model, smallest partial
  segment of 102).

  Scope (honest boundary): every line of the segment's OWN logic is
  mirrored — USAGE, parse_args (exact Rust `u64` FromStr grammar,
  defaults, caps, error strings incl. `{:?}` Debug escaping of the
  offending argument, error precedence), and main's decision tree
  (non-UTF-8 argv exit 2, parse error exit 2, config construction
  2000/60000 then fuzz=0/prompt=200 override, call order and
  short-circuiting, generation-failure exit 1 after partial stdout,
  JSON wrapper lines, implicit exit 0 even when a suite reports
  failure). The callees `engine::adversarial/drawing/stereotypy`
  are OTHER proof-map segments and are modelled here as an oracle
  (Ok/Err + to_json strings); their behaviour is NOT claimed.
  Differential evidence: pristine file compiled against a stub
  `engine` crate (env-controlled oracle + call log), compared
  field-by-field (exit, stdout, stderr, call sequence) — see
  differential.py / REPORT.md. Differential-tested, not extracted.
  Earned at integration only: direct stays 35/102, binding 28/73
  until coordinator integration.

  Declared boundaries: (1) `usize::try_from(u64)` "too large"
  branches are unreachable on 64-bit (modelled as identity on the
  u64 range; on a 32-bit target they would be reachable and this
  model would be wrong there). (2) Rust Debug escaping of exotic
  unicode (grapheme-extend / unprintable categories) is modelled
  only for quote/backslash/\n/\r/\t/C0 controls/DEL; other chars
  pass through, matching Rust for printable text.
-/

namespace AdvDump

def USAGE : String := "usage: adversarial_dump [seed] [fuzz_cases] [battery]"
def U64_MAX : Nat := 18446744073709551615

/-- Rust `str::parse::<u64>`: optional leading '+', then >=1 ASCII
    digit, value <= u64::MAX. No whitespace/underscore/sign-minus. -/
/- Grammar+value without the range check. -/
def u64Value (s : String) : Option Nat :=
  let ds := match s.toList with
    | '+' :: rest => rest
    | cs => cs
  if ds.isEmpty then none
  else if ds.all (fun c => '0' ≤ c ∧ c ≤ '9') then
    some (ds.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0)
  else none

def parseU64 (s : String) : Option Nat :=
  (u64Value s).filter (fun v => v ≤ U64_MAX)

/-- Hex without leading zeros (for \u{...} Debug escapes). -/
def hexNat : Nat → String
  | 0 => "0"
  | n + 1 =>
    let digits := "0123456789abcdef".toList
    let rec go : Nat → List Char
      | 0 => []
      | m + 1 =>
        let q := (m + 1) / 16
        let r := (m + 1) % 16
        go q ++ [digits.getD r '0']
    String.ofList (go (n + 1))

/-- Rust `{:?}` for a string, declared scope (see header). -/
def debugStr (s : String) : String :=
  "\"" ++ String.ofList (s.toList.flatMap (fun c =>
    if c = '"' then ['\\', '"']
    else if c = '\\' then ['\\', '\\']
    else if c = '\n' then ['\\', 'n']
    else if c = '\r' then ['\\', 'r']
    else if c = '\t' then ['\\', 't']
    else if c.toNat < 0x20 ∨ c.toNat = 0x7f then
      ("\\u{" ++ hexNat c.toNat ++ "}").toList
    else [c])) ++ "\""

/-- Mirror of parse_args. The list-pattern dispatch is exactly
    `args.get(0/1/2)` plus the `len > 3` arity check.
    Returns (seed, fuzz_cases, battery). -/
def parseOne (name : String) (dflt : Nat) : Option String → Except String Nat
  | none => Except.ok dflt
  | some s =>
    match parseU64 s with
    | some v => Except.ok v
    | none => Except.error
        (name ++ " must be a non-negative integer, got " ++ debugStr s
          ++ "\n" ++ USAGE)

def parseArgs (args : List String) : Except String (Nat × Nat × Nat) :=
  let slots : Option (Option String × Option String × Option String) :=
    match args with
    | [] => some (none, none, none)
    | [a] => some (some a, none, none)
    | [a, b] => some (some a, some b, none)
    | [a, b, c] => some (some a, some b, some c)
    | _ => none
  match slots with
  | none => Except.error USAGE
  | some (s0, s1, s2) =>
    match parseOne "seed" 24301 s0 with
    | Except.error e => Except.error e
    | Except.ok seed =>
    match parseOne "fuzz_cases" 300 s1 with
    | Except.error e => Except.error e
    | Except.ok fuzz =>
    match parseOne "battery" 12 s2 with
    | Except.error e => Except.error e
    | Except.ok battery =>
    if battery = 0 then
      Except.error ("battery must be positive\n" ++ USAGE)
    else if fuzz > 1000000 ∨ battery > 10000 then
      Except.error ("fuzz_cases <= 1000000 and battery <= 10000\n" ++ USAGE)
    else Except.ok (seed, fuzz, battery)

/-- Oracle boundary: the three generation callees + to_json strings. -/
structure Oracle where
  smallErr : Option String
  unconErr : Option String
  genErr : Option String
  json1 : String
  json2 : String
  json3 : String
deriving Repr

structure Outcome where
  exitCode : Nat
  stdout : String
  stderr : String
  calls : List String
deriving Repr, DecidableEq

/-- Mirror of main. `utf8Ok=false` models args_os into_string failure.
    Call strings match the stub-engine call log format exactly. -/
def mainModel (utf8Ok : Bool) (args : List String) (o : Oracle) : Outcome :=
  if !utf8Ok then
    { exitCode := 2, stdout := "",
      stderr := "adversarial_dump: argument is not valid UTF-8\n", calls := [] }
  else match parseArgs args with
  | Except.error e =>
    { exitCode := 2, stdout := "",
      stderr := "adversarial_dump: " ++ e ++ "\n", calls := [] }
  | Except.ok (seed, fuzz, battery) =>
    let c1 := s!"small_battery seed={seed} battery={battery}"
    match o.smallErr with
    | some e =>
      { exitCode := 1, stdout := "",
        stderr := "adversarial_dump: small battery generation failed: " ++ e ++ "\n",
        calls := [c1] }
    | none =>
    let out1 := "{\"small_constrained_suite\": " ++ o.json1 ++ "}\n"
    let c2 := s!"run_suite tasks={battery} seed={seed} fuzz={fuzz} prompt=2000 max=60000"
    let c3 := s!"unconstrained_battery seed={seed} battery={battery}"
    match o.unconErr with
    | some e =>
      { exitCode := 1, stdout := out1,
        stderr := "adversarial_dump: unconstrained battery failed: " ++ e ++ "\n",
        calls := [c1, c2, c3] }
    | none =>
    let out2 := out1 ++ "{\"unconstrained_suite\": " ++ o.json2 ++ "}\n"
    let c4 := s!"run_suite tasks={battery} seed={seed} fuzz=0 prompt=200 max=60000"
    let c5 := s!"generate_tasks count=30 seed={seed}"
    match o.genErr with
    | some e =>
      { exitCode := 1, stdout := out2,
        stderr := "adversarial_dump: default battery generation failed: " ++ e ++ "\n",
        calls := [c1, c2, c3, c4, c5] }
    | none =>
      { exitCode := 0,
        stdout := out2 ++ "{\"default_battery_stereotypy\": " ++ o.json3 ++ "}\n",
        stderr := "",
        calls := [c1, c2, c3, c4, c5, "measure_stereotypy tasks=30"] }

def okOracle : Oracle :=
  { smallErr := none, unconErr := none, genErr := none,
    json1 := "{\"passed\": true}", json2 := "{\"passed\": false}",
    json3 := "{\"no_data\": false}" }

-- ===== Theorems (mirror properties) =====

theorem parse_defaults : parseArgs [] = Except.ok (24301, 300, 12) := by rfl
theorem parse_explicit : parseArgs ["7", "0", "1"] = Except.ok (7, 0, 1) := by rfl
theorem parse_caps_boundary_ok :
    parseArgs ["1", "1000000", "10000"] = Except.ok (1, 1000000, 10000) := by rfl
theorem parse_seed_max_ok :
    parseArgs ["18446744073709551615", "0", "1"]
      = Except.ok (18446744073709551615, 0, 1) := by rfl
theorem parse_plus_and_leading_zeros :
    parseArgs ["+007", "000", "01"] = Except.ok (7, 0, 1) := by rfl
theorem parse_extra_args_usage :
    parseArgs ["1", "2", "3", "4"] = Except.error USAGE := by rfl
theorem parse_battery_zero :
    parseArgs ["7", "0", "0"]
      = Except.error ("battery must be positive\n" ++ USAGE) := by rfl
theorem parse_fuzz_over_cap :
    parseArgs ["1", "1000001", "12"]
      = Except.error ("fuzz_cases <= 1000000 and battery <= 10000\n" ++ USAGE) := by
  rfl
theorem parse_battery_over_cap :
    parseArgs ["1", "0", "10001"]
      = Except.error ("fuzz_cases <= 1000000 and battery <= 10000\n" ++ USAGE) := by
  rfl
/-- Error precedence: arity beats a bad seed; seed beats fuzz;
    battery=0 beats the caps check. -/
theorem parse_precedence_arity_first :
    parseArgs ["abc", "x", "y", "z"] = Except.error USAGE := by rfl
theorem parse_precedence_seed_first :
    parseArgs ["abc", "xyz", "0"] =
      Except.error ("seed must be a non-negative integer, got \"abc\"\n" ++ USAGE) := by
  rfl
theorem parse_precedence_zero_before_caps :
    parseArgs ["1", "1000001", "0"]
      = Except.error ("battery must be positive\n" ++ USAGE) := by rfl
theorem parse_error_debug_escape :
    parseArgs ["a\"b\\c\nd"] =
      Except.error ("seed must be a non-negative integer, got \"a\\\"b\\\\c\\nd\"\n"
        ++ USAGE) := by rfl
/-- Accepted-parse characterization (forward): any accepted triple
    respects the caps and battery positivity. -/
theorem parseOne_ok_le {name : String} {dflt : Nat} {s : Option String}
    {v : Nat} (hd : dflt ≤ U64_MAX) (h : parseOne name dflt s = Except.ok v) :
    v ≤ U64_MAX := by
  cases s with
  | none => simp [parseOne] at h; omega
  | some t =>
    simp only [parseOne] at h
    cases hp : parseU64 t with
    | none => rw [hp] at h; cases h
    | some u =>
      rw [hp] at h; injection h with h'; subst h'
      cases hv : u64Value t with
      | none => simp [parseU64, hv] at hp
      | some w =>
        simp [parseU64, hv] at hp; exact hp.2

theorem parse_ok_caps {args : List String} {seed fuzz battery : Nat}
    (h : parseArgs args = Except.ok (seed, fuzz, battery)) :
    battery ≥ 1 ∧ battery ≤ 10000 ∧ fuzz ≤ 1000000 ∧ seed ≤ U64_MAX := by
  unfold parseArgs at h
  match args with
  | [] | [_] | [_, _] | [_, _, _] =>
    simp only [] at h
    -- generic: destruct the three stages in h
    cases h0 : parseOne "seed" 24301 _ with
    | error e => rw [h0] at h; cases h
    | ok s0 =>
      rw [h0] at h
      cases h1 : parseOne "fuzz_cases" 300 _ with
      | error e => rw [h1] at h; cases h
      | ok f0 =>
        rw [h1] at h
        cases h2 : parseOne "battery" 12 _ with
        | error e => rw [h2] at h; cases h
        | ok b0 =>
          rw [h2] at h
          dsimp only [] at h
          by_cases hb : b0 = 0
          · rw [if_pos hb] at h; cases h
          · rw [if_neg hb] at h
            by_cases hc : f0 > 1000000 ∨ b0 > 10000
            · rw [if_pos hc] at h; cases h
            · rw [if_neg hc] at h
              injection h with h'
              injection h' with hseed hrest
              injection hrest with hfuzz hbatt
              subst hseed; subst hfuzz; subst hbatt
              have hc1 : f0 ≤ 1000000 := by omega
              have hc2 : b0 ≤ 10000 := by omega
              exact ⟨Nat.pos_of_ne_zero hb, hc2, hc1,
                parseOne_ok_le (by unfold U64_MAX; omega) h0⟩
  | _ :: _ :: _ :: _ :: _ => cases h

theorem main_all_ok :
    mainModel true [] okOracle =
      { exitCode := 0,
        stdout := "{\"small_constrained_suite\": {\"passed\": true}}\n"
          ++ "{\"unconstrained_suite\": {\"passed\": false}}\n"
          ++ "{\"default_battery_stereotypy\": {\"no_data\": false}}\n",
        stderr := "",
        calls := ["small_battery seed=24301 battery=12",
          "run_suite tasks=12 seed=24301 fuzz=300 prompt=2000 max=60000",
          "unconstrained_battery seed=24301 battery=12",
          "run_suite tasks=12 seed=24301 fuzz=0 prompt=200 max=60000",
          "generate_tasks count=30 seed=24301",
          "measure_stereotypy tasks=30"] } := by decide
theorem main_small_err_short_circuits :
    (mainModel true [] { okOracle with smallErr := some "boom" }).calls
      = ["small_battery seed=24301 battery=12"]
    ∧ (mainModel true [] { okOracle with smallErr := some "boom" }).exitCode = 1
    ∧ (mainModel true [] { okOracle with smallErr := some "boom" }).stdout = "" := by
  decide
theorem main_utf8_err_no_calls :
    mainModel false ["1"] okOracle =
      { exitCode := 2, stdout := "",
        stderr := "adversarial_dump: argument is not valid UTF-8\n",
        calls := [] } := by decide
theorem main_parse_err_no_calls :
    (mainModel true ["abc"] okOracle).calls = []
    ∧ (mainModel true ["abc"] okOracle).exitCode = 2 := by decide

-- ===== Refutations (mandatory) =====

/-- Refutes "fuzz_cases must be positive like battery": 0 accepted. -/
theorem refute_fuzz_zero_rejected :
    ¬ (parseArgs ["7", "0", "1"]).toOption.isNone := by decide
/-- Refutes "seed is unbounded": u64::MAX+1 is a parse error, and
    the error names the seed, not a cap. -/
theorem refute_seed_unbounded :
    parseArgs ["18446744073709551616", "0", "1"] =
      Except.error ("seed must be a non-negative integer, got "
        ++ "\"18446744073709551616\"\n" ++ USAGE) := by rfl
/-- Refutes "digits only": Rust u64 FromStr accepts a leading '+'. -/
theorem refute_digits_only : parseU64 "+42" = some 42 := by decide
/-- Refutes "whitespace/underscore tolerated": both rejected. -/
theorem refute_lenient_parse :
    parseU64 " 42" = none ∧ parseU64 "4_2" = none ∧ parseU64 "" = none
    ∧ parseU64 "+" = none ∧ parseU64 "-1" = none := by decide
/-- Refutes "exit code reflects suite verdict": unconstrained suite
    reporting passed=false still exits 0 (dump, not gate). -/
theorem refute_exit_reflects_verdict :
    (mainModel true [] okOracle).exitCode = 0 := by decide
/-- Refutes "failure prints nothing": unconstrained generation
    failure exits 1 AFTER the small-suite line is already printed. -/
theorem refute_failure_no_partial_output :
    (mainModel true [] { okOracle with unconErr := some "x" }).stdout
      = "{\"small_constrained_suite\": {\"passed\": true}}\n"
    ∧ (mainModel true [] { okOracle with unconErr := some "x" }).exitCode = 1 := by
  decide
/-- Refutes "second suite reuses first config": fuzz/prompt differ
    (0/200 vs parsed/2000), seed/max inherited. -/
theorem refute_second_suite_same_config :
    (mainModel true ["9", "5", "2"] okOracle).calls[3]?
      = some "run_suite tasks=2 seed=9 fuzz=0 prompt=200 max=60000" := by decide
/-- Refutes "caps are per-field messages": both cap violations
    produce the identical combined message. -/
theorem refute_caps_distinct_messages :
    parseArgs ["1", "1000001", "12"] = parseArgs ["1", "0", "10001"] := by rfl
/-- Refutes "adding a valid arg keeps acceptance": a 4th arg turns
    an accepted invocation into a usage error. -/
theorem refute_more_args_still_ok :
    (parseArgs ["1", "2", "3"]).toOption.isSome
    ∧ (parseArgs ["1", "2", "3", "4"]).toOption.isNone := by decide
/-- Refutes "battery default applies when 0 given": explicit 0 is
    an error, never the default 12. -/
theorem refute_zero_means_default :
    (parseArgs ["7", "0", "0"]).toOption.isNone := by decide

#print axioms parse_defaults
#print axioms parse_explicit
#print axioms parse_caps_boundary_ok
#print axioms parse_seed_max_ok
#print axioms parse_plus_and_leading_zeros
#print axioms parse_extra_args_usage
#print axioms parse_battery_zero
#print axioms parse_fuzz_over_cap
#print axioms parse_battery_over_cap
#print axioms parse_precedence_arity_first
#print axioms parse_precedence_seed_first
#print axioms parse_precedence_zero_before_caps
#print axioms parse_error_debug_escape
#print axioms parseOne_ok_le
#print axioms parse_ok_caps
#print axioms main_all_ok
#print axioms main_small_err_short_circuits
#print axioms main_utf8_err_no_calls
#print axioms main_parse_err_no_calls
#print axioms refute_fuzz_zero_rejected
#print axioms refute_seed_unbounded
#print axioms refute_digits_only
#print axioms refute_lenient_parse
#print axioms refute_exit_reflects_verdict
#print axioms refute_failure_no_partial_output
#print axioms refute_second_suite_same_config
#print axioms refute_caps_distinct_messages
#print axioms refute_more_args_still_ok
#print axioms refute_zero_means_default

end AdvDump
