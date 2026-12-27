/- RowMergeLibraryMeasureDirect: Lean mirror of the segment's own
   logic in row_merge_library_measure.rs (291 lines). Callees
   (standard_atoms, grammar_hypotheses, mdl_prior,
   KernelPosterior::new, KernelConfig::default, select_kernel,
   select_twin_pair) are oracle boundary, env-controlled in the
   stub crate and mirrored here as scaffolding functions.
   Timing values are masked <T> (declared normalization);
   median_ms is modelled + theorem-checked, not observed. -/
namespace RowMerge

def mix (h w : UInt64) : UInt64 := h * 1000003 ^^^ w

def debugString (s : String) : String :=
  "\"" ++ String.ofList (s.toList.flatMap (fun c =>
    if c = '"' then ['\\', '"']
    else if c = '\\' then ['\\', '\\']
    else if c = '\n' then ['\\', 'n']
    else if c = '\r' then ['\\', 'r']
    else if c = '\t' then ['\\', 't']
    else [c])) ++ "\""

def debugStringList (xs : List String) : String :=
  "[" ++ String.intercalate ", " (xs.map debugString) ++ "]"

def errString : Nat → String
  | 1 => ""
  | 2 => "err \"q\" \\"
  | 3 => "multi\nline"
  | 4 => "échec 🚀"
  | 5 => "tab\terr"
  | _ => "boom"

def atomsOf : Nat → List String
  | 1 => []
  | 2 => ["only"]
  | 3 => ["a0","a1","a2","a3","a4","a5","a6","a7","a8","a9","a10"]
  | 4 => ["é","🚀","","a","a","b","c","d","e","f"]
  | 5 => (List.range 44).map (fun i => "x" ++ toString i)
  | _ => ["language","noise","symbol_binding","spatial","symmetry",
          "depth3d","rotation3d","nesting","memory","relation"]

structure Cfg where
  lambda : Float
  mu : Float
  compress : Bool
  epig : Float
  topK : Nat
deriving Inhabited

def cfgOf : Nat → Cfg
  | 1 => ⟨0.0, 0.0, false, 0.0, 16⟩
  | 2 => ⟨9.0, 8.0, true, 2.5, 1⟩
  | 3 => ⟨-1.5, Float.inf, false, -0.0, 0⟩
  | _ => ⟨0.0, 0.0, true, 0.0, 16⟩

def boolStr (b : Bool) : String := if b then "true" else "false"

def cfgFields (c : Cfg) : String :=
  "lambda_bits=" ++ toString c.lambda.toBits
  ++ " mu_bits=" ++ toString c.mu.toBits
  ++ " compress=" ++ boolStr c.compress
  ++ " epig_bits=" ++ toString c.epig.toBits
  ++ " epig_top_k=" ++ toString c.topK

def cfgStr (c : Cfg) : String :=
  "cfg_lambda_bits=" ++ toString c.lambda.toBits
  ++ " cfg_mu_bits=" ++ toString c.mu.toBits
  ++ " cfg_compress=" ++ boolStr c.compress
  ++ " cfg_epig_bits=" ++ toString c.epig.toBits
  ++ " cfg_epig_top_k=" ++ toString c.topK

structure Case where
  argCount : Nat
  atomsMode : Nat
  hypsMode : Nat
  postFailAt : Int
  errIdx : Nat
  selectFailAt : Int
  kernelIdxMode : Nat
  scoreMode : Nat
  classesMode : Nat
  pairsMode : Nat
  twinIdxMode : Nat
  cfgMode : Nat
deriving Inhabited

structure St where
  stdout : String
  calls : List String
  grammarCalls : Nat
  postCalls : Nat
  selectCalls : Nat
  phase : Nat
deriving Inhabited

structure Outcome where
  exitCode : Nat
  stdout : String
  stderr : String
  calls : List String
deriving Inhabited

def panic (st : St) (msg : String) : Except Outcome α :=
  Except.error ⟨101, st.stdout, "PANIC: " ++ msg ++ "\n", st.calls⟩

def addCall (st : St) (line : String) : St :=
  { st with calls := st.calls ++ [line] }

-- candidate construction (segment's cand + pool builders)
structure Cand where
  id : Nat
  features : List (Nat × Float)
  twinGroup : Nat
deriving Inhabited

def candSeed (id : Nat) : Nat := 900000 + id
def candBranch : String := "row_merge_library"

def hashCand (h : UInt64) (c : Cand) : UInt64 :=
  let h := mix h c.id.toUInt64
  let h := mix h candBranch.length.toUInt64
  let h := candBranch.toList.foldl (fun h ch => mix h ch.toNat.toUInt64) h
  let h := mix h c.features.length.toUInt64
  let h := c.features.foldl (fun h f => mix (mix h f.1.toUInt64) f.2.toBits) h
  let h := mix h c.twinGroup.toUInt64
  let h := mix h (0.0 : Float).toBits
  let h := mix h (0.0 : Float).toBits
  mix h (candSeed c.id).toUInt64

def load3 (i : Nat) : Float :=
  match i % 3 with | 0 => 0.45 | 1 => 0.85 | _ => 1.25

def kernelCand (bench i : Nat) : Cand :=
  match bench with
  | 0 => ⟨i, [(i % 10, 0.1 + i.toFloat * 0.0001)], 0⟩
  | 1 => ⟨i, [(0, 1.0 + i.toFloat * 1e-9)], 0⟩
  | 2 => let cls := i % 500
         ⟨i, [(cls % 10, 0.2 + (cls / 10).toFloat * 0.02)], 0⟩
  | 3 => ⟨i, [(100 + i % 500, load3 i)], 0⟩
  | _ => ⟨i, [(100 + i % 1000, load3 i)], 0⟩

def kernelPoolLen : Nat → Nat
  | 0 => 5000 | 1 => 2000 | 2 => 12500 | 3 => 12500 | _ => 8000

def pairs10 : List (Nat × Nat) :=
  (List.range 10).flatMap (fun i =>
    (List.range 10).filterMap (fun j => if i < j then some (i, j) else none))

def twinCand (copies idx : Nat) : Cand :=
  let perGroup := 4 * copies
  let groupIdx := idx / perGroup
  let rem := idx % perGroup
  let pattern := rem / copies
  let copy := rem % copies
  let ij := pairs10.getD groupIdx (0, 0)
  let base : List (Nat × Float) := match pattern with
    | 0 => []
    | 1 => [(ij.1, 0.85)]
    | 2 => [(ij.2, 0.85)]
    | _ => [(ij.1, 0.85), (ij.2, 0.85)]
  ⟨idx, base ++ [(100 + copy % 8, 0.1)], groupIdx + 1⟩

def poolHashKernel (bench : Nat) : UInt64 :=
  let len := kernelPoolLen bench
  (List.range len).foldl (fun h i => hashCand h (kernelCand bench i))
    (mix 0 len.toUInt64)

def poolHashTwin (copies : Nat) : UInt64 :=
  let len := 180 * copies
  (List.range len).foldl (fun h i => hashCand h (twinCand copies i))
    (mix 0 len.toUInt64)

structure PoolHashes where
  k0 : UInt64
  k1 : UInt64
  k2 : UInt64
  k3 : UInt64
  k4 : UInt64
  t5 : UInt64
  t10 : UInt64
  t25 : UInt64
deriving Inhabited

def computePoolHashes : PoolHashes :=
  ⟨poolHashKernel 0, poolHashKernel 1, poolHashKernel 2,
   poolHashKernel 3, poolHashKernel 4,
   poolHashTwin 5, poolHashTwin 10, poolHashTwin 25⟩

def kernelHash (h : PoolHashes) : Nat → UInt64
  | 0 => h.k0 | 1 => h.k1 | 2 => h.k2 | 3 => h.k3 | _ => h.k4

def twinHash (h : PoolHashes) : Nat → UInt64
  | 5 => h.t5 | 10 => h.t10 | _ => h.t25

-- median_ms model: empty -> NaN; total_cmp sort; upper median.
def totalKey (x : Float) : UInt64 :=
  let b := x.toBits
  if b >>> 63 = 1 then ~~~b else b ||| 9223372036854775808

def insertSorted (x : Float) : List Float → List Float
  | [] => [x]
  | y :: ys => if totalKey x <= totalKey y then x :: y :: ys
               else y :: insertSorted x ys

def sortTotal (xs : List Float) : List Float :=
  xs.foldr insertSorted []

def medianMs (xs : List Float) : Float :=
  if xs.isEmpty then Float.nan
  else (sortTotal xs).getD (xs.length / 2) Float.nan

def insertInt (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x <= y then x :: y :: ys else y :: insertInt x ys

def nthOpt : List Int → Nat → Option Int
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nthOpt xs n

def medianUpperInt (xs : List Int) : Option Int :=
  if xs.isEmpty then none
  else nthOpt (xs.foldr insertInt []) (xs.length / 2)

-- score assert: |merged - raw| < 1e-12 (abs is nonneg or NaN, so
-- bit order decides; NaN bits exceed the threshold -> false).
def scoreOk (merged raw : Float) : Bool :=
  (merged - raw).abs.toBits < (1e-12 : Float).toBits

-- pair_reduction {:.1}: exact rational rounding half-even on the
-- preregistered pairs pool; 0/0 = NaN, x/0 = inf.
def fmt1 (raw merged : Nat) : String :=
  if merged = 0 then (if raw = 0 then "NaN" else "inf")
  else
    let scaled := raw * 10
    let q := scaled / merged
    let r := scaled % merged
    let q := if 2 * r > merged then q + 1
             else if 2 * r = merged ∧ q % 2 = 1 then q + 1
             else q
    toString (q / 10) ++ "." ++ toString (q % 10)

-- oracle scaffolding (mirrors stub crate exactly)
def grammarFormula (n : Nat) : Nat := 4 + n + n * (n - 1) / 2

def hypsLen (mode call n : Nat) : Nat :=
  let f := grammarFormula n
  match mode, call with
  | 1, 0 => f - 1
  | 2, 0 => f + 1
  | 3, 0 => 0
  | 4, 1 => f - 1
  | 5, 1 => 0
  | _, _ => f

def hypsHash (len : Nat) : UInt64 :=
  (List.range len).foldl (fun h i =>
    let label := "h" ++ toString i
    label.toList.foldl (fun h ch => mix h ch.toNat.toUInt64)
      (mix h label.length.toUInt64)) (mix 0 len.toUInt64)

def priorHash (len : Nat) : UInt64 :=
  (List.range len).foldl (fun h _ => mix h (0.5 : Float).toBits)
    (mix 0 len.toUInt64)

def scoreFor (mode phase : Nat) : Float :=
  let pair : Float × Float := match mode with
    | 1 => (0.0, 5e-13)
    | 2 => (0.0, 9.99e-13)
    | 3 => (0.0, 1e-12)
    | 4 => (0.0, 2e-12)
    | 5 => (0.0, -1e-12)
    | 6 => (0.0, Float.nan)
    | 7 => (Float.inf, Float.inf)
    | 8 => (-Float.inf, Float.inf)
    | 9 => (1.0, 1.0 + 5e-13)
    | _ => (0.0, 0.0)
  match phase with | 0 => pair.1 | 1 => pair.2 | _ => 0.0

def classesFor (mode poolLen : Nat) : Nat × Nat :=
  match mode with
  | 1 => (0, 0)
  | 2 => (3, 3)
  | 3 => (9223372036854775808, 123456789)
  | _ => (poolLen, poolLen)

def kernelIndex (mode phase len : Nat) : Nat :=
  match mode with
  | 1 => len - 1
  | 2 => if phase = 1 then 1 else 0
  | 3 => if phase = 0 then len else 0
  | 4 => if phase = 1 then len else 0
  | 5 => if phase = 0 then 18446744073709551615 else 0
  | 6 => if phase < 2 then 0 else (phase * 997) % len
  | 7 => if phase < 2 then 0 else len + 5
  | _ => 0

def twinIndices (mode phase len : Nat) : Nat × Nat :=
  if phase >= 2 then (0, 1)
  else match mode, phase with
    | 1, 1 => (1, 0)
    | 2, 1 => (0, 2)
    | 3, 0 => (len, 1)
    | 4, 0 => (0, len)
    | 5, 1 => (0, len)
    | 6, _ => (0, 0)
    | 7, 0 => (len - 2, len - 1)
    | 7, _ => (len - 1, len - 2)
    | _, _ => (0, 1)

def pairsFor (mode phase poolLen : Nat) : Nat :=
  let pair : Nat × Nat := match mode with
    | 1 => (0, 0)
    | 2 => (0, 5)
    | 3 => (4, 9)
    | 4 => (4, 11)
    | 5 => (3, 10)
    | 6 => (1, 1000000)
    | 7 => (7, 3)
    | _ => let copies := poolLen / 180
           let per := 4 * copies
           (1260, 45 * per * (per - 1) / 2)
  if phase = 1 then pair.2 else pair.1

def sortPair (p : Nat × Nat) : Nat × Nat :=
  if p.1 <= p.2 then p else (p.2, p.1)

def timingTurns (repeats : Nat) : List Bool :=
  (List.range repeats).flatMap (fun r =>
    (List.range 2).map (fun which => (r + which) % 2 = 0))

-- segment steps
def posteriorStep (c : Case) (hyps : Nat) (st : St) : Except Outcome St := do
  let st := { st with phase := 0 }
  let st := addCall st ("mdl_prior hyps_len=" ++ toString hyps
    ++ " lambda_bits=" ++ toString (0.7 : Float).toBits
    ++ " -> prior_len=" ++ toString hyps
    ++ " prior_hash=" ++ toString (priorHash hyps))
  let baseBits := [0.30, 0.10, 0.20, 0.20, 0.05, 0.15].map
    (fun b : Float => toString b.toBits)
  let fail := c.postFailAt = (st.postCalls : Int)
  let st := addCall st ("KernelPosterior::new prior_len=" ++ toString hyps
    ++ " prior_hash=" ++ toString (priorHash hyps)
    ++ " gamma_bits=" ++ toString (0.98 : Float).toBits
    ++ " epsilon_bits=" ++ toString (0.05 : Float).toBits
    ++ " base_bits=[" ++ String.intercalate ", " baseBits ++ "]"
    ++ " -> " ++ (if fail then "err" else "ok"))
  let st := { st with postCalls := st.postCalls + 1 }
  if fail then
    panic st ("posterior: Oracle(" ++ debugString (errString c.errIdx) ++ ")")
  else
    return st

def selectKernelStep (c : Case) (hyps poolLen : Nat) (poolHash : UInt64)
    (cfg : Cfg) (st : St) :
    Except Outcome (Nat × Float × Nat × Nat × St) := do
  let g := st.selectCalls
  let phase := st.phase
  let head := "select_kernel #" ++ toString g
    ++ " phase=" ++ toString phase
    ++ " post_prior_len=" ++ toString hyps
    ++ " post_gamma_bits=" ++ toString (0.98 : Float).toBits
    ++ " post_epsilon_bits=" ++ toString (0.05 : Float).toBits
    ++ " hyps_len=" ++ toString hyps
    ++ " pool_len=" ++ toString poolLen
    ++ " pool_hash=" ++ toString poolHash
    ++ " branches=" ++ debugStringList [candBranch]
    ++ " used=0 reference=0 " ++ cfgStr cfg
  let st := { st with selectCalls := g + 1, phase := phase + 1 }
  if c.selectFailAt = (g : Int) then
    panic (addCall st (head ++ " -> err"))
      ("select_kernel: Oracle(" ++ debugString (errString c.errIdx) ++ ")")
  else
    let idx := kernelIndex c.kernelIdxMode phase poolLen
    let score := scoreFor c.scoreMode phase
    let classes := (classesFor c.classesMode poolLen).1
    let evaluated := (classesFor c.classesMode poolLen).2
    let st := addCall st (head ++ " -> ok candidate_index=" ++ toString idx
      ++ " score_bits=" ++ toString score.toBits
      ++ " classes=" ++ toString classes
      ++ " evaluated=" ++ toString evaluated)
    return (idx, score, classes, evaluated, st)

def selectTwinStep (c : Case) (hyps poolLen : Nat) (poolHash : UInt64)
    (cfg : Cfg) (st : St) :
    Except Outcome (Nat × Nat × Float × Nat × Nat × St) := do
  let g := st.selectCalls
  let phase := st.phase
  let head := "select_twin_pair #" ++ toString g
    ++ " phase=" ++ toString phase
    ++ " post_prior_len=" ++ toString hyps
    ++ " post_gamma_bits=" ++ toString (0.98 : Float).toBits
    ++ " post_epsilon_bits=" ++ toString (0.05 : Float).toBits
    ++ " hyps_len=" ++ toString hyps
    ++ " pool_len=" ++ toString poolLen
    ++ " pool_hash=" ++ toString poolHash
    ++ " branches=" ++ debugStringList [candBranch]
    ++ " used=0 " ++ cfgStr cfg
  let st := { st with selectCalls := g + 1, phase := phase + 1 }
  if c.selectFailAt = (g : Int) then
    panic (addCall st (head ++ " -> err"))
      ("select_twin_pair: Oracle(" ++ debugString (errString c.errIdx) ++ ")")
  else
    let ij := twinIndices c.twinIdxMode phase poolLen
    let score := scoreFor c.scoreMode phase
    let classes := (classesFor c.classesMode poolLen).1
    let pairs := pairsFor c.pairsMode phase poolLen
    let st := addCall st (head ++ " -> ok first_index=" ++ toString ij.1
      ++ " second_index=" ++ toString ij.2
      ++ " score_bits=" ++ toString score.toBits
      ++ " classes=" ++ toString classes
      ++ " pairs_evaluated=" ++ toString pairs)
    return (ij.1, ij.2, score, classes, pairs, st)

def oobMsg (len idx : Nat) : String :=
  "index out of bounds: the len is " ++ toString len
  ++ " but the index is " ++ toString idx

def timingKernel (c : Case) (hyps poolLen : Nat) (poolHash : UInt64)
    (cfg rawCfg : Cfg) (repeats : Nat) (st : St) : Except Outcome St :=
  (timingTurns repeats).foldlM (fun st mergedTurn => do
    let (_, _, _, _, st) ← selectKernelStep c hyps poolLen poolHash
      (if mergedTurn then cfg else rawCfg) st
    return st) st

def timingTwin (c : Case) (hyps poolLen : Nat) (poolHash : UInt64)
    (cfg rawCfg : Cfg) (repeats : Nat) (st : St) : Except Outcome St :=
  (timingTurns repeats).foldlM (fun st mergedTurn => do
    let (_, _, _, _, _, st) ← selectTwinStep c hyps poolLen poolHash
      (if mergedTurn then cfg else rawCfg) st
    return st) st

def benchKernel (c : Case) (name : String) (hyps poolLen : Nat)
    (poolHash : UInt64) (repeats : Nat) (st : St) : Except Outcome St := do
  let st ← posteriorStep c hyps st
  let default := cfgOf c.cfgMode
  let st := addCall st ("KernelConfig::default -> " ++ cfgFields default)
  let cfg : Cfg := { default with lambda := 0.3, mu := 0.7 }
  let rawCfg : Cfg := { cfg with compress := false }
  let (mIdx, mScore, mClasses, mEval, st) ←
    selectKernelStep c hyps poolLen poolHash cfg st
  let (rIdx, rScore, _, _, st) ←
    selectKernelStep c hyps poolLen poolHash rawCfg st
  if mIdx >= poolLen then panic st (oobMsg poolLen mIdx)
  else if rIdx >= poolLen then panic st (oobMsg poolLen rIdx)
  else if mIdx ≠ rIdx then
    panic st ("assertion `left == right` failed: " ++ name
      ++ ": chosen id must match uncompressed\n  left: " ++ toString mIdx
      ++ "\n right: " ++ toString rIdx)
  else if !(scoreOk mScore rScore) then
    panic st (name ++ ": score")
  else do
    let st ← timingKernel c hyps poolLen poolHash cfg rawCfg repeats st
    let line := name ++ ": pool=" ++ toString poolLen
      ++ " hyps=" ++ toString hyps
      ++ " classes=" ++ toString mClasses
      ++ " evaluated=" ++ toString mEval
      ++ " chosen_id=" ++ toString mIdx
      ++ " merged_median_ms=<T> raw_median_ms=<T> speedup_vs_raw=<T>x\n"
    return { st with stdout := st.stdout ++ line }

def benchTwin (c : Case) (name : String) (hyps poolLen : Nat)
    (poolHash : UInt64) (repeats : Nat) (st : St) : Except Outcome St := do
  let st ← posteriorStep c hyps st
  let cfg := cfgOf c.cfgMode
  let st := addCall st ("KernelConfig::default -> " ++ cfgFields cfg)
  let rawCfg : Cfg := { cfg with compress := false }
  let (mf, ms, mScore, mClasses, mPairs, st) ←
    selectTwinStep c hyps poolLen poolHash cfg st
  let (rf, rs, rScore, _, rPairs, st) ←
    selectTwinStep c hyps poolLen poolHash rawCfg st
  if mf >= poolLen then panic st (oobMsg poolLen mf)
  else if ms >= poolLen then panic st (oobMsg poolLen ms)
  else if rf >= poolLen then panic st (oobMsg poolLen rf)
  else if rs >= poolLen then panic st (oobMsg poolLen rs)
  else
    let mids := sortPair (mf, ms)
    let rids := sortPair (rf, rs)
    if mids ≠ rids then
      panic st ("assertion `left == right` failed: " ++ name
        ++ ": chosen pair must match uncompressed\n  left: ["
        ++ toString mids.1 ++ ", " ++ toString mids.2 ++ "]\n right: ["
        ++ toString rids.1 ++ ", " ++ toString rids.2 ++ "]")
    else if !(scoreOk mScore rScore) then
      panic st (name ++ ": score")
    else do
      let st ← timingTwin c hyps poolLen poolHash cfg rawCfg repeats st
      let line := name ++ ": pool=" ++ toString poolLen
        ++ " hyps=" ++ toString hyps
        ++ " classes=" ++ toString mClasses
        ++ " pairs_merged=" ++ toString mPairs
        ++ " pairs_raw=" ++ toString rPairs
        ++ " pair_reduction=" ++ fmt1 rPairs mPairs ++ "x"
        ++ " chosen_pair=[" ++ toString mids.1 ++ ", " ++ toString mids.2 ++ "]"
        ++ " merged_median_ms=<T> raw_median_ms=<T> speedup_vs_raw=<T>x\n"
      return { st with stdout := st.stdout ++ line }

def grammarStep (c : Case) (atoms : List String) (st : St) :
    Nat × St :=
  let len := hypsLen c.hypsMode st.grammarCalls atoms.length
  let st := addCall st ("grammar_hypotheses atoms=" ++ debugStringList atoms
    ++ " -> hyps_len=" ++ toString len
    ++ " hyps_hash=" ++ toString (hypsHash len))
  (len, { st with grammarCalls := st.grammarCalls + 1 })

def mainModel (h : PoolHashes) (c : Case) : Outcome :=
  if c.argCount > 0 then
    ⟨2, "", "usage: row_merge_library_measure  (no arguments; fixed seeded measurement)\n", []⟩
  else
    let st0 : St := ⟨"", [], 0, 0, 0, 0⟩
    let atoms := atomsOf c.atomsMode
    let st0 := addCall st0 ("standard_atoms -> " ++ debugStringList atoms)
    let (hyps, st0) := grammarStep c atoms st0
    if hyps ≠ 59 then
      ⟨101, "", "PANIC: assertion `left == right` failed\n  left: "
        ++ toString hyps ++ "\n right: 59\n", st0.calls⟩
    else
      let result : Except Outcome St := do
        let st ← benchKernel c "adversarial_all_distinct" 59 5000 h.k0 9 st0
        let st ← benchKernel c "adversarial_near_identical_1e-9" 59 2000 h.k1 9 st
        let st ← benchKernel c "sigdup_classes500_dup25" 59 12500 h.k2 5 st
        let st ← benchKernel c "rowcollapse_sig500_dup25_to_3" 59 12500 h.k3 5 st
        let names := (List.range 44).map (fun i => "atom" ++ toString i)
        let (hyps44, st) := grammarStep c names st
        if hyps44 ≠ 994 then
          panic st ("assertion `left == right` failed\n  left: "
            ++ toString hyps44 ++ "\n right: 994")
        else do
          let st ← benchKernel c "atoms44_rowcollapse_pool8000_to_3" 994 8000 h.k4 3 st
          let st ← benchTwin c "twin_45groups_4patterns_copies5" 59 900 h.t5 3 st
          let st ← benchTwin c "twin_45groups_4patterns_copies10" 59 1800 h.t10 3 st
          let st ← benchTwin c "twin_45groups_4patterns_copies25" 59 4500 h.t25 3 st
          return st
      match result with
      | Except.ok st =>
          ⟨0, st.stdout ++ "ALL ASSERTIONS PASSED\n", "", st.calls⟩
      | Except.error o => o

-- theorems and refutations
theorem cand_seed (i : Nat) : candSeed i = 900000 + i := rfl
theorem refute_cand_seed_not_id : candSeed 0 ≠ 0 := by decide
theorem kernel_cand_id (bench i : Nat) : (kernelCand bench i).id = i := by
  unfold kernelCand
  split <;> rfl
theorem twin_cand_id (copies idx : Nat) : (twinCand copies idx).id = idx := rfl
theorem refute_twin_group_starts_at_zero : (twinCand 5 0).twinGroup ≠ 0 := by decide
theorem twin_first_group_one : (twinCand 5 0).twinGroup = 1 := by decide
theorem pairs10_count : pairs10.length = 45 := by decide
theorem grammar_10 : grammarFormula 10 = 59 := by decide
theorem grammar_44 : grammarFormula 44 = 994 := by decide
theorem refute_grammar_9_is_59 : grammarFormula 9 ≠ 59 := by decide
theorem refute_median_not_mean : medianUpperInt [1, 4] = some 4 ∧ medianUpperInt [1, 4] ≠ some 2 := by decide
theorem median_three : medianUpperInt [3, 1, 2] = some 2 := by decide
theorem refute_median_empty_not_zero : medianUpperInt [] = none ∧ medianUpperInt [] ≠ some 0 := by decide
theorem median_ms_empty_nan : (medianMs []).toBits = Float.nan.toBits := by decide
theorem refute_score_exactly_1e_12 : scoreOk 0.0 1e-12 = false := by decide
theorem score_below_boundary : scoreOk 0.0 5e-13 = true := by decide
theorem score_near_boundary : scoreOk 0.0 9.99e-13 = true := by decide
theorem refute_score_nan_passes : scoreOk 0.0 Float.nan = false := by decide
theorem refute_score_both_inf_passes : scoreOk Float.inf Float.inf = false := by decide
theorem refute_fmt1_half_up : fmt1 9 4 = "2.2" ∧ fmt1 9 4 ≠ "2.3" := by decide
theorem fmt1_275_rounds_up : fmt1 11 4 = "2.8" := by decide
theorem refute_fmt1_zero_zero_is_zero : fmt1 0 0 = "NaN" ∧ fmt1 0 0 ≠ "0.0" := by decide
theorem fmt1_div_zero_inf : fmt1 5 0 = "inf" := by decide
theorem fmt1_copies25 : fmt1 222750 1260 = "176.8" := by decide
theorem refute_arg_ignored (h : PoolHashes) (c : Case) (hc : c.argCount > 0) :
    (mainModel h c).exitCode = 2 := by simp [mainModel, hc]
theorem refute_sorted_pair_mismatch : sortPair (0, 2) ≠ sortPair (0, 1) := by decide
theorem sorted_pair_swap_passes : sortPair (1, 0) = sortPair (0, 1) := by decide
theorem refute_same_index_pair_rejected : sortPair (0, 0) = (0, 0) := by decide
theorem timing_turns_3 : timingTurns 3 = [true, false, false, true, true, false] := by decide
theorem refute_timing_always_merged_first : timingTurns 2 ≠ [true, false, true, false] := by decide
theorem refute_near_identical_loads_merge :
    ((kernelCand 1 0).features.map Prod.snd).map Float.toBits
    ≠ ((kernelCand 1 1).features.map Prod.snd).map Float.toBits := by decide
theorem rowcollapse_loads_cycle :
    (kernelCand 3 0).features.map Prod.fst = [100]
    ∧ (kernelCand 3 1).features.map Prod.fst = [101]
    ∧ (kernelCand 3 3).features.map Prod.fst = [103] := by decide
theorem twin_pattern3_features : (twinCand 5 15).features.length = 3 := by decide
theorem twin_pattern0_features : (twinCand 5 0).features.length = 1 := by decide
theorem refute_cfg_default_always_compress : (cfgOf 1).compress = false := by decide
theorem raw_cfg_never_compress (cfg : Cfg) :
    ({ cfg with compress := false } : Cfg).compress = false := rfl
theorem refute_classes_always_pool : classesFor 1 5000 = (0, 0) ∧ classesFor 1 5000 ≠ (5000, 5000) := by decide
theorem pairs_copies25 : pairsFor 0 1 4500 = 222750 ∧ pairsFor 0 0 4500 = 1260 := by decide
theorem oob_msg_format : oobMsg 5000 5000 = "index out of bounds: the len is 5000 but the index is 5000" := by decide
theorem atoms44_names : ((List.range 44).map (fun i => "atom" ++ toString i)).length = 44
    ∧ ((List.range 44).map (fun i => "atom" ++ toString i)).getD 43 "" = "atom43" := by decide

#print axioms cand_seed
#print axioms refute_cand_seed_not_id
#print axioms kernel_cand_id
#print axioms twin_cand_id
#print axioms refute_twin_group_starts_at_zero
#print axioms twin_first_group_one
#print axioms pairs10_count
#print axioms grammar_10
#print axioms grammar_44
#print axioms refute_grammar_9_is_59
#print axioms refute_median_not_mean
#print axioms median_three
#print axioms refute_median_empty_not_zero
#print axioms median_ms_empty_nan
#print axioms refute_score_exactly_1e_12
#print axioms score_below_boundary
#print axioms score_near_boundary
#print axioms refute_score_nan_passes
#print axioms refute_score_both_inf_passes
#print axioms refute_fmt1_half_up
#print axioms fmt1_275_rounds_up
#print axioms refute_fmt1_zero_zero_is_zero
#print axioms fmt1_div_zero_inf
#print axioms fmt1_copies25
#print axioms refute_arg_ignored
#print axioms refute_sorted_pair_mismatch
#print axioms sorted_pair_swap_passes
#print axioms refute_same_index_pair_rejected
#print axioms timing_turns_3
#print axioms refute_timing_always_merged_first
#print axioms refute_near_identical_loads_merge
#print axioms rowcollapse_loads_cycle
#print axioms twin_pattern3_features
#print axioms twin_pattern0_features
#print axioms refute_cfg_default_always_compress
#print axioms raw_cfg_never_compress
#print axioms refute_classes_always_pool
#print axioms pairs_copies25
#print axioms oob_msg_format
#print axioms atoms44_names

end RowMerge
