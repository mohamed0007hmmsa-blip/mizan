/-
  MixedDirect — direct Lean model of
  `crates/engine-extensions/src/mixed.rs`
  (Team4 next14, 2026-12-24; partial-model -> direct-model).
  Patch-ready: coordinator copies to `rust/lean/MixedDirect.lean`.

  The segment is the mixed-language branch: each question word
  is rendered in a seed-chosen language (Arabic/English/German),
  every whitespace-separated token is decomposed into characters
  interleaved with separator glyph patterns, and the answer must
  be re-encoded under exactly the same separator rule, gaps
  counted across the whole text and restarted for the answer.

  Mirrored step-for-step: the 16 separator patterns and language
  codes, parameter lookup (first match) and the
  empty/duplicate/unknown-key rejection with exact refusal
  strings, option parsing in Rust validation order (style,
  languages, source defaulting from data_file presence, source
  validation, data_file requirement, question/answer pairing),
  separator derivation (explicit-separator validation; otherwise
  the answer-avoiding filtered pool shuffled by
  `PyRandom(seed ^ 0x4D495845445F4C41)` via `PyRngDirect`),
  `separator_at` for all four styles, separator-char collection,
  positional encode/decode including the malformed-recovery path,
  stripped decoding, exact rule text, per-word language plan
  (`PyRandom(seed ^ 0x4C414E475F504C41)` choice sequence plus the
  at-least-two-languages guarantee), entry selection over supplied
  builtin/user entry lists (custom bypass, source pool assembly,
  form filter, empty-pool refusals, `seed % pool_size`), task
  assembly with exact prompt and metadata list, certificate
  rebuild-and-bind conjunction, and scoring (exact verdict,
  positional/stripped/submitted candidates, boundary-ink rule,
  Levenshtein similarity incl. the >4,000,000-cell greedy bound
  as exact Rat, form score with the 99/100 padding cap,
  classification strings, decoded answer).

  Named boundaries (differential-checked, not modelled):
  * The built-in dataset and user-file loading (`dataset.rs`, a
    different segment): entries are supplied here as token lists
    (word forms per language, or literals) plus answer; the
    builtin pool size 1638, form pool sizes and every rendered
    string are differential-checked against the executed CLI,
    not proven here. That the three word forms mean the same
    thing, and that the known answer is correct, are empirical/
    asserted — NOT proven; this mirror proves only that one
    known answer is held fixed and encoded injectively.
  * Extension framework: fairness prompt prefix, JSON rendering,
    registry admission/shortcut gate, and the declared
    line-whitespace equivalence the registry applies on top of
    branch score (padded ideal: branch verdict 0 / form 99/100,
    registry lifts to verdict 1 / `exact_whitespace_variant`;
    both layers differential-checked).
  * Rust `char::is_whitespace` / `str::trim` / `split_whitespace`
    Unicode tables vs Lean `Char.isWhitespace` here; f64 score
    arithmetic as exact Rat; `{:?}` debug quoting modelled for
    plain codes and separator glyphs (escape cases beyond
    backslash/quote/control are outside).
  * `PyRngDirect` rejection fuel: `none` (fuel exhausted) is an
    error here; Rust loops unboundedly. Empty separator list
    would panic in Rust (`separators[gap % 0]`); unreachable from
    `deriveAvoiding` and outside this model (returns "").
  * Concrete generate/score/similarity theorems use
    `native_decide` (compiled evaluation; they depend on
    a per-theorem `native_decide` axiom in addition to the
    standard axioms,
    still zero `sorryAx` — see `#print axioms` output).
  * Model != executed Rust (differential-tested, not extracted;
    executed Rust = Lean remains 0/101). Nothing here proves the
    mixed rendering measures general linguistic intelligence or
    any general-intelligence claim. No sculpting leaf states
    mixed-language validity: binding stays 28/73, sculpting
    28/73, conditions 0/12.
-/

import PyRngDirect

set_option maxRecDepth 16384

namespace MixedDirect

/-- Rust `SEPARATORS`, in order. -/
def separators : List String :=
  ["_+_", "-=-", "~^~", ".:.", "><", "*/\\", "#_#", "@-@", "%~%",
   "&=&", "|+|", "<->", "=_=", "^-^", ".:~", "~:."]

/-- Rust `LANGUAGES` (dataset.rs). -/
def languages : List String := ["ar", "en", "de"]

/-- Rust `SepStyle`. -/
inductive Style where
  | fixed
  | alternating
  | growing
  | mirrored
deriving DecidableEq, Repr

def styleName : Style → String
  | .fixed => "fixed"
  | .alternating => "alternating"
  | .growing => "growing"
  | .mirrored => "mirrored"

/-- Debug quoting for plain codes / separator glyphs. -/
def dq (s : String) : String :=
  "\"" ++ String.ofList (s.toList.flatMap fun c =>
    if c = '\\' then ['\\', '\\']
    else if c = '"' then ['\\', '"']
    else if c = '\n' then ['\\', 'n']
    else if c = '\t' then ['\\', 't']
    else if c = '\r' then ['\\', 'r']
    else [c]) ++ "\""

/-- Rust `SepStyle::parse`, exact refusal string. -/
def parseStyle (text : String) : Except String Style :=
  match text with
  | "fixed" => .ok .fixed
  | "alternating" => .ok .alternating
  | "growing" => .ok .growing
  | "mirrored" => .ok .mirrored
  | other => .error ("unknown separator style " ++ dq other ++
      " (expected fixed|alternating|growing|mirrored)")

/-- Extension parameters: ordered key/value pairs. -/
abbrev Params := List (String × String)

/-- Rust `param`: first match wins. -/
def paramOf : Params → String → Option String
  | [], _ => none
  | (k, v) :: rest, key => if k = key then some v else paramOf rest key

/-- Trim whitespace chars from both ends. -/
def trimStr (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile
    Char.isWhitespace).reverse

/-- Split on whitespace runs (Rust `split_whitespace` shape). -/
def wordsOf (s : String) : List String :=
  let rec go : List Char → List Char → List String
    | [], cur => if cur.isEmpty then [] else [String.ofList cur.reverse]
    | c :: rest, cur =>
        if c.isWhitespace then
          if cur.isEmpty then go rest []
          else String.ofList cur.reverse :: go rest []
        else go rest (c :: cur)
  go s.toList []

/-- Whitespace-normalised form: words joined by single spaces. -/
def normalize (s : String) : String := String.intercalate " " (wordsOf s)

/-- Declared allowed parameter keys, in Rust order. -/
def allowedKeys : List String :=
  ["style", "languages", "source", "data_file", "form",
   "separator", "question", "answer"]

/-- Rust `reject_unknown_params` decision + exact refusal string,
    in Rust check order per key: empty, duplicate, unknown. -/
def rejectUnknown : Params → List String → Option String
  | [], _ => none
  | (k, _) :: rest, seen =>
      if (trimStr k).isEmpty then
        some "empty parameter key for extension \"mixed-language\""
      else if seen.contains k then
        some ("duplicate parameter " ++ dq k ++
          " for extension \"mixed-language\"")
      else if !(allowedKeys.contains k) then
        some ("unknown parameter " ++ dq k ++
          " for extension \"mixed-language\" (allowed: " ++
          String.intercalate ", " allowedKeys ++ ")")
      else rejectUnknown rest (k :: seen)

/-- Rust `MixedOptions`. -/
structure Options where
  style : Style
  languages : String
  source : String
  dataFile : Option String
  form : Option String
  separator : Option String
  question : Option String
  answer : Option String
deriving DecidableEq, Repr

/-- Rust `MixedOptions::parse`, exact refusal strings and order. -/
def parseOptions (params : Params) : Except String Options :=
  match rejectUnknown params [] with
  | some err => .error err
  | none =>
    match parseStyle ((paramOf params "style").getD "alternating") with
    | .error err => .error err
    | .ok style =>
      let langs := (paramOf params "languages").getD "mixed"
      if langs != "mixed" && !(languages.contains langs) then
        .error ("unknown languages " ++ dq langs ++
          " (expected mixed|ar|en|de)")
      else
        let dataFile := paramOf params "data_file"
        let source := (paramOf params "source").getD
          (if dataFile.isSome then "mixed" else "builtin")
        if source != "builtin" && source != "user" && source != "mixed" then
          .error ("unknown source " ++ dq source ++
            " (expected builtin|user|mixed)")
        else if source != "builtin" && dataFile.isNone then
          .error ("source=" ++ source ++ " needs a data_file parameter")
        else
          let question := paramOf params "question"
          let answer := paramOf params "answer"
          if question.isSome != answer.isSome then
            .error "custom mixed tasks need both question and answer parameters"
          else
            .ok { style, languages := langs, source, dataFile,
                  form := paramOf params "form",
                  separator := paramOf params "separator",
                  question, answer }

/-- Rust `SepPattern`. -/
structure Pattern where
  style : Style
  separators : List String
deriving DecidableEq, Repr

/-- The answer-avoiding pool before shuffling, in Rust order. -/
def poolOf (avoid : String) : List String :=
  separators.filter fun sep => !(sep.toList.any fun c => avoid.toList.contains c)

/-- Rust `SepPattern::derive_avoiding`. The shuffle is
    `PyRngDirect.shuffleList` on pool indices (Fisher-Yates with
    the same randbelow draws as Rust `PyRandom::shuffle`). -/
def deriveAvoiding (seed : Nat) (style : Style)
    (explicit : Option String) (avoid : String) :
    Except String Pattern :=
  match explicit with
  | some separator =>
      if separator.isEmpty || separator.toList.any Char.isWhitespace then
        .error "separator must be non-empty and contain no whitespace"
      else .ok { style, separators := [separator] }
  | none =>
      let pool := poolOf avoid
      if pool.isEmpty then
        .error ("every separator pattern collides with the answer " ++
          "text; supply an explicit separator")
      else
        match PyRngDirect.shuffleList
            (PyRngDirect.new (seed ^^^ 0x4D495845445F4C41).toUInt64)
            (List.range pool.length) with
        | some (indices, _) =>
            .ok { style,
                  separators := indices.map fun i => pool[i]! }
        | none => .error "internal error: rng fuel exhausted"

/-- Rust `SepPattern::separator_at`. -/
def separatorAt (pattern : Pattern) (gap : Nat) : String :=
  match pattern.separators with
  | [] => ""
  | first :: _ =>
      let base := pattern.separators[gap % pattern.separators.length]!
      match pattern.style with
      | .fixed => first
      | .alternating => base
      | .growing =>
          String.ofList ((List.replicate (1 + gap % 3) first.toList).flatten)
      | .mirrored =>
          if gap % 2 = 0 then first
          else String.ofList first.toList.reverse

/-- Rust `SepPattern::separator_chars`: first-use order over gaps
    `0 .. max(len, 4)`. -/
def separatorChars (pattern : Pattern) : List Char :=
  (List.range (max pattern.separators.length 4)).foldl
    (fun chars gap =>
      (separatorAt pattern gap).toList.foldl
        (fun chars c => if chars.contains c then chars else chars ++ [c])
        chars)
    []

/-- Encode one word, threading the gap counter. -/
def encodeWord (pattern : Pattern) : List Char → Nat → String × Nat
  | [], gap => ("", gap)
  | [c], gap => (String.ofList [c], gap)
  | c :: rest, gap =>
      let (tail, gap') := encodeWord pattern rest (gap + 1)
      (String.ofList [c] ++ separatorAt pattern gap ++ tail, gap')

/-- Rust `SepPattern::encode`: words joined by spaces, gaps
    counted across the whole text. -/
def encode (pattern : Pattern) (text : String) : String :=
  let rec go : List String → Nat → List String
    | [], _ => []
    | word :: rest, gap =>
        let (encoded, gap') := encodeWord pattern word.toList gap
        encoded :: go rest gap'
  String.intercalate " " (go (wordsOf text) 0)

/-- Decode one word positionally with malformed recovery.
    Fuel is the word length; each step consumes a content char. -/
def decodeWord (pattern : Pattern) :
    Nat → List Char → Nat → String × Bool × Nat
  | 0, _, gap => ("", true, gap)
  | _ + 1, [], gap => ("", true, gap)
  | fuel + 1, c :: rest, gap =>
      if rest.isEmpty then (String.ofList [c], true, gap)
      else
        let sep := (separatorAt pattern gap).toList
        if rest.take sep.length = sep && sep.length < rest.length then
          let (tail, wf, gap') :=
            decodeWord pattern fuel (rest.drop sep.length) (gap + 1)
          (String.ofList [c] ++ tail, wf, gap')
        else
          let sepChars := separatorChars pattern
          (String.ofList
            (c :: rest.filter fun x => !(sepChars.contains x)),
           false, gap + 1)

/-- Rust `SepPattern::decode`: decoded text + well-formedness. -/
def decode (pattern : Pattern) (text : String) : String × Bool :=
  let rec go : List String → Nat → List String × Bool
    | [], _ => ([], true)
    | word :: rest, gap =>
        let (decoded, wf, gap') :=
          decodeWord pattern word.toList.length word.toList gap
        let (tails, wfs) := go rest gap'
        (decoded :: tails, wf && wfs)
  let (words, wf) := go (wordsOf text) 0
  (String.intercalate " " words, wf)

/-- Rust `SepPattern::decode_stripped`. -/
def decodeStripped (pattern : Pattern) (text : String) : String :=
  let sepChars := separatorChars pattern
  normalize (String.ofList
    (text.toList.filter fun c => !(sepChars.contains c)))

/-- Rust `SepPattern::rule_text`, exact strings. -/
def ruleText (pattern : Pattern) : String :=
  let first := pattern.separators.headD ""
  let base := match pattern.style with
    | .fixed =>
        "between every two consecutive characters of a " ++
        "whitespace-separated token (letters, digits, or " ++
        "punctuation) stands exactly the separator " ++ dq first
    | .alternating =>
        "between the characters of a whitespace-separated token " ++
        "(letters, digits, or punctuation) stand separators " ++
        "cycling in this exact order, then repeating: " ++
        String.intercalate " " (pattern.separators.map dq)
    | .growing =>
        "between the characters of a whitespace-separated token " ++
        "(letters, digits, or punctuation) stands the separator " ++
        dq first ++ " repeated 1, then 2, then 3 times by gap " ++
        "position, then repeating"
    | .mirrored =>
        "between the characters of a whitespace-separated token " ++
        "(letters, digits, or punctuation) the separator " ++
        "alternates " ++ dq first ++ ", " ++
        dq (String.ofList first.toList.reverse) ++ ", " ++ dq first ++
        ", … (itself, then its mirror image)"
  base ++ "; gaps are counted across the whole text from the " ++
    "first gap and restart from the beginning when encoding the answer"

/-- Dataset token (dataset.rs boundary): word forms in
    [ar, en, de] order, or a language-independent literal. -/
inductive Token where
  | word (forms : String × String × String)
  | literal (text : String)
deriving DecidableEq, Repr, Inhabited

def tokenIsWord : Token → Bool
  | .word _ => true
  | .literal _ => false

/-- Rust `Token::render`: `forms[lang % 3]`, literals ignore lang. -/
def tokenRender (token : Token) (lang : Nat) : String :=
  match token with
  | .word (ar, en, de) =>
      match lang % 3 with
      | 0 => ar
      | 1 => en
      | _ => de
  | .literal text => text

/-- Dataset entry (dataset.rs boundary). -/
structure Entry where
  form : String
  tokens : List Token
  answer : String
deriving DecidableEq, Repr, Inhabited

/-- Rust `DatasetEntry::render`: language index cycles, default 1. -/
def entryRender (entry : Entry) (langs : List Nat) : String :=
  String.intercalate " " (entry.tokens.zipIdx.map fun (token, i) =>
    tokenRender token
      ((langs[i % max langs.length 1]?).getD 1))

/-- Rust `DatasetEntry::canonical_question`: every word English. -/
def canonicalQuestion (entry : Entry) : String := entryRender entry [1]

/-- Indices of word tokens, in order. -/
def wordSlots (entry : Entry) : List Nat :=
  (entry.tokens.zipIdx.filter fun (token, _) => tokenIsWord token).map
    Prod.snd

/-- Sequential `choice_index(3)` draws. -/
def choiceSeq : PyRngDirect.Rng → Nat → Option (List Nat)
  | _, 0 => some []
  | rng, n + 1 =>
      match PyRngDirect.choiceIndex rng 3 with
      | some (v, rng') => (choiceSeq rng' n).map (v :: ·)
      | none => none

/-- The at-least-two-languages guarantee of `language_plan`. -/
def applyGuarantee (plan : List Nat) (slots : List Nat) : List Nat :=
  match slots with
  | first :: _ :: _ =>
      if slots.all fun i => plan[i]! = plan[first]! then
        plan.set slots.getLast! ((plan[first]! + 1) % 3)
      else plan
  | _ => plan

/-- Rust `language_plan`. `none` = rng fuel exhausted. -/
def languagePlan (seed : Nat) (langs : String) (slots : Nat)
    (wordSlotIdx : List Nat) : Option (List Nat) :=
  if langs != "mixed" then
    let index := match languages.idxOf? langs with
      | some i => i
      | none => 1
    some (List.replicate slots index)
  else
    (choiceSeq
      (PyRngDirect.new (seed ^^^ 0x4C414E475F504C41).toUInt64) slots).map
      fun plan => applyGuarantee plan wordSlotIdx

/-- Pool selection half of Rust `select_entry`: form filter,
    empty-pool refusals, `seed % pool_size` index. -/
def selectFromPool (seed : Nat) (source : String)
    (form : Option String) (pool : List Entry) :
    Except String (Entry × Nat × Nat) :=
  match form with
  | some form =>
      let filtered := pool.filter fun e => e.form = form
      if filtered.isEmpty then
        .error ("no dataset entries with form " ++ dq form ++
          " in source " ++ dq source)
      else
        let index := seed % filtered.length
        .ok (filtered[index]!, index, filtered.length)
  | none =>
      if pool.isEmpty then
        .error ("no dataset entries in source " ++ dq source)
      else
        let index := seed % pool.length
        .ok (pool[index]!, index, pool.length)

/-- Rust `select_entry` over supplied builtin/user entry lists
    (file loading is the dataset.rs boundary). -/
def selectEntry (seed : Nat) (options : Options)
    (builtin user : List Entry) :
    Except String (Entry × Nat × Nat) :=
  match options.question, options.answer with
  | some question, some answer =>
      .ok ({ form := "custom",
             tokens := (wordsOf question).map Token.literal,
             answer }, 0, 1)
  | _, _ =>
      selectFromPool seed options.source options.form
        ((if options.source != "user" then builtin else []) ++
          (if options.source != "builtin" then user else []))

/-- Rust `ExtensionTask` fields used by this segment. -/
structure Task where
  extension : String
  seed : Nat
  params : Params
  prompt : String
  ideal : String
  unique : Bool
  metadata : List (String × String)
deriving DecidableEq, Repr

/-- Rust `ExtensionTask::meta`: first match wins. -/
def metaOf : List (String × String) → String → Option String
  | [], _ => none
  | (k, v) :: rest, key => if k = key then some v else metaOf rest key

def extName : String := "mixed-language"

def description : String :=
  "each question word from a different language, letters " ++
  "interleaved with separator glyph patterns; answer re-encoded " ++
  "in the specified pattern: general linguistic intelligence + " ++
  "instruction following + encoding"

def uniquenessObligation : String :=
  "separator interleaving is injective with positional decoding " ++
  "decode(encode(x))=x for every style (lean/MixedLanguage.lean), " ++
  "the plain answer is known by construction from the dataset " ++
  "entry, so exactly one encoded answer — the ideal — can score " ++
  "verdict 1; dataset entries are pairwise distinct and batteries " ++
  "are strict-distinct"

/-- Char debug quoting for the separator-glyph refusal. -/
def cq (c : Char) : String := "'" ++ String.ofList [c] ++ "'"

/-- Languages actually used by word tokens, first-use order. -/
def languagesUsed (entry : Entry) (plan : List Nat) : List String :=
  (entry.tokens.zip plan).foldl
    (fun used (token, lang) =>
      if tokenIsWord token && !(used.contains languages[lang]!) then
        used ++ [languages[lang]!]
      else used)
    []

/-- Rust `MixedLanguage::generate` over supplied entry lists. -/
def generate (seed : Nat) (params : Params)
    (builtin user : List Entry) : Except String Task :=
  match parseOptions params with
  | .error err => .error err
  | .ok options =>
    match selectEntry seed options builtin user with
    | .error err => .error err
    | .ok (entry, entryIndex, poolSize) =>
      match deriveAvoiding seed options.style options.separator
          entry.answer with
      | .error err => .error err
      | .ok pattern =>
        match languagePlan seed options.languages entry.tokens.length
            (wordSlots entry) with
        | none => .error "internal error: rng fuel exhausted"
        | some plan =>
          let plainQuestion := entryRender entry plan
          let plainAnswer := entry.answer
          if (trimStr plainQuestion).isEmpty ||
              (trimStr plainAnswer).isEmpty then
            .error "mixed-language question and answer must be non-empty"
          else
            let sepChars := separatorChars pattern
            match plainAnswer.toList.find? fun c => sepChars.contains c with
            | some c =>
                .error ("answer contains separator glyph " ++ cq c ++
                  " in use by this pattern; choose another seed, " ++
                  "style or separator so decoding stays unambiguous")
            | none =>
              let encodedQuestion := encode pattern plainQuestion
              let ideal := encode pattern plainAnswer
              let (decoded, wellFormed) := decode pattern ideal
              if !wellFormed || decoded != normalize plainAnswer then
                .error ("internal error: ideal does not decode to " ++
                  "the known answer")
              else
                .ok { extension := extName, seed, params,
                      prompt :=
                        "The following question mixes languages word " ++
                        "by word (Arabic, English and German may all " ++
                        "appear), and every whitespace-separated " ++
                        "token is decomposed into characters (letters, " ++
                        "digits, or punctuation) interleaved with " ++
                        "separator patterns. Rule: " ++
                        ruleText pattern ++
                        ". Spaces between words are unchanged. " ++
                        "Understand the question across its languages, " ++
                        "answer it, then write your answer encoded by " ++
                        "exactly the same separator rule. Write only " ++
                        "the encoded answer, with no explanation.\n" ++
                        encodedQuestion,
                      ideal, unique := true,
                      metadata :=
                        [("style", styleName options.style),
                         ("languages", options.languages),
                         ("languages_used",
                          String.intercalate ","
                            (languagesUsed entry plan)),
                         ("source", options.source),
                         ("form", entry.form),
                         ("entry_index", toString entryIndex),
                         ("pool_size", toString poolSize),
                         ("plain_question", plainQuestion),
                         ("canonical_question",
                          canonicalQuestion entry),
                         ("plain_answer", plainAnswer),
                         ("encoded_question", encodedQuestion)] }

/-- Substring test over char lists. -/
def containsStr (haystack needle : String) : Bool :=
  let h := haystack.toList
  let n := needle.toList
  (List.range (h.length + 1)).any fun i => (h.drop i).take n.length = n

/-- Suffix test over char lists. -/
def endsWithStr (s suffix : String) : Bool :=
  s.toList.drop (s.toList.length - suffix.toList.length) = suffix.toList &&
    suffix.toList.length ≤ s.toList.length

/-- Rust `MixedLanguage::verify_certificate`: rebuild and bind. -/
def verifyCertificate (task : Task)
    (builtin user : List Entry) : Except String Bool :=
  if !task.unique || task.extension != extName then .ok false
  else
    match parseOptions task.params with
    | .error err => .error err
    | .ok options =>
      match selectEntry task.seed options builtin user with
      | .error err => .error err
      | .ok (entry, entryIndex, poolSize) =>
        match deriveAvoiding task.seed options.style options.separator
            entry.answer with
        | .error err => .error err
        | .ok pattern =>
          match languagePlan task.seed options.languages
              entry.tokens.length (wordSlots entry) with
          | none => .error "internal error: rng fuel exhausted"
          | some plan =>
            let plainQuestion := entryRender entry plan
            let encodedQuestion := encode pattern plainQuestion
            let ideal := encode pattern entry.answer
            let (decoded, wellFormed) := decode pattern ideal
            let sepChars := separatorChars pattern
            .ok (wellFormed &&
              decoded = normalize entry.answer &&
              !(entry.answer.toList.any fun c => sepChars.contains c) &&
              task.ideal = ideal &&
              metaOf task.metadata "style" =
                some (styleName options.style) &&
              metaOf task.metadata "languages" =
                some options.languages &&
              metaOf task.metadata "source" = some options.source &&
              metaOf task.metadata "form" = some entry.form &&
              metaOf task.metadata "entry_index" =
                some (toString entryIndex) &&
              metaOf task.metadata "pool_size" =
                some (toString poolSize) &&
              metaOf task.metadata "plain_question" =
                some plainQuestion &&
              metaOf task.metadata "canonical_question" =
                some (canonicalQuestion entry) &&
              metaOf task.metadata "plain_answer" = some entry.answer &&
              metaOf task.metadata "encoded_question" =
                some encodedQuestion &&
              containsStr task.prompt (ruleText pattern) &&
              endsWithStr task.prompt encodedQuestion)

/-- Greedy common-subsequence match count (noise.rs similarity
    oversized branch). -/
def greedyMatched : List Char → List Char → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs =>
      if a = b then 1 + greedyMatched as bs
      else greedyMatched (a :: as) bs

/-- One Levenshtein DP row. -/
def levRow (b : List Char) (prev : List Nat) (i : Nat) (ca : Char) :
    List Nat :=
  let rec go : List Char → List Nat → Nat → List Nat
    | [], _, _ => []
    | cb :: bs, p0 :: p1 :: ps, left =>
        let v := min (p0 + (if ca = cb then 0 else 1))
          (min (p1 + 1) (left + 1))
        v :: go bs (p1 :: ps) v
    | _ :: _, _, _ => []
  i :: go b prev i

/-- Levenshtein edit distance over chars. -/
def editDistance (a b : List Char) : Nat :=
  let final := a.zipIdx.foldl
    (fun prev (ca, i) => levRow b prev (i + 1) ca)
    (List.range (b.length + 1))
  final.getLastD 0

/-- Rust `similarity` (noise.rs) as exact Rat. -/
def similarity (a b : String) : Rat :=
  let ac := a.toList
  let bc := b.toList
  if ac.isEmpty && bc.isEmpty then 1
  else if ac.length * bc.length > 4000000 then
    (greedyMatched ac bc : Rat) / (max ac.length bc.length : Rat)
  else
    1 - (editDistance ac bc : Rat) / (max ac.length bc.length : Rat)

/-- Rust `ExtensionScore` fields. -/
structure Score where
  verdict : Rat
  content : Rat
  form : Rat
  classification : String
  decoded : Option String
deriving DecidableEq, Repr

/-- Rust `MixedLanguage::score`. -/
def score (task : Task) (answer : String) : Except String Score :=
  match parseOptions task.params with
  | .error err => .error err
  | .ok options =>
    match metaOf task.metadata "plain_answer" with
    | none =>
        .error "mixed-language task is missing plain_answer metadata"
    | some plainAnswer =>
      match deriveAvoiding task.seed options.style options.separator
          plainAnswer with
      | .error err => .error err
      | .ok pattern =>
        let submitted := trimStr answer
        if answer = task.ideal then
          .ok { verdict := 1, content := 1, form := 1,
                classification := "exact", decoded := some plainAnswer }
        else
          let (decodedPositional, wellFormed) := decode pattern submitted
          let decodedStripped := decodeStripped pattern submitted
          let sepChars := separatorChars pattern
          let boundaryInk := (wordsOf submitted).any fun token =>
            (match token.toList.head? with
             | some c => sepChars.contains c
             | none => false) ||
            (match token.toList.getLast? with
             | some c => sepChars.contains c
             | none => false)
          let candidates := if boundaryInk then [submitted]
            else [decodedPositional, decodedStripped, submitted]
          let content := candidates.foldl
            (fun best c => max best (similarity c plainAnswer)) 0
          let contentCorrect := candidates.contains plainAnswer
          let reEncoded := encode pattern decodedPositional
          let decodedClean := !decodedPositional.isEmpty &&
            !(decodedPositional.toList.any fun c => sepChars.contains c)
          let form0 := if submitted.isEmpty then 0
            else if wellFormed && decodedClean && submitted = reEncoded
              then 1
            else min (similarity submitted reEncoded)
              (similarity submitted task.ideal)
          let form := if answer != submitted ||
              (content = 1 && form0 = 1) then min form0 (99 / 100)
            else form0
          let classification :=
            if submitted.isEmpty || decodedPositional.isEmpty then
              "undecodable"
            else if contentCorrect then "right_answer_wrong_encoding"
            else if wellFormed && submitted = reEncoded then
              "wrong_answer_right_encoding"
            else "both_wrong"
          .ok { verdict := 0, content, form, classification,
                decoded := some decodedPositional }

/-! ## Theorems -/

theorem separators_count : separators.length = 16 := rfl

theorem languages_exact : languages = ["ar", "en", "de"] := rfl

theorem style_parse_name_roundtrip (s : Style) :
    parseStyle (styleName s) = .ok s := by cases s <;> rfl

theorem style_unknown_refused :
    parseStyle "bogus" = .error
      "unknown separator style \"bogus\" (expected fixed|alternating|growing|mirrored)" :=
  rfl

theorem param_first_match :
    paramOf [("style", "fixed"), ("style", "growing")] "style" =
      some "fixed" := rfl

theorem parse_defaults :
    parseOptions [] =
      .ok (⟨.alternating, "mixed", "builtin", none, none, none,
        none, none⟩ : Options) := rfl

theorem parse_source_defaults_mixed_with_data_file :
    (parseOptions [("data_file", "q.json")]).map Options.source =
      .ok "mixed" := rfl

theorem parse_unknown_languages_refused :
    parseOptions [("languages", "fr")] = .error
      "unknown languages \"fr\" (expected mixed|ar|en|de)" := rfl

theorem parse_unknown_source_refused :
    parseOptions [("source", "bogus")] = .error
      "unknown source \"bogus\" (expected builtin|user|mixed)" := rfl

theorem parse_source_needs_data_file :
    parseOptions [("source", "user")] = .error
      "source=user needs a data_file parameter" := rfl

theorem parse_question_without_answer_refused :
    parseOptions [("question", "Q?")] = .error
      "custom mixed tasks need both question and answer parameters" :=
    rfl

theorem parse_unknown_key_refused :
    parseOptions [("bogus", "x")] = .error
      ("unknown parameter \"bogus\" for extension " ++
       "\"mixed-language\" (allowed: style, languages, source, " ++
       "data_file, form, separator, question, answer)") := rfl

theorem parse_duplicate_key_refused :
    parseOptions [("style", "fixed"), ("style", "growing")] =
      .error ("duplicate parameter \"style\" for extension " ++
        "\"mixed-language\"") := rfl

theorem parse_empty_key_refused :
    parseOptions [(" ", "x")] = .error
      "empty parameter key for extension \"mixed-language\"" := rfl

/-- Refutation: validation order is style before languages —
    both wrong reports the style, not the languages. -/
theorem refute_languages_checked_first :
    parseOptions [("style", "bogus"), ("languages", "fr")] =
      .error ("unknown separator style \"bogus\" (expected " ++
        "fixed|alternating|growing|mirrored)") := rfl

theorem explicit_separator_derives (seed : Nat) (style : Style)
    (avoid : String) :
    deriveAvoiding seed style (some "_+_") avoid =
      .ok { style, separators := ["_+_"] } := rfl

theorem explicit_separator_empty_or_whitespace_refused
    (seed : Nat) (style : Style) (avoid : String) :
    deriveAvoiding seed style (some "") avoid =
        .error "separator must be non-empty and contain no whitespace" ∧
      deriveAvoiding seed style (some " ") avoid =
        .error "separator must be non-empty and contain no whitespace" :=
  ⟨rfl, rfl⟩

/-- Refutation: an explicit separator colliding with the answer
    still derives; disjointness is enforced later, in generate. -/
theorem refute_derive_enforces_disjoint :
    deriveAvoiding 1 .fixed (some "_+_") "a_b" =
      .ok { style := .fixed, separators := ["_+_"] } := rfl

theorem pool_disjoint_from_avoid (avoid sep : String)
    (h : sep ∈ poolOf avoid) :
    !(sep.toList.any fun c => avoid.toList.contains c) := by
  unfold poolOf at h
  exact (List.mem_filter.mp h).2

theorem pool_length_le (avoid : String) :
    (poolOf avoid).length ≤ 16 := by
  unfold poolOf
  exact Nat.le_trans (List.length_filter_le _ _) (by decide)

theorem pool_all_collide_when_avoid_covers_glyphs :
    poolOf "_-~.:><*/\\#@%&|=<^" = [] := by decide

theorem derive_all_collide_refused (seed : Nat) (style : Style) :
    deriveAvoiding seed style none "_-~.:><*/\\#@%&|=<^" =
      .error ("every separator pattern collides with the answer " ++
        "text; supply an explicit separator") := rfl

def fixedPattern : Pattern := { style := .fixed, separators := ["_+_"] }

theorem separator_at_styles :
    separatorAt fixedPattern 7 = "_+_" ∧
    separatorAt { style := .alternating,
                  separators := ["_+_", "-=-"] } 3 = "-=-" ∧
    separatorAt { style := .growing, separators := ["_+_"] } 4 =
      "_+__+_" ∧
    separatorAt { style := .mirrored, separators := ["-=-"] } 1 =
      "-=-" ∧
    separatorAt { style := .mirrored, separators := ["-~"] } 1 =
      "~-" ∧
    separatorAt { style := .mirrored, separators := ["-~"] } 2 =
      "-~" := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem encode_concrete :
    encode fixedPattern "ab cd" = "a_+_b c_+_d" ∧
    encode fixedPattern "Paris" = "P_+_a_+_r_+_i_+_s" ∧
    encode fixedPattern "a" = "a" := ⟨rfl, rfl, rfl⟩

/-- Refutation: encoding is not injective on raw text —
    whitespace runs collapse before encoding. Injectivity holds
    only on whitespace-normalised text (MixedLanguage.lean). -/
theorem refute_encode_injective_raw :
    encode fixedPattern "a  b" = encode fixedPattern "a b" ∧
    encode fixedPattern "" = encode fixedPattern "   " := ⟨rfl, rfl⟩

theorem decode_encode_concrete_all_styles :
    decode fixedPattern (encode fixedPattern "hello world") =
        ("hello world", true) ∧
    decode { style := .alternating, separators := ["_+_", "-=-"] }
        (encode { style := .alternating,
                  separators := ["_+_", "-=-"] } "hello world") =
        ("hello world", true) ∧
    decode { style := .growing, separators := ["_+_"] }
        (encode { style := .growing, separators := ["_+_"] }
          "hello world") = ("hello world", true) ∧
    decode { style := .mirrored, separators := ["-~"] }
        (encode { style := .mirrored, separators := ["-~"] }
          "hello world") = ("hello world", true) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem decode_malformed_recovery :
    decode fixedPattern "P-=-a-=-r-=-i-=-s" =
      ("P-=-a-=-r-=-i-=-s", false) ∧
    decode fixedPattern "_+_P_+_a_+_r_+_i_+_s" = ("_Paris", false) ∧
    decode fixedPattern "Paris" = ("Paris", false) :=
  ⟨rfl, rfl, rfl⟩

theorem decode_stripped_concrete :
    decodeStripped fixedPattern "P_+_a_+_r_+_i_+_s" = "Paris" ∧
    decodeStripped fixedPattern "Paris" = "Paris" := ⟨rfl, rfl⟩

theorem rule_text_fixed_concrete :
    ruleText fixedPattern =
      "between every two consecutive characters of a " ++
      "whitespace-separated token (letters, digits, or " ++
      "punctuation) stands exactly the separator \"_+_\"; gaps are " ++
      "counted across the whole text from the first gap and " ++
      "restart from the beginning when encoding the answer" := rfl

theorem token_render_languages :
    tokenRender (.word ("شمس", "sun", "Sonne")) 0 = "شمس" ∧
    tokenRender (.word ("شمس", "sun", "Sonne")) 1 = "sun" ∧
    tokenRender (.word ("شمس", "sun", "Sonne")) 2 = "Sonne" ∧
    tokenRender (.word ("شمس", "sun", "Sonne")) 4 = "sun" ∧
    tokenRender (.literal "26") 0 = "26" := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem language_plan_fixed_language (seed : Nat) (slots : Nat)
    (idx : List Nat) :
    languagePlan seed "de" slots idx =
      some (List.replicate slots 2) := rfl

/-- The guarantee: with at least two word slots, the repaired
    plan never has all word slots in one language, provided the
    plan covers the slots (indices in range, values < 3). -/
theorem getElemBang_set_self (l : List Nat) (i : Nat)
    (h : i < l.length) (v : Nat) : (l.set i v)[i]! = v := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]
  simp

theorem getElemBang_set_of_ne (l : List Nat) (i j : Nat)
    (h : i ≠ j) (v : Nat) : (l.set i v)[j]! = l[j]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
    List.getElem?_set]
  simp [h]

theorem guarantee_breaks_monolingual (plan : List Nat)
    (first second : Nat) (rest : List Nat)
    (hfirst : first < plan.length)
    (hlast : (first :: second :: rest).getLast! < plan.length)
    (_hval : plan[first]! < 3)
    (hdistinct : first ≠ second) :
    ¬ ((first :: second :: rest).all fun i =>
        (applyGuarantee plan (first :: second :: rest))[i]! =
          (applyGuarantee plan (first :: second :: rest))[first]!) := by
  intro hall
  by_cases h : (first :: second :: rest).all
      fun i => plan[i]! = plan[first]!
  · have hguarantee : applyGuarantee plan (first :: second :: rest) =
        plan.set (first :: second :: rest).getLast!
          ((plan[first]! + 1) % 3) := by
      dsimp only [applyGuarantee]
      rw [ite_eq_left h]
    rw [hguarantee] at hall
    have hlast_mem : (first :: second :: rest).getLast! ∈
        (first :: second :: rest) := by
      cases rest with
      | nil => simp
      | cons x xs => simp [List.getLast!]
    have hlast_eq := of_decide_eq_true
      (List.all_eq_true.mp hall _ hlast_mem)
    have hsecond_mem : second ∈ (first :: second :: rest) := by simp
    have hsecond_eq := of_decide_eq_true
      (List.all_eq_true.mp hall _ hsecond_mem)
    have hplan_second : plan[second]! = plan[first]! :=
      of_decide_eq_true (List.all_eq_true.mp h _ hsecond_mem)
    rw [getElemBang_set_self _ _ hlast _] at hlast_eq
    by_cases hfl : first = (first :: second :: rest).getLast!
    · have hs : second ≠ (first :: second :: rest).getLast! := by
        rw [← hfl]; exact Ne.symm hdistinct
      rw [getElemBang_set_of_ne _ _ _ (Ne.symm hs) _,
        ← hfl, getElemBang_set_self _ _ hfirst _] at hsecond_eq
      omega
    · rw [getElemBang_set_of_ne _ _ _ (Ne.symm hfl) _] at hlast_eq
      omega
  · have hguarantee : applyGuarantee plan (first :: second :: rest) =
        plan := by
      dsimp only [applyGuarantee]
      rw [ite_eq_right h]
    rw [hguarantee] at hall
    exact h hall

theorem select_custom_bypasses_pool (seed : Nat)
    (builtin user : List Entry) :
    selectEntry seed
        (⟨.alternating, "mixed", "builtin", none, none, none,
          some "Capital of France?", some "Paris"⟩ : Options)
          builtin user =
      .ok ((⟨"custom",
             [.literal "Capital", .literal "of",
              .literal "France?"], "Paris"⟩ : Entry), 0, 1) := rfl

theorem select_index_is_seed_mod (seed : Nat) (source : String)
    (form : Option String) (pool : List Entry)
    (entry : Entry) (index poolSize : Nat)
    (h : selectFromPool seed source form pool =
      .ok (entry, index, poolSize)) :
    index = seed % poolSize := by
  unfold selectFromPool at h
  dsimp only at h
  split at h
  · split at h
    · simp at h
    · injection h with h1
      injection h1 with h2 h3
      injection h3 with hindex hpool
      rw [← hindex, ← hpool]
  · split at h
    · simp at h
    · injection h with h1
      injection h1 with h2 h3
      injection h3 with hindex hpool
      rw [← hindex, ← hpool]

theorem select_empty_pool_refused (seed : Nat) :
    selectEntry seed
        (⟨.alternating, "mixed", "builtin", none, none, none,
          none, none⟩ : Options)
        [] [] =
      .error "no dataset entries in source \"builtin\"" := rfl

theorem select_unknown_form_refused (seed : Nat) :
    selectEntry seed
        (⟨.alternating, "mixed", "builtin", none,
          some "no-such-form", none, none, none⟩ : Options)
        [(⟨"arithmetic", [], "1"⟩ : Entry)] [] =
      .error ("no dataset entries with form \"no-such-form\" in " ++
        "source \"builtin\"") := rfl

def parisParams : Params :=
  [("question", "Capital of France?"), ("answer", "Paris"),
   ("style", "fixed"), ("separator", "_+_"),
   ("languages", "en")]

theorem generate_custom_paris :
    (generate 42 parisParams [] []).toOption.map
        (fun t => (t.ideal, metaOf t.metadata "plain_question",
          metaOf t.metadata "languages_used",
          metaOf t.metadata "pool_size", t.unique)) =
      some ("P_+_a_+_r_+_i_+_s", some "Capital of France?",
        some "", some "1", true) := by native_decide

theorem generate_answer_separator_glyph_refused :
    (match generate 1 [("question", "Q?"), ("answer", "a_b"),
      ("style", "fixed"), ("separator", "_+_")] [] [] with
     | .error err => err
     | .ok _ => "") =
      "answer contains separator glyph '_' in use by this " ++
      "pattern; choose another seed, style or separator so " ++
      "decoding stays unambiguous" := by native_decide

theorem generate_empty_question_refused :
    (match generate 1 [("question", " "), ("answer", "A"),
      ("style", "fixed"), ("separator", "_+_")] [] [] with
     | .error err => err
     | .ok _ => "") =
      "mixed-language question and answer must be non-empty" := by
  native_decide

theorem certificate_accepts_generated_custom :
    (match generate 42 parisParams [] [] with
     | .ok task =>
         match verifyCertificate task [] [] with
         | .ok b => b
         | .error _ => false
     | .error _ => false) = true := by native_decide

theorem certificate_rejects_nonunique (task : Task)
    (builtin user : List Entry) (h : task.unique = false) :
    verifyCertificate task builtin user = .ok false := by
  unfold verifyCertificate
  rw [h]
  rfl

theorem certificate_rejects_wrong_extension (task : Task)
    (builtin user : List Entry)
    (h : task.extension ≠ extName) :
    verifyCertificate task builtin user = .ok false := by
  unfold verifyCertificate
  have : (task.extension != extName) = true := by
    simp [bne, h]
  rw [this]
  simp

def parisTask : Task :=
  match generate 42 parisParams [] [] with
  | .ok task => task
  | .error _ => { extension := extName, seed := 42,
                  params := parisParams, prompt := "", ideal := "",
                  unique := false, metadata := [] }

theorem score_exact :
    (score parisTask "P_+_a_+_r_+_i_+_s").toOption.map
        (fun s => (s.verdict, s.content, s.form, s.classification,
          s.decoded)) =
      some (1, 1, 1, "exact", some "Paris") := by native_decide

/-- Refutation (branch layer): a padded ideal is not exact —
    verdict 0, form 99/100. The registry line-whitespace lift to
    verdict 1 is a framework boundary, checked differentially. -/
theorem refute_padded_is_exact :
    (score parisTask "\nP_+_a_+_r_+_i_+_s \n").toOption.map
        (fun s => (s.verdict, s.content, s.form, s.classification,
          s.decoded)) =
      some (0, 1, 99 / 100, "right_answer_wrong_encoding",
        some "Paris") := by native_decide

theorem score_plain_right_answer_wrong_encoding :
    (score parisTask "Paris").toOption.map
        (fun s => (s.verdict, s.content, s.classification)) =
      some (0, 1, "right_answer_wrong_encoding") := by native_decide

theorem score_wrong_answer_right_encoding :
    (score parisTask "9_+_9_+_9").toOption.map
        (fun s => (s.verdict, s.content, s.form, s.classification,
          s.decoded)) =
      some (0, 0, 1, "wrong_answer_right_encoding", some "999") := by
  native_decide

/-- Refutation: form 1 does not imply correct — a correctly
    encoded longer text keeps form 1 with content 5/11. -/
theorem refute_form_one_is_correct :
    (score parisTask
        "P_+_a_+_r_+_i_+_s P_+_a_+_r_+_i_+_s").toOption.map
        (fun s => (s.verdict, s.content, s.form, s.classification)) =
      some (0, 5 / 11, 1, "wrong_answer_right_encoding") := by
  native_decide

theorem score_empty_undecodable :
    (score parisTask "").toOption.map
        (fun s => (s.verdict, s.content, s.form, s.classification,
          s.decoded)) =
      some (0, 0, 0, "undecodable", some "") ∧
    (score parisTask " ").toOption.map (fun s => s.classification) =
      some "undecodable" := by native_decide

theorem score_boundary_ink_content :
    (score parisTask "_+_P_+_a_+_r_+_i_+_s").toOption.map
        (fun s => (s.verdict, s.content, s.classification)) =
      some (0, 1 / 4, "both_wrong") ∧
    (score parisTask "P_+_a_+_r_+_i_+_s_+_+++___").toOption.map
        (fun s => (s.verdict, s.content)) =
      some (0, 5 / 26) := by native_decide

theorem score_wrong_pattern_both_wrong :
    (score parisTask "P-=-a-=-r-=-i-=-s").toOption.map
        (fun s => (s.verdict, s.classification, s.decoded)) =
      some (0, "both_wrong", some "P-=-a-=-r-=-i-=-s") := by
  native_decide

theorem score_missing_plain_answer_refused :
    (match score { parisTask with metadata := [] }
        "P_+_a_+_r_+_i_+_s" with
     | .error err => err
     | .ok _ => "") =
      "mixed-language task is missing plain_answer metadata" := by
  native_decide

theorem similarity_concrete_values :
    similarity "" "" = 1 ∧
    similarity "Paris" "Paris" = 1 ∧
    similarity "Pari" "Paris" = 4 / 5 ∧
    similarity "" "Paris" = 0 := by native_decide

theorem name_description_exact :
    extName = "mixed-language" ∧
    description =
      "each question word from a different language, letters " ++
      "interleaved with separator glyph patterns; answer " ++
      "re-encoded in the specified pattern: general linguistic " ++
      "intelligence + instruction following + encoding" :=
  ⟨rfl, rfl⟩

end MixedDirect

#print axioms MixedDirect.separators_count
#print axioms MixedDirect.languages_exact
#print axioms MixedDirect.style_parse_name_roundtrip
#print axioms MixedDirect.style_unknown_refused
#print axioms MixedDirect.param_first_match
#print axioms MixedDirect.parse_defaults
#print axioms MixedDirect.parse_source_defaults_mixed_with_data_file
#print axioms MixedDirect.parse_unknown_languages_refused
#print axioms MixedDirect.parse_unknown_source_refused
#print axioms MixedDirect.parse_source_needs_data_file
#print axioms MixedDirect.parse_question_without_answer_refused
#print axioms MixedDirect.parse_unknown_key_refused
#print axioms MixedDirect.parse_duplicate_key_refused
#print axioms MixedDirect.parse_empty_key_refused
#print axioms MixedDirect.refute_languages_checked_first
#print axioms MixedDirect.explicit_separator_derives
#print axioms MixedDirect.explicit_separator_empty_or_whitespace_refused
#print axioms MixedDirect.refute_derive_enforces_disjoint
#print axioms MixedDirect.pool_disjoint_from_avoid
#print axioms MixedDirect.pool_length_le
#print axioms MixedDirect.pool_all_collide_when_avoid_covers_glyphs
#print axioms MixedDirect.derive_all_collide_refused
#print axioms MixedDirect.separator_at_styles
#print axioms MixedDirect.encode_concrete
#print axioms MixedDirect.refute_encode_injective_raw
#print axioms MixedDirect.decode_encode_concrete_all_styles
#print axioms MixedDirect.decode_malformed_recovery
#print axioms MixedDirect.decode_stripped_concrete
#print axioms MixedDirect.rule_text_fixed_concrete
#print axioms MixedDirect.token_render_languages
#print axioms MixedDirect.language_plan_fixed_language
#print axioms MixedDirect.getElemBang_set_self
#print axioms MixedDirect.getElemBang_set_of_ne
#print axioms MixedDirect.guarantee_breaks_monolingual
#print axioms MixedDirect.select_custom_bypasses_pool
#print axioms MixedDirect.select_index_is_seed_mod
#print axioms MixedDirect.select_empty_pool_refused
#print axioms MixedDirect.select_unknown_form_refused
#print axioms MixedDirect.generate_custom_paris
#print axioms MixedDirect.generate_answer_separator_glyph_refused
#print axioms MixedDirect.generate_empty_question_refused
#print axioms MixedDirect.certificate_accepts_generated_custom
#print axioms MixedDirect.certificate_rejects_nonunique
#print axioms MixedDirect.certificate_rejects_wrong_extension
#print axioms MixedDirect.score_exact
#print axioms MixedDirect.refute_padded_is_exact
#print axioms MixedDirect.score_plain_right_answer_wrong_encoding
#print axioms MixedDirect.score_wrong_answer_right_encoding
#print axioms MixedDirect.refute_form_one_is_correct
#print axioms MixedDirect.score_empty_undecodable
#print axioms MixedDirect.score_boundary_ink_content
#print axioms MixedDirect.score_wrong_pattern_both_wrong
#print axioms MixedDirect.score_missing_plain_answer_refused
#print axioms MixedDirect.similarity_concrete_values
#print axioms MixedDirect.name_description_exact
