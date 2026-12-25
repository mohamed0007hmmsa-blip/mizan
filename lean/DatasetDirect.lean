/-
  DatasetDirect — direct Lean model of
  `crates/engine-extensions/src/dataset.rs` (848 lines; Team3
  next16, 2026-12-24; partial-model -> direct-model candidate,
  prepared isolated for coordinator integration).

  Why this segment: it is the input dataset of the mixed-language
  branch (mixed.rs is already direct-model; its 1638-entry built-in
  dataset and the user-dataset parser were not). Every public item
  is mirrored step-for-step: LANGUAGES, LANG_NAMES, VOCAB (48
  trilingual triples, mechanically extracted from the Rust source
  by gen_lean.py in the team dir, then differential-checked),
  Token::render/is_word, DatasetEntry::render (per-word language
  cycling, empty langs defaults to English) / canonical_question,
  vocab_word (index/lang modulo), builtin_dataset (enumeration
  order, forms, template tokens, answers for all seven sections),
  distinct_count, has_forbidden_format_char (exact codepoint
  ranges), parse_user_dataset (bounds, key checks, validation
  order, exact error strings), and the load_user_dataset decision
  layer (open/read/oversize/UTF-8/parse outcomes).

  Declared boundaries, named exactly:
  * `JsonValue::parse` (crates/engine-text/src/custom.rs, itself
    partial-model) is a parameter: `parseUserDataset` takes the
    already-parsed `Json` (or the parser's error string, wrapped
    exactly as Rust wraps it). JSON syntax and parser error text
    are custom.rs's segment, not this one; `Json.get` (last
    duplicate key wins) and `as_str` are mirrored here because
    dataset.rs's behaviour depends on them. Float payloads are
    carried as raw text: dataset.rs only discriminates variants.
  * File IO in load_user_dataset is a parameter (open/read error
    strings, byte count, UTF-8 decode outcome); the capped-read
    allocation bound itself is IO behaviour, differential-checked
    on real files, not modelled. Byte lengths are exact UTF-8
    lengths (utf8Len), differential-checked.
  * Rust `char::is_whitespace` is the Unicode White_Space property
    (25 codepoints, listed exactly); `char::is_control` is Cc
    (0x00-0x1F, 0x7F-0x9F). Both exact, sweep-checked.
  * `{:?}` debug escaping (rustDebug) mirrors Rust for quotes,
    backslash, \n \r \t \0 and other control characters
    (\u{...}); exotic Unicode non-printables beyond the control
    ranges are the declared boundary (same as GlyphDirect).
  * HashSet/HashMap iteration order is never observed by
    dataset.rs (only membership/count), so lists model them.
  * `native_decide` is used for the whole-dataset concrete
    checks (length, form counts, distinctness, boundary entries,
    whitespace-set size, and the refutations over all 1638
    entries): those theorems depend on a per-theorem
    `_native.native_decide` axiom, disclosed per-theorem by `#print axioms`, zero sorryAx.
    Everything else is kernel `decide`/`rfl`/structural proof.
  * Model != executed Rust (differential-tested, not extracted;
    executed Rust = Lean remains 0/101 segments). No sculpting
    leaf moves: no leaf states dataset enumeration or user-data
    validation; binding stays 28/73.
-/

namespace DatasetDirect

/-- Rust `LANGUAGES`. -/
def languages : List String := ["ar", "en", "de"]

/-- Rust `LANG_NAMES[target][spoken]`. -/
def langNames : List (List String) := [["العربية", "Arabic", "Arabisch"], ["الإنجليزية", "English", "Englisch"], ["الألمانية", "German", "Deutsch"]]

/-- Rust `VOCAB`: 48 (Arabic, English, German) triples. -/
def vocab : List (String × String × String) :=
  [("شمس", "sun", "Sonne"),
    ("قمر", "moon", "Mond"),
    ("بحر", "sea", "Meer"),
    ("نهر", "river", "Fluss"),
    ("جبل", "mountain", "Berg"),
    ("شجرة", "tree", "Baum"),
    ("زهرة", "flower", "Blume"),
    ("كتاب", "book", "Buch"),
    ("باب", "door", "Tür"),
    ("نافذة", "window", "Fenster"),
    ("بيت", "house", "Haus"),
    ("مدينة", "city", "Stadt"),
    ("قرية", "village", "Dorf"),
    ("طريق", "road", "Straße"),
    ("جسر", "bridge", "Brücke"),
    ("حديقة", "garden", "Garten"),
    ("سوق", "market", "Markt"),
    ("مدرسة", "school", "Schule"),
    ("مكتبة", "library", "Bibliothek"),
    ("مستشفى", "hospital", "Krankenhaus"),
    ("قطار", "train", "Zug"),
    ("سفينة", "ship", "Schiff"),
    ("طائرة", "plane", "Flugzeug"),
    ("سيارة", "car", "Auto"),
    ("حصان", "horse", "Pferd"),
    ("كلب", "dog", "Hund"),
    ("قطة", "cat", "Katze"),
    ("طائر", "bird", "Vogel"),
    ("سمكة", "fish", "Fisch"),
    ("خبز", "bread", "Brot"),
    ("ماء", "water", "Wasser"),
    ("حليب", "milk", "Milch"),
    ("قهوة", "coffee", "Kaffee"),
    ("شاي", "tea", "Tee"),
    ("سكر", "sugar", "Zucker"),
    ("ملح", "salt", "Salz"),
    ("تفاح", "apple", "Apfel"),
    ("برتقال", "orange", "Orange"),
    ("عنب", "grapes", "Trauben"),
    ("ليمون", "lemon", "Zitrone"),
    ("يد", "hand", "Hand"),
    ("عين", "eye", "Auge"),
    ("قلب", "heart", "Herz"),
    ("رأس", "head", "Kopf"),
    ("وقت", "time", "Zeit"),
    ("يوم", "day", "Tag"),
    ("ليل", "night", "Nacht"),
    ("نجم", "star", "Stern")]

/-- Rust `Token`: `Word([ar, en, de])` or `Literal(text)`. -/
inductive Tok
  | word (ar en de : String)
  | lit (text : String)
deriving DecidableEq, Repr

/-- Rust `Token::render`: `forms[lang % 3]`, literals ignore lang. -/
def Tok.render : Tok → Nat → String
  | .word ar en de, lang =>
      match lang % 3 with
      | 0 => ar
      | 1 => en
      | _ => de
  | .lit text, _ => text

/-- Rust `Token::is_word`. -/
def Tok.isWord : Tok → Bool
  | .word _ _ _ => true
  | .lit _ => false

/-- Rust `DatasetEntry`. -/
structure Entry where
  form : String
  tokens : List Tok
  answer : String
deriving DecidableEq, Repr

/-- Rust `DatasetEntry::render`: token i in
    `langs[i % max(langs.len, 1)]`, default 1 (English) when the
    index is absent (empty langs), joined with single spaces. -/
def Entry.render (e : Entry) (langs : List Nat) : String :=
  String.intercalate " " (e.tokens.mapIdx fun i t =>
    t.render ((langs[i % max langs.length 1]?).getD 1))

/-- Rust `canonical_question`: every word in English. -/
def Entry.canonical (e : Entry) : String := e.render [1]

/-- Rust `vocab_word`: `VOCAB[index % 48][lang % 3]`. The `none`
    branch is unreachable (`index % 48 < 48 = vocab.length`,
    `vocabWord_none_unreachable` below). -/
def vocabWord (index lang : Nat) : String :=
  match vocab[index % 48]? with
  | some (ar, en, de) =>
      match lang % 3 with
      | 0 => ar
      | 1 => en
      | _ => de
  | none => ""

/-- Inclusive stepped range, Rust `(lo..=hi).step_by(step)`. -/
def stepped (lo hi step : Nat) : List Nat :=
  (List.range (hi + 1)).filter fun x =>
    lo ≤ x && (x - lo) % step == 0

/-- Inclusive range, Rust `lo..=hi`. -/
def incl (lo hi : Nat) : List Nat := List.range' lo (hi + 1 - lo)

def reverseWord (w : String) : String := String.ofList w.toList.reverse
def firstChar (w : String) : String :=
  match w.toList with | c :: _ => String.ofList [c] | [] => ""
def lastChar (w : String) : String :=
  match w.toList.getLast? with | some c => String.ofList [c] | none => ""

/-- builtin_dataset section 1a: addition/subtraction grids.
    Rust integers are i32 here, so subtraction answers go negative. -/
def arithAddSub : List Entry :=
  (stepped 12 98 7).flatMap fun (a : Nat) =>
  (stepped 11 89 9).flatMap fun (b : Nat) =>
    [⟨"arithmetic",
       [.word "ما" "What" "Was", .word "ناتج" "is" "ist",
        .lit (toString a), .lit "+", .lit (toString b)],
       toString (a + b)⟩,
     ⟨"arithmetic",
       [.word "ما" "What" "Was", .word "ناتج" "is" "ist",
        .lit (toString a), .lit "-", .lit (toString b)],
       toString ((a : Int) - (b : Int))⟩]

/-- Section 1b: multiplication grid. -/
def arithMul : List Entry :=
  (incl 6 19).flatMap fun a =>
  (incl 3 9).map fun b =>
    ⟨"arithmetic",
     [.word "احسب" "Compute" "Berechne", .lit (toString a),
      .lit "*", .lit (toString b)],
     toString (a * b)⟩

/-- Section 2: translation, every word, every direction
    (source ≠ target); target-name token is LANG_NAMES[target]. -/
def translation : List Entry :=
  (List.range 48).flatMap fun index =>
  (List.range 3).flatMap fun source =>
  (langNames.zipIdx).filterMap fun (names, target) =>
    if source == target then none
    else some ⟨"translation",
      [.word "ترجم" "Translate" "Übersetze",
       .lit (vocabWord index source),
       .word "إلى" "to" "ins",
       .word (names[0]?.getD "") (names[1]?.getD "") (names[2]?.getD "")],
      vocabWord index target⟩

/-- Section 3: reversal / letter-count / first / last letter,
    every vocabulary word in every language. -/
def wordTasks : List Entry :=
  (List.range 48).flatMap fun index =>
  (List.range 3).flatMap fun lang =>
    let w := vocabWord index lang
    [⟨"reverse",
       [.word "اعكس" "Reverse" "Kehre", .word "كلمة" "word" "Wort",
        .lit w], reverseWord w⟩,
     ⟨"letter-count",
       [.word "كم" "How" "Wie", .word "حرفا" "many" "viele",
        .word "في" "letters" "Buchstaben", .lit w],
       toString w.toList.length⟩,
     ⟨"first-letter",
       [.word "ما" "What" "Was", .word "أول" "first" "erster",
        .word "حرف" "letter" "Buchstabe", .word "في" "of" "von",
        .lit w], firstChar w⟩,
     ⟨"last-letter",
       [.word "ما" "What" "Was", .word "آخر" "last" "letzter",
        .word "حرف" "letter" "Buchstabe", .word "في" "of" "von",
        .lit w], lastChar w⟩]

/-- Section 4: arithmetic-progression next term. -/
def sequences : List Entry :=
  (stepped 2 40 2).flatMap fun start =>
  (incl 2 9).map fun step =>
    ⟨"sequence",
     [.word "ما" "What" "Was", .word "التالي" "next" "nächste",
      .word "في" "in" "in", .word "المتتالية" "the" "der",
      .word "الحسابية" "arithmetic" "arithmetischen",
      .word "ذات" "sequence" "Folge", .word "الفرق" "with" "mit",
      .word "الثابت" "constant" "konstantem",
      .word "بين" "difference" "Abstand",
      .lit (String.intercalate ","
        ((List.range 4).map fun i => toString (start + i * step)))],
     toString (start + 4 * step)⟩

/-- Section 5: comparison, larger of two (a ≠ b). -/
def comparison : List Entry :=
  (stepped 15 95 8).flatMap fun a =>
  (stepped 13 91 11).filterMap fun b =>
    if a == b then none
    else some ⟨"comparison",
      [.word "أيهما" "Which" "Welche", .word "أكبر" "larger" "größer",
       .lit (toString a), .word "أم" "or" "oder", .lit (toString b)],
      toString (max a b)⟩

/-- Section 6: parity / doubling / halving. -/
def parityDoubleHalf : List Entry :=
  (incl 3 80).flatMap fun n =>
    [⟨"parity",
       [.word "هل" "Is" "Ist", .lit (toString n),
        .word "زوجي" "even" "gerade", .word "أم" "or" "oder",
        .word "فردي" "odd" "ungerade",
        .lit "(answer in English: even or odd)"],
       if n % 2 == 0 then "even" else "odd"⟩,
     ⟨"double",
       [.word "ما" "What" "Was", .word "ضعف" "double" "doppelt",
        .lit (toString n)], toString (2 * n)⟩]
    ++ (if n % 2 == 0 then
          [⟨"half",
             [.word "ما" "What" "Was", .word "نصف" "half" "halb",
              .lit (toString n)], toString (n / 2)⟩]
        else [])

/-- Rust `builtin_dataset`: sections concatenated in order. -/
def builtinDataset : List Entry :=
  arithAddSub ++ arithMul ++ translation ++ wordTasks ++
  sequences ++ comparison ++ parityDoubleHalf

/-- Append-if-absent deduplication (HashSet membership count). -/
def dedup {α : Type} [BEq α] (l : List α) : List α :=
  l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- Rust `distinct_count`: distinct (canonical, answer) pairs. -/
def distinctCount (entries : List Entry) : Nat :=
  (dedup (entries.map fun e => (e.canonical, e.answer))).length

/-- Unicode White_Space property (Rust `char::is_whitespace`):
    exactly these 25 codepoints. -/
def isWhitespaceCp (n : Nat) : Bool :=
  (0x09 ≤ n && n ≤ 0x0D) || n == 0x20 || n == 0x85 || n == 0xA0 ||
  n == 0x1680 || (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 ||
  n == 0x2029 || n == 0x202F || n == 0x205F || n == 0x3000

/-- Rust `char::is_control`: general category Cc. -/
def isControlCp (n : Nat) : Bool :=
  n < 0x20 || (0x7F ≤ n && n ≤ 0x9F)

/-- Rust `has_forbidden_format_char`, codepoint predicate:
    control, or the exact format/invisible ranges listed in Rust. -/
def isForbiddenCp (n : Nat) : Bool :=
  isControlCp n ||
  n == 0x00AD || n == 0x034F || (0x0600 ≤ n && n ≤ 0x0605) ||
  n == 0x061C || n == 0x06DD || n == 0x070F || n == 0x0890 ||
  n == 0x0891 || n == 0x08E2 || n == 0x115F || n == 0x1160 ||
  n == 0x17B4 || n == 0x17B5 || n == 0x180E ||
  (0x200B ≤ n && n ≤ 0x200F) || (0x202A ≤ n && n ≤ 0x202E) ||
  (0x2060 ≤ n && n ≤ 0x2064) || (0x2066 ≤ n && n ≤ 0x206F) ||
  n == 0x2800 || n == 0xFEFF || n == 0xFFA0 ||
  (0xFFF9 ≤ n && n ≤ 0xFFFB) || n == 0x110BD || n == 0x110CD ||
  (0x13430 ≤ n && n ≤ 0x13438) || (0x1BCA0 ≤ n && n ≤ 0x1BCA3) ||
  (0x1D173 ≤ n && n ≤ 0x1D17A) || n == 0xE0001 ||
  (0xE0020 ≤ n && n ≤ 0xE007F)

def hasForbiddenFormatChar (text : String) : Bool :=
  text.toList.any fun c => isForbiddenCp c.toNat

/-- Rust `str::split_whitespace` word list. -/
def wordsOf (text : String) : List String :=
  let rec go : List Char → List Char → List String
    | [], cur => if cur.isEmpty then [] else [String.ofList cur.reverse]
    | c :: cs, cur =>
        if isWhitespaceCp c.toNat then
          (if cur.isEmpty then [] else [String.ofList cur.reverse]) ++
            go cs []
        else go cs (c :: cur)
  go text.toList []

/-- Rust `text.trim().is_empty()`. -/
def trimIsEmpty (text : String) : Bool :=
  text.toList.all fun c => isWhitespaceCp c.toNat

/-- Exact UTF-8 byte length (Rust `str::len`). -/
def charUtf8Len (c : Char) : Nat :=
  let n := c.toNat
  if n < 0x80 then 1 else if n < 0x800 then 2
  else if n < 0x10000 then 3 else 4

def utf8Len (text : String) : Nat :=
  (text.toList.map charUtf8Len).sum

/-- Lowercase hex without leading zeros (Rust `\u{...}` body). -/
def toHex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- Rust `{:?}` for a string, declared boundary in header. -/
def rustDebug (text : String) : String :=
  "\"" ++ String.join (text.toList.map fun c =>
    match c with
    | '"' => "\\\""
    | '\\' => "\\\\"
    | '\n' => "\\n"
    | '\r' => "\\r"
    | '\t' => "\\t"
    | '\x00' => "\\0"
    | _ => if isControlCp c.toNat then "\\u{" ++ toHex c.toNat ++ "}"
           else String.ofList [c]) ++ "\""

/-- Mirror of `engine_text::custom::JsonValue` as dataset.rs sees
    it. Float payload is raw text (only the variant matters). -/
inductive Json
  | null
  | bool (b : Bool)
  | int (raw : String)
  | float (raw : String)
  | str (s : String)
  | arr (items : List Json)
  | obj (pairs : List (String × Json))
deriving BEq, Repr

/-- Rust `JsonValue::get`: last duplicate key wins; non-object
    yields none. -/
def Json.get : Json → String → Option Json
  | .obj pairs, key =>
      (pairs.reverse.find? fun p => p.1 == key).map Prod.snd
  | _, _ => none

/-- Rust `JsonValue::as_str`. -/
def Json.asStr : Json → Option String
  | .str s => some s
  | _ => none

def maxDatasetBytes : Nat := 64 * 1024 * 1024
def maxEntries : Nat := 1000000
def maxFieldBytes : Nat := 64 * 1024

/-- Rust `check_keys` closure: per key, duplicate check first,
    then unknown-key check; first failure wins, in document order. -/
def checkKeys (pairs : List (String × Json)) (allowed : List String)
    (what : String) : Except String Unit :=
  let rec go : List (String × Json) → List String → Except String Unit
    | [], _ => .ok ()
    | (key, _) :: rest, seen =>
        if seen.contains key then
          .error s!"{what}: duplicate key {rustDebug key}"
        else if !(allowed.contains key) then
          .error s!"{what}: unknown key {rustDebug key} (allowed: {String.intercalate ", " allowed})"
        else go rest (key :: seen)
  go pairs []

/-- Per-entry loop of `parse_user_dataset`, validation order
    exactly as Rust: keys, question, answer, trim-empty, field
    bytes, question whitespace collapse, answer whitespace
    collapse, forbidden chars, duplicate pair, ambiguity
    (same question, different answer), form label. -/
def parseItems : Nat → List Json → List Entry →
    List (String × String) → List (String × String) →
    Except String (List Entry)
  | _, [], entries, _, _ => .ok entries.reverse
  | i, item :: rest, entries, seen, byQuestion => do
      let _ ← match item with
      | .obj pairs =>
          checkKeys pairs ["question", "answer", "form"]
            s!"user dataset entry {i}"
      | _ => .ok ()
      let question ← match (item.get "question").bind Json.asStr with
        | some q => .ok q
        | none => .error s!"user dataset entry {i}: missing string \"question\""
      let answer ← match (item.get "answer").bind Json.asStr with
        | some a => .ok a
        | none => .error s!"user dataset entry {i}: missing string \"answer\""
      if trimIsEmpty question || trimIsEmpty answer then
        .error s!"user dataset entry {i}: question and answer must be non-empty"
      else if utf8Len question > maxFieldBytes ||
          utf8Len answer > maxFieldBytes then
        .error s!"user dataset entry {i}: question/answer exceeds the {maxFieldBytes}-byte bound"
      else if String.intercalate " " (wordsOf question) != question then
        .error s!"user dataset entry {i}: question whitespace would be silently collapsed by rendering; use single spaces"
      else if String.intercalate " " (wordsOf answer) != answer then
        .error s!"user dataset entry {i}: answer whitespace would be silently collapsed by encoding; use single spaces"
      else if hasForbiddenFormatChar question ||
          hasForbiddenFormatChar answer then
        .error s!"user dataset entry {i}: question/answer contains a control, zero-width or bidi-format character"
      else if seen.contains (question, answer) then
        .error s!"user dataset entry {i}: duplicate question+answer {rustDebug question}"
      else
        if (match byQuestion.find? (fun p => p.1 == question) with
            | some (_, previous) => previous != answer
            | none => false) then
          .error s!"user dataset entry {i}: question {rustDebug question} already has a different answer; no unique ideal"
        else
          let byQuestion' :=
            if byQuestion.any (fun p => p.1 == question) then byQuestion
            else (question, answer) :: byQuestion
          match item.get "form" with
          | none =>
              parseItems (i + 1) rest
                (⟨"custom", (wordsOf question).map Tok.lit, answer⟩ ::
                  entries)
                ((question, answer) :: seen) byQuestion'
          | some v =>
              match v.asStr with
              | some form =>
                  if !form.isEmpty && utf8Len form ≤ 128 &&
                      !(form.toList.any fun c =>
                        isWhitespaceCp c.toNat) &&
                      !hasForbiddenFormatChar form then
                    parseItems (i + 1) rest
                      (⟨form, (wordsOf question).map Tok.lit,
                        answer⟩ :: entries)
                      ((question, answer) :: seen) byQuestion'
                  else
                    .error s!"user dataset entry {i}: \"form\" must be a non-empty string of at most 128 bytes with no whitespace or format characters"
              | none =>
                  .error s!"user dataset entry {i}: \"form\" must be a non-empty string of at most 128 bytes with no whitespace or format characters"

/-- Rust `parse_user_dataset`, with `JsonValue::parse` supplied as
    `parsed` (declared boundary) and the input byte length given
    (exact UTF-8 length; see `parseUserDatasetText`). -/
def parseUserDataset (byteLen : Nat) (parsed : Except String Json) :
    Except String (List Entry) := do
  if byteLen > maxDatasetBytes then
    .error s!"user dataset of {byteLen} bytes exceeds the {maxDatasetBytes}-byte bound"
  else
    let value ← match parsed with
      | .ok v => .ok v
      | .error e => .error s!"invalid user dataset JSON: {e}"
    match value with
    | .obj pairs => checkKeys pairs ["items"] "user dataset"
    | _ => .ok ()
    let items ← match value with
      | .arr items => .ok items
      | .obj _ =>
          match value.get "items" with
          | some (.arr items) => .ok items
          | _ => .error "user dataset must be a JSON array of {question, answer} or {\"items\": [...]}"
      | _ => .error "user dataset must be a JSON array of {question, answer} or {\"items\": [...]}"
    if items.isEmpty then
      .error "user dataset is empty"
    else if items.length > maxEntries then
      .error s!"user dataset has {items.length} entries, above the {maxEntries}-entry bound"
    else
      parseItems 0 items [] [] []

/-- `parse_user_dataset(text)` with byte length computed exactly. -/
def parseUserDatasetText (text : String)
    (parsed : Except String Json) : Except String (List Entry) :=
  parseUserDataset (utf8Len text) parsed

/-- Outcome of the IO part of `load_user_dataset` (declared
    boundary): open error, read error, or bytes read with their
    UTF-8 decode outcome. -/
inductive LoadOutcome
  | openError (msg : String)
  | readError (msg : String)
  | bytes (count : Nat) (decoded : Except String String)
deriving Repr

/-- Rust `load_user_dataset` decision layer. `parsed` is the
    `JsonValue::parse` outcome for the decoded text. -/
def loadUserDataset (path : String) (outcome : LoadOutcome)
    (parsed : Except String Json) : Except String (List Entry) :=
  match outcome with
  | .openError e =>
      .error s!"cannot read user dataset {rustDebug path}: {e}"
  | .readError e =>
      .error s!"cannot read user dataset {rustDebug path}: {e}"
  | .bytes count decoded =>
      if count > maxDatasetBytes then
        .error s!"user dataset {rustDebug path} exceeds the {maxDatasetBytes}-byte bound"
      else match decoded with
        | .error e =>
            .error s!"user dataset {rustDebug path} is not valid UTF-8: {e}"
        | .ok text => parseUserDatasetText text parsed

/-- Core Lean has no `DecidableEq (Except ε α)` instance; local
    one so concrete parse/load equalities are `decide`-checkable. -/
local instance [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b => match decEq a b with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by intro he; cases he; exact h rfl)
  | .error a, .error b => match decEq a b with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by intro he; cases he; exact h rfl)
  | .ok _, .error _ => isFalse (by intro he; cases he)
  | .error _, .ok _ => isFalse (by intro he; cases he)

/-! ## Theorems -/

theorem languages_length : languages.length = 3 := rfl
#print axioms languages_length

theorem vocab_length : vocab.length = 48 := rfl
#print axioms vocab_length

theorem langNames_shape :
    langNames.length = 3 ∧
    (langNames.map List.length) = [3, 3, 3] := by decide
#print axioms langNames_shape

theorem vocab_arabic_column_distinct :
    (dedup (vocab.map Prod.fst)).length = 48 := by decide
#print axioms vocab_arabic_column_distinct

theorem vocab_english_column_distinct :
    (dedup (vocab.map fun t => t.2.1)).length = 48 := by decide
#print axioms vocab_english_column_distinct

theorem vocab_german_column_distinct :
    (dedup (vocab.map fun t => t.2.2)).length = 48 := by decide
#print axioms vocab_german_column_distinct

/-- No vocabulary word contains a space (separator safety). -/
theorem vocab_no_spaces :
    vocab.all (fun t =>
      !(t.1.toList.contains ' ') && !(t.2.1.toList.contains ' ') &&
      !(t.2.2.toList.contains ' ')) = true := by decide
#print axioms vocab_no_spaces

theorem tok_render_word_mod (ar en de : String) (lang : Nat) :
    (Tok.word ar en de).render (lang + 3) =
      (Tok.word ar en de).render lang := by
  simp only [Tok.render]
  rw [Nat.add_mod_right]
#print axioms tok_render_word_mod

theorem tok_render_lit_any (s : String) (lang : Nat) :
    (Tok.lit s).render lang = s := rfl
#print axioms tok_render_lit_any

theorem tok_isWord_word (ar en de : String) :
    (Tok.word ar en de).isWord = true := rfl
#print axioms tok_isWord_word

theorem tok_isWord_lit (s : String) :
    (Tok.lit s).isWord = false := rfl
#print axioms tok_isWord_lit

theorem canonical_is_english_render (e : Entry) :
    e.canonical = e.render [1] := rfl
#print axioms canonical_is_english_render

theorem vocabWord_index_periodic (i lang : Nat) :
    vocabWord (i + 48) lang = vocabWord i lang := by
  simp only [vocabWord, Nat.add_mod_right]
#print axioms vocabWord_index_periodic

theorem vocabWord_lang_periodic (i lang : Nat) :
    vocabWord i (lang + 3) = vocabWord i lang := by
  simp only [vocabWord, Nat.add_mod_right]
#print axioms vocabWord_lang_periodic

theorem vocabWord_none_unreachable (i : Nat) :
    (vocab[i % 48]?).isSome = true := by
  have h : i % 48 < vocab.length := by
    rw [vocab_length]; exact Nat.mod_lt i (by decide)
  simp [List.getElem?_eq_getElem h]
#print axioms vocabWord_none_unreachable

theorem stepped_add_grid :
    stepped 12 98 7 =
      [12, 19, 26, 33, 40, 47, 54, 61, 68, 75, 82, 89, 96] := by
  decide
#print axioms stepped_add_grid

theorem builtin_length : builtinDataset.length = 1638 := by
  native_decide
#print axioms builtin_length

theorem builtin_form_counts :
    (builtinDataset.filter (·.form == "arithmetic")).length = 332 ∧
    (builtinDataset.filter (·.form == "translation")).length = 288 ∧
    (builtinDataset.filter (·.form == "reverse")).length = 144 ∧
    (builtinDataset.filter (·.form == "letter-count")).length = 144 ∧
    (builtinDataset.filter (·.form == "first-letter")).length = 144 ∧
    (builtinDataset.filter (·.form == "last-letter")).length = 144 ∧
    (builtinDataset.filter (·.form == "sequence")).length = 160 ∧
    (builtinDataset.filter (·.form == "comparison")).length = 87 ∧
    (builtinDataset.filter (·.form == "parity")).length = 78 ∧
    (builtinDataset.filter (·.form == "double")).length = 78 ∧
    (builtinDataset.filter (·.form == "half")).length = 39 := by
  native_decide
#print axioms builtin_form_counts

/-- The headline distinctness claim, in the model: every one of
    the 1638 canonical question+answer pairs is distinct. -/
theorem builtin_all_distinct :
    distinctCount builtinDataset = 1638 := by native_decide
#print axioms builtin_all_distinct

theorem builtin_answers_tokens_nonempty :
    builtinDataset.all (fun e =>
      !e.answer.isEmpty && !e.tokens.isEmpty) = true := by
  native_decide
#print axioms builtin_answers_tokens_nonempty

theorem builtin_first_entry :
    builtinDataset[0]?.map (fun e => (e.form, e.canonical, e.answer)) =
      some ("arithmetic", "What is 12 + 11", "23") := by native_decide
#print axioms builtin_first_entry

theorem builtin_last_entry :
    builtinDataset[1637]?.map (fun e => (e.form, e.canonical, e.answer)) =
      some ("half", "What half 80", "40") := by native_decide
#print axioms builtin_last_entry

theorem dedup_foldl_length_le {α : Type} [BEq α]
    (l acc : List α) :
    (l.foldl (fun a x => if a.contains x then a else a ++ [x])
      acc).length ≤ acc.length + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.length_cons]
      split
      · have := ih (acc := acc); omega
      · have := ih (acc := acc ++ [x])
        simp at this ⊢; omega

theorem distinctCount_le_length (entries : List Entry) :
    distinctCount entries ≤ entries.length := by
  have h := dedup_foldl_length_le
    (entries.map fun e => (e.canonical, e.answer)) ([] : List (String × String))
  simp [distinctCount, dedup] at h ⊢
  exact h
#print axioms distinctCount_le_length

theorem distinctCount_empty : distinctCount [] = 0 := rfl
#print axioms distinctCount_empty

theorem forbidden_zwsp : isForbiddenCp 0x200B = true := by decide
#print axioms forbidden_zwsp

theorem forbidden_bidi_override : isForbiddenCp 0x202E = true := by
  decide
#print axioms forbidden_bidi_override

theorem forbidden_bom : isForbiddenCp 0xFEFF = true := by decide
#print axioms forbidden_bom

theorem forbidden_soft_hyphen : isForbiddenCp 0x00AD = true := by
  decide
#print axioms forbidden_soft_hyphen

theorem forbidden_control : isForbiddenCp 0x0000 = true ∧
    isForbiddenCp 0x0085 = true ∧ isForbiddenCp 0x007F = true := by
  decide
#print axioms forbidden_control

/-- Ordinary combining marks stay legal (Arabic diacritic). -/
theorem arabic_diacritic_legal : isForbiddenCp 0x064B = false := by
  decide
#print axioms arabic_diacritic_legal

theorem whitespace_nbsp : isWhitespaceCp 0x00A0 = true := by decide
#print axioms whitespace_nbsp

theorem whitespace_set_size :
    ((List.range 0x110000).filter isWhitespaceCp).length = 25 := by
  native_decide
#print axioms whitespace_set_size

theorem wordsOf_collapses : wordsOf "  a \t b\n c " = ["a", "b", "c"] := by
  decide
#print axioms wordsOf_collapses

theorem utf8Len_examples :
    utf8Len "abc" = 3 ∧ utf8Len "شمس" = 6 ∧ utf8Len "Tür" = 4 ∧
    utf8Len "😀" = 4 := by decide
#print axioms utf8Len_examples

theorem rustDebug_examples :
    rustDebug "a\"b" = "\"a\\\"b\"" ∧
    rustDebug "a\nb" = "\"a\\nb\"" ∧
    rustDebug "a\x01b" = "\"a\\u{1}b\"" := by decide
#print axioms rustDebug_examples

theorem json_get_last_wins :
    ((Json.obj [("k", .int "1"), ("k", .int "2")]).get "k" ==
      some (.int "2")) = true := by native_decide
#print axioms json_get_last_wins

theorem json_get_non_object :
    ((Json.arr []).get "k" == none) = true ∧
    (Json.str "x").asStr = some "x" ∧
    (Json.int "1").asStr = none := by decide
#print axioms json_get_non_object

theorem parse_valid_array :
    parseUserDataset 40 (.ok (.arr
      [.obj [("question", .str "2+2"), ("answer", .str "4")]])) =
    .ok [⟨"custom", [.lit "2+2"], "4"⟩] := by decide
#print axioms parse_valid_array

theorem parse_valid_wrapped_form :
    parseUserDataset 60 (.ok (.obj [("items", .arr
      [.obj [("question", .str "capital of France?"),
             ("answer", .str "Paris"), ("form", .str "geo")]])])) =
    .ok [⟨"geo", [.lit "capital", .lit "of", .lit "France?"],
          "Paris"⟩] := by decide
#print axioms parse_valid_wrapped_form

theorem parse_empty_rejected :
    parseUserDataset 2 (.ok (.arr [])) =
      .error "user dataset is empty" := by decide
#print axioms parse_empty_rejected

theorem parse_byte_bound :
    parseUserDataset (maxDatasetBytes + 1) (.ok (.arr [])) =
      .error "user dataset of 67108865 bytes exceeds the 67108864-byte bound" := by
  decide
#print axioms parse_byte_bound

theorem parse_json_error_wrapped (e : String) :
    parseUserDataset 3 (.error e) =
      .error s!"invalid user dataset JSON: {e}" := rfl
#print axioms parse_json_error_wrapped

theorem parse_scalar_rejected :
    parseUserDataset 1 (.ok (.int "5")) =
      .error "user dataset must be a JSON array of {question, answer} or {\"items\": [...]}" := by
  decide
#print axioms parse_scalar_rejected

theorem parse_missing_question :
    parseUserDataset 20 (.ok (.arr [.obj [("answer", .str "4")]])) =
      .error "user dataset entry 0: missing string \"question\"" := by
  decide
#print axioms parse_missing_question

theorem load_open_error :
    loadUserDataset "x.json" (.openError "No such file") (.ok (.arr [])) =
      .error "cannot read user dataset \"x.json\": No such file" := by
  decide
#print axioms load_open_error

theorem load_oversize :
    loadUserDataset "x.json"
        (.bytes (maxDatasetBytes + 1) (.ok "[]")) (.ok (.arr [])) =
      .error "user dataset \"x.json\" exceeds the 67108864-byte bound" := by
  decide
#print axioms load_oversize

theorem load_utf8_error :
    loadUserDataset "x.json" (.bytes 2 (.error "invalid utf-8"))
        (.ok (.arr [])) =
      .error "user dataset \"x.json\" is not valid UTF-8: invalid utf-8" := by
  decide
#print axioms load_utf8_error

/-! ## Refutations (mandatory) -/

/-- Subtraction answers are NOT all non-negative (i32 arithmetic). -/
theorem refute_answers_nonnegative :
    ¬ (builtinDataset.all (fun e =>
        !(e.answer.toList.head? == some '-')) = true) := by
  native_decide
#print axioms refute_answers_nonnegative

theorem refute_canonical_is_arabic :
    ¬ ((builtinDataset[332]?.map (fun e => e.canonical)) =
       (builtinDataset[332]?.map (fun e => e.render [0]))) := by
  native_decide
#print axioms refute_canonical_is_arabic

theorem refute_distinct_below_length :
    ¬ distinctCount builtinDataset < builtinDataset.length := by
  native_decide
#print axioms refute_distinct_below_length

/-- NBSP is whitespace, not a forbidden format character; it is
    rejected through the whitespace-collapse rule instead. -/
theorem refute_nbsp_forbidden : isForbiddenCp 0x00A0 = false := by
  decide
#print axioms refute_nbsp_forbidden

/-- Zero-width space is forbidden, not whitespace. -/
theorem refute_zwsp_whitespace : isWhitespaceCp 0x200B = false := by
  decide
#print axioms refute_zwsp_whitespace

/-- Key-check order: an unknown key is reported at its first
    occurrence, before its duplicate is ever seen. -/
theorem refute_duplicate_reported_before_unknown :
    checkKeys [("x", .null), ("x", .null)] ["items"] "user dataset" =
      .error "user dataset: unknown key \"x\" (allowed: items)" := by
  decide
#print axioms refute_duplicate_reported_before_unknown

/-- Same question with two answers is not accepted (no unique
    ideal), even though the pairs are distinct. -/
theorem refute_ambiguous_question_accepted :
    parseUserDataset 90 (.ok (.arr
      [.obj [("question", .str "capital?"), ("answer", .str "Paris")],
       .obj [("question", .str "capital?"),
             ("answer", .str "London")]])) =
    .error "user dataset entry 1: question \"capital?\" already has a different answer; no unique ideal" := by
  decide
#print axioms refute_ambiguous_question_accepted

theorem refute_whitespace_form_accepted :
    parseUserDataset 60 (.ok (.arr
      [.obj [("question", .str "q"), ("answer", .str "a"),
             ("form", .str " geo ")]])) =
    .error "user dataset entry 0: \"form\" must be a non-empty string of at most 128 bytes with no whitespace or format characters" := by
  decide
#print axioms refute_whitespace_form_accepted

/-- Empty langs does not render Arabic; it defaults to English. -/
theorem refute_empty_langs_arabic :
    (builtinDataset[332]?.map (fun e => e.render [])) =
      (builtinDataset[332]?.map (fun e => e.canonical)) ∧
    ¬ ((builtinDataset[332]?.map (fun e => e.render [])) =
       (builtinDataset[332]?.map (fun e => e.render [0]))) := by
  native_decide
#print axioms refute_empty_langs_arabic

/-- Question-whitespace rejection fires before the forbidden-char
    rejection when both apply (validation order is observable). -/
theorem refute_forbidden_checked_before_whitespace :
    parseUserDataset 60 (.ok (.arr
      [.obj [("question", .str "a  b\u200b"),
             ("answer", .str "x")]])) =
    .error "user dataset entry 0: question whitespace would be silently collapsed by rendering; use single spaces" := by
  decide
#print axioms refute_forbidden_checked_before_whitespace

theorem refute_empty_dataset_accepted :
    ¬ (parseUserDataset 2 (.ok (.arr []))).isOk := by decide
#print axioms refute_empty_dataset_accepted

theorem refute_oversize_load_accepted :
    ¬ (loadUserDataset "x" (.bytes (maxDatasetBytes + 1) (.ok "[]"))
        (.ok (.arr []))).isOk := by decide
#print axioms refute_oversize_load_accepted

end DatasetDirect
