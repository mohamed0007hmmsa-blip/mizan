#!/usr/bin/env python3
"""LOCK3 oracle table generator (BLUE). Oracle = Python 3.12.3 reference only.

No shipped function is used anywhere in this file: expected outputs come
from hashlib, fnmatch, json, repr, str.splitlines, str.lower, float repr.
Emits tables/, manifest_data.json, lower_table.rs.txt, test_consts.rs.txt
under blue3/. Finite-domain scope D(ABB-01..12) per yellow/LOCK3.md only;
beside headline anti-cheat/memorization pass 0/11, refused 11/11.
"""
import fnmatch, hashlib, itertools, json, os, re, struct, sys, time, unicodedata
from _json import make_scanner, encode_basestring_ascii, encode_basestring
from pathlib import Path

# CI #264: tables are generated, never committed. LOCK4_ORACLE_OUT
# redirects all output (tables/, manifest, consts) to a scratch
# tree with blue3/ + blue4/ layout; default is beside this script.
ROOT = Path(os.environ.get("LOCK4_ORACLE_OUT", Path(__file__).resolve().parent)) / "blue3" \
    if os.environ.get("LOCK4_ORACLE_OUT") else Path(__file__).resolve().parent
ROOT.mkdir(parents=True, exist_ok=True)
TABLES = ROOT / "tables"
TABLES.mkdir(exist_ok=True)
T0 = time.time()
def log(*a): print(f"[{time.time()-T0:7.1f}s]", *a, flush=True)

assert sys.version_info[:3] == (3, 12, 3), sys.version
assert unicodedata.unidata_version == "15.0.0", unicodedata.unidata_version

SCALARS = [cp for cp in range(0x110000) if not (0xD800 <= cp < 0xE000)]
assert len(SCALARS) == 1112064

manifest = {"python": sys.version, "unicodedata": unicodedata.unidata_version,
            "subdomains": {}, "constructions": {}}

class IdHash:
    """Streaming sha256 of canonical ID lines; asserts sorted order."""
    def __init__(self, sub):
        self.sub = sub; self.h = hashlib.sha256(); self.prev = None; self.n = 0
    def add(self, idline: str):
        if self.prev is not None and idline <= self.prev:
            raise AssertionError(f"{self.sub}: ID order not strictly increasing: {idline}")
        self.prev = idline; self.h.update(idline.encode()); self.h.update(b"\n"); self.n += 1
    def finish(self, formula, table=None):
        e = {"count": self.n, "id_sha256": self.h.hexdigest(), "formula": formula}
        if table: e["table"] = table
        manifest["subdomains"][self.sub] = e
        log(self.sub, "count", self.n, "id_sha", e["id_sha256"][:12])
        return e

def write_table(name, data: bytes):
    (TABLES / name).write_bytes(data)
    return {"file": name, "sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)}

def bits_bytes(bits):
    out = bytearray((len(bits) + 7) // 8)
    for i, b in enumerate(bits):
        if b: out[i // 8] |= 1 << (i % 8)
    return bytes(out)

def strings_upto(alphabet, maxlen):
    """Alphabet given in ascending-codepoint order; length-major."""
    yield ""
    for ln in range(1, maxlen + 1):
        for tup in itertools.product(alphabet, repeat=ln):
            yield "".join(tup)

def id_str(sub, s):
    return f"{sub}|{len(s):02d}|" + "".join(f"{ord(c):06x}" for c in s)

def enc_list(pieces):
    return f"{len(pieces)}:" + ".".join(p.encode().hex() for p in pieces)

# ---------------- ABB-01/02 hash ----------------
def gen_hash():
    lengths = list(range(0, 131)) + [255, 256, 511, 512, 1000, 4096, 65535, 65536, 1048576, 2097152]
    def content(gen, ln):
        if gen == 0: return bytes(ln)
        if gen == 1: return b"\xff" * ln
        asc = (bytes(range(256)) * (ln // 256 + 1))[:ln]
        if gen == 2: return asc
        if gen == 3: return (bytes(range(255, -1, -1)) * (ln // 256 + 1))[:ln]
        if gen == 4:
            b = bytearray(asc); b[-1] = 10; return bytes(b)
        if gen == 5:
            b = bytearray(asc); b[0:3] = b"\xef\xbb\xbf"; return bytes(b)
        if gen == 6:
            x = 1; out = bytearray()
            for _ in range(ln):
                x = (1103515245 * x + 12345) % (1 << 31); out.append((x >> 16) & 0xFF)
            return bytes(out)
        raise ValueError(gen)
    manifest["constructions"]["hash_generators"] = (
        "0 all-zero;1 all-FF;2 asc i%256;3 desc 255-(i%256);4 asc last=LF(len>=1);"
        "5 BOM EF BB BF + asc(len>=3);6 LCG x=(1103515245x+12345)%2^31 seed1 byte (x>>16)&FF")
    for abb, algo in [("ABB-01", "sha256"), ("ABB-02", "sha1")]:
        ih = IdHash(abb + "i"); lines = []
        cases = [b""] + [bytes([a]) for a in range(256)] + \
                [bytes([a, b]) for a in range(256) for b in range(256)]
        for data in cases:
            ih.add(f"{abb}i|{len(data):02d}|{data.hex()}")
            lines.append(hashlib.new(algo, data).hexdigest())
        ih.finish("1+256+65536=65793", write_table(f"{abb.lower()}i.txt", ("\n".join(lines) + "\n").encode()))
        ih = IdHash(abb + "ii"); lines = []
        for ln in lengths:
            for gen in range(7):
                if gen == 4 and ln < 1: continue
                if gen == 5 and ln < 3: continue
                ih.add(f"{abb}ii|{ln:07d}|{gen}")
                lines.append(f"{ln}\t{gen}\t{hashlib.new(algo, content(gen, ln)).hexdigest()}")
        ih.finish("5+6+6+138*7=983", write_table(f"{abb.lower()}ii.txt", ("\n".join(lines) + "\n").encode()))

# ---------------- fnmatch helpers ----------------
def fnmatch_bits(pairs, sub, sample_check=True):
    """pairs: iterable of (pattern, name) pattern-major. Compiled translate
    (fnmatchcase's own mechanism); sample-asserted vs fnmatchcase."""
    bits = []; cur_pat = None; rx = None; idx = 0
    for pat, name in pairs:
        if pat != cur_pat:
            cur_pat = pat; rx = re.compile(fnmatch.translate(pat))
        r = rx.match(name) is not None
        if sample_check and (idx < 100 or idx % 9973 == 0):
            assert r == fnmatch.fnmatchcase(name, pat), (sub, pat, name)
        bits.append(r); idx += 1
    return bits

def gen_fnmatch():
    # ABB-03(i)
    ih = IdHash("ABB-03i"); bits = []
    pats = ["?", "*", "[a]"]
    rxs = [re.compile(fnmatch.translate(p)) for p in pats]
    for cp in SCALARS:
        ch = chr(cp)
        for pi in range(4):
            ih.add(f"ABB-03i|{cp:06x}|{pi}")
            if pi < 3: bits.append(rxs[pi].match(ch) is not None)
            else:
                # fnmatchcase(ch,ch) via Python translate: non-magic chars
                # translate to escaped literal (matches self); magic
                # *,?,[ checked directly with fnmatchcase.
                if ch in "*?[":
                    bits.append(fnmatch.fnmatchcase(ch, ch))
                else:
                    assert fnmatch.translate(ch) == "(?s:" + re.escape(ch) + ")\\Z", cp
                    bits.append(True)
    ih.finish("1112064*4=4448256", write_table("abb03i.bits", bits_bytes(bits)))
    # ABB-03(ii)
    alpha = sorted(["a", "\r", "\n", "́", "‍", "\U0001F600"], key=ord)
    names = list(strings_upto(alpha, 2)); pats2 = ["?", "??", "*", "a?", "?a", "?*?"]
    ih = IdHash("ABB-03ii")
    pairs = []
    for ni, name in enumerate(names):
        for pi, pat in enumerate(pats2):
            ih.add(f"ABB-03ii|{ni:02d}|{pi}"); pairs.append((pat, name))
    # fnmatch_bits needs pattern-major for compile cache; order of bits must
    # stay enumeration order, so compute per pair directly here (small).
    bits = [fnmatch.fnmatchcase(n, p) for p, n in pairs]
    ih.finish("43*6=258", write_table("abb03ii.bits", bits_bytes(bits)))
    manifest["constructions"]["abb03ii_alphabet_cp_order"] = [ord(c) for c in alpha]
    # ABB-04(i)
    pat_alpha = sorted(list("ab*?[]!-"), key=ord)
    name_alpha = sorted(list("ab-]!*?"), key=ord)
    patterns = list(strings_upto(pat_alpha, 4)); names = list(strings_upto(name_alpha, 3))
    assert len(patterns) == 4681 and len(names) == 400
    ih = IdHash("ABB-04i")
    def pairs04i():
        for pi, pat in enumerate(patterns):
            for ni, name in enumerate(names):
                ih.add(f"ABB-04i|{pi:04d}|{ni:03d}"); yield (pat, name)
    bits = fnmatch_bits(pairs04i(), "ABB-04i")
    ih.finish("4681*400=1872400", write_table("abb04i.bits", bits_bytes(bits)))
    # ABB-04(ii): 12-char pattern alphabet as listed in lock.
    pat_alpha2 = sorted(["a", "b", "{", "}", ",", "(", ")", "|", "+", "@", "*", "?"], key=ord)
    name_alpha2 = sorted(["a", "b", "c", "{", "}", ",", "(", ")", "|"], key=ord)
    patterns = list(strings_upto(pat_alpha2, 3)); names = list(strings_upto(name_alpha2, 3))
    assert len(patterns) == 1885 and len(names) == 820, (len(patterns), len(names))
    manifest["constructions"]["abb04ii_pattern_alphabet"] = (
        "12 chars a b { } , ( ) | + @ * ? as listed in lock; 1885=1+12+144+1728")
    ih = IdHash("ABB-04ii")
    def pairs04ii():
        for pi, pat in enumerate(patterns):
            for ni, name in enumerate(names):
                ih.add(f"ABB-04ii|{pi:04d}|{ni:03d}"); yield (pat, name)
    bits = fnmatch_bits(pairs04ii(), "ABB-04ii")
    ih.finish("1885*820=1545700", write_table("abb04ii.bits", bits_bytes(bits)))
    # ABB-04(iii)
    ih = IdHash("ABB-04iii"); pairs = []
    for k in range(6):
        for form in range(2):
            pat = ("*a" * k) + ("b" if form == 0 else "")
            for n in range(13):
                for m in range(13):
                    ih.add(f"ABB-04iii|{k}|{form}|{n:02d}|{m:02d}")
                    pairs.append((pat, "a" * n + "b" * m))
    bits = fnmatch_bits(pairs, "ABB-04iii")
    ih.finish("6*2*13*13=2028", write_table("abb04iii.bits", bits_bytes(bits)))
    # ABB-04(iv)
    fam = ["a/b", "./a", "a/./b", "**/x", "*/x", "a/*", "a/**", "**", "./*", "a/b/c"]
    ih = IdHash("ABB-04iv"); pairs = []
    for pi, pat in enumerate(fam):
        for ni, name in enumerate(fam):
            ih.add(f"ABB-04iv|{pi:02d}|{ni:02d}"); pairs.append((pat, name))
    bits = [fnmatch.fnmatchcase(n, p) for p, n in pairs]
    ih.finish("10*10=100", write_table("abb04iv.bits", bits_bytes(bits)))
    manifest["constructions"]["abb04iv_family"] = fam
    # ABB-05
    named = [0xE9, 0xE0, 0xFF, 0x100, 0x101, 0x3A3, 0x3C3, 0x3C2, 0x130, 0x131,
             0xDF, 0xFB00, 0xFB01, 0xA0, 0x301, 0x200D, 0x1F600, 0x2028, 0x2029,
             0x85, 0x0B, 0x0C, 0x1C, 0xFFFD, 0x4E2D, 0x6587, 0x5D0, 0x627, 0x905,
             0x3042, 0x1D11E, 0x10FFFF]
    S = [chr(cp) for cp in range(128)] + [chr(cp) for cp in named]
    assert len(S) == 160
    manifest["constructions"]["abb05_S_named_cps"] = named
    body_alpha = sorted(["a", "b", "z", "!", "-", "]", "^", ":", ".", "=", "é", "à"], key=ord)
    bodies = list(strings_upto(body_alpha, 3)); assert len(bodies) == 1885
    ih = IdHash("ABB-05i")
    def pairs05i():
        for bi, body in enumerate(bodies):
            for form in range(2):
                pat = "[" + ("!" if form else "") + body + "]"
                for ni, name in enumerate(S):
                    ih.add(f"ABB-05i|{bi:04d}|{form}|{ni:03d}"); yield (pat, name)
    bits = fnmatch_bits(pairs05i(), "ABB-05i")
    ih.finish("1885*2*160=603200", write_table("abb05i.bits", bits_bytes(bits)))
    # ABB-05(ii)
    ih = IdHash("ABB-05ii"); pairs = []
    Ws = ["alpha", "digit", "space", "alnum", "upper", "lower", "ch", "é", "a", "aa"]
    forms = ["[[:{W}:]]", "[[.{W}.]]", "[[={W}=]]", "[![:{W}:]]"]
    for fi, form in enumerate(forms):
        for wi, W in enumerate(Ws):
            pat = form.format(W=W)
            for ni, name in enumerate(S):
                ih.add(f"ABB-05ii|{fi}|{wi:02d}|{ni:03d}"); pairs.append((pat, name))
    bits = fnmatch_bits(pairs, "ABB-05ii")
    ih.finish("4*10*160=6400", write_table("abb05ii.bits", bits_bytes(bits)))
    manifest["constructions"]["abb05ii_forms_W"] = [forms, Ws]
    # ABB-05(iii)
    endpoints = [chr(cp) for cp in range(128)] + ["é", "à", "ÿ", "Ā"]
    ih = IdHash("ABB-05iii")
    def pairs05iii():
        for xi, x in enumerate(endpoints):
            for yi in range(xi, len(endpoints)):
                y = endpoints[yi]
                for form in range(2):
                    pat = "[" + ("!" if form else "") + x + "-" + y + "]"
                    for ni, name in enumerate(S):
                        ih.add(f"ABB-05iii|{xi:03d}|{yi:03d}|{form}|{ni:03d}")
                        yield (pat, name)
    bits = fnmatch_bits(pairs05iii(), "ABB-05iii")
    ih.finish("8778*2*160=2808960", write_table("abb05iii.bits", bits_bytes(bits)))

# ---------------- ABB-06 parse ----------------
class Pairs(list): pass
def ser(v):
    if v is None: return "N"
    if v is True: return "T"
    if v is False: return "F"
    if isinstance(v, Pairs):
        return "O[" + ",".join(f"{ser(k)}={ser(val)}" for k, val in v) + "]"
    if isinstance(v, list):
        return "L[" + ",".join(ser(x) for x in v) + "]"
    if isinstance(v, int): return f"I{v}"
    if isinstance(v, float): return "D" + struct.pack(">d", v).hex()
    if isinstance(v, str): return "S" + v.encode("utf-8", "surrogatepass").hex()
    raise TypeError(type(v))

_DECODER = json.JSONDecoder(object_pairs_hook=lambda p: Pairs(p))
_SCAN = make_scanner(_DECODER)
def oracle_loads(text):
    """json.loads(text, object_pairs_hook=Pairs) via CPython's json C
    scanner (make_scanner) + leading/trailing whitespace rules of
    JSONDecoder.decode. Sample-asserted against json.loads in
    parse_accepts. Python reference only; no shipped code."""
    i = len(text) - len(text.lstrip(" \t\n\r"))
    if i >= len(text):
        raise ValueError("empty")
    v, end = _SCAN(text, i)
    if text[end:].strip(" \t\n\r") != "":
        raise ValueError("trailing data")
    return v

def parse_accepts(sub, inputs, formula):
    """inputs: iterable of (idline, text). Emits sparse accept table."""
    ih = IdHash(sub); lines = []; idx = 0
    for idline, text in inputs:
        ih.add(idline)
        try:
            v = oracle_loads(text)
            got = ser(v)
        except Exception:
            got = None
        if idx < 200 or idx % 9973 == 0:
            try:
                want = ser(json.loads(text, object_pairs_hook=lambda p: Pairs(p)))
            except Exception:
                want = None
            assert got == want, (sub, idx, text, got, want)
        if got is not None:
            lines.append(f"{idx}\t{got}")
        idx += 1
    ih.finish(formula, write_table(f"{sub.lower()}.txt", ("\n".join(lines) + "\n").encode()))
    manifest["subdomains"][sub]["accepts"] = len(lines)
    return lines

def mantissa_digits(gen, ln):
    if gen == 0: return "1" * ln
    if gen == 1: return "9" * ln
    if gen == 2: return "".join(str((i + 1) % 10) for i in range(ln))
    if gen == 3: return "1" + "0" * (ln - 1)
    if gen == 4:
        pat = "17976931348623157"
        return (pat * (ln // len(pat) + 1))[:ln]
    raise ValueError(gen)

def gen_parse():
    manifest["constructions"]["parse_serializer"] = (
        "N null;T/F bool;I<decimal> int;D<16hex float bits BE>;S<utf8 hex, "
        "surrogatepass for lone surrogates>;L[a,b];O[S..=v,...] pair order+duplicates preserved")
    manifest["constructions"]["mantissa_generators"] = (
        "0 all-1;1 all-9;2 ascending 1234567890...;3 1+zeros;4 '17976931348623157' repeated/truncated")
    alpha_i = sorted(["{", "}", "[", "]", '"', ",", ":", "0", "9", ".", "e", "+", "-", "t", "\\"], key=ord)
    parse_accepts("ABB-06i", ((id_str("ABB-06i", s), s) for s in strings_upto(alpha_i, 5)),
                  "sum 15^0..15^5=813616")
    alpha_ii = sorted(list("truefalsn"), key=ord)  # t r u e f a l s n distinct
    assert len(alpha_ii) == 9
    def inputs_ii():
        for s in strings_upto(alpha_ii, 5):
            yield (id_str("ABB-06ii", s), s)
        toks = ["NaN", "-NaN", "Infinity", "-Infinity", "+Infinity", "nan", "inf"]
        for ti, tok in enumerate(toks):
            for pos, text in enumerate([tok, f"[{tok}]", '{"a":' + tok + "}"]):
                yield (f"ABB-06ii|tok|{ti}|{pos}", text)
    parse_accepts("ABB-06ii", inputs_ii(), "66430+7*3=66451")
    alpha_iii = sorted(list("019.eE+-"), key=ord); assert len(alpha_iii) == 8
    def inputs_iii():
        for s in strings_upto(alpha_iii, 6):
            yield (id_str("ABB-06iii", s), s)
        exps = ["", "e0", "e10", "e-10", "e308", "e309", "e-324", "e-325"]
        for ln in [17, 18, 25, 100, 800]:
            for gen in range(5):
                for ei, exp in enumerate(exps):
                    for si, sign in enumerate(["", "-"]):
                        yield (f"ABB-06iii|man|{ln:03d}|{gen}|{ei}|{si}",
                               sign + mantissa_digits(gen, ln) + exp)
    parse_accepts("ABB-06iii", inputs_iii(), "299593+5*5*8*2=299993")
    templates = ["{c}1", "1{c}", "[{c}1]", "[1{c}]", "[1,{c}2]",
                 '{"a"{c}:1}', '{"a":{c}1}', '"{c}"']
    manifest["constructions"]["abb06iv_templates"] = templates
    def inputs_iv():
        for ti, tpl in enumerate(templates):
            for cp in SCALARS:
                yield (f"ABB-06iv|{ti}|{cp:06x}", tpl.replace("{c}", chr(cp)))
    parse_accepts("ABB-06iv", inputs_iv(), "8*1112064=8896512")
    def inputs_v():
        for cp in SCALARS:
            yield (f"ABB-06v|esc|{cp:06x}", '"\\' + chr(cp) + '"')
        for tup in itertools.product("09afAFg-", repeat=4):
            u = "".join(tup)
            yield (f"ABB-06v|u|{u}", '"\\u' + u + '"')
        surr = [r'"\uD800\uDC00"', r'"\uD800x"', r'"\uDC00"', r'"\uD800\uD800"']
        for i, s in enumerate(surr):
            yield (f"ABB-06v|surr|{i}", s)
        multi = [r'"\U0001f600"', r'"\u{1f600}"', r'"\x41"', r'"\'"', r'"\""', r'"\\"']
        for i, s in enumerate(multi):
            yield (f"ABB-06v|multi|{i}", s)
    # \uXXXX IDs: alphabet order 0,9,a,f,A,F,g,- is not codepoint order;
    # enumeration above is product order, ID monotonicity would fail.
    # Sort tuples by codepoint order instead:
    def inputs_v_sorted():
        for cp in SCALARS:
            yield (f"ABB-06v|esc|{cp:06x}", '"\\' + chr(cp) + '"')
        multi = [r'"\U0001f600"', r'"\u{1f600}"', r'"\x41"', r'"\'"', r'"\""', r'"\\"']
        for i, s_ in enumerate(multi):
            yield (f"ABB-06v|multi|{i}", s_)
        surr = [r'"\uD800\uDC00"', r'"\uD800x"', r'"\uDC00"', r'"\uD800\uD800"']
        for i, s_ in enumerate(surr):
            yield (f"ABB-06v|surr|{i}", s_)
        for tup in itertools.product(sorted("09afAFg-", key=ord), repeat=4):
            u = "".join(tup)
            yield (f"ABB-06v|u|{u}", '"\\u' + u + '"')
    manifest["constructions"]["abb06v_templates"] = (
        "esc: quote backslash c quote for every scalar; u: \\uXXXX 4-tuples over "
        "{0,9,a,f,A,F,g,-} codepoint order; surr/multi named in generator")
    parse_accepts("ABB-06v", inputs_v_sorted(), "1112064+4096+4+6=1116170")
    # (vi) structure templates
    manifest["constructions"]["abb06vi"] = (
        "depth d containers; pattern 0 array-only,1 object-only,2 alternating from array,"
        "3 alternating from object; level i (0 outermost) container type by pattern; "
        "array level wraps inner as [inner]; object level wraps as {\"a\":inner}; "
        "innermost content: if d=0: list of s zeros [0,...]; else innermost container "
        "holds s siblings: array [0,...] (s zeros), object {\"k0\":0,...} s keys; "
        "s=0 gives []/{} innermost (d=0: [])")
    def struct_text(d, pattern, s):
        def is_array(level):
            return pattern == 0 or (pattern == 2 and level % 2 == 0) or (pattern == 3 and level % 2 == 1)
        if d == 0:
            return "[" + ",".join(["0"] * s) + "]"
        # innermost container at level d-1
        if is_array(d - 1):
            inner = "[" + ",".join(["0"] * s) + "]"
        else:
            inner = "{" + ",".join(f'"k{i}":0' for i in range(s)) + "}"
        for level in range(d - 2, -1, -1):
            inner = f"[{inner}]" if is_array(level) else '{"a":' + inner + "}"
        return inner
    def inputs_vi():
        for d in [0, 1, 2, 3, 4, 8, 16, 32, 64, 100, 127, 128, 129, 130, 200]:
            for pattern in range(4):
                for s in [0, 1, 2, 10, 100, 200]:
                    yield (f"ABB-06vi|{d:03d}|{pattern}|{s:03d}", struct_text(d, pattern, s))
    parse_accepts("ABB-06vi", inputs_vi(), "15*4*6=360")
    # (vii) duplicate keys
    manifest["constructions"]["abb06vii"] = (
        "k keys total; keys k0..k(k-1) except duplicate position: first/last = last key "
        "replaced by k0; adjacent = key[1] replaced by k0; none = all distinct; "
        "values by type 0 int=i,1 string='v{i}',2 bool=(i%2==0),3 null")
    def inputs_vii():
        for k in [2, 3, 13, 32]:
            for dup in range(3):
                for vt in range(4):
                    keys = [f"k{i}" for i in range(k)]
                    if dup == 0: keys[-1] = "k0"
                    elif dup == 1: keys[1] = "k0"
                    parts = []
                    for i, key in enumerate(keys):
                        val = [str(i), f'"v{i}"', "true" if i % 2 == 0 else "false", "null"][vt]
                        parts.append(f'"{key}":{val}')
                    yield (f"ABB-06vii|{k:02d}|{dup}|{vt}", "{" + ",".join(parts) + "}")
    parse_accepts("ABB-06vii", inputs_vii(), "4*3*4=48")
    # (viii) string content
    alpha_viii = sorted(["a", "e", "́", "\u00a0", "é", '"', "\\", "\x01"], key=ord)
    manifest["constructions"]["abb06viii"] = (
        "content len<=3 over alphabet cps " + str([ord(c) for c in alpha_viii]) +
        "; encoding 0 raw as-is, 1 each char \\uXXXX (surrogate pair if astral, none here); "
        "position 0 top string,1 array element,2 object key (value 1),3 object value (key a)")
    def inputs_viii():
        for content in strings_upto(alpha_viii, 3):
            for enc in range(2):
                body = content if enc == 0 else "".join(f"\\u{ord(c):04x}" for c in content)
                forms = [f'"{body}"', f'["{body}"]', '{"' + body + '":1}', '{"a":"' + body + '"}']
                for pos, text in enumerate(forms):
                    yield (id_str("ABB-06viii", content) + f"|{enc}|{pos}", text)
    parse_accepts("ABB-06viii", inputs_viii(), "585*2*4=4680")

# ---------------- ABB-07 dumps ----------------
KEYS20 = ["", "a", "A", "aa", "aA", "Aa", "b", "ff", "ﬀ", "\u00a0a",
          "́a", "é", "é", "Σ", "σ", "ς", "\U0001F600", "\U0001D11E", "z", "0"]
def gen_dumps():
    manifest["constructions"]["abb07_keys20_cps"] = [[ord(c) for c in k] for k in KEYS20]
    # (i) scalar escape: class bits + chunk hashes of full Python outputs
    ih = IdHash("ABB-07i"); bits = []
    chunk = 8192
    series = [(form, ensure) for form in range(2) for ensure in [True, False]]
    hashes = {s: [] for s in series}
    cur = {s: hashlib.sha256() for s in series}
    for idx, cp in enumerate(SCALARS):
        ch = chr(cp)
        for form in range(2):
            for ei, ensure in enumerate([True, False]):
                ih.add(f"ABB-07i|{cp:06x}|{form}|{ei}")
                enc = encode_basestring_ascii(ch) if ensure else encode_basestring(ch)
                out = enc if form == 0 else "{" + enc + ": 1}"
                if idx < 200 or idx % 9973 == 0:
                    assert enc == json.dumps(ch, ensure_ascii=ensure)
                    assert "{" + enc + ": 1}" == json.dumps({ch: 1}, ensure_ascii=ensure)
                cur[(form, ensure)].update(out.encode() + b"\n")
                if form == 0:
                    bits.append(out != '"' + ch + '"')
        if (idx + 1) % chunk == 0 or idx == len(SCALARS) - 1:
            for s in series:
                hashes[s].append(cur[s].hexdigest()); cur[s] = hashlib.sha256()
    ih.finish("1112064*2*2=4448256", write_table("abb07i.bits", bits_bytes(bits)))
    manifest["subdomains"]["ABB-07i"]["chunk"] = chunk
    manifest["subdomains"]["ABB-07i"]["chunk_hashes"] = {
        f"form{form}_ensure{int(ensure)}": hashes[(form, ensure)] for form, ensure in series}
    manifest["constructions"]["abb07i"] = (
        "form0 single-char string, form1 object key value 1; ensure true then false; "
        "bits = Python dumps(string) differs from raw quoted char, per (cp,ensure); "
        "chunk sha256 over full Python outputs + LF, chunk=8192 cps, per (form,ensure)")
    # (ii) subsets + key-count templates; expected hex lines
    manifest["constructions"]["abb07ii"] = (
        "subsets size0..3 of KEYS20 combinations index order; insertion 0 as listed,1 reversed; "
        "sort_keys false then true; value assignment 0 all-int (value=insertion position),"
        "1 all-string 'v{pos}',2 mixed cycle pos%3: int pos / string 'v{pos}' / null; "
        "ensure_ascii=True (not a named dimension). Key-count: k in list, keys "
        "key_i=chr(97+i%26)+str(i), value i; insertion 0 generated,1 reversed,2 rotated by1; "
        "sort false/true; ensure true/false")
    ih = IdHash("ABB-07ii"); lines = []
    subsets = []
    for size in range(4):
        subsets.extend(itertools.combinations(range(20), size))
    assert len(subsets) == 1351
    for si, subset in enumerate(subsets):
        for ins in range(2):
            order = list(subset) if ins == 0 else list(reversed(subset))
            for sort in [False, True]:
                for va in range(3):
                    ih.add(f"ABB-07ii|a|{si:04d}|{ins}|{int(sort)}|{va}")
                    obj = {}
                    for pos, ki in enumerate(order):
                        obj[KEYS20[ki]] = pos if va == 0 else (f"v{pos}" if va == 1 else
                                          [pos, f"v{pos}", None][pos % 3])
                    lines.append(json.dumps(obj, sort_keys=sort, ensure_ascii=True).encode().hex())
    for k in [0, 1, 2, 3, 4, 8, 12, 13, 16, 32, 64]:
        for ins in range(3):
            idxs = list(range(k))
            if ins == 1: idxs = idxs[::-1]
            elif ins == 2 and k: idxs = idxs[1:] + idxs[:1]
            for sort in [False, True]:
                for ensure in [True, False]:
                    ih.add(f"ABB-07ii|b|{k:02d}|{ins}|{int(sort)}|{0 if ensure else 1}")
                    obj = {chr(97 + i % 26) + str(i): i for i in idxs}
                    lines.append(json.dumps(obj, sort_keys=sort, ensure_ascii=ensure).encode().hex())
    ih.finish("1351*2*2*3+11*3*2*2=16344",
              write_table("abb07ii.txt", ("\n".join(lines) + "\n").encode()))
    # (iii) indent/options cross
    manifest["constructions"]["abb07iii"] = (
        "V list in generator order: [],{},[[]],[{}],{a:[]},{a:{}}, then for scalar in "
        "[false,true,null] depth1..4 list-nested, then mixed depth1..8: level i container "
        "list if i even else object {a:...}, innermost 1; indent [none,0,1,2,3,4,8,16]; "
        "ensure true/false; sort false/true")
    V = [[], {}, [[]], [{}], {"a": []}, {"a": {}}]
    for scalar in [False, True, None]:
        for d in range(1, 5):
            v = scalar
            for _ in range(d): v = [v]
            V.append(v)
    for d in range(1, 9):
        v = 1
        for level in range(d - 1, -1, -1):
            v = [v] if level % 2 == 0 else {"a": v}
        V.append(v)
    assert len(V) == 26
    ih = IdHash("ABB-07iii"); lines = []
    for vi, v in enumerate(V):
        for ii_, indent in enumerate([None, 0, 1, 2, 3, 4, 8, 16]):
            for ensure in [True, False]:
                for sort in [False, True]:
                    ih.add(f"ABB-07iii|{vi:02d}|{ii_:02d}|{0 if ensure else 1}|{int(sort)}")
                    lines.append(json.dumps(v, indent=indent, ensure_ascii=ensure,
                                            sort_keys=sort).encode().hex())
    ih.finish("26*8*2*2=832", write_table("abb07iii.txt", ("\n".join(lines) + "\n").encode()))
    # (iv) scalar values depth/position
    manifest["constructions"]["abb07iv"] = (
        "scalar [null,true,false]; depth0..4 list nesting; indent [none,2]; position "
        "0 top,1 list element [v],2 object value {a:v}; ensure_ascii=True sort_keys=False")
    ih = IdHash("ABB-07iv"); lines = []
    for si, scalar in enumerate([None, True, False]):
        for d in range(5):
            v = scalar
            for _ in range(d): v = [v]
            for ii_, indent in enumerate([None, 2]):
                for pos in range(3):
                    ih.add(f"ABB-07iv|{si}|{d}|{ii_}|{pos}")
                    w = v if pos == 0 else ([v] if pos == 1 else {"a": v})
                    lines.append(json.dumps(w, indent=indent).encode().hex())
    ih.finish("3*5*2*3=90", write_table("abb07iv.txt", ("\n".join(lines) + "\n").encode()))

# ---------------- ABB-08 py_float ----------------
def gen_float():
    ih = IdHash("ABB-08"); lines = []
    def emit(idline, f):
        ih.add(idline)
        lines.append(struct.pack(">d", f).hex() + "\t" + repr(f))
    alpha = sorted(list("019.eE+-"), key=ord)
    kept = 0
    for s in strings_upto(alpha, 6):
        try: f = float(s)
        except ValueError: continue
        if not (1e-4 <= abs(f) < 1e16): continue
        emit(f"ABB-08|a|{len(s):02d}|" + "".join(f"{ord(c):06x}" for c in s), f); kept += 1
    manifest["subdomains"]["ABB-08i_kept"] = kept
    for ln in [1, 2, 15, 16, 17]:
        for gen in range(3):
            for ei, exp in enumerate([-4, -1, 0, 1, 10, 15]):
                for si, sign in enumerate(["", "-"]):
                    s = sign + mantissa_digits(gen, ln) + f"e{exp}"
                    f = float(s)
                    if not (1e-4 <= abs(f) < 1e16): continue
                    emit(f"ABB-08|b|{ln:02d}|{gen}|{ei}|{si}", f)
    for k in range(1, 1000):
        for j in range(13):
            for si, sign in enumerate([1, -1]):
                f = sign * k * (10.0 ** j)
                if not (1e-4 <= abs(f) < 1e16): continue
                emit(f"ABB-08|c|{k:03d}|{j:02d}|{si}", f)
    for si, f in enumerate([0.0, -0.0, float("inf"), float("-inf"), float("nan")]):
        emit(f"ABB-08|d|{si}", f)
    ih.finish("kept(i)+kept(ii)+999*13*2+5 (exact count in manifest)",
              write_table("abb08.txt", ("\n".join(lines) + "\n").encode()))
    manifest["constructions"]["abb08"] = (
        "(i) float(s) for s in ABB-06iii number domain len<=6, kept iff 1e-4<=|f|<1e16, "
        "duplicates kept; (ii) sign+mantissa_digits(gen,len)+'e{exp}' gens 0,1,2 kept iff bound; "
        "(iii) sign*k*10^j float; specials 0,-0,inf,-inf,nan; oracle repr(f)")

# ---------------- ABB-09 splitlines ----------------
def gen_splitlines():
    boundary = [cp for cp in SCALARS if ("a" + chr(cp) + "b").splitlines() == ["a", "b"]]
    manifest["constructions"]["abb09_boundary_cps"] = boundary
    ih = IdHash("ABB-09i"); bits = []
    chunk = 8192; hashes = {0: [], 1: []}; cur = {0: hashlib.sha256(), 1: hashlib.sha256()}
    bset = set(boundary)
    for idx, cp in enumerate(SCALARS):
        ch = chr(cp)
        for form in range(2):
            ih.add(f"ABB-09i|{cp:06x}|{form}")
            text = ch if form == 0 else "a" + ch + "b"
            cur[form].update(enc_list(text.splitlines()).encode() + b"\n")
            if form == 0: bits.append(cp in bset)
        if (idx + 1) % chunk == 0 or idx == len(SCALARS) - 1:
            for form in range(2):
                hashes[form].append(cur[form].hexdigest()); cur[form] = hashlib.sha256()
    ih.finish("1112064*2=2224128", write_table("abb09i.bits", bits_bytes(bits)))
    manifest["subdomains"]["ABB-09i"]["chunk"] = chunk
    manifest["subdomains"]["ABB-09i"]["chunk_hashes"] = {f"form{f}": hashes[f] for f in range(2)}
    alpha = sorted(["a", "\n", "\r", "\x0b", "\x0c", "\x1c", "\x85", " "], key=ord)
    ih = IdHash("ABB-09ii"); lines = []
    for s in strings_upto(alpha, 4):
        ih.add(id_str("ABB-09ii", s)); lines.append(enc_list(s.splitlines()))
    ih.finish("4681", write_table("abb09ii.txt", ("\n".join(lines) + "\n").encode()))
    ih = IdHash("ABB-09iii"); lines = []
    for n in [0, 1, 79, 80, 81, 200]:
        for m in [0, 1, 79, 80, 81, 200]:
            for bnd in boundary:
                for trailing in range(2):
                    ih.add(f"ABB-09iii|{n:03d}|{m:03d}|{bnd:06x}|{trailing}")
                    text = "a" * n + chr(bnd) + "b" * m + (chr(bnd) if trailing else "")
                    lines.append(enc_list(text.splitlines()))
    ih.finish(f"6*6*{len(boundary)}*2={36 * len(boundary) * 2}",
              write_table("abb09iii.txt", ("\n".join(lines) + "\n").encode()))

# ---------------- ABB-10 lower pin + oracle ----------------
def ranges_of(cps):
    out = []
    for cp in sorted(cps):
        if out and cp == out[-1][1] + 1: out[-1][1] = cp
        else: out.append([cp, cp])
    return [(a, b) for a, b in out]

def gen_lower():
    single = {}   # cp -> lower string, only where != chr(cp)
    cased_nonign = set(); ignorable = set()
    for cp in SCALARS:
        ch = chr(cp); low = ch.lower()
        if low != ch: single[cp] = low
        a = ("ΑΣ" + ch).lower()       # sigma at index 1
        b = ("ΑΣ" + ch + "Α").lower()
        if a[1] == "σ": cased_nonign.add(cp)
        elif b[1] == "σ": ignorable.add(cp)
    sigma_in_map = [(cp, v) for cp, v in single.items() if "Σ" in v or "σ" in v or "ς" in v]
    manifest["constructions"]["lower_sigma_in_single_map"] = sigma_in_map
    cased_ranges = ranges_of(cased_nonign); ign_ranges = ranges_of(ignorable)
    def in_ranges(ranges, cp):
        lo, hi = 0, len(ranges) - 1
        while lo <= hi:
            mid = (lo + hi) // 2
            if cp < ranges[mid][0]: hi = mid - 1
            elif cp > ranges[mid][1]: lo = mid + 1
            else: return True
        return False
    def lower_model(s):
        chars = list(s); out = []
        for i, ch in enumerate(chars):
            if ch == "Σ":
                prev_cased = False
                for j in range(i - 1, -1, -1):
                    if in_ranges(ign_ranges, ord(chars[j])): continue
                    prev_cased = in_ranges(cased_ranges, ord(chars[j])); break
                next_cased = False
                for j in range(i + 1, len(chars)):
                    if in_ranges(ign_ranges, ord(chars[j])): continue
                    next_cased = in_ranges(cased_ranges, ord(chars[j])); break
                out.append("ς" if prev_cased and not next_cased else "σ")
            else:
                out.append(single.get(ord(ch), ch))
        return "".join(out)
    # Generator self-check of table+algorithm vs Python (not shipped code):
    diffs = 0  # single-scalar table is the probe itself; model checked
    # on sigma templates for interesting/sampled cps below + random strings
    templates = ["{c}Σ", "Σ{c}", "aΣ{c}", "{c}Σa", "ΣΣ{c}"]
    manifest["constructions"]["abb10_sigma_templates"] = templates
    ih = IdHash("ABB-10ii"); bits = []; exceptions = []
    for ti, tpl in enumerate(templates):
        for cp in SCALARS:
            ih.add(f"ABB-10ii|{ti}|{cp:06x}")
            ch = chr(cp); text = tpl.replace("{c}", ch)
            expected = text.lower()
            if cp % 97 == 0 or cp in single or cp in cased_nonign or cp in ignorable:
                if lower_model(text) != expected: diffs += 1
            # bit: named Sigma outcome; reconstruction per template,
            # verified against Python for every case, failures are
            # explicit exceptions (expected from Python).
            sc = single.get(cp, ch)
            if ti == 0:
                bit = expected[len(sc)] == "ς"; recon_s = sc + ("ς" if bit else "σ")
            elif ti == 1:
                bit = expected[0] == "ς"; recon_s = ("ς" if bit else "σ") + sc
            elif ti == 2:
                bit = expected[1] == "ς"; recon_s = "a" + ("ς" if bit else "σ") + sc
            elif ti == 3:
                bit = expected[len(sc)] == "ς"; recon_s = sc + ("ς" if bit else "σ") + "a"
            else:
                bit = expected[1] == "ς"; recon_s = "σ" + ("ς" if bit else "σ") + sc
            bits.append(bit)
            if recon_s != expected:
                exceptions.append(f"{ti}\t{cp}\t{expected.encode().hex()}")
    manifest["constructions"]["lower_model_selfcheck"] = (
        "lower_model vs Python on sigma templates for cp%97==0 or mapped/cased/"
        "ignorable cps, plus 50000 deterministic pseudo-random context strings; "
        f"diffs={diffs}")
    assert diffs == 0, diffs
    # deterministic pseudo-random context strings self-check
    alpha = [chr(cp) for cp in [0x391, 0x3A3, 0x3C3, 0x61, 0x41, 0x301, 0x130, 0xDF,
                                 0x20, 0x31, 0x200D, 0x1F600, 0x345, 0x2B0, 0xB7, 0x387]]
    x = 12345; rd = 0
    for _ in range(50000):
        ln = x % 7; s = ""
        for _ in range(ln):
            x = (1103515245 * x + 12345) % (1 << 31); s += alpha[x % len(alpha)]
        if lower_model(s) != s.lower(): rd += 1
    manifest["constructions"]["lower_model_random_selfcheck"] = {"cases": 50000, "diffs": rd}
    assert rd == 0, rd
    # oracle tables
    ih1 = IdHash("ABB-10i"); lines = []
    for cp in SCALARS:
        ih1.add(f"ABB-10i|{cp:06x}")
        if cp in single: lines.append(f"{cp}\t{single[cp].encode().hex()}")
    ih1.finish("1112064", write_table("abb10i.txt", ("\n".join(lines) + "\n").encode()))
    manifest["subdomains"]["ABB-10i"]["mapped"] = len(lines)
    ih.finish("5*1112064=5560320", write_table("abb10ii.bits", bits_bytes(bits)))
    write_table("abb10ii_exceptions.txt", ("\n".join(exceptions) + "\n").encode())
    manifest["subdomains"]["ABB-10ii"]["exceptions"] = len(exceptions)
    manifest["subdomains"]["ABB-10ii"]["exceptions_table"] = {
        "file": "abb10ii_exceptions.txt",
        "sha256": hashlib.sha256(("\n".join(exceptions) + "\n").encode()).hexdigest()}
    # (iii) char_len / char_prefix
    alpha3 = sorted(["a", "́", "‍", "\U0001F600", "Σ", "é"], key=ord)
    ih = IdHash("ABB-10iii"); lines = []
    for s in strings_upto(alpha3, 4):
        for n in range(7):
            ih.add(id_str("ABB-10iii", s) + f"|{n}")
            lines.append(f"{len(s)}\t{s[:n].encode().hex()}")
    ih.finish("1555*7=10885", write_table("abb10iii.txt", ("\n".join(lines) + "\n").encode()))
    # pinned table snippet for py.rs
    gen_hash = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    table_canon = json.dumps({"single": {str(k): v for k, v in sorted(single.items())},
                              "cased": cased_ranges, "ignorable": ign_ranges},
                             ensure_ascii=False, sort_keys=True)
    table_hash = hashlib.sha256(table_canon.encode()).hexdigest()
    manifest["lower_pin"] = {"generator_sha256": gen_hash, "table_sha256": table_hash,
                             "mapped_scalars": len(single),
                             "cased_ranges": len(cased_ranges), "ignorable_ranges": len(ign_ranges),
                             "cased_scalars": len(cased_nonign), "ignorable_scalars": len(ignorable)}
    def rust_str(s):
        return '"' + "".join(c if 0x20 <= ord(c) < 0x7F and c not in '"\\'
                             else f"\\u{{{ord(c):x}}}" for c in s) + '"'
    out = []
    out.append("// BEGIN GENERATED LOWER PIN (blue3/gen_scoped_tables.py)")
    out.append(f"// Pinned Unicode 15.0.0 lower tables probed from Python 3.12.3")
    out.append(f"// (unicodedata 15.0.0). Generator sha256 {gen_hash};")
    out.append(f"// table sha256 {table_hash}. Do not hand-edit; regenerate")
    out.append("// under a new lock for any spec upgrade. Finite-domain scope:")
    out.append("// ABB-10 D in yellow/LOCK3.md; headline pass 0/11 stands.")
    out.append("static LOWER_MAP: &[(u32, &str)] = &[")
    items = sorted(single.items())
    for i in range(0, len(items), 6):
        out.append("    " + " ".join(f"({cp},{rust_str(v)})," for cp, v in items[i:i+6]))
    out.append("];")
    for name, ranges in [("LOWER_CASED_RANGES", cased_ranges),
                         ("LOWER_CASE_IGNORABLE_RANGES", ign_ranges)]:
        out.append(f"static {name}: &[(u32, u32)] = &[")
        for i in range(0, len(ranges), 8):
            out.append("    " + " ".join(f"({a},{b})," for a, b in ranges[i:i+8]))
        out.append("];")
    out.append("fn lower_in_ranges(ranges: &[(u32, u32)], cp: u32) -> bool {")
    out.append("    ranges.binary_search_by(|&(lo, hi)| {")
    out.append("        if cp < lo { std::cmp::Ordering::Greater }")
    out.append("        else if cp > hi { std::cmp::Ordering::Less }")
    out.append("        else { std::cmp::Ordering::Equal }")
    out.append("    }).is_ok()")
    out.append("}")
    out.append("/// Python str.lower() pinned to Unicode 15.0.0 (Python 3.12.3):")
    out.append("/// single-scalar mapping table + final-sigma context rule over")
    out.append("/// probed cased / case-ignorable sets. Declared behavior change:")
    out.append("/// scalars whose casing changed after Unicode 15.0 revert to")
    out.append("/// Python 15.0 behavior until a spec upgrade under a new lock.")
    out.append("pub fn lower(s: &str) -> String {")
    out.append("    let chars: Vec<char> = s.chars().collect();")
    out.append("    let mut out = String::with_capacity(s.len());")
    out.append("    for (i, &ch) in chars.iter().enumerate() {")
    out.append("        if ch == '\\u{3a3}' {")
    out.append("            let mut prev_cased = false;")
    out.append("            for &p in chars[..i].iter().rev() {")
    out.append("                if lower_in_ranges(LOWER_CASE_IGNORABLE_RANGES, p as u32) { continue; }")
    out.append("                prev_cased = lower_in_ranges(LOWER_CASED_RANGES, p as u32);")
    out.append("                break;")
    out.append("            }")
    out.append("            let mut next_cased = false;")
    out.append("            for &p in &chars[i + 1..] {")
    out.append("                if lower_in_ranges(LOWER_CASE_IGNORABLE_RANGES, p as u32) { continue; }")
    out.append("                next_cased = lower_in_ranges(LOWER_CASED_RANGES, p as u32);")
    out.append("                break;")
    out.append("            }")
    out.append("            out.push(if prev_cased && !next_cased { '\\u{3c2}' } else { '\\u{3c3}' });")
    out.append("        } else if let Ok(idx) = LOWER_MAP.binary_search_by_key(&(ch as u32), |e| e.0) {")
    out.append("            out.push_str(LOWER_MAP[idx].1);")
    out.append("        } else {")
    out.append("            out.push(ch);")
    out.append("        }")
    out.append("    }")
    out.append("    out")
    out.append("}")
    out.append("// END GENERATED LOWER PIN")
    (ROOT / "lower_table.rs.txt").write_text("\n".join(out) + "\n")
    log("lower pin mapped", len(single), "cased ranges", len(cased_ranges),
        "ignorable ranges", len(ign_ranges), "exceptions", len(exceptions))

# ---------------- ABB-11 repr_str ----------------
def gen_repr():
    ih = IdHash("ABB-11i"); lines = []
    for cp in range(128):
        ih.add(f"ABB-11i|{cp:03d}"); lines.append(repr(chr(cp)).encode().hex())
    ih.finish("128", write_table("abb11i.txt", ("\n".join(lines) + "\n").encode()))
    alpha = sorted(["a", "'", '"', "\\", "\n", "\r", "\t", "\x00", "\x1f", "\x7f", " "], key=ord)
    ih = IdHash("ABB-11ii"); lines = []
    for s in strings_upto(alpha, 4):
        ih.add(id_str("ABB-11ii", s)); lines.append(repr(s).encode().hex())
    ih.finish("16105", write_table("abb11ii.txt", ("\n".join(lines) + "\n").encode()))
    ih = IdHash("ABB-11iii"); lines = []
    for n in [0, 1, 2, 3, 4, 10, 30, 31, 32, 40]:
        for kind in range(3):
            for posi, pos in enumerate([0, n // 2, n]):
                ih.add(f"ABB-11iii|{n:02d}|{kind}|{posi}")
                ins = ["'", '"', "'\""][kind]
                s = "a" * pos + ins + "a" * (n - pos)
                lines.append(repr(s).encode().hex())
    ih.finish("10*3*3=90", write_table("abb11iii.txt", ("\n".join(lines) + "\n").encode()))
    manifest["constructions"]["abb11iii"] = "a^n with '/\"/both inserted at p in {0,n/2,n}"

# ---------------- ABB-12 cross ----------------
NAMED32 = [0xE9, 0xE0, 0xFF, 0x100, 0x101, 0x3A3, 0x3C3, 0x3C2, 0x130, 0x131,
           0xDF, 0xFB00, 0xFB01, 0xA0, 0x301, 0x200D, 0x1F600, 0x2028, 0x2029,
           0x85, 0x0B, 0x0C, 0x1C, 0xFFFD, 0x4E2D, 0x6587, 0x5D0, 0x627, 0x905,
           0x3042, 0x1D11E, 0x10FFFF]
def cross_value(k, depth, alpha_kind, float_kind):
    floats = [0.1, 1.5, 123456.789, 1e15, 0.0001]
    def leaf(i):
        t = i % 5
        if t == 0: return i
        if t == 1:
            return f"s{i}" if alpha_kind == 0 else chr(NAMED32[i % 32]) + str(i)
        if t == 2: return i % 2 == 0
        if t == 3: return None
        return floats[i % 5] if float_kind else i * 7
    def build(d):
        obj = {}
        leaves = k - 1 if d > 1 else k
        for i in range(max(leaves, 0)):
            key = f"key{i:02d}" if alpha_kind == 0 else chr(NAMED32[i % 32]) + str(i)
            obj[key] = leaf(i)
        if d > 1:
            obj["child"] = build(d - 1)
        return obj
    return build(depth)

def gen_cross():
    manifest["constructions"]["abb12"] = (
        "object depth d: level with d>1 has max(k-1,0) leaf keys + 'child' nested d-1; "
        "d=1 has k leaf keys; leaf key alpha0 'key{i:02d}' alpha1 NAMED32[i%32]+str(i); "
        "leaf value i%5: int i / string s{i} or NAMED32[i%32]+str(i) / bool i%2==0 / null / "
        "float cycle [0.1,1.5,123456.789,1e15,0.0001] if float_kind else i*7; "
        "options sort false/true x ensure true/false x indent none/2")
    ih = IdHash("ABB-12"); lines = []
    for k in [0, 1, 3, 13, 32, 64]:
        for depth in [1, 2, 4, 8]:
            for alpha_kind in range(2):
                for float_kind in range(2):
                    v = cross_value(k, depth, alpha_kind, float_kind)
                    for sort in [False, True]:
                        for ensure in [True, False]:
                            for ii_, indent in enumerate([None, 2]):
                                ih.add(f"ABB-12|{k:02d}|{depth}|{alpha_kind}|{float_kind}"
                                       f"|{int(sort)}|{0 if ensure else 1}|{ii_}")
                                dump = json.dumps(v, sort_keys=sort, ensure_ascii=ensure,
                                                  indent=indent)
                                lines.append(dump.encode().hex() + "\t" +
                                             hashlib.sha256(dump.encode()).hexdigest())
    ih.finish("6*4*2*2*2*2*2=768", write_table("abb12.txt", ("\n".join(lines) + "\n").encode()))

def main():
    for fn in [gen_hash, gen_fnmatch, gen_parse, gen_dumps, gen_float,
               gen_splitlines, gen_lower, gen_repr, gen_cross]:
        fn()
        (ROOT / "manifest_data.json").write_text(
            json.dumps(manifest, indent=1, ensure_ascii=False))
    (ROOT / "manifest_data.json").write_text(json.dumps(manifest, indent=1, ensure_ascii=False))
    # test constants snippet
    out = ["// GENERATED by blue3/gen_scoped_tables.py - do not hand-edit.",
           "static SUBDOMAINS: &[(&str, u64, &str, &str, &str)] = &["]
    for sub, e in manifest["subdomains"].items():
        if not isinstance(e, dict) or "count" not in e: continue
        t = e.get("table", {})
        out.append(f'    ("{sub}", {e["count"]}, "{e["id_sha256"]}", '
                   f'"{t.get("file", "")}", "{t.get("sha256", "")}"),')
    out.append("];")
    for sub in ["ABB-07i", "ABB-09i"]:
        e = manifest["subdomains"][sub]
        for series, hs in e["chunk_hashes"].items():
            name = (sub + "_" + series).upper().replace("-", "_")
            out.append(f"static {name}_CHUNKS: &[&str] = &[")
            for i in range(0, len(hs), 4):
                out.append("    " + " ".join(f'"{h}",' for h in hs[i:i+4]))
            out.append("];")
    (ROOT / "test_consts.rs.txt").write_text("\n".join(out) + "\n")
    log("done", time.time() - T0)

if __name__ == "__main__":
    main()
