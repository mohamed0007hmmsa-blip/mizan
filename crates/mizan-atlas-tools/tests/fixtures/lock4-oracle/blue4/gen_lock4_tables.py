#!/usr/bin/env python3
"""LOCK4 oracle-table generator (blue4). Python 3.12.3 reference only;
no shipped function in any expected-output path.

D' = LOCK3 D minus integer magnitude outside i64, nesting depth > 128,
unpaired \\uD800-\\uDFFF escapes (named scoped-out dimensions), plus
i64 boundary cases, corrected duplicate-key oracle (json.loads
default dict), dual float renderings. Unchanged subdomains' tables
are copied byte-for-byte from blue3/tables after sha256 verification
against blue3/manifest_data.json; changed subdomains (ABB-06iii/v/vi/
vii, ABB-08, new ABB-08dumps) are regenerated here from Python.
Beside headline anti-cheat/memorization pass 0/11, refused 11/11.
"""
import hashlib, itertools, json, os, shutil, struct, sys, unicodedata
from pathlib import Path
from json.scanner import make_scanner

# CI #264: see blue3 generator; LOCK4_ORACLE_OUT scratch layout.
HERE = Path(os.environ["LOCK4_ORACLE_OUT"]) / "blue4" \
    if os.environ.get("LOCK4_ORACLE_OUT") else Path(__file__).resolve().parent
HERE.mkdir(parents=True, exist_ok=True)
BLUE3 = HERE.parent / "blue3"
TABLES = HERE / "tables"
TABLES.mkdir(exist_ok=True)
assert sys.version_info[:3] == (3, 12, 3), sys.version
assert unicodedata.unidata_version == "15.0.0"
SCALARS = [cp for cp in range(0x110000) if not 0xD800 <= cp < 0xE000]
I64_MIN, I64_MAX = -(2**63), 2**63 - 1

manifest = {"python": sys.version, "unicodedata": unicodedata.unidata_version,
            "subdomains": {}, "constructions": {}, "probes": []}
old = json.loads((BLUE3 / "manifest_data.json").read_text())

class IdHash:
    def __init__(self, sub):
        self.sub, self.sha, self.prev, self.n = sub, hashlib.sha256(), b"", 0
    def add(self, idline):
        b = idline.encode()
        assert b > self.prev, (self.sub, idline)
        self.prev = b; self.sha.update(b + b"\n"); self.n += 1
    def finish(self, formula, table):
        manifest["subdomains"][self.sub] = {
            "count": self.n, "id_sha256": self.sha.hexdigest(),
            "formula": formula, "table": table}
        print(f"{self.sub} count {self.n} id_sha {self.sha.hexdigest()[:12]}", flush=True)

def write_table(name, data: bytes):
    (TABLES / name).write_bytes(data)
    return {"file": name, "sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)}

def strings_upto(alpha, maxlen):
    out = [""]
    for ln in range(1, maxlen + 1):
        out += ["".join(t) for t in itertools.product(alpha, repeat=ln)]
    return out

def id_str(sub, s):
    return f"{sub}|{len(s):02d}|" + "".join(f"{ord(c):06x}" for c in s)

# --- copy unchanged tables, hash-verified against LOCK3 manifest ---
CHANGED = {"ABB-06iii", "ABB-06v", "ABB-06vi", "ABB-06vii", "ABB-08"}
for sub, info in old["subdomains"].items():
    if sub in CHANGED or not isinstance(info, dict) or "table" not in info:
        continue
    src = BLUE3 / "tables" / info["table"]["file"]
    data = src.read_bytes()
    assert hashlib.sha256(data).hexdigest() == info["table"]["sha256"], sub
    assert len(data) == info["table"]["bytes"], sub
    (TABLES / info["table"]["file"]).write_bytes(data)
    manifest["subdomains"][sub] = dict(info, reused_from_lock3=True)
# abb10ii exceptions side table
exc = (BLUE3 / "tables" / "abb10ii_exceptions.txt").read_bytes()
assert hashlib.sha256(exc).hexdigest() == \
    old["subdomains"]["ABB-10ii"]["exceptions_table"]["sha256"]
(TABLES / "abb10ii_exceptions.txt").write_bytes(exc)
print("unchanged tables copied+verified:", len(manifest["subdomains"]), flush=True)

# --- parse oracle: Python json only. Pairs hook for subdomains with
# no duplicate keys in D' (identical to default there); default dict
# for ABB-06vii per LOCK4 Decision 1. ---
class Pairs(list): pass
def ser(v):
    if v is None: return "N"
    if v is True: return "T"
    if v is False: return "F"
    if isinstance(v, (Pairs, list)) and not isinstance(v, Pairs):
        return "L[" + ",".join(ser(x) for x in v) + "]"
    if isinstance(v, Pairs):
        return "O[" + ",".join(f"{ser(k)}={ser(val)}" for k, val in v) + "]"
    if isinstance(v, dict):
        return "O[" + ",".join(f"{ser(k)}={ser(val)}" for k, val in v.items()) + "]"
    if isinstance(v, int): return f"I{v}"
    if isinstance(v, float): return "D" + struct.pack(">d", v).hex()
    if isinstance(v, str): return "S" + v.encode("utf-8", "surrogatepass").hex()
    raise TypeError(type(v))

_DEC = json.JSONDecoder(object_pairs_hook=lambda p: Pairs(p))
_SCAN = make_scanner(_DEC)
def oracle_pairs(text):
    i = len(text) - len(text.lstrip(" \t\n\r"))
    if i >= len(text): raise ValueError("empty")
    v, end = _SCAN(text, i)
    if text[end:].strip(" \t\n\r") != "": raise ValueError("trailing")
    return v

def parse_accepts(sub, inputs, formula, default_dict=False):
    ih = IdHash(sub); lines = []; idx = 0
    for idline, text in inputs:
        ih.add(idline)
        try:
            v = json.loads(text) if default_dict else oracle_pairs(text)
            got = ser(v)
        except Exception:
            got = None
        if idx < 200 or idx % 9973 == 0:
            try:
                want = ser(json.loads(text) if default_dict
                           else json.loads(text, object_pairs_hook=lambda p: Pairs(p)))
            except Exception:
                want = None
            assert got == want, (sub, idx, text, got, want)
        if got is not None:
            lines.append(f"{idx}\t{got}")
        idx += 1
    ih.finish(formula, write_table(f"{sub.lower()}.txt",
                                   ("\n".join(lines) + "\n").encode()))
    manifest["subdomains"][sub]["accepts"] = len(lines)

def mantissa_digits(gen, ln):
    if gen == 0: return "1" * ln
    if gen == 1: return "9" * ln
    if gen == 2: return "".join(str((i + 1) % 10) for i in range(ln))
    if gen == 3: return "1" + "0" * (ln - 1)
    pat = "17976931348623157"
    return (pat * (ln // len(pat) + 1))[:ln]

# ABB-06iii D': LOCK3 minus 30 out-of-i64 integer templates
# (ln 25/100/800, exp="", 5 gens x 2 signs), plus 2 i64 boundaries.
removed_bigint = []
def inputs_iii():
    alpha = sorted(list("019.eE+-"), key=ord)
    for s in strings_upto(alpha, 6):
        yield (id_str("ABB-06iii", s), s)
    exps = ["", "e0", "e10", "e-10", "e308", "e309", "e-324", "e-325"]
    for ln in [17, 18, 25, 100, 800]:
        for gen in range(5):
            for ei, exp in enumerate(exps):
                for si, sign in enumerate(["", "-"]):
                    text = sign + mantissa_digits(gen, ln) + exp
                    if exp == "" and not I64_MIN <= int(text) <= I64_MAX:
                        removed_bigint.append(text)
                        continue
                    yield (f"ABB-06iii|man|{ln:03d}|{gen}|{ei}|{si}", text)
    yield ("ABB-06iii|zbound|0", str(I64_MAX))
    yield ("ABB-06iii|zbound|1", str(I64_MIN))
parse_accepts("ABB-06iii", inputs_iii(), "299593+400-30+2=299965")
assert len(removed_bigint) == 30, len(removed_bigint)
manifest["constructions"]["abb06iii_lock4"] = (
    "LOCK3 iii minus 30 out-of-i64 integer templates (ln25/100/800 exp='' "
    "5gensx2signs; P1 probes) plus i64 max/min boundary counting cases")
manifest["probes"].append({"id": "P1", "removed_templates": 30,
    "boundary_refusals": [str(I64_MAX + 1), str(I64_MIN - 1)]})

# ABB-06v D': LOCK3 minus 3 unpaired-surrogate templates (surr 1..3);
# paired surr0 stays counting.
def inputs_v():
    for cp in SCALARS:
        yield (f"ABB-06v|esc|{cp:06x}", '"\\' + chr(cp) + '"')
    multi = [r'"\U0001f600"', r'"\u{1f600}"', r'"\x41"', r'"\'"', r'"\""', r'"\\"']
    for i, s in enumerate(multi):
        yield (f"ABB-06v|multi|{i}", s)
    yield ("ABB-06v|surr|0", r'"\uD800\uDC00"')
    for tup in itertools.product(sorted("09afAFg-", key=ord), repeat=4):
        u = "".join(tup)
        yield (f"ABB-06v|u|{u}", '"\\u' + u + '"')
parse_accepts("ABB-06v", inputs_v(), "1112064+4096+1+6=1116167")
manifest["constructions"]["abb06v_lock4"] = (
    "LOCK3 v minus unpaired surr1..3 (P3 probes, U+FFFD declared); "
    "paired \\uD800\\uDC00 counting")

# ABB-06vi D': depths <=128 only (12 depths x 4 patterns x 6 siblings).
def struct_text(d, pattern, s):
    def is_array(level):
        return pattern == 0 or (pattern == 2 and level % 2 == 0) \
            or (pattern == 3 and level % 2 == 1)
    if d == 0:
        return "[" + ",".join(["0"] * s) + "]"
    inner = ("[" + ",".join(["0"] * s) + "]") if is_array(d - 1) else \
        "{" + ",".join(f'"k{i}":0' for i in range(s)) + "}"
    for level in range(d - 2, -1, -1):
        inner = f"[{inner}]" if is_array(level) else '{"a":' + inner + "}"
    return inner
def inputs_vi():
    for d in [0, 1, 2, 3, 4, 8, 16, 32, 64, 100, 127, 128]:
        for pattern in range(4):
            for s in [0, 1, 2, 10, 100, 200]:
                yield (f"ABB-06vi|{d:03d}|{pattern}|{s:03d}",
                       struct_text(d, pattern, s))
parse_accepts("ABB-06vi", inputs_vi(), "12*4*6=288")
manifest["constructions"]["abb06vi_lock4"] = (
    "LOCK3 vi depths<=128 only; depth>128 scoped out, P2 probes "
    "129/130/200/10000 x array/object typed refusal")

# ABB-06vii: same 48 cases, oracle = json.loads DEFAULT dict
# (Decision 1; pair-list preservation not claimed).
def inputs_vii():
    for k in [2, 3, 13, 32]:
        for dup in range(3):
            for vt in range(4):
                keys = [f"k{i}" for i in range(k)]
                if dup == 0: keys[-1] = "k0"
                elif dup == 1: keys[1] = "k0"
                parts = []
                for i, key in enumerate(keys):
                    val = [str(i), f'"v{i}"',
                           "true" if i % 2 == 0 else "false", "null"][vt]
                    parts.append(f'"{key}":{val}')
                yield (f"ABB-06vii|{k:02d}|{dup}|{vt}",
                       "{" + ",".join(parts) + "}")
parse_accepts("ABB-06vii", inputs_vii(), "4*3*4=48", default_dict=True)
assert json.loads('{"a":1,"b":9,"a":2}') == {"a": 2, "b": 9}
assert list(json.loads('{"a":1,"b":9,"a":2}')) == ["a", "b"]
manifest["constructions"]["abb06vii_lock4"] = (
    "same 48 cases; oracle json.loads default dict (later duplicate "
    "replaces value, first position); serializer O[...] over dict items")

# ABB-08: same 35,519 values/IDs; table now bits<TAB>json<TAB>repr.
old08 = (BLUE3 / "tables" / "abb08.txt").read_text().splitlines()
assert len(old08) == 35519
lines = []
for line in old08:
    bits_hex, old_repr = line.split("\t")
    f = struct.unpack(">d", bytes.fromhex(bits_hex))[0]
    assert repr(f) == old_repr, (bits_hex, f)
    lines.append(f"{bits_hex}\t{json.dumps(f)}\t{repr(f)}")
info = dict(old["subdomains"]["ABB-08"])
info["table"] = write_table("abb08.txt", ("\n".join(lines) + "\n").encode())
info["formula"] = "35519 values x2 renderings (json.dumps + repr), not 71038 cases"
manifest["subdomains"]["ABB-08"] = info
print("ABB-08 count 35519 dual-rendering table", flush=True)

# ABB-08dumps: {inf,-inf,nan} x {top,list,object} vs json.dumps.
ih = IdHash("ABB-08dumps"); dlines = []
for vi, v in enumerate([float("inf"), float("-inf"), float("nan")]):
    for pos, val in enumerate([v, [v], {"a": v}]):
        ih.add(f"ABB-08dumps|{vi}|{pos}")
        dlines.append(json.dumps(val))
ih.finish("3*3=9", write_table("abb08dumps.txt",
                               ("\n".join(dlines) + "\n").encode()))

manifest["probes"] += [
    {"id": "P2", "depths": [129, 130, 200, 10000], "shapes": ["array", "object"]},
    {"id": "P3", "inputs": [r'"\uD800x"', r'"\uDC00"', r'"\uD800\uD800"'],
     "declared": "U+FFFD at unpaired positions"},
    {"id": "P4", "inputs": ["Infinity", "-Infinity", "NaN"],
     "declared": "dumps(parse(x)) == x"}]
manifest["abb06_total"] = sum(manifest["subdomains"][s]["count"] for s in
    ["ABB-06i", "ABB-06ii", "ABB-06iii", "ABB-06iv", "ABB-06v",
     "ABB-06vi", "ABB-06vii", "ABB-06viii"])
assert manifest["abb06_total"] == 11197727, manifest["abb06_total"]
(HERE / "manifest_data.json").write_text(json.dumps(manifest, indent=1))
# constants snippet for the scoped test (changed entries only)
with open(HERE / "test_consts_lock4.rs.txt", "w") as fh:
    for sub in ["ABB-06iii", "ABB-06v", "ABB-06vi", "ABB-06vii",
                "ABB-08", "ABB-08dumps"]:
        i = manifest["subdomains"][sub]
        fh.write(f'    ("{sub}", {i["count"]}, "{i["id_sha256"]}", '
                 f'"{i["table"]["file"]}", "{i["table"]["sha256"]}"),\n')
print("ABB-06 total", manifest["abb06_total"], "= 11197830-105+2 OK")
