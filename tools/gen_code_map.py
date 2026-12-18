#!/usr/bin/env python3
"""Generate the code map from the project's real data.

Outputs (all under rust/docs/):
  code-map-3d.html   self-contained interactive 3D map (no CDN,
                     no external assets): nodes = workspace crates
                     + their modules sized by line count, edges =
                     crate dependencies from `cargo metadata` and
                     module dependencies parsed from `use`
                     statements / qualified paths in the sources.
  cargo-tree.txt     `cargo tree --workspace` output.
  depgraph.dot       Graphviz DOT of the crate graph, generated
                     here from `cargo metadata` (render with
                     `dot -Tsvg depgraph.dot -o depgraph.svg`).
  module-tree.txt    `cargo modules structure` per crate, when
                     cargo-modules is installed.
  tokei.txt          `tokei` line counts, when tokei is installed.

Every artifact is stamped with the tool + version that produced
it. Tools are optional: when one is missing the script says so in
the artifact instead of faking its output, and falls back to
`cargo metadata` parsing (which is always the source of truth
for the crate graph).

Tool choices and licenses (evaluated 2026-12-18):
  cargo metadata / cargo tree  part of Cargo (MIT OR Apache-2.0)
  tokei 15.0.0                 MIT OR Apache-2.0
  cargo-modules 0.28.0         MPL-2.0 (external tool only; its
                               factual module-tree output is not
                               merged code)
  cargo-depgraph 1.6.0         GPL-3.0-or-later -- REJECTED for
                               this product; the DOT graph is
                               generated from cargo metadata
                               instead, so no GPL code or output
                               pipeline enters the repo.
  3d-force-graph / three.js    MIT, but vendoring a large
                               minified blob was judged worse
                               than the small purpose-written
                               canvas viewer below; the data is
                               the real metadata either way.

Usage:  python3 tools/gen_code_map.py     (from rust/)
Env:    CARGO=/path/to/cargo overrides the cargo binary.
"""

import json
import os
import re
import shutil
import subprocess
import sys
from datetime import datetime, timezone

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DOCS = os.path.join(ROOT, "docs")
CARGO = os.environ.get("CARGO", "cargo")


def run(cmd, cwd=ROOT):
    env = dict(os.environ)
    env["PATH"] = os.path.expanduser("~/workspace/.cargo/bin") + ":" + env["PATH"]
    env.setdefault("RUSTUP_HOME", os.path.expanduser("~/workspace/.rustup"))
    env.setdefault("CARGO_HOME", os.path.expanduser("~/workspace/.cargo"))
    p = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True)
    return p


def tool_version(name, args=("--version",)):
    exe = shutil.which(name, path=os.path.expanduser("~/workspace/.cargo/bin")
                       + ":" + os.environ["PATH"])
    if not exe:
        return None, None
    p = run([exe, *args])
    out = (p.stdout or p.stderr).strip().splitlines()
    return exe, (out[0] if out else "unknown version")


def main():
    os.makedirs(DOCS, exist_ok=True)
    stamp = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC")

    # ---- source of truth: cargo metadata -------------------------------
    p = run([CARGO, "metadata", "--format-version", "1", "--no-deps"])
    if p.returncode != 0:
        sys.exit(f"cargo metadata failed:\n{p.stderr}")
    meta = json.loads(p.stdout)
    cargo_ver = run([CARGO, "--version"]).stdout.strip()
    members = set(meta["workspace_members"])
    pkgs = {pkg["id"]: pkg for pkg in meta["packages"] if pkg["id"] in members}
    by_name = {pkg["name"]: pkg for pkg in pkgs.values()}

    crates = []          # {name, dir, deps:[(name,kind)], modules:[...]}
    mod_owner = {}       # module name -> crate name
    for name in sorted(by_name):
        pkg = by_name[name]
        crate_dir = os.path.dirname(pkg["manifest_path"])
        deps = []
        for dep in pkg["dependencies"]:
            if dep["name"] in by_name:
                deps.append((dep["name"], dep["kind"] or "normal"))
        modules = []
        for target in pkg["targets"]:
            src = target["src_path"]
            kind = target["kind"][0]
            if kind in ("lib", "bin", "example"):
                mod = os.path.splitext(os.path.basename(src))[0]
                if kind == "example":
                    mod = "example:" + mod
                elif kind == "bin":
                    mod = "bin:" + target["name"]
                lines = sum(1 for _ in open(src, encoding="utf-8"))
                modules.append({"name": mod, "path": os.path.relpath(src, ROOT),
                                "lines": lines, "kind": kind, "src": src})
                if kind == "lib" and mod != "lib":
                    mod_owner[mod] = name
        # sibling module files of the lib (pub mod x; -> src/x.rs)
        lib_src = next((t["src_path"] for t in pkg["targets"]
                        if "lib" in t["kind"]), None)
        if lib_src:
            src_dir = os.path.dirname(lib_src)
            for fn in sorted(os.listdir(src_dir)):
                if fn.endswith(".rs") and fn not in ("lib.rs", "main.rs"):
                    mod = fn[:-3]
                    path = os.path.join(src_dir, fn)
                    lines = sum(1 for _ in open(path, encoding="utf-8"))
                    modules.append({"name": mod,
                                    "path": os.path.relpath(path, ROOT),
                                    "lines": lines, "kind": "module",
                                    "src": path})
                    mod_owner[mod] = name
        crates.append({"name": name, "dir": os.path.relpath(crate_dir, ROOT),
                       "description": pkg.get("description") or "",
                       "deps": sorted(deps), "modules": modules})

    # ---- module dependency edges from use statements -------------------
    # A module depends on module M of another (or the same) crate when
    # its source mentions `<crate_ident>::M` or `crate::M` in a use
    # statement or qualified path. Doc comments are stripped first.
    ident2crate = {c["name"].replace("-", "_"): c["name"] for c in crates}
    mod_edges = set()
    for crate in crates:
        for mod in crate["modules"]:
            text = open(mod["src"], encoding="utf-8").read()
            text = re.sub(r"^\s*//.*$", "", text, flags=re.M)
            refs = set()
            for ident, m in re.findall(r"\b(engine_[a-z_]+)::([a-z_]+)", text):
                if ident in ident2crate and m in mod_owner:
                    refs.add((ident2crate[ident], m))
            for m in re.findall(r"\bcrate::([a-z_]+)", text):
                if m in mod_owner:
                    refs.add((crate["name"], m))
            for m in re.findall(r"\bengine::([a-z_]+)", text):
                if m in mod_owner:
                    refs.add((mod_owner[m], m))
            for (ocrate, omod) in refs:
                if (ocrate, omod) != (crate["name"], mod["name"]):
                    mod_edges.add((crate["name"], mod["name"], ocrate, omod))

    # ---- optional OSS tools ---------------------------------------------
    provenance = [f"cargo metadata / cargo tree: {cargo_ver} (MIT OR Apache-2.0)"]
    tokei_exe, tokei_ver = tool_version("tokei")
    if tokei_exe:
        provenance.append(f"tokei: {tokei_ver} (MIT OR Apache-2.0)")
        p = run([tokei_exe, "crates", "--output", "json"])
        tokei = json.loads(p.stdout) if p.returncode == 0 else None
        p2 = run([tokei_exe, "crates"])
        with open(os.path.join(DOCS, "tokei.txt"), "w") as f:
            f.write(f"# Generated by {tokei_ver} on {stamp}\n"
                    f"# Command: tokei crates\n\n{p2.stdout}")
    else:
        provenance.append("tokei: NOT INSTALLED (line counts are plain "
                          "file line counts from this script)")
        tokei = None
        with open(os.path.join(DOCS, "tokei.txt"), "w") as f:
            f.write(f"# tokei not installed on {stamp}; not faked.\n"
                    "# Install: cargo install --locked tokei\n")

    cm_exe, cm_ver = tool_version("cargo-modules", ("modules", "--version"))
    if cm_exe:
        provenance.append(f"cargo-modules: {cm_ver} (MPL-2.0, external tool)")
        chunks = [f"# Generated by {cm_ver} on {stamp}\n"
                  "# Commands per crate: cargo modules structure --lib -p <crate>;\n"
                  "# cargo modules orphans --lib -p <crate>\n"]
        for crate in crates:
            po = run([cm_exe, "modules", "orphans", "--lib", "-p", crate["name"]])
            orphans = re.sub(r"\x1b\[[0-9;]*m", "",
                             (po.stdout or po.stderr)).strip()
            chunks.append(f"\n## {crate['name']} orphans: {orphans}\n")
            p = run([cm_exe, "modules", "structure", "--lib", "-p", crate["name"]])
            chunks.append(f"\n## {crate['name']}\n")
            # strip ANSI colour codes: the file is read on GitHub
            clean = re.sub(r"\x1b\[[0-9;]*m", "", p.stdout)
            chunks.append(clean if p.returncode == 0
                          else f"(cargo-modules failed: {p.stderr.strip()})\n")
        with open(os.path.join(DOCS, "module-tree.txt"), "w") as f:
            f.write("\n".join(chunks))
    else:
        provenance.append("cargo-modules: NOT INSTALLED (module list is "
                          "from cargo metadata targets + src/*.rs)")
        with open(os.path.join(DOCS, "module-tree.txt"), "w") as f:
            f.write(f"# cargo-modules not installed on {stamp}; not faked.\n"
                    "# Install: cargo install --locked cargo-modules\n")

    p = run([CARGO, "tree", "--workspace", "--edges", "normal,dev"])
    with open(os.path.join(DOCS, "cargo-tree.txt"), "w") as f:
        f.write(f"# Generated by {cargo_ver} on {stamp}\n"
                f"# Command: cargo tree --workspace --edges normal,dev\n\n"
                f"{p.stdout}")

    # DOT from metadata (cargo-depgraph rejected: GPL-3.0-or-later)
    dot = ["// Crate dependency graph of the symbol-engine workspace.",
           f"// Generated {stamp} by tools/gen_code_map.py from",
           f"// `cargo metadata --format-version 1` ({cargo_ver}).",
           "// cargo-depgraph was evaluated and rejected (GPL-3.0-or-later);",
           "// this DOT is generated from metadata instead.",
           "// Render: dot -Tsvg depgraph.dot -o depgraph.svg",
           "digraph workspace {", "  rankdir=BT; node [shape=box, style=rounded];"]
    for crate in crates:
        total = sum(m["lines"] for m in crate["modules"])
        dot.append(f'  "{crate["name"]}" [label="{crate["name"]}\\n{total} lines"];')
    for crate in crates:
        for dep, kind in crate["deps"]:
            style = ' [style=dashed, label="dev"]' if kind == "dev" else ""
            dot.append(f'  "{crate["name"]}" -> "{dep}"{style};')
    dot.append("}")
    with open(os.path.join(DOCS, "depgraph.dot"), "w") as f:
        f.write("\n".join(dot) + "\n")

    # ---- 3D HTML ----------------------------------------------------------
    nodes, edges = [], []
    for crate in crates:
        total = sum(m["lines"] for m in crate["modules"])
        nodes.append({"id": crate["name"], "label": crate["name"],
                      "crate": crate["name"], "lines": total, "kind": "crate",
                      "desc": crate["description"]})
        for mod in crate["modules"]:
            nid = f'{crate["name"]}::{mod["name"]}'
            nodes.append({"id": nid, "label": mod["name"],
                          "crate": crate["name"], "lines": mod["lines"],
                          "kind": mod["kind"], "desc": mod["path"]})
            edges.append({"a": crate["name"], "b": nid, "kind": "contains"})
        for dep, kind in crate["deps"]:
            edges.append({"a": crate["name"], "b": dep,
                          "kind": "dev-dep" if kind == "dev" else "dep"})
    for (c1, m1, c2, m2) in sorted(mod_edges):
        if c1 != c2:  # intra-crate module edges would drown the map
            edges.append({"a": f"{c1}::{m1}", "b": f"{c2}::{m2}",
                          "kind": "module-dep"})
    data = {"generated": stamp, "provenance": provenance,
            "crates": [{k: c[k] for k in ("name", "dir", "description", "deps")}
                       for c in crates],
            "nodes": nodes, "edges": edges,
            "tokei_rust_code": (tokei or {}).get("Rust", {}).get("code")}
    html = HTML_TEMPLATE.replace("__DATA__", json.dumps(data))
    with open(os.path.join(DOCS, "code-map-3d.html"), "w") as f:
        f.write(html)

    total_lines = sum(n["lines"] for n in nodes if n["kind"] != "crate")
    print(f"crates={len(crates)} nodes={len(nodes)} edges={len(edges)} "
          f"module_lines={total_lines}")
    for line in provenance:
        print(" ", line)
    print("wrote docs/code-map-3d.html docs/cargo-tree.txt docs/depgraph.dot "
          "docs/module-tree.txt docs/tokei.txt")


HTML_TEMPLATE = r"""<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<title>symbol-engine code map (3D)</title>
<!-- Generated by tools/gen_code_map.py from `cargo metadata`
     plus module line counts and use-statement parsing.
     Self-contained: no CDN, no external assets. The 3D
     force-directed viewer below is purpose-written for this
     repo (three.js/3d-force-graph are MIT but vendoring a
     large minified blob was judged worse). Regenerate with:
     python3 tools/gen_code_map.py -->
<style>
 body{margin:0;font:14px system-ui,sans-serif;background:#101418;color:#e8edf2}
 #bar{padding:10px 14px;display:flex;gap:14px;flex-wrap:wrap;align-items:center}
 #bar b{font-size:16px} .muted{color:#9fb0c0;font-size:12px}
 canvas{display:block;width:100vw;height:calc(100vh - 120px);cursor:grab}
 #info{padding:8px 14px;min-height:34px} .sw{display:inline-block;width:10px;height:10px;border-radius:50%;margin-right:4px}
 button{background:#1d2630;color:#e8edf2;border:1px solid #3a4a5a;border-radius:6px;padding:4px 10px;cursor:pointer}
</style></head><body>
<div id="bar"><b>symbol-engine code map</b>
 <span class="muted" id="meta"></span>
 <button id="toggleModules">modules: on</button>
 <button id="reset">reset view</button>
 <span class="muted">drag = rotate &middot; wheel = zoom &middot; click node = focus neighbours</span>
 <span id="legend"></span></div>
<canvas id="cv"></canvas><div id="info" class="muted"></div>
<script>
const DATA = __DATA__;
const COLORS = ["#e6194B","#3cb44b","#ffe119","#4363d8","#f58231","#911eb4","#42d4f4","#f032e6","#bfef45","#fabed4"];
const crateColor = {}; DATA.crates.forEach((c,i)=>crateColor[c.name]=COLORS[i%COLORS.length]);
document.getElementById("meta").textContent =
  DATA.nodes.length+" nodes, "+DATA.edges.length+" edges, generated "+DATA.generated+
  " | "+DATA.provenance.join(" | ");
document.getElementById("legend").innerHTML = DATA.crates.map(c=>
  '<span class="sw" style="background:'+crateColor[c.name]+'"></span>'+c.name).join("  ");
let showModules = true, focus = null;
const cv = document.getElementById("cv"), ctx = cv.getContext("2d");
let W,H; function resize(){W=cv.width=cv.clientWidth*devicePixelRatio;H=cv.height=cv.clientHeight*devicePixelRatio;}
addEventListener("resize",resize); resize();
// deterministic pseudo-random layout seed so the map is stable
let seed = 42; const rnd = ()=> (seed = (seed*1103515245+12345)%2147483648)/2147483648;
const nodes = DATA.nodes.map(n=>({...n,
  x:(rnd()-.5)*600, y:(rnd()-.5)*600, z:(rnd()-.5)*600, vx:0,vy:0,vz:0,
  r: n.kind==="crate" ? 7+Math.sqrt(n.lines)/4 : 2.5+Math.sqrt(n.lines)/6}));
const byId = {}; nodes.forEach(n=>byId[n.id]=n);
const edges = DATA.edges.filter(e=>byId[e.a]&&byId[e.b]);
function visible(n){ return showModules || n.kind==="crate"; }
function step(){
  const vis = nodes.filter(visible);
  for(const a of vis){ a.vx*=.85;a.vy*=.85;a.vz*=.85;
    for(const b of vis){ if(a===b) continue;
      let dx=a.x-b.x,dy=a.y-b.y,dz=a.z-b.z,d2=dx*dx+dy*dy+dz*dz+40;
      let f=2600/d2; a.vx+=dx*f*.01;a.vy+=dy*f*.01;a.vz+=dz*f*.01; }
    a.vx-=a.x*.0012;a.vy-=a.y*.0012;a.vz-=a.z*.0012; }
  for(const e of edges){ const a=byId[e.a],b=byId[e.b];
    if(!visible(a)||!visible(b)) continue;
    const rest = e.kind==="contains"?70:170;
    let dx=b.x-a.x,dy=b.y-a.y,dz=b.z-a.z,d=Math.hypot(dx,dy,dz)||1;
    let f=(d-rest)/d*.012*(e.kind==="module-dep"?.35:1);
    a.vx+=dx*f;a.vy+=dy*f;a.vz+=dz*f;b.vx-=dx*f;b.vy-=dy*f;b.vz-=dz*f; }
  for(const a of vis){a.x+=a.vx;a.y+=a.vy;a.z+=a.vz;}
}
let rx=.5, ry=.7, zoom=1, dragging=false, px=0, py=0, moved=0;
cv.addEventListener("pointerdown",e=>{dragging=true;moved=0;px=e.clientX;py=e.clientY;});
addEventListener("pointerup",e=>{ if(dragging&&moved<4) pick(e); dragging=false; });
addEventListener("pointermove",e=>{ if(!dragging)return;
  moved+=Math.abs(e.clientX-px)+Math.abs(e.clientY-py);
  ry+=(e.clientX-px)*.008; rx+=(e.clientY-py)*.008; px=e.clientX;py=e.clientY; });
cv.addEventListener("wheel",e=>{e.preventDefault();zoom*=e.deltaY<0?1.1:.9;},{passive:false});
document.getElementById("toggleModules").onclick=e=>{showModules=!showModules;
  e.target.textContent="modules: "+(showModules?"on":"off");};
document.getElementById("reset").onclick=()=>{rx=.5;ry=.7;zoom=1;focus=null;info("");};
function project(n){ const cy=Math.cos(ry),sy=Math.sin(ry),cx=Math.cos(rx),sx=Math.sin(rx);
  let x=n.x*cy-n.z*sy, z=n.x*sy+n.z*cy, y=n.y*cx-z*sx; z=n.y*sx+z*cx;
  const s=zoom*900/(900+z); return {x:W/2+x*s,y:H/2+y*s,s,z}; }
let projected=[];
function draw(){ step(); ctx.clearRect(0,0,W,H);
  const neigh = focus? new Set([focus,...edges.flatMap(e=>
    e.a===focus?[e.b]:e.b===focus?[e.a]:[])]) : null;
  for(const e of edges){ const a=byId[e.a],b=byId[e.b];
    if(!visible(a)||!visible(b)) continue;
    const pa=project(a),pb=project(b);
    const dim = neigh && !(neigh.has(e.a)&&neigh.has(e.b));
    ctx.strokeStyle = e.kind==="contains"?"rgba(150,170,190,.18)":
      e.kind==="dev-dep"?"rgba(255,200,80,.55)":
      e.kind==="dep"?"rgba(230,240,250,.75)":"rgba(120,200,255,.35)";
    if(dim) ctx.strokeStyle="rgba(120,130,140,.06)";
    ctx.lineWidth=(e.kind==="dep"?1.6:.8)*devicePixelRatio;
    ctx.beginPath();ctx.moveTo(pa.x,pa.y);ctx.lineTo(pb.x,pb.y);ctx.stroke(); }
  projected = nodes.filter(visible).map(n=>({n,p:project(n)}))
                     .sort((a,b)=>b.p.z-a.p.z);
  for(const {n,p} of projected){
    const dim = neigh && !neigh.has(n.id);
    ctx.globalAlpha = dim?.18:1;
    ctx.fillStyle = crateColor[n.crate];
    ctx.beginPath();ctx.arc(p.x,p.y,Math.max(1.5,n.r*p.s*devicePixelRatio*.7),0,7);ctx.fill();
    if(n.kind==="crate"||focus===n.id||(neigh&&neigh.has(n.id))){
      ctx.fillStyle="#e8edf2";ctx.font=(11*devicePixelRatio)+"px system-ui";
      ctx.fillText(n.label,p.x+8*devicePixelRatio,p.y+3*devicePixelRatio); }
    ctx.globalAlpha=1; }
  requestAnimationFrame(draw); }
function info(t){document.getElementById("info").textContent=t;}
function pick(e){ const r=cv.getBoundingClientRect();
  const mx=(e.clientX-r.left)*devicePixelRatio,my=(e.clientY-r.top)*devicePixelRatio;
  let best=null,bd=1e9;
  for(const {n,p} of projected){const d=Math.hypot(p.x-mx,p.y-my);if(d<bd){bd=d;best=n;}}
  if(best&&bd<26*devicePixelRatio){ focus = focus===best.id?null:best.id;
    const deps=edges.filter(x=>x.a===best.id&&x.kind!=="contains").map(x=>x.b);
    info(best.id+" — "+best.lines+" lines — "+best.desc+
         (deps.length?" — depends on: "+deps.join(", "):""));
  } else { focus=null; info(""); } }
draw();
</script></body></html>
"""

if __name__ == "__main__":
    main()
