"""Collect layout facts for a bundle: per file imports, defined names, private names, top-level
set_option/open lines outside namespaces, and CI wall/peak/olean from a CI log. Writes JSON.
Usage: python -I layout_info.py <task dir> <ci_log> <out.json>
"""
import json
import re
import sys
from pathlib import Path

bdir, logp, outp = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
log = logp.read_text(encoding="utf-8", errors="replace")
ci = {}
for m in re.finditer(r"OK\s+\S+?\.(\w+)\s+\(([\w/]+)\)\s+wall=([\d.]+)s\s+peak=([\d.]+)GiB.*?olean=([\d.]+)MiB", log):
    ci[m.group(1)] = dict(wall=float(m.group(3)), peak=float(m.group(4)), olean=float(m.group(5)))

pref = "Conjectures.Cuts." + bdir.name + "."
DECL = re.compile(r"^(private |protected )?(noncomputable )?(def|theorem|lemma|abbrev|structure|instance|inductive|class)\s+([^\s:({\[]+)")
info = {}
for f in sorted(bdir.glob("*.lean")):
    text = f.read_text(encoding="utf-8")
    lines = text.split("\n")
    imports, names, privs, toplevel = [], [], [], []
    depth = 0
    for ln in lines:
        if ln.startswith("import "):
            t = ln[7:].strip()
            imports.append(t[len(pref):] if t.startswith(pref) else "EXT:" + t)
            continue
        if re.match(r"^namespace \S+", ln) or re.match(r"^section\b", ln):
            depth += 1
        elif re.match(r"^end\b", ln):
            depth -= 1
        elif depth == 0 and (ln.startswith("open ") or ln.startswith("set_option ") and not ln.rstrip().endswith(" in")):
            toplevel.append(ln)
        m = DECL.match(ln)
        if m:
            names.append(m.group(4))
            if m.group(1) == "private ":
                privs.append(m.group(4))
    info[f.stem] = dict(size=len(text.encode("utf-8")), imports=imports, names=names, privs=privs,
                        toplevel=toplevel, ci=ci.get(f.stem))
outp.write_text(json.dumps(info, indent=1), encoding="utf-8")
print(len(info), "files")
