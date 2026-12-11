"""v6 (superseded for Mod03 by make_v9.py): split one ModNN file of a 4791 bundle into G class groups,
each checked with directModRawOKL (needs patch_api.py applied to BaseCDModAPI first).
Usage: python -I split_mod.py <ModNN.lean in> <ModNN.lean out> <real|stub> <G>
"""
import re, sys
from math import gcd
src_path, out_path, mode, G = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
t = open(src_path, encoding="utf-8").read()
m = re.search(r"theorem low_(\d+) : LowBandPsiOK \d+ :=\n  lowBand_of_direct \(tk := (\d+)\) \(nCells := (\d+)\) \(q := (\d+)\) (\(by decide\) \(by decide\) \(by decide\)) (sorry|\(by decide \+kernel\))\n    (\[.*?\])\n    (.*)\nend Task4791Bundle", t, re.S)
assert m, "pattern"
q, tk, nC, q2, hd3, hhi, items, tail = m.group(1), m.group(2), m.group(3), m.group(4), m.group(5), m.group(6), m.group(7), m.group(8)
assert q == q2
q = int(q)
head = t[: t.index("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem low_")]
cop = [a for a in range(q) if gcd(a, q) == 1]
groups = [cop[i:i + G] for i in range(0, len(cop), G)]
stub = mode == "stub"
kern = "sorry" if stub else "by decide +kernel"
out = [head.rstrip("\n") + "\n"]
out.append(f"noncomputable def items{q} : List (DirectOrbit {tk} × (ℕ → List ℤ × Bool)) :=\n    {items}\n")
for k, g in enumerate(groups):
    out.append("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
               f"private theorem dir{q}_{k} : directModRawOKL {tk} {nC} {q} (twValOf {tk}) (primResValOf {tk}) (biasValOf {tk})\n"
               f"    (items{q}.map fun it => (it.1.quads, it.2)) {g} = true := {kern}\n".replace("[", "[").replace(",", ", ").replace(",  ", ", "))
chain = f"dir{q}_0"
for k in range(1, len(groups)):
    chain = f"(directModRawOKL_append {chain} dir{q}_{k})"
ortho = "sorry" if stub else "(by decide +kernel)"
out.append("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
           f"theorem low_{q} : LowBandPsiOK {q} :=\n"
           f"  lowBand_of_direct (tk := {tk}) (nCells := {nC}) (q := {q}) {hd3} {hhi}\n"
           f"    items{q} {ortho}\n"
           f"    (directModRawOK_of_L {chain} (by decide +kernel))\nend Task4791Bundle\n")
s = "".join(out)
open(out_path, "w", encoding="utf-8", newline="\n").write(s)
print(out_path, "groups", len(groups), "bytes", len(s.encode()), "tail was:", tail[:80])
