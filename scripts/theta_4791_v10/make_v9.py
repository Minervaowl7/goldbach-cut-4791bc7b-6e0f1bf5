"""Build v9 from v8: spread Mod03's 48 residue-class checks over Mod03 and Mod05..Mod09
(8 classes each, separate files = separate lean processes) and assemble low_65 in Mod10.
Usage: python -I make_v9.py <v8 lean task dir> <v9 lean task dir>
"""
import re
import sys
from pathlib import Path

src, dst = Path(sys.argv[1]), Path(sys.argv[2])
P = "Conjectures.Cuts.Task4791bc7b846a11d507c88136"


def rd(name):
    return (src / f"{name}.lean").read_text(encoding="utf-8").replace("\r\n", "\n")


def wr(name, text):
    (dst / f"{name}.lean").write_bytes(text.encode("utf-8"))


m3 = rd("Mod03")
lines = m3.split("\n")
# all classes in the v8 groups, in order
classes = []
for g in re.findall(r"\[([\d, ]+)\] = true := by decide \+kernel", m3):
    classes += [int(x) for x in g.split(",")]
assert len(classes) == 48, len(classes)
groups = [classes[i * 8:(i + 1) * 8] for i in range(6)]

head_end = next(i for i, l in enumerate(lines) if l.startswith("set_option maxRecDepth"))
head = "\n".join(lines[:head_end])  # imports, namespace, opens, items65
assert "noncomputable def items65" in head

PRE = "directModRawOKL 3 152840 65 (twValOf 3) (primResValOf 3) (biasValOf 3)\n    (items65.map fun it => (it.1.quads, it.2))"


def group_thm(k):
    return ("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
            f"theorem dir65_{k} : {PRE} {groups[k]} = true := by decide +kernel\n")


# Mod03: header + group 0
wr("Mod03", head + "\n" + group_thm(0) + "end Task4791Bundle\n")

# Mod05..Mod09: import Mod03, add group k before the closing `end`
hosts = ["Mod05", "Mod06", "Mod07", "Mod08", "Mod09"]
for k, h in enumerate(hosts, start=1):
    t = rd(h)
    assert t.rstrip().endswith("end Task4791Bundle"), h
    imp = f"import {P}.Mod03\n"
    t = imp + t
    body, _, _ = t.rstrip().rpartition("end Task4791Bundle")
    wr(h, body + group_thm(k) + "end Task4791Bundle\n")

# Mod10: import Mod03 + hosts, assemble low_65
t = rd("Mod10")
imps = "".join(f"import {P}.{m}\n" for m in ["Mod03"] + hosts)
t = imps + t
body, _, _ = t.rstrip().rpartition("end Task4791Bundle")
old_low = re.search(r"set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem low_65 :.*?\n(?=end Task4791Bundle)", m3, re.S).group(0)
chain = "dir65_0"
for k in range(1, 6):
    chain = f"(directModRawOKL_append {chain} dir65_{k})"
new_low = re.sub(r"\(directModRawOK_of_L .*\(by decide \+kernel\)\)\n$",
                 f"(directModRawOK_of_L {chain} (by decide +kernel))\n", old_low, flags=re.S)
assert new_low != old_low
wr("Mod10", body + new_low + "end Task4791Bundle\n")
print("groups:", groups)
