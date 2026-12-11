"""Estimate per-module CI wall/peak for v10 from v8 CI walls, write JSON for sim_sched.py --walls.
Split Orb parts: wall and excess peak shared in proportion to orbit-item source bytes.
Merged Div hosts: wall = sum; peak = max + 0.5 * sum of the others' excess over 4 GiB (CI keeps heap).
Mod03 hosts (v9 split): 1/6 of Mod03 each. Mod04/12/13: Mod04 split 3/3/2 of 8 class groups.
Usage: python -I est_v10.py <ci_log> <v10 task dir> <out.json>
"""
import json
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text(encoding="utf-8", errors="replace")
bdir, outp = Path(sys.argv[2]), Path(sys.argv[3])
ci = {m.group(1): dict(wall=float(m.group(2)), peak=float(m.group(3)))
      for m in re.finditer(r"OK\s+\S+?\.(\w+)\s+\([\w/]+\)\s+wall=([\d.]+)s\s+peak=([\d.]+)GiB", log)}
ROOT_INTO = {"Root02": "Div02", "Root03": "Div02", "Root07": "Div04", "Root09": "Div04", "Root12": "Div05",
             "Root13": "Div06", "Root14": "Div07", "Root15": "Div08", "Root16": "Div09", "Root18": "Div10",
             "Root05": "Root04", "Root11": "Root10", "Root08": "Root01"}
TOWER = dict(zip(["Orb01", "Orb02", "Orb07", "Orb08", "Orb15"], [f"Orb{n}" for n in range(59, 64)]))
SPLIT = dict(zip(["Orb31", "Orb38", "Orb37", "Orb32", "Orb39", "Orb40", "Orb41", "Orb28", "Orb27", "Orb23"],
                 [f"Orb{n}" for n in range(49, 59)]))
BASE = 9.0
est = {m: dict(v) for m, v in ci.items()}


def orbit_bytes(m):
    t = (bdir / f"{m}.lean").read_text(encoding="utf-8")
    return sum(len(x) for x in re.findall(r"^.*_\d_\d+_\d+.*$", t, re.M))


for orb, part in SPLIT.items():
    a, b = orbit_bytes(part), orbit_bytes(orb)
    w, p = ci[orb]["wall"], ci[orb]["peak"]
    for m, fr in ((part, a / (a + b)), (orb, b / (a + b))):
        est[m] = dict(wall=w * fr + 15, peak=BASE + (p - BASE) * fr)
hosts = {}
for r, h in ROOT_INTO.items():
    hosts.setdefault(h, []).append(r)
for h, rs in hosts.items():
    grp = [ci[x] for x in rs + [h]]
    mx = max(g["peak"] for g in grp)
    est[h] = dict(wall=sum(g["wall"] for g in grp) - 15 * len(rs),
                  peak=mx + 0.5 * (sum(max(0, g["peak"] - 4) for g in grp) - max(0, mx - 4)))
    for r in rs:
        est.pop(r, None)
a, b = est.pop("Div07"), est["Div05"]
est["Div05"] = dict(wall=a["wall"] + b["wall"] - 15, peak=max(a["peak"], b["peak"]) + 0.5 * max(0, min(a["peak"], b["peak"]) - 4))
a, b = est.pop("BaseCDBands0"), est["BaseCDBands123"]
est["BaseCDBands123"] = dict(wall=a["wall"] + b["wall"] - 10, peak=max(a["peak"], b["peak"]) + 1)
for orb, part in TOWER.items():  # Orb01 profile: prefix through cA4 = 67% of time; spikes split cEv4 | cA6+cA7
    w, p = ci[orb]["wall"], ci[orb]["peak"]
    est[part] = dict(wall=0.67 * w + 15, peak=BASE + (p - BASE) * 0.65)
    est[orb] = dict(wall=0.33 * w + 15, peak=BASE + (p - BASE) * 0.6)
m3 = ci["Mod03"]
est["Mod03"] = dict(wall=m3["wall"] / 6 + 10, peak=BASE + (m3["peak"] - BASE) / 6 * 1.3)
for h in ["Mod05", "Mod06", "Mod07", "Mod08", "Mod09"]:
    est[h] = dict(wall=ci[h]["wall"] + m3["wall"] / 6, peak=max(ci[h]["peak"], BASE + (m3["peak"] - BASE) / 6 * 1.3))
m4 = ci["Mod04"]
est["Mod11"] = dict(wall=ci["Mod11"]["wall"] + ci["Mod12"]["wall"] + ci["Mod13"]["wall"] - 20,
                    peak=max(ci[x]["peak"] for x in ["Mod11", "Mod12", "Mod13"]) + 1)
for m, fr in (("Mod04", 3 / 8), ("Mod12", 3 / 8), ("Mod13", 2 / 8)):
    est[m] = dict(wall=m4["wall"] * fr + 10, peak=BASE + (m4["peak"] - BASE) * fr * 1.2)
present = {f.stem for f in bdir.glob("*.lean")}
est = {m: v for m, v in est.items() if m in present or m.startswith("Task")}
outp.write_text(json.dumps(est, indent=1), encoding="utf-8")
pk = sorted(est.items(), key=lambda kv: -kv[1]["peak"])
print("top est peaks:", ", ".join(f"{m} {v['peak']:.1f}" for m, v in pk[:16]))
print("n>=30:", sum(v["peak"] >= 30 for v in est.values()), " n>=25:", sum(v["peak"] >= 25 for v in est.values()),
      " total wall:", int(sum(v["wall"] for v in est.values())))
