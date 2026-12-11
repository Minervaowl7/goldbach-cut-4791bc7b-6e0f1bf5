"""Simulate CI compile wall time for a bundle DAG with per-module walls taken from a CI log.
Usage: python -I sim_sched.py <ci_log.txt> <bundle task dir> <workers> [Mod03split]
List scheduling, ready modules picked by longest remaining path. Prints makespan and critical path.
With Mod03split, Mod03's v8 wall is divided into 6 parts: Mod03 gets 1/6 and Mod05..09 each get +1/6.
"""
import re
import sys
import heapq
from pathlib import Path

log = Path(sys.argv[1]).read_text(encoding="utf-8", errors="replace")
bdir = Path(sys.argv[2])
W = int(sys.argv[3])
split = len(sys.argv) > 4 and sys.argv[4] == "Mod03split"

wall = {}
for m in re.finditer(r"OK\s+\S+?\.(\w+)\s+\(([\w/]+)\)\s+wall=([\d.]+)s", log):
    wall[m.group(1)] = float(m.group(3))
if len(sys.argv) > 4 and sys.argv[4].endswith(".json"):  # estimated walls override (est_v10.py)
    import json
    for k, v in json.loads(Path(sys.argv[4]).read_text(encoding="utf-8")).items():
        wall[k] = v["wall"]
pref = "Conjectures.Cuts." + bdir.name + "."
deps = {}
for f in bdir.glob("*.lean"):
    ds = []
    for line in f.read_text(encoding="utf-8").splitlines():
        if line.startswith("import "):
            t = line[7:].strip()
            if t.startswith(pref):
                ds.append(t[len(pref):])
        elif line.strip():
            break
    deps[f.stem] = ds
if split:
    part = wall["Mod03"] / 6
    wall["Mod03"] = part
    for h in ["Mod05", "Mod06", "Mod07", "Mod08", "Mod09"]:
        wall[h] = wall.get(h, 0) + part
missing = [m for m in deps if m not in wall]
for m in missing:
    wall[m] = 0.0

memo = {}
users = {m: [] for m in deps}
for m, ds in deps.items():
    for d in ds:
        users[d].append(m)


def tail(m):
    if m not in memo:
        memo[m] = wall[m] + max((tail(u) for u in users[m]), default=0.0)
    return memo[m]


indeg = {m: len(ds) for m, ds in deps.items()}
ready = [(-tail(m), m) for m in deps if indeg[m] == 0]
heapq.heapify(ready)
running = []  # (finish, m)
t = 0.0
done = 0
while ready or running:
    while ready and len(running) < W:
        _, m = heapq.heappop(ready)
        heapq.heappush(running, (t + wall[m], m))
    t, m = heapq.heappop(running)
    done += 1
    for u in users[m]:
        indeg[u] -= 1
        if indeg[u] == 0:
            heapq.heappush(ready, (-tail(u), u))
# critical path
roots = [m for m in deps if not deps[m]]
best = max(roots, key=tail)
path = [best]
while users[path[-1]]:
    path.append(max(users[path[-1]], key=tail))
print(f"modules={len(deps)} missing_walls={missing} workers={W} makespan={t:.0f}s ({t/3600:.2f}h) critical={tail(best):.0f}s")
print(" > ".join(f"{p}({wall[p]:.0f})" for p in path))
