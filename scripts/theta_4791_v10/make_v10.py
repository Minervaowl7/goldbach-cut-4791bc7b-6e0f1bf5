"""Build v10 from v9 (local only): rebalance the 128-file layout.
  1. merge Root files into the Div file that imports them (frees file slots),
  2. split heavy multi-orbit Orb files into two parallel files by orbit (no new cached values),
  3. merge Mod12, Mod13 into Mod11 and reuse those names to spread Mod04's 69 classes.
Usage: python -I make_v10.py <v9 task dir> <v10 task dir> <ci_log> [--dry]
"""
import re
import sys
import json
from pathlib import Path

src, dst, logp = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
DRY = "--dry" in sys.argv
PKG = src.name
PREF = f"Conjectures.Cuts.{PKG}."
NS = "Task4791Bundle"

ROOT_INTO = {  # Root -> host Div
    "Root02": "Div02", "Root03": "Div02",
    "Root07": "Div04", "Root09": "Div04",
    "Root12": "Div05", "Root13": "Div06", "Root14": "Div07",
    "Root15": "Div08", "Root16": "Div09", "Root18": "Div10",
    "Root05": "Root04", "Root11": "Root10", "Root08": "Root01",
}
MERGE2 = {"Div07": "Div05"}            # second stage, same-namespace merge of already merged hosts
CHAIN_MERGE = {"BaseCDBands0": "BaseCDBands123"}  # A -> B where B imports A: plain concatenation
ORB_SPLIT = ["Orb31", "Orb38", "Orb37", "Orb32", "Orb39", "Orb40", "Orb41", "Orb28", "Orb27", "Orb23"]
NEW_ORB = [f"Orb{n}" for n in range(49, 49 + len(ORB_SPLIT))]
TOWER_SPLIT = ["Orb01", "Orb02", "Orb07", "Orb08", "Orb15"]  # single orbit: tower up to cA4 | rest
NEW_TOWER = [f"Orb{n}" for n in range(59, 59 + len(TOWER_SPLIT))]

files = {f.stem: f.read_text(encoding="utf-8").replace("\r\n", "\n") for f in src.glob("*.lean")}
log = logp.read_text(encoding="utf-8", errors="replace")
ci = {m.group(1): dict(wall=float(m.group(2)), peak=float(m.group(3)), olean=float(m.group(4)))
      for m in re.finditer(r"OK\s+\S+?\.(\w+)\s+\([\w/]+\)\s+wall=([\d.]+)s\s+peak=([\d.]+)GiB.*?olean=([\d.]+)MiB", log)}


# ---------- parsing ----------
def parse(text):
    """-> (imports list of module stems or EXT:full, opens list, items list[str]) for single-namespace files."""
    lines = text.rstrip("\n").split("\n")
    imps, i = [], 0
    while i < len(lines) and (lines[i].startswith("import ") or not lines[i].strip()):
        if lines[i].startswith("import "):
            t = lines[i][7:].strip()
            imps.append(t[len(PREF):] if t.startswith(PREF) else "EXT:" + t)
        i += 1
    assert lines[i] == f"namespace {NS}", lines[i]
    assert lines[-1] == f"end {NS}", lines[-1]
    body = lines[i + 1:-1]
    for ln in body:
        assert not re.match(r"^(namespace|end|section)\b", ln), ln
    opens = []
    while body and body[0].startswith("open "):
        opens.append(body.pop(0))
    START = re.compile(r"^(set_option|private|protected|noncomputable|def|theorem|lemma|abbrev|instance|structure|--|/--|@\[|open )")
    items, cur = [], []
    for ln in body:
        if START.match(ln):
            pending_prefix = cur and all(re.match(r"^(set_option .* in|--.*|/--.*)$", c) or not c.strip() for c in cur)
            if cur and not pending_prefix:
                items.append("\n".join(cur))
                cur = []
        cur.append(ln)
    if cur:
        items.append("\n".join(cur))
    return imps, opens, items


DECL = re.compile(r"^(private |protected )?(noncomputable )?(def|theorem|lemma|abbrev|structure|instance)\s+([^\s:({\[]+)", re.M)


def item_name(it):
    m = DECL.search(it)
    return (m.group(4), m.group(1) == "private ") if m else (None, False)


def orbit_key(name):
    m = re.search(r"_(\d)_(\d+)_(\d+)", name or "")
    return f"{m.group(1)}_{m.group(2)}_{m.group(3)}" if m else None


def render(imps, opens, items):
    out = [("import " + i[4:]) if i.startswith("EXT:") else f"import {PREF}{i}" for i in imps]
    out += ["", f"namespace {NS}"] + opens + items + [f"end {NS}", ""]
    return "\n".join(out)


def uniq(seq):
    seen, out = set(), []
    for x in seq:
        if x not in seen:
            seen.add(x)
            out.append(x)
    return out


new = dict(files)
rename_imports = {}   # removed module -> host
extra_imports = {}    # module -> extra modules every importer must also import
report = []

# ---------- 1. Root -> Div merges ----------
olean_est = {m: v["olean"] for m, v in ci.items()}


def merge_stage(into):
  hosts = {}
  for r, h in into.items():
    hosts.setdefault(h, []).append(r)
  for h, rs in hosts.items():
    himps, hopens, hitems = parse(new[h])
    allimps, allitems, opens = [], [], []
    hpriv = {item_name(it)[0] for it in hitems if item_name(it)[1]}
    for r in rs:
        rimps, ropens, ritems = parse(new[r])
        rpriv = {item_name(it)[0] for it in ritems if item_name(it)[1]}
        clash = rpriv & hpriv
        body = "\n".join(ritems)
        for p in clash:
            body = re.sub(rf"(?<![\w.']){re.escape(p)}(?![\w'])", f"{p}_{r}", body)
        hpriv |= {p if p not in clash else f"{p}_{r}" for p in rpriv}
        allimps += rimps
        opens += [o for o in ropens if o not in opens]
        allitems.append(f"-- merged from {r} (layout only)\n" + body)
        rename_imports[r] = h
        del new[r]
    opens += [o for o in hopens if o not in opens]
    imps = uniq([i for i in allimps + himps if i not in rs])
    new[h] = render(imps, opens, allitems + hitems)
    olean = sum(olean_est[x] for x in rs + [h])
    olean_est[h] = olean
    report.append(f"merge {rs} -> {h}: olean est {olean:.0f} MiB")
    assert olean < 900, (h, olean)


merge_stage(ROOT_INTO)
merge_stage(MERGE2)

# ---------- 1b. chain merge (A's body before B's body, B imported A) ----------
for a, b in CHAIN_MERGE.items():
    ta, tb = new[a], new[b]
    ia = [l for l in ta.split("\n") if l.startswith("import ")]
    ib = [l for l in tb.split("\n") if l.startswith("import ")]
    assert f"import {PREF}{a}" in ib, (a, b)
    body_a = ta.split("\n")[len(ia):]
    body_b = tb.split("\n")[len(ib):]
    pa = set(re.findall(r"^private (?:noncomputable )?(?:def|theorem|lemma|abbrev)\s+(\S+)", ta, re.M))
    pb = set(re.findall(r"^private (?:noncomputable )?(?:def|theorem|lemma|abbrev)\s+(\S+)", tb, re.M))
    assert not (pa & pb), (a, b, pa & pb)
    depth, top = 0, []
    for ln in body_a:
        if re.match(r"^(namespace|section)\b", ln):
            depth += 1
        elif re.match(r"^end\b", ln):
            depth -= 1
        elif depth == 0 and re.match(r"^(open|set_option|variable|universe)\b", ln) and not ln.rstrip().endswith(" in"):
            top.append(ln)
    assert depth == 0 and not top, (a, top)
    imps = uniq(ia + [l for l in ib if l != f"import {PREF}{a}"])
    new[b] = "\n".join(imps + ["-- merged from " + a + " (layout only)"] + body_a + body_b)
    while "\n\n\n" in new[b]:
        new[b] = new[b].replace("\n\n\n", "\n\n")
    rename_imports[a] = b
    del new[a]
    report.append(f"chain merge {a} -> {b}: {len(new[b].encode())} B")

# ---------- 2. Orb splits ----------
TKW = {0: 4.0, 1: 2.2, 2: 1.6, 3: 1.0}
for orb, part in zip(ORB_SPLIT, NEW_ORB):
    imps, opens, items = parse(new[orb])
    keyed = [(it, orbit_key(item_name(it)[0])) for it in items]
    head = [it for it, k in keyed if k is None]
    for it in head:
        nm, priv = item_name(it)
        assert nm is None or priv, (orb, nm)
    keys = uniq([k for _, k in keyed if k])
    names_of = {k: {item_name(it)[0] for it, kk in keyed if kk == k} for k in keys}
    for it, k in keyed:
        if not k:
            continue
        toks = set(re.findall(r"[A-Za-z_][\w']*", it))
        for k2 in keys:
            if k2 != k and toks & names_of[k2]:
                raise SystemExit(f"{orb}: orbit {k} references {k2}: {toks & names_of[k2]}")
    w = {k: TKW[int(k[0])] * (1 + 0.02 * len(names_of[k])) for k in keys}
    binA, binB = [], []
    for k in sorted(keys, key=lambda k: -w[k]):
        (binA if sum(w[x] for x in binA) <= sum(w[x] for x in binB) else binB).append(k)
    itemsA = [it for it, k in keyed if k is None or k in binA]
    itemsB = [it for it, k in keyed if k is None or k in binB]
    new[part] = render(imps, opens, ["-- orbit part split from " + orb + " (layout only)"] + itemsA)
    new[orb] = render(imps, opens, itemsB)
    extra_imports[orb] = [part]
    report.append(f"split {orb} ({ci[orb]['peak']} GiB) -> {part}: {binA} | {orb}: {binB}")

# ---------- 2b. tower splits of single-orbit files: prefix up to cA4 -> new file ----------
for orb, part in zip(TOWER_SPLIT, NEW_TOWER):
    imps, opens, items = parse(new[orb])
    names = [item_name(it) for it in items]
    first = min(i for i, (n, _) in enumerate(names) if orbit_key(n))
    key = re.search(r"_(\d_\d+_\d+)", names[first][0]).group(1)
    for n, _ in names[first:]:
        assert n is None or f"_{key}" in n, (orb, key, n)
    head = items[:first]
    for n, p in names[:first]:
        assert n is None or p, (orb, n)
    cut = max(i for i, (n, _) in enumerate(names) if n and re.match(r"^cA4_", n)) + 1
    pre, post = items[first:cut], items[cut:]
    pre_priv = {n for n, p in names[first:cut] if p}
    post_toks = set(re.findall(r"[A-Za-z_][\w']*", "\n".join(post)))
    assert not (pre_priv & post_toks), (orb, pre_priv & post_toks)
    new[part] = render(imps, opens, ["-- tower part (cA1..cA4) split from " + orb + " (layout only)"] + head + pre)
    new[orb] = render(uniq(imps + [part]), opens, head + post)
    report.append(f"tower split {orb} -> {part}: {len(pre)} items | {orb}: {len(post)} items")

# ---------- 3. Mods ----------
imps11, op11, it11 = parse(new["Mod11"])
for m in ["Mod12", "Mod13"]:
    i2, o2, t2 = parse(new[m])
    imps11 += i2
    op11 += [o for o in o2 if o not in op11]
    it11 += t2
new["Mod11"] = render(uniq(imps11), op11, it11)
i4, o4, t4 = parse(new["Mod04"])
grp = [it for it in t4 if re.search(r"theorem dir69_\d+", it)]
low = [it for it in t4 if "theorem low_69" in it]
rest = [it for it in t4 if it not in grp and it not in low]
grp = [g.replace("private theorem dir69_", "theorem dir69_") for g in grp]
assert len(grp) == 8 and len(low) == 1
new["Mod04"] = render(i4, o4, rest + grp[0:3])
new["Mod12"] = render(["Mod04"], o4, grp[3:6])
new["Mod13"] = render(["Mod04", "Mod12"], o4, grp[6:8] + low)
report.append("Mod12,Mod13 -> Mod11; Mod04 groups 0-2 | Mod12 groups 3-5 | Mod13 groups 6-7 + low_69")

# ---------- 4. rewrite imports everywhere ----------
for m in list(new):
    if m in ("Mod12", "Mod13") or m in NEW_ORB:
        pass
    text = new[m]
    lines = text.split("\n")
    out, seen = [], set()
    for ln in lines:
        if ln.startswith(f"import {PREF}"):
            t = ln[len("import ") + len(PREF):].strip()
            while t in rename_imports:
                t = rename_imports[t]
            for t2 in [t] + extra_imports.get(t, []):
                if t2 != m and t2 not in seen:
                    seen.add(t2)
                    out.append(f"import {PREF}{t2}")
            continue
        out.append(ln)
    new[m] = "\n".join(out)

# ---------- checks ----------
deps = {m: [l[len("import ") + len(PREF):].strip() for l in t.split("\n") if l.startswith(f"import {PREF}")] for m, t in new.items()}
for m, ds in deps.items():
    for d in ds:
        assert d in new, (m, d)
state = {}


def dfs(m, stack=()):
    if state.get(m) == 2:
        return
    if state.get(m) == 1:
        raise SystemExit(f"cycle at {m}: {stack}")
    state[m] = 1
    for d in deps[m]:
        dfs(d, stack + (m,))
    state[m] = 2


for m in new:
    dfs(m)
big = {m: len(t.encode()) for m, t in new.items() if len(t.encode()) > 131072}
assert not big, big
print("\n".join(report))
print(f"files in task dir: {len(new)} (+entry = {len(new) + 1})")
if not DRY:
    dst.mkdir(parents=True, exist_ok=True)
    for f in dst.glob("*.lean"):
        f.unlink()
    for m, t in new.items():
        (dst / f"{m}.lean").write_bytes(t.encode("utf-8"))
    print("written", dst)
