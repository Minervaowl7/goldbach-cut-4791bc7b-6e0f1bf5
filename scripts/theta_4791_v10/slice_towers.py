"""Split heavy tower declarations of the Orb files of a 4791 bundle into point slices (evaluation) and row
slices (interpolation), so that each kernel check stays under a memory budget.

Usage: python -I slice_towers.py <task_pkg_dir> <real|stub> [B=3.0] [ONLY=Orb01,Orb02] [OLMAX=990] [OLJSON=sizes.json]
  task_pkg_dir: .../lean/Conjectures/Cuts/Task4791bc7b846a11d507c88136 (rewritten in place)
  B: per-declaration memory budget (GB, model units)
  OLJSON: json {OrbNN: current olean MiB}; a whole-level split that adds an evaluation checkpoint is skipped
          when the file would pass OLMAX MiB.
Prints a per-file plan (est. peak before/after, added olean MiB).
"""
import json
import re
import sys
from pathlib import Path

PKG = Path(sys.argv[1])
STUB = sys.argv[2] == "stub"
OPT = dict(a.split("=", 1) for a in sys.argv[3:])
B = float(OPT.get("B", "3.0"))
T = float(OPT.get("T", OPT.get("B", "3.0")))
DRY = OPT.get("DRY") == "1"
MAXK = {}
ONLY = set(OPT["ONLY"].split(",")) if "ONLY" in OPT else None
OLMAX = float(OPT.get("OLMAX", "990"))
IO = OPT.get("IO", "1") == "1"   # interp-only splits (CI showed memory blow-up with >2 slices)
OLD = json.loads(Path(OPT["OLJSON"]).read_text(encoding="utf-8")) if "OLJSON" in OPT else {}
sys.stdout.reconfigure(encoding="utf-8")

W = {0: 25, 1: 26, 2: 27, 3: 28}
TOP = {0: 15753252, 1: 7867096, 2: 3931101, 3: 1965551}
O = {0: 2018586, 1: 1009293, 2: 504646, 3: 252323}


def prec(tk, k):
    return W[tk] * (TOP[tk] + 1 - k * O[tk])


U0 = 40.9e6  # tierPrec 3 2, calibration point (Orb01 cEv2 / cI2 measurements)


def u(tk, k):
    return prec(tk, k) / U0


# spec sizes
specs = {}
stext = (PKG / "BaseSpecs.lean").read_text(encoding="utf-8")
for m in re.finditer(r"def (specL\d+) : CycloSpec where\n((?:  .*\n)+)", stext):
    body = m.group(2)
    d = int(re.search(r"d := (\d+)", body).group(1))
    pts = re.search(r"pts := \[(.*)\]", body).group(1)
    npts = len(re.findall(r"\(\(?-?\d+\)?, ", pts))
    specs[m.group(1)] = (d, npts)

SO = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
RR = ":= sorry" if STUB else ":= by refine ⟨?v, ?c⟩; case c => reduce; rfl"
HELP = (Path(__file__).parent.parent / "probe" / "slice_helpers.lean.txt").read_text(encoding="utf-8")

# level kind table: (eval fn, point fn, eval wrapper, constructor, is_mul, uses SM a1)
KIND = {
    "towerA2SM": ("evalSqSM", "ptSqSM", "evSqSM", "mkTowerA2FromEval", False, True),
    "towerA3SM": ("evalMulSML", "ptMulSML", "evMulSML", "mkTowerA3FromEval", True, True),
    "towerA4": ("evalSqF", "ptSqF", "evSqF", "mkTowerA4FromEval", False, False),
    "towerA5": ("evalMulF", "ptMulF", "evMulF", "mkTA5", True, False),
    "towerA6": ("evalSqF", "ptSqF", "evSqF", "mkTA6", False, False),
    "towerA7": ("evalMulF", "ptMulF", "evMulF", "mkTA7", True, False),
}
EVK = {"evalSqSM": ("ptSqSM", "evSqSM", False, True), "evalMulSML": ("ptMulSML", "evMulSML", True, True),
       "evalSqF": ("ptSqF", "evSqF", False, False), "evalMulF": ("ptMulF", "evMulF", True, False)}


def per_pt(tk, k, d, mul, sm):
    uu = max(u(tk, k), u(tk, 1) if sm else 0)
    return 0.0152 * 1.2 * d * uu * (3.0 if mul else (1.0 if sm else 1.45))


def per_row(tk, k, npts):
    return 0.0229 * 1.32 * npts * u(tk, k)


def cuts(n, size):
    out, a = [], 0
    while a < n:
        b = min(size, n - a)
        out.append((a, b))
        a += b
    return out


def chain(names, comb):
    c = names[0]
    for n in names[1:]:
        c = f"({comb} {c} {n})"
    return c


def eval_block(tag, S, tk, k, evf, args):
    d, npts = specs[S]
    pt, ev, mul, sm = EVK[evf]
    size = max(1, int(B / per_pt(tk, k, d, mul, sm)))
    out, names = [], []
    for j, (a, b) in enumerate(cuts(npts, size)):
        n = f"cE{tag}s{j}"
        names.append(n)
        out.append(SO + f"noncomputable def {n} : CacheVal ((({S}.pts.drop {a}).take {b}).map ({pt} {S} (tierPrec {tk} {k}) {args})) {RR}\n")
    return out, names, size


def interp_block(tag, S, tk, k, ev_name):
    d, npts = specs[S]
    size = max(1, int(B / per_row(tk, k, npts)))
    out, names = [], []
    for j, (a, b) in enumerate(cuts(d, size)):
        n = f"cI{tag}s{j}"
        names.append(n)
        out.append(SO + f"noncomputable def {n} : CacheVal (interpSliceF {S} (tierPrec {tk} {k}) {a} {b} {ev_name}.val) {RR}\n")
    return out, names, size


RE_LVL = re.compile(r"^noncomputable def (cA([2-7])_(\w+)) : CacheVal \((towerA[2-7](?:SM)?) (specL\d+) (\d) ((?:\S+\.val ?)+)\) "
                    r":= by refine ⟨\?v, \?c⟩; case c => reduce; rfl\n", re.M)
RE_EV = re.compile(r"^noncomputable def (cEv([2-7])_(\w+)) : CacheVal \((evalSqSM|evalMulSML|evalSqF|evalMulF) (specL\d+) "
                   r"\(tierPrec (\d) (\d)\) (.*)\) := by refine ⟨\?v, \?c⟩; case c => reduce; rfl\n", re.M)
SOP = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"

total_add = 0.0
for f in sorted(PKG.glob("Orb*.lean")):
    if ONLY and f.stem not in ONLY:
        continue
    t = f.read_text(encoding="utf-8")
    plan, add_mib, used_help = [], 0.0, False
    cur = OLD.get(f.stem, 0.0)

    def rep_ev(m):
        global used_help
        name, k, X, evf, S, tk, k2, args = m.groups()
        k, tk = int(k), int(tk)
        d, npts = specs[S]
        pt, ev, mul, sm = EVK[evf]
        whole = per_pt(tk, k, d, mul, sm) * npts
        if whole <= T:
            return m.group(0)
        blk, names, size = eval_block(f"{k}_{X}", S, tk, k, evf, args)
        plan.append(f"{name}: eval {whole:.1f}G -> {len(names)}x{size}pt")
        return "".join(blk) + f"noncomputable def {name} : CacheVal ({evf} {S} (tierPrec {tk} {k}) {args}) :=\n  {ev} (fullSl (by rfl) {chain(names, 'catSl')})\n"

    def rep_lvl(m):
        nonlocal_add = 0.0
        name, k, X, kind, S, tk, vals = m.groups()
        k, tk = int(k), int(tk)
        vals = vals.split()
        d, npts = specs[S]
        evf, pt, ev, mk, mul, sm = KIND[kind]
        M = f"(tierPrec {tk} {k})"
        if kind == "towerA2SM":
            args = vals[0]
        elif kind == "towerA3SM":
            args = f"{vals[0]} (trimVecL {M} {vals[1]})"
        else:
            args = " ".join(f"(trimVecL {M} {v})" for v in vals)
        evtot = per_pt(tk, k, d, mul, sm) * npts
        ipr = per_row(tk, k, npts)
        whole = evtot + ipr * d
        if whole <= T:
            MAXK[f.stem] = max(MAXK.get(f.stem, 0), whole)
            return m.group(0)
        evmib = npts * (prec(tk, k) + 64) / 8 / 2**20
        if name not in CHOSEN and not IO:
            MAXK[f.stem] = max(MAXK.get(f.stem, 0), whole)
            plan.append(f"{name}: {whole:.1f}G kept")
            return m.group(0)
        if name not in CHOSEN:
            # interpolation-only split: every slice recomputes the evaluation, nothing new is stored
            r = max(1, int((T - evtot) / ipr)) if T > evtot else 1
            r = min(r, d)
            if r >= d:
                return m.group(0)
            est = evtot + r * ipr
            MAXK[f.stem] = max(MAXK.get(f.stem, 0), est)
            tag = f"{k}_{X}"
            evx = f"({evf} {S} {M} {args})"
            out, inn = [], []
            for j, (a0, b0) in enumerate(cuts(d, r)):
                n = f"cI{tag}s{j}"
                inn.append(n)
                out.append(SO + f"noncomputable def {n} : CacheVal (interpSliceF {S} {M} {a0} {b0} {evx}) {RR}\n")
            plan.append(f"{name}: {whole:.1f}G -> interp-only {len(inn)}x{r}row, est {est:.1f}G (+0)")
            s = "".join(out)
            s += (f"noncomputable def {name} : CacheVal ({kind} {S} {tk} {' '.join(vals)}) :=\n"
                  f"  {mk} (⟨{evx[1:-1]}, rfl⟩ : CacheVal {evx}) (fullI (by rfl) {chain(inn, 'catI')})\n")
            return s
        add_box[0] += evmib
        tag = f"{k}_{X}"
        eb, en, es = eval_block(tag, S, tk, k, evf, args)
        ib, inn, isz = interp_block(tag, S, tk, k, f"cE{tag}")
        plan.append(f"{name}: {whole:.1f}G -> ev {len(en)}x{es}pt + ip {len(inn)}x{isz}row (+{evmib:.0f} MiB)")
        s = "".join(eb)
        s += f"noncomputable def cE{tag} : CacheVal ({evf} {S} {M} {args}) :=\n  {ev} (fullSl (by rfl) {chain(en, 'catSl')})\n"
        s += "".join(ib)
        s += (f"noncomputable def {name} : CacheVal ({kind} {S} {tk} {' '.join(vals)}) :=\n"
              f"  {mk} cE{tag} (fullI (by rfl) {chain(inn, 'catI')})\n")
        return s

    add_box = [0.0]
    # greedy olean budget: heaviest levels first
    cands = []
    for mm in RE_LVL.finditer(t):
        nm, kk, XX, kind_, S_, tk_, vals_ = mm.groups()
        kk, tk_ = int(kk), int(tk_)
        d_, np_ = specs[S_]
        _, _, _, _, mul_, sm_ = KIND[kind_]
        w_ = per_pt(tk_, kk, d_, mul_, sm_) * np_ + per_row(tk_, kk, np_) * d_
        ev_ = per_pt(tk_, kk, d_, mul_, sm_) * np_
        if w_ > T and ev_ + per_row(tk_, kk, np_) > T:
            cands.append((w_, nm, np_ * (prec(tk_, kk) + 64) / 8 / 2**20))
    CHOSEN, acc = set(), 0.0
    for w_, nm, mib in sorted(cands, reverse=True):
        if not cur or cur + acc + mib <= OLMAX:
            CHOSEN.add(nm)
            acc += mib
    # the set_option prefix stays in front of the first emitted declaration; emitted slices carry their own
    t2 = RE_EV.sub(rep_ev, t)
    t2 = RE_LVL.sub(rep_lvl, t2)
    if t2 != t:
        t2 = t2.replace(SOP + SO, SO)
        anchor = "private def nilLP"
        i = t2.index(anchor)
        j = t2.index("\n", i) + 1
        t2 = t2[:j] + HELP + t2[j:]
        if not DRY:
            f.write_text(t2, encoding="utf-8", newline="\n")
    total_add += add_box[0]
    print(f"{f.stem}: {len(t2.encode())} B, +{add_box[0]:.0f} MiB (cur {cur:.0f})")
    for p in plan:
        print("   ", p)
print(f"TOTAL added olean ~{total_add:.0f} MiB; files with kept level > 6G: {sorted((k, round(v,1)) for k, v in MAXK.items() if v > 6)}")
