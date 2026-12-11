"""Rewrite a goldbach cut bundle (opt_v3 layout) so that its heavy cache declarations are split into
smaller declarations (lower peak memory per declaration on CI).

Usage: python -I transform_bundle.py <task_root_in> <task_root_out> [real|stub]
  task_root_in: directory containing lean/Conjectures/Cuts/<Task>.lean and lean/Conjectures/Cuts/<Task>/
  stub: every heavy computation (cache values, kernel decides) is replaced by sorry, for a quick
        structural build of the rewritten files.
"""
import math
import re
import shutil
import sys
from pathlib import Path

SRC = Path(sys.argv[1])
DST = Path(sys.argv[2])
STUB = len(sys.argv) > 3 and sys.argv[3] == "stub"
# thresholds (GB): name=value pairs after the mode argument, e.g. A1=4 QUAD=14 BLK=12 RAW=14
THR = {"A1": 4.0, "QUAD": 14.0, "BLK": 12.0, "RAW": 14.0}
# optional olean budget: BUDGET=<json file> mapping OrbNN -> MiB of .olean growth allowed over the original.
# Without it every eligible split is applied (v1 behaviour).
BUDGET = None
# NOCR=1: per-coordinate a1 split without the cR row cache (rows re-extracted from the word in each coordinate)
NOCR = False
for _a in sys.argv[4:]:
    _k, _v = _a.split("=")
    if _k == "NOCR":
        NOCR = _v == "1"
    elif _k == "BUDGET":
        import json as _json
        BUDGET = _json.loads(Path(_v).read_text(encoding="utf-8"))
    else:
        THR[_k] = float(_v)
# fitted .olean growth per rewrite (MiB), from CI telemetry of the v1 run
COST = {"a1": 65.0, "quad": 84.0, "tower": 33.0}
if NOCR:
    COST["a1"] = 0.0  # measured on Orb19: without cR the a1 split adds 0.3 MiB (v1 with cR: +46.7)
SEL = {}        # fname -> set of (kind, x) rewrites allowed (only when BUDGET is given)
PLAN_LOG = []
TASK = SRC.name
PKG = SRC / "lean" / "Conjectures" / "Cuts" / TASK
OUTPKG = DST / "lean" / "Conjectures" / "Cuts" / TASK

N1 = {0: 8846374, 1: 4423187, 2: 2211594, 3: 1105797}


def sc(tk):
    return N1[tk] / N1[3]


def cop(d):
    return [c for c in range(d) if math.gcd(c, d) == 1]


# memory estimates in GB (measured at small tiers, scaled linearly in the tier word size)
def a_coord(tk, f, bw):   # one coordinate of buildOrbitInputSM (measured 0.65 GB at tk 3, f 13)
    return 0.65 * sc(tk) * len(cop(f)) / 12 * max(1.0, bw / 8)


def q_one(tk):            # one quadAtModWith (measured 1.67 GB at tk 2)
    return 0.85 * sc(tk)


def ctx(tk):              # mkModCtx (measured 0.67 GB at tk 2)
    return 0.35 * sc(tk)


ROWS_X_D = {0: 24, 1: 48, 2: 96, 3: 192}   # rows * d per row-chunk check

SO = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
RR = ":= by refine ⟨?v, ?c⟩; case c => reduce; rfl"
VAL = ":= sorry" if STUB else RR
KER = "sorry" if STUB else "(by decide +kernel)"
KER_THM = ":= sorry" if STUB else ":= by decide +kernel"

NOTE = ("-- Split helpers (grass2333) for the open opt_v3 bundle by Minervaowl7 (MIT license): heavy caches\n"
        "-- are assembled from per-row and per-coordinate caches, so each declaration needs less memory.\n")

COMMON_HELPERS = r"""
private def consLP {β : Type} {F : ℕ → β} {a : ℕ} {xs : List ℕ} (c : CacheVal (F a))
    (rest : CacheVal (xs.map F)) : CacheVal ((a :: xs).map F) :=
  ⟨c.val :: rest.val, by rw [c.eq, rest.eq, List.map_cons]⟩
private def nilLP {β : Type} (F : ℕ → β) : CacheVal (([] : List ℕ).map F) := ⟨[], rfl⟩
"""

DIV_HELPERS = COMMON_HELPERS + r"""
private def selRowsP (d r : ℕ) (cs ws : List ℕ) : List ℕ :=
  List.zipWith (fun c w => if c % d = r then w else 0) cs ws
private theorem sumSelP (d r : ℕ) : ∀ (cs ws : List ℕ) (acc : ℕ),
    sumMatchingRowsL d r cs (selRowsP d r cs ws) acc = sumMatchingRowsL d r cs ws acc
  | [], _, _ => by simp [selRowsP, sumMatchingRowsL]
  | _ :: _, [], _ => by simp [selRowsP, sumMatchingRowsL]
  | c :: cs, w :: ws, acc => by
    have ih := sumSelP d r cs ws
    simp only [selRowsP, List.zipWith_cons_cons] at ih ⊢
    simp only [sumMatchingRowsL, load_eq]
    by_cases h : c % d = r
    · simp only [h, if_true]; exact ih _
    · simp only [h, if_false]; exact ih _
private def divRowFastP (tk f d bw wordF r : ℕ) : ℕ :=
  let n1 := tierN1 tk; let rowWF := bw * n1
  let csF := copRes f
  load ((1 <<< rowWF) - 1) fun maskF =>
  if bw = 16 then
    loadList (selRowsP d r csF ((List.range csF.length).map fun j => (wordF >>> (rowWF * j)) &&& maskF)) fun rows16 =>
      sumMatchingRowsL d r csF rows16 0
  else
    let nHalf := (n1 + 1) / 2; let w2 := 2 * bw; let ncH := (nHalf + 131071) / 131072
    load (Low43.CommonBands.repeatBits w2 nHalf ((1 <<< bw) - 1)) fun mEv =>
    load ((1 <<< (16 * n1)) - 1) fun fullMask =>
    loadPairList (mkSpreadMasksL 17 w2 32) fun sm =>
    loadList (selRowsP d r csF ((List.range csF.length).map fun j =>
      load ((wordF >>> (rowWF * j)) &&& maskF) fun rwF => rwF &&& mEv)) fun evs =>
    loadList (selRowsP d r csF ((List.range csF.length).map fun j =>
      load ((wordF >>> (rowWF * j)) &&& maskF) fun rwF => (rwF >>> bw) &&& mEv)) fun ods =>
      load (sumMatchingRowsL d r csF evs 0) fun sE =>
      load (sumMatchingRowsL d r csF ods 0) fun sO =>
      load (spreadTreeL 17 w2 32 sm ncH ncH sE) fun e16 =>
      load (spreadTreeL 17 w2 32 sm ncH ncH sO) fun o16 =>
        (e16 + (o16 <<< 16)) &&& fullMask
private theorem divRowsEqP (tk f d bw wordF : ℕ) :
    computeDivHistFast tk f d bw wordF =
      packRowWordsTreeL (16 * tierN1 tk) (copRes d).length ((copRes d).map (divRowFastP tk f d bw wordF)) := by
  unfold computeDivHistFast divRowFastP
  by_cases h : bw = 16
  · simp only [h, if_true, load_eq, loadList_eq, List.length_map, sumSelP]
  · simp only [h, if_false, load_eq, loadList_eq, loadPairList_eq, List.length_map, sumSelP]
private theorem divCacheEqP {tk f d bw w : ℕ} {L : List ℕ} (hL : copRes d = L) (vs : List ℕ)
    (hvs : vs = L.map (divRowFastP tk f d bw w)) :
    Nat.mul (computeDivHistFast tk f d bw w) 1 = packRowWordsTreeL (16 * tierN1 tk) vs.length vs := by
  show computeDivHistFast tk f d bw w * 1 = _
  rw [Nat.mul_one, divRowsEqP, hL, hvs, List.length_map]
private def divHistCacheP {tk f d bw w : ℕ} {L : List ℕ} (hL : copRes d = L)
    (cs : CacheVal (L.map (divRowFastP tk f d bw w)))
    (cp : Cache (packRowWordsTreeL (16 * tierN1 tk) cs.val.length cs.val)) :
    Cache (computeDivHistFast tk f d bw w) :=
  ⟨cp.val, by rw [cp.eq, divCacheEqP hL cs.val cs.eq]⟩
"""

DIV_ROWS_HELPERS = r"""
private def divRowRowsP (tk f d bw : ℕ) (rowsF : List ℕ) (r : ℕ) : ℕ :=
  let n1 := tierN1 tk
  let csF := copRes f
  if bw = 16 then
    sumMatchingRowsL d r csF rowsF 0
  else
    let nHalf := (n1 + 1) / 2; let w2 := 2 * bw; let ncH := (nHalf + 131071) / 131072
    load (Low43.CommonBands.repeatBits w2 nHalf ((1 <<< bw) - 1)) fun mEv =>
    load ((1 <<< (16 * n1)) - 1) fun fullMask =>
    loadPairList (mkSpreadMasksL 17 w2 32) fun sm =>
    loadList (selRowsP d r csF (rowsF.map fun rwF => rwF &&& mEv)) fun evs =>
    loadList (selRowsP d r csF (rowsF.map fun rwF => (rwF >>> bw) &&& mEv)) fun ods =>
      load (sumMatchingRowsL d r csF evs 0) fun sE =>
      load (sumMatchingRowsL d r csF ods 0) fun sO =>
      load (spreadTreeL 17 w2 32 sm ncH ncH sE) fun e16 =>
      load (spreadTreeL 17 w2 32 sm ncH ncH sO) fun o16 =>
        (e16 + (o16 <<< 16)) &&& fullMask
private theorem divRowsRowsEqP (tk f d bw : ℕ) (rowsF : List ℕ) :
    computeDivRowsFast tk f d bw rowsF = (copRes d).map (divRowRowsP tk f d bw rowsF) := by
  unfold computeDivRowsFast divRowRowsP
  by_cases h : bw = 16
  · simp only [h, if_true]
  · simp only [h, if_false, load_eq, loadList_eq, loadPairList_eq, sumSelP]
private def divRowsCacheP {tk f d bw : ℕ} {rowsF : List ℕ} {L : List ℕ} (hL : copRes d = L)
    (cs : CacheVal (L.map (divRowRowsP tk f d bw rowsF))) : CacheVal (computeDivRowsFast tk f d bw rowsF) :=
  ⟨cs.val, by rw [cs.eq, divRowsRowsEqP, hL]⟩
"""

ORB_A1_HELPERS = r"""
private def orbitRowsP (tk f bw w : ℕ) : List ℕ :=
  (List.range (copRes f).length).map fun j =>
    (w >>> (bw * tierN1 tk * j)) &&& ((1 <<< (bw * tierN1 tk)) - 1)
private def orbitCoordP (tk f bw : ℕ) (rows : List ℕ) (S : Cyclo43.CycloToom.CycloSpec) (ind : ℕ → ℕ)
    (r : ℕ) : Bool × ℕ :=
  let n1 := tierN1 tk; let w := tierW tk
  let nHalf := (n1 + 1) / 2; let w2 := 2 * bw; let ncH := (nHalf + 131071) / 131072
  let cops := copRes f
  let cols := cops.map fun c => Cyclo43.CycloToom.redCol S.d S.phiCoeffs (ind (c % f))
  let biasC := 1 <<< 15
  load ((1 <<< (w * n1)) - 1) fun fullMask =>
  load (Low43.CommonBands.repeatBits w2 nHalf ((1 <<< bw) - 1)) fun mEv =>
  load (Low43.CommonBands.repeatBits w2 nHalf biasC) fun bHalf =>
  load (Low43.CommonBands.repeatBits w n1 biasC) fun biasW =>
  loadPairList (mkSpreadMasksL 17 w2 (2 * w)) fun sm =>
    loadPair (accumPosNegL r ((rows.map fun rw => rw &&& mEv).zip cols) 0 0) fun accE =>
    loadPair (accumPosNegL r ((rows.map fun rw => (rw >>> bw) &&& mEv).zip cols) 0 0) fun accO =>
    load (bHalf + accE.1 - accE.2) fun uE =>
    load (bHalf + accO.1 - accO.2) fun uO =>
    load (spreadTreeL 17 w2 (2 * w) sm ncH ncH uE) fun sE =>
    load (spreadTreeL 17 w2 (2 * w) sm ncH ncH uO) fun sO =>
    load ((sE + (sO <<< w)) &&& fullMask) fun sFull =>
      if biasW ≤ sFull then (false, sFull - biasW) else (true, biasW - sFull)
private theorem a1CoordsP (tk f bw w : ℕ) (S : Cyclo43.CycloToom.CycloSpec) (ind : ℕ → ℕ) :
    buildOrbitInputSM tk f bw w S ind = (List.range S.d).map (orbitCoordP tk f bw (orbitRowsP tk f bw w) S ind) := by
  unfold buildOrbitInputSM orbitCoordP orbitRowsP
  simp only [load_eq, loadPairList_eq, loadList_eq, List.map_map, Function.comp_def]
private theorem a1RowsCoordsP (tk f bw : ℕ) (rows : List ℕ) (S : Cyclo43.CycloToom.CycloSpec) (ind : ℕ → ℕ) :
    buildOrbitInputRowsSM tk f bw rows S ind = (List.range S.d).map (orbitCoordP tk f bw rows S ind) := by
  unfold buildOrbitInputRowsSM orbitCoordP
  simp only [load_eq, loadPairList_eq, loadList_eq, List.map_map, Function.comp_def]
private def a1CacheP {tk f bw w : ℕ} {S : Cyclo43.CycloToom.CycloSpec} {ind : ℕ → ℕ} {L : List ℕ}
    (cR : CacheVal (orbitRowsP tk f bw w)) (hL : List.range S.d = L)
    (cs : CacheVal (L.map (orbitCoordP tk f bw cR.val S ind))) : CacheVal (buildOrbitInputSM tk f bw w S ind) :=
  ⟨cs.val, by rw [cs.eq, a1CoordsP, cR.eq, hL]⟩
private def a1CacheW {tk f bw w : ℕ} {S : Cyclo43.CycloToom.CycloSpec} {ind : ℕ → ℕ} {L : List ℕ}
    (hL : List.range S.d = L)
    (cs : CacheVal (L.map (orbitCoordP tk f bw (orbitRowsP tk f bw w) S ind))) : CacheVal (buildOrbitInputSM tk f bw w S ind) :=
  ⟨cs.val, by rw [cs.eq, a1CoordsP, hL]⟩
private def a1RowsCacheP {tk f bw : ℕ} {rows : List ℕ} {S : Cyclo43.CycloToom.CycloSpec} {ind : ℕ → ℕ}
    {L : List ℕ} (hL : List.range S.d = L)
    (cs : CacheVal (L.map (orbitCoordP tk f bw rows S ind))) : CacheVal (buildOrbitInputRowsSM tk f bw rows S ind) :=
  ⟨cs.val, by rw [cs.eq, a1RowsCoordsP, hL]⟩
"""

ORB_Q_HELPERS = r"""
private def chkRowsP (tk d : ℕ) (wbs : List (List ℕ)) (qs : List QuadMod) (rows : List (List ℤ))
    (th : List ℕ) : Bool :=
  loadList ((List.range (tierModS tk)).map fun j =>
    stitchBandsF (tierModW tk) (subLensMod tk j) (wbs.getD j []) th) fun thrWs =>
  withModCtx tk fun ctx =>
    rows.all fun row =>
      decide (row.length = d) &&
      orbitRowModOKF (tierModW tk) (tierModS tk) (orbitCap tk) (Task4791Bridge.listMax th) ctx.os thrWs qs ctx.bias row
private theorem chkRowsP_app {tk d : ℕ} {wbs : List (List ℕ)} {qs : List QuadMod} {th : List ℕ}
    {a b : List (List ℤ)} (ha : chkRowsP tk d wbs qs a th = true) (hb : chkRowsP tk d wbs qs b th = true) :
    chkRowsP tk d wbs qs (a ++ b) th = true := by
  unfold chkRowsP at ha hb ⊢
  simp only [loadList_eq, withModCtx_eq, List.all_append, Bool.and_eq_true] at ha hb ⊢
  exact ⟨ha, hb⟩
private theorem chkRowsP_sound {tk : ℕ} {S : Cyclo43.CycloToom.CycloSpec} {wbs : List (List ℕ)} {tw : Tower7SM}
    {rows rows' : List (List ℤ)} {th : List ℕ} {L : List ℕ} (hL : List.range S.d = L)
    (cq : CacheVal (L.map (quadAtModWith tk (mkModCtx tk) tw)))
    (hth : th.length = (tierLens tk).length) (hp : rows' = rows)
    (h : chkRowsP tk S.d wbs cq.val rows' th = true) :
    checkOrbitEnvUniformFromTwMod tk S wbs tw rows th = true := by
  subst hp
  have hq : cq.val = (List.range S.d).map (quadAtModWith tk (mkModCtx tk) tw) := by rw [cq.eq, hL]
  unfold chkRowsP at h
  rw [hq] at h
  unfold checkOrbitEnvUniformFromTwMod
  simp only [loadList_eq, loadTower7SM_eq, withModCtx_eq, loadQuadModList_eq] at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hth, h⟩
"""

GUARD_L = r"(?<![A-Za-z0-9_])"
GUARD_R = r"(?![A-Za-z0-9_])"
GUARD_FORBIDDEN = re.compile("".join([
    r'"|[«»]|simproc|builtin_|native|bv_decide|ofReduce|reduceNat|reduceBool',
    r"|" + GUARD_L + r"(?:Lean|System|IO|Elab|Meta|Lake|FS|Process|EIO)" + GUARD_R,
    r"|_root_" + GUARD_R + r"|RealWorld|BaseIO|include_str|notation|[A-Za-z0-9_]%|polyrith|initialize|run_cmd|run_tac|run_elab|run_meta|by_elab",
    r"|" + GUARD_L + r"elab|" + GUARD_L + r"macro|" + GUARD_L + r"syntax" + GUARD_R + r"|" + GUARD_L + r"attribute" + GUARD_R,
    r"|" + GUARD_L + r"axiom" + GUARD_R + r"|" + GUARD_L + r"opaque" + GUARD_R + r"|unsafe|" + GUARD_L + r"partial" + GUARD_R + r"|sorry|" + GUARD_L + r"admit" + GUARD_R,
    r"|#[a-z_][a-z_]{2,}|implemented_by|extern",
    r"|`\([a-z]+\||\$\(|%\[|@\[|register_|declare_|lcProof|lcUnreachable|" + GUARD_L + r"infix|" + GUARD_L + r"prefix" + GUARD_R + r"|" + GUARD_L + r"postfix" + GUARD_R,
    r"|set_option|binder_predicate|unif_hint|^\s*add_\w+|unseal|compile_inductive|irreducible_def",
]), re.MULTILINE)
GUARD_LIMIT = re.compile(r"set_option (?:maxRecDepth|maxHeartbeats|synthInstance\.maxSize|synthInstance\.maxHeartbeats) [0-9]+ in(?![A-Za-z0-9_])")
GUARD_SIMP = re.compile(r"@\[(?:local )?simp\]")
GUARD_IMPORT_WORD = re.compile(r"(?:^|[^A-Za-z0-9_])import(?:[^A-Za-z0-9_]|$)")


def guard(name, text):
    lines = text.split("\n")
    i = 0
    while i < len(lines) and (lines[i].strip() == "" or lines[i].startswith("import ")):
        i += 1
    for j in range(i, len(lines)):
        if GUARD_IMPORT_WORD.search(lines[j]):
            return f"{name}:{j + 1}: import word"
    for j, ln in enumerate(lines, 1):
        bad = GUARD_FORBIDDEN.search(GUARD_SIMP.sub("", GUARD_LIMIT.sub("", ln)))
        if bad:
            return f"{name}:{j}: {bad.group(0)!r}"
    return None


def lf(p):
    return p.read_bytes().decode("utf-8").replace("\r\n", "\n")


def lst(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def chain(names):
    s = "(nilLP _)"
    for n in reversed(names):
        s = f"(consLP {n} {s})"
    return s[1:-1]


def stub_sub(t):
    if not STUB:
        return t
    t = t.replace(RR, ":= sorry")
    t = re.sub(r":= by decide \+kernel$", ":= sorry", t, flags=re.M)
    return t.replace("(by decide +kernel)", "sorry").replace("⟨by decide +kernel⟩", "⟨sorry⟩")


# ---------------------------------------------------------------- metadata
texts = {p.stem: lf(p) for p in PKG.glob("*.lean")}
spec_d = {m.group(1): int(m.group(2)) for m in re.finditer(r"def (specL\d+) : CycloSpec where\n\s+d := (\d+)", texts["BaseSpecs"])}
hist = {}
for t in texts.values():
    for m in re.finditer(r"def (\w+) : (CondHistRows|CondHist) (\d+) (\d+) (\d+)", t):
        hist[m.group(1)] = (m.group(2), int(m.group(3)), int(m.group(4)), int(m.group(5)))


def count_rows(name):
    for t in texts.values():
        m = re.search(r"def " + name + r" : List \(List ℤ\) :=\s*\[", t)
        if m:
            i, depth, n = m.end(), 1, 0
            while depth > 0:
                ch = t[i]
                if ch == "[":
                    if depth == 1:
                        n += 1
                    depth += 1
                elif ch == "]":
                    depth -= 1
                i += 1
            return n
    raise SystemExit(f"rows table not found: {name}")


existing = set()
for t in texts.values():
    existing.update(re.findall(r"(?:def|theorem|abbrev|structure) (\w+)", t))
new_names = set()


def fresh(n):
    if n in existing or n in new_names:
        raise SystemExit(f"name clash: {n}")
    new_names.add(n)
    return n


def split_blocks(text):
    """Blocks = optional set_option ... in lines + one top-level line + indented continuation lines."""
    lines = text.split("\n")
    blocks, cur, pend = [], [], []
    for ln in lines:
        if ln.startswith("set_option ") and ln.rstrip().endswith(" in"):
            if cur:
                blocks.append(cur)
                cur = []
            pend.append(ln)
            continue
        if ln.startswith((" ", "\t")) and (cur or pend):
            (cur if cur else pend).append(ln)
            continue
        if cur:
            blocks.append(cur)
        cur = pend + [ln]
        pend = []
    if cur:
        blocks.append(cur)
    if pend:
        blocks.append(pend)
    return ["\n".join(b) for b in blocks]


def cache_line(name, ty, reuse=False):
    n = name if reuse else fresh(name)
    return f"{SO}noncomputable def {n} : {ty} {VAL}"


stats = {}


def bump(k, n=1):
    stats[k] = stats.get(k, 0) + n


# ---------------------------------------------------------------- Div
def tr_div(text):
    out, changed = [], False
    for b in split_blocks(text):
        m = re.search(r"noncomputable def cH_(\w+) : Cache \(computeDivHistFast (\d+) (\d+) (\d+) (\d+) (\w+)\.word\) " + re.escape(RR), b)
        if m and len(cop(int(m.group(4)))) >= 2:
            x, tk, f, d, bw, h = m.groups()
            rs = cop(int(d))
            names = [f"cHr_{x}_{r}" for r in rs]
            out += [cache_line(n, f"CacheVal (divRowFastP {tk} {f} {d} {bw} {h}.word {r})") for n, r in zip(names, rs)]
            cs, cp = fresh(f"cHs_{x}"), fresh(f"cHp_{x}")
            out.append(f"noncomputable def {cs} : CacheVal ({lst(rs)}.map (divRowFastP {tk} {f} {d} {bw} {h}.word)) :=\n  {chain(names)}")
            out.append(f"{SO}noncomputable def {cp} : Cache (packRowWordsTreeL (16 * tierN1 {tk}) {cs}.val.length {cs}.val) {VAL}")
            out.append(f"noncomputable def cH_{x} : Cache (computeDivHistFast {tk} {f} {d} {bw} {h}.word) :=\n  divHistCacheP (by decide) {cs} {cp}")
            bump("div_hist")
            changed = True
            continue
        m = re.search(r"noncomputable def cH_(\w+) : CacheVal \(computeDivRowsFast (\d+) (\d+) (\d+) (\d+) (\w+)\.rows\) " + re.escape(RR), b)
        if m and len(cop(int(m.group(4)))) >= 2:
            x, tk, f, d, bw, h = m.groups()
            rs = cop(int(d))
            names = [f"cHr_{x}_{r}" for r in rs]
            out += [cache_line(n, f"CacheVal (divRowRowsP {tk} {f} {d} {bw} {h}.rows {r})") for n, r in zip(names, rs)]
            cs = fresh(f"cHs_{x}")
            out.append(f"noncomputable def {cs} : CacheVal ({lst(rs)}.map (divRowRowsP {tk} {f} {d} {bw} {h}.rows)) :=\n  {chain(names)}")
            out.append(f"noncomputable def cH_{x} : CacheVal (computeDivRowsFast {tk} {f} {d} {bw} {h}.rows) :=\n  divRowsCacheP (by decide) {cs}")
            bump("div_rows")
            changed = True
            continue
        if "def cH_" in b:
            bump("div_kept")
        out.append(stub_sub(b))
    return "\n".join(out), changed


# ---------------------------------------------------------------- Orb
def a1_lines(x, tk, f, bw, h, spec, ind, rows_kind, split, reuse):
    """Lines defining cA1_x; reuse: cA1_x is an existing name being replaced."""
    d = spec_d[spec]
    fn = "buildOrbitInputRowsSM" if rows_kind else "buildOrbitInputSM"
    src = f"{h}.rows" if rows_kind else f"{h}.word"
    if not split:
        return [cache_line(f"cA1_{x}", f"CacheVal ({fn} {tk} {f} {bw} {src} {spec} (indFn {ind}))", reuse)]
    out = []
    if rows_kind:
        rowsT = f"{h}.rows"
    elif NOCR:
        rowsT = f"(orbitRowsP {tk} {f} {bw} {h}.word)"
    else:
        cr = fresh(f"cR_{x}")
        out.append(cache_line(cr, f"CacheVal (orbitRowsP {tk} {f} {bw} {h}.word)", True))
        rowsT = f"{cr}.val"
    names = [f"cA1c_{x}_{k}" for k in range(d)]
    out += [cache_line(n, f"CacheVal (orbitCoordP {tk} {f} {bw} {rowsT} {spec} (indFn {ind}) {k})") for k, n in enumerate(names)]
    cs = fresh(f"cA1s_{x}")
    out.append(f"noncomputable def {cs} : CacheVal ({lst(range(d))}.map (orbitCoordP {tk} {f} {bw} {rowsT} {spec} (indFn {ind}))) :=\n  {chain(names)}")
    a1 = f"cA1_{x}" if reuse else fresh(f"cA1_{x}")
    if rows_kind:
        out.append(f"noncomputable def {a1} : CacheVal ({fn} {tk} {f} {bw} {src} {spec} (indFn {ind})) :=\n  a1RowsCacheP (by decide) {cs}")
    elif NOCR:
        out.append(f"noncomputable def {a1} : CacheVal ({fn} {tk} {f} {bw} {src} {spec} (indFn {ind})) :=\n  a1CacheW (by decide) {cs}")
    else:
        out.append(f"noncomputable def {a1} : CacheVal ({fn} {tk} {f} {bw} {src} {spec} (indFn {ind})) :=\n  a1CacheP {cr} (by decide) {cs}")
    bump("a1_coord_decls", d)
    return out


def quad_check(x, tk, spec, rows_name, thetas):
    """Per-coordinate quad caches + row-chunk kernel checks; returns (lines, proof term of the uniform check)."""
    d = spec_d[spec]
    out = []
    qn = [f"cQm_{x}_{k}" for k in range(d)]
    out += [cache_line(n, f"CacheVal (quadAtModWith {tk} (mkModCtx {tk}) tw_{x} {k})") for k, n in enumerate(qn)]
    cq = fresh(f"cQms_{x}")
    out.append(f"noncomputable def {cq} : CacheVal ({lst(range(d))}.map (quadAtModWith {tk} (mkModCtx {tk}) tw_{x})) :=\n  {chain(qn)}")
    nrows = count_rows(rows_name)
    per = max(1, ROWS_X_D[tk] // d)
    chunks = [list(range(i, min(i + per, nrows))) for i in range(0, nrows, per)] or [[]]
    pq = []
    for j, ch in enumerate(chunks):
        rc = fresh(f"rc_{x}_{j}")
        out.append(f"def {rc} : List (List ℤ) := [" + ", ".join(f"{rows_name}.getD {i} []" for i in ch) + "]")
        p = fresh(f"pq_{x}_{j}")
        stmt = f"chkRowsP {tk} {spec}.d (wbsModValOf {tk}) {cq}.val {rc} {thetas} = true"
        out.append(f"{SO}private theorem {p} : {stmt} {KER_THM}")
        out.append(f"private def {fresh('_sq_' + x + '_' + str(j))} : PLift ({stmt}) := ⟨{p}⟩")
        pq.append(p)
    term = pq[-1]
    for p in reversed(pq[:-1]):
        term = f"(chkRowsP_app {p} {term})"
    proof = f"(chkRowsP_sound (by decide) {cq} (by decide) (by decide +kernel)\n      {term})"
    bump("quad_decls", d)
    bump("chunk_thms", len(chunks))
    return out, proof


TOWER = [("cA2", "towerA2SM {s} {tk} cA1_{x}.val"), ("cA3", "towerA3SM {s} {tk} cA1_{x}.val cA2_{x}.val"),
         ("cA4", "towerA4 {s} {tk} cA2_{x}.val"), ("cA5", "towerA5 {s} {tk} cA2_{x}.val cA3_{x}.val"),
         ("cA6", "towerA6 {s} {tk} cA3_{x}.val"), ("cA7", "towerA7 {s} {tk} cA3_{x}.val cA4_{x}.val")]

ENV_HEAD = r"noncomputable def (\w+) : EnvOrbit (\d+) :=\n  "
ARGS = r" (\w+) \(by decide\) \(by decide\) (specL\d+) (valid_L\d+) (\d+) \(indFn (\w+)\) \(by decide \+kernel\)\n    "
TH = r"(\[[^\]]*\]|th_\w+)"


def tr_orb(text, fname):
    blocks = split_blocks(text)
    blk_coords = {}
    for b in blocks:
        m = re.search(r"^def blk_(\w+)_(\d+) : List ℕ × List \(List ℤ\) := \(\[([\d, ]*)\]", b, re.M)
        if m:
            blk_coords.setdefault(m.group(1), []).append(len(m.group(3).split(",")))
    # ---- candidates: (kind, x, est GB before, est GB after, olean MiB cost)
    cands = []
    for x, cs in blk_coords.items():
        tk = int(x.split("_")[0])
        if max(cs) * q_one(tk) + ctx(tk) > THR["BLK"]:
            cands.append(("blk", x, max(cs) * q_one(tk) + ctx(tk), q_one(tk) + ctx(tk), COST["quad"]))
    for b in blocks:
        m = re.search(r"noncomputable def cA1_(\w+) : CacheVal \(buildOrbitInput(Rows)?SM (\d+) (\d+) (\d+) (\w+)\.(?:word|rows) (specL\d+) \(indFn (\w+)\)\) " + re.escape(RR), b)
        if m:
            x, _, tk, f, bw, _, spec, _ = m.groups()
            d, a = spec_d[spec], a_coord(int(tk), int(f), int(bw))
            if d >= 2 and d * a > THR["A1"]:
                cands.append(("a1", x, d * a, a, COST["a1"]))
            continue
        m = re.search(ENV_HEAD + r"(mkEnvOrbitUniformFromTw(?:Rows)?Mod)" + ARGS + r"(.*)\n    (rowsL\d+) " + TH + r" tw_(\w+) rfl \(by decide \+kernel\)$", b)
        if m:
            spec, x = m.group(5), m.group(12)
            d, tki = spec_d[spec], int(m.group(2))
            if d >= 2 and d * q_one(tki) + ctx(tki) > THR["QUAD"]:
                cands.append(("q", x, d * q_one(tki) + ctx(tki), q_one(tki) + ctx(tki), COST["quad"]))
            continue
        m = re.search(ENV_HEAD + r"mkEnvOrbitUniformMod (\w+)(\.toCondHist)? \(by decide\) \(by decide\) (specL\d+) (valid_L\d+) (\d+) \(indFn (\w+)\) \(by decide \+kernel\)\n    (rowsL\d+) " + TH + r" \(by decide \+kernel\)$", b)
        if m:
            env, tk, h, _, spec = m.groups()[:5]
            tki, d = int(tk), spec_d[spec]
            _, _, hf, hbw = hist[h]
            a = a_coord(tki, hf, hbw)
            est = d * a + d * q_one(tki) + ctx(tki)
            if est > THR["RAW"]:
                x = env[len("envOrb_"):] if env.startswith("envOrb_") else env
                split_a1 = d >= 2 and d * a > THR["A1"]
                after = max(a if split_a1 else d * a, q_one(tki) + ctx(tki))
                cost = COST["tower"] + COST["quad"] + (COST["a1"] if split_a1 else 0)
                cands.append(("raw", x, est, after, cost))
    if BUDGET is None:
        allow = {(k, x) for k, x, *_ in cands}
    else:
        left = BUDGET.get(fname.replace(".lean", ""), 0.0)
        allow = set()
        for k, x, before, after, cost in sorted(cands, key=lambda c: -c[2]):
            if cost > left:
                break
            allow.add((k, x)); left -= cost
        top_left = max([c[2] for c in cands if (c[0], c[1]) not in allow], default=0.0)
        PLAN_LOG.append((fname, len(allow), len(cands), round(BUDGET.get(fname.replace(".lean", ""), 0.0) - left), round(top_left, 1)))
    conv_blocks = {x for k, x, *_ in cands if k == "blk" and (k, x) in allow}
    out, changed = [], False
    for b in blocks:
        if any(re.search(r"(?:def blks?_|private theorem p_|private def _sync_)" + re.escape(x) + r"(?:_\d+)? :", b) for x in conv_blocks):
            changed = True
            continue
        # cA1 split
        m = re.search(r"noncomputable def cA1_(\w+) : CacheVal \(buildOrbitInput(Rows)?SM (\d+) (\d+) (\d+) (\w+)\.(?:word|rows) (specL\d+) \(indFn (\w+)\)\) " + re.escape(RR), b)
        if m:
            x, rows_kind, tk, f, bw, h, spec, ind = m.groups()
            d = spec_d[spec]
            if ("a1", x) in allow:
                out += a1_lines(x, tk, f, bw, h, spec, ind, bool(rows_kind), True, True)
                bump("a1_split")
                changed = True
                continue
            bump("a1_kept")
        # FromTwMod / FromTwRowsMod
        m = re.search(ENV_HEAD + r"(mkEnvOrbitUniformFromTw(?:Rows)?Mod)" + ARGS + r"(.*)\n    (rowsL\d+) " + TH + r" tw_(\w+) rfl \(by decide \+kernel\)$", b)
        if m:
            env, tk, mk, h, spec, valid, L, ind, cs7, rows_name, th, x = m.groups()
            d, tki = spec_d[spec], int(tk)
            if ("q", x) in allow:
                lines, proof = quad_check(x, tki, spec, rows_name, th)
                out += lines
                out.append(stub_sub(b[: m.end() - len("(by decide +kernel)")]) + proof)
                bump("fromtw_conv")
                changed = True
                continue
            bump("fromtw_kept")
        elif "mkEnvOrbitUniformFromTw" in b:
            bump("fromtw_UNMATCHED")
        # BlocksMod / BlocksRowsMod
        m = re.search(ENV_HEAD + r"mkEnvOrbitBlocks(Rows)?Mod" + ARGS + r"(.*)\n    (rowsL\d+) (th_\w+) blks_\w+ rfl \(by decide \+kernel\) tw_(\w+) rfl \(by", b)
        if m:
            env, tk, rows_kind, h, spec, valid, L, ind, cs7, rows_name, th, x = m.groups()
            if x in conv_blocks:
                lines, proof = quad_check(x, int(tk), spec, rows_name, th)
                out += lines
                mk = "mkEnvOrbitUniformFromTwRowsMod" if rows_kind else "mkEnvOrbitUniformFromTwMod"
                pre = b[: b.index("noncomputable def")]
                out.append(f"{pre}noncomputable def {env} : EnvOrbit {tk} :=\n  {mk} {h} (by decide) (by decide) {spec} {valid} {L} (indFn {ind}) {KER}\n    {cs7}\n    {rows_name} {th} tw_{x} rfl {proof}")
                bump("blocks_conv")
                changed = True
                continue
            bump("blocks_kept")
        elif "mkEnvOrbitBlocks" in b:
            bump("blocks_UNMATCHED")
        # raw UniformMod
        m = re.search(ENV_HEAD + r"mkEnvOrbitUniformMod (\w+)(\.toCondHist)? \(by decide\) \(by decide\) (specL\d+) (valid_L\d+) (\d+) \(indFn (\w+)\) \(by decide \+kernel\)\n    (rowsL\d+) " + TH + r" \(by decide \+kernel\)$", b)
        if m:
            env, tk, h, toch, spec, valid, L, ind, rows_name, th = m.groups()
            tki, d = int(tk), spec_d[spec]
            kind, htk, hf, hbw = hist[h]
            rows_kind = kind == "CondHistRows"
            assert htk == tki and (rows_kind == bool(toch)), (fname, env)
            x = env[len("envOrb_"):] if env.startswith("envOrb_") else env
            if ("raw", x) in allow:
                split_a1 = d >= 2 and d * a_coord(tki, hf, hbw) > THR["A1"]
                out += a1_lines(x, tk, hf, hbw, h, spec, ind, rows_kind, split_a1, False)
                for nm, ty in TOWER:
                    out.append(cache_line(f"{nm}_{x}", "CacheVal (" + ty.format(s=spec, tk=tk, x=x) + ")"))
                tw = fresh(f"tw_{x}")
                out.append(f"noncomputable def {tw} : Tower7SM := ⟨" + ", ".join(f"cA{i}_{x}.val" for i in range(1, 8)) + "⟩")
                lines, proof = quad_check(x, tki, spec, rows_name, th)
                out += lines
                pre = b[: b.index("noncomputable def")]
                cs7 = " ".join(f"cA{i}_{x}" for i in range(1, 8))
                mk = "mkEnvOrbitUniformFromTwRowsMod" if rows_kind else "mkEnvOrbitUniformFromTwMod"
                out.append(f"{pre}noncomputable def {env} : EnvOrbit {tk} :=\n  {mk} {h} (by decide) (by decide) {spec} {valid} {L} (indFn {ind}) {KER}\n    {cs7}\n    {rows_name} {th} {tw} rfl {proof}")
                bump("raw_conv")
                changed = True
                continue
            bump("raw_kept")
        elif "mkEnvOrbitUniformMod " in b:
            bump("raw_UNMATCHED")
        out.append(stub_sub(b))
    return "\n".join(out), changed


def insert_helpers(text, helpers):
    m = re.search(r"^namespace \w+\nopen [^\n]*\n", text, re.M)
    return text[: m.end()] + NOTE + helpers.lstrip("\n") + text[m.end():]


# ---------------------------------------------------------------- run
if DST.exists():
    shutil.rmtree(DST)
for p in SRC.rglob("*"):
    q = DST / p.relative_to(SRC)
    if p.is_dir():
        q.mkdir(parents=True, exist_ok=True)
    else:
        q.parent.mkdir(parents=True, exist_ok=True)
        if p.suffix == ".lean":
            q.write_bytes(lf(p).encode("utf-8"))
        else:
            shutil.copy2(p, q)

changed_files = []
for name, text in sorted(texts.items()):
    if name.startswith("Div"):
        new, ch = tr_div(text)
        helpers = DIV_HELPERS + (DIV_ROWS_HELPERS if "divRowRowsP" in new else "")
    elif name.startswith("Orb"):
        new, ch = tr_orb(text, name)
        helpers = COMMON_HELPERS + ORB_A1_HELPERS + ORB_Q_HELPERS
    else:
        if STUB:
            (OUTPKG / f"{name}.lean").write_bytes(stub_sub(text).encode("utf-8"))
        continue
    if ch:
        new = insert_helpers(new, helpers)
        changed_files.append(name)
    (OUTPKG / f"{name}.lean").write_bytes(new.encode("utf-8"))

problems = []
for p in sorted(list(OUTPKG.glob("*.lean")) + [OUTPKG.parent / f"{TASK}.lean"]):
    b = p.read_bytes()
    if len(b) > 131072:
        problems.append(f"{p.name}: {len(b)} bytes")
    if b.startswith(b"\xef\xbb\xbf") or b"\r" in b:
        problems.append(f"{p.name}: BOM/CR")
    if not STUB:
        g = guard(p.name, b.decode("utf-8"))
        if g:
            problems.append(g)
for row in PLAN_LOG:
    print("plan %-10s applied %2d/%2d  cost %4d MiB  largest unsplit est %5.1f GB" % row)
print("changed", len(changed_files), " ".join(changed_files))
print(dict(sorted(stats.items())))
print("max size", max(len(p.read_bytes()) for p in OUTPKG.glob("*.lean")))
print("PROBLEMS", problems if problems else "none")
