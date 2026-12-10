#!/usr/bin/env python3
from __future__ import annotations

import json
import os
import re
import shutil
import sys
from collections import defaultdict
from pathlib import Path

ROOT_SCRATCH = Path(os.environ.get("GOLDBACH_WORK_DIR", str(Path(__file__).resolve().parent.parent / "work")))
FIXED_BUNDLE = ROOT_SCRATCH / "bundle_4791bc7b_fixed"
OPT_V2 = ROOT_SCRATCH / "opt_v2"
OPT_SRC_HELPERS = OPT_V2 / "src" / "Conjectures" / "Cuts" / "Task4791bc7b846a11d507c88136"
CERT_JSON = ROOT_SCRATCH / "gen_4791bc7b" / "cert_payload_26.json"
ENTRY_6E = ROOT_SCRATCH / "test_6e0f1bf5_entry.lean"
CLI_DIR = Path(os.environ.get("GOLDBACH_CLI_DIR", str(Path(__file__).resolve().parent.parent / "goldbach-proofs-cli")))

sys.path.insert(0, str(CLI_DIR))
from goldbach_cli.archive_submit import validate_bundle
from goldbach_cli.lean_guard import local_check_proof

OLD_MOD = "Conjectures.Cuts.Task4791bc7b846a11d507c88136"
NEW_MOD = "Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d"
R_TO_TK = {524288: 0, 262144: 1, 131072: 2, 65536: 3}
TK_TO_R = {0: 524288, 1: 262144, 2: 131072, 3: 65536}
ROWS_CONDS: set[tuple[int, int]] = {(1, 75), (1, 25)}
MAX_BLK_TARGET = {0: 1, 1: 1, 2: 2, 3: 2}
SPLIT_TK1_D2 = True

MODIFIED_BASES = {"BaseCDMom.lean", "BaseCDAPI.lean", "BaseCDRows.lean"}

FROZEN_4791 = (
    "theorem Conjectures.Cuts.Task4791bc7b846a11d507c88136 : "
    "(∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → ¬Nat.Prime x1 → "
    "x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → "
    "|∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1 ∧ Nat.Prime x11, "
    "Real.log ↑x11 - ↑x3 / ↑x1.totient| ≤ "
    "↑x3 / ((3360 : ℝ) * Real.log ↑x3) - "
    "(Real.log (4 : ℝ) * √↑x3 + (2 : ℝ) * ↑x3 ^ (1 / 3 : ℝ) * Real.log ↑x3)) := by"
)

FROZEN_6E0F = (
    "theorem Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d : "
    "(∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → ¬Nat.Prime x1 → "
    "x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → "
    "|∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, "
    "ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ "
    "↑x3 / ((3360 : ℝ) * Real.log ↑x3)) := by"
)


def fmt_int_list(xs: list[int]) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def fmt_rows(rows: list[list[int]]) -> str:
    return "[" + ", ".join(fmt_int_list(r) for r in rows) + "]"


def compute_order_blocks(cert: dict) -> dict[int, list[tuple[list[int], list[int]]]]:
    out: dict[int, list[tuple[list[int], list[int]]]] = {}
    for L_str, oi in cert["orders_25"].items():
        L = int(L_str)
        if L == 1:
            continue
        rows = oi["ram_rows_pm"]
        d = len(rows[0])
        parent = list(range(d))

        def find(x: int) -> int:
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for r in rows:
            nz = [k for k, v in enumerate(r) if v != 0]
            for k in nz[1:]:
                ra, rb = find(nz[0]), find(k)
                if ra != rb:
                    parent[rb] = ra

        comps: dict[int, list[int]] = defaultdict(list)
        for k in range(d):
            comps[find(k)].append(k)
        comp_rows: dict[int, list[int]] = defaultdict(list)
        for ri, r in enumerate(rows):
            nz = [k for k, v in enumerate(r) if v != 0]
            comp_rows[find(nz[0])].append(ri)
        out[L] = sorted((sorted(cs), comp_rows[root]) for root, cs in comps.items())
    return out


def pack_blocks(comps: list[tuple[list[int], list[int]]], limit: int) -> list[tuple[list[int], list[int]]] | None:
    if max(len(cs) for cs, _ in comps) > limit:
        return None
    packed: list[tuple[list[int], list[int]]] = []
    cur_c: list[int] = []
    cur_r: list[int] = []
    for cs, rs in comps:
        if cur_c and len(cur_c) + len(cs) > limit:
            packed.append((cur_c, cur_r))
            cur_c, cur_r = list(cs), list(rs)
        else:
            cur_c.extend(cs)
            cur_r.extend(rs)
    if cur_c:
        packed.append((cur_c, cur_r))
    return packed


def build_cond_info(fixed_helpers: Path) -> dict[tuple[int, int], tuple[str, int]]:
    info: dict[tuple[int, int], tuple[str, int]] = {(0, 9): ("hist524_9", 8)}
    for p in sorted(fixed_helpers.glob("Root*.lean")):
        txt = p.read_text(encoding="utf-8")
        for m in re.finditer(r"noncomputable def (h_(\d+)_(\d+)) : CondHist(?:Rows)? \d+ \d+ (\d+)", txt):
            info[(int(m.group(2)), int(m.group(3)))] = (m.group(1), int(m.group(4)))
    for p in sorted(fixed_helpers.glob("Div*.lean")):
        txt = p.read_text(encoding="utf-8")
        for m in re.finditer(r"noncomputable def (h_(\d+)_(\d+)) : CondHist(?:Rows)? \d+ \d+ (\d+)", txt):
            info[(int(m.group(2)), int(m.group(3)))] = (m.group(1), int(m.group(4)))
    return info


def emit_a1_to_a7(tk: int, f: int, bw: int, hsym: str, L: int, oid: int, is_rows: bool) -> list[str]:
    tag = f"{tk}_{f}_{oid}"
    if is_rows:
        a1_expr = f"buildOrbitInputRowsSM {tk} {f} {bw} {hsym}.rows specL{L} (indFn ind_{f}_{oid})"
    else:
        a1_expr = f"buildOrbitInputSM {tk} {f} {bw} {hsym}.word specL{L} (indFn ind_{f}_{oid})"
    return [
        "set_option maxRecDepth 100000 in",
        "set_option maxHeartbeats 0 in",
        f"noncomputable def cA1_{tag} : CacheVal ({a1_expr}) := by refine ⟨?v, ?c⟩; case c => reduce; rfl",
        "set_option maxRecDepth 100000 in",
        "set_option maxHeartbeats 0 in",
        f"noncomputable def cA2_{tag} : CacheVal (towerA2SM specL{L} {tk} cA1_{tag}.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl",
        "set_option maxRecDepth 100000 in",
        "set_option maxHeartbeats 0 in",
        f"noncomputable def cA3_{tag} : CacheVal (towerA3SM specL{L} {tk} cA1_{tag}.val cA2_{tag}.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl",
        "set_option maxRecDepth 100000 in",
        "set_option maxHeartbeats 0 in",
        f"noncomputable def cA4_{tag} : CacheVal (towerA4 specL{L} {tk} cA2_{tag}.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl",
        "set_option maxRecDepth 100000 in",
        "set_option maxHeartbeats 0 in",
        f"noncomputable def cA5_{tag} : CacheVal (towerA5 specL{L} {tk} cA2_{tag}.val cA3_{tag}.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl",
        "set_option maxRecDepth 100000 in",
        "set_option maxHeartbeats 0 in",
        f"noncomputable def cA6_{tag} : CacheVal (towerA6 specL{L} {tk} cA3_{tag}.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl",
        "set_option maxRecDepth 100000 in",
        "set_option maxHeartbeats 0 in",
        f"noncomputable def cA7_{tag} : CacheVal (towerA7 specL{L} {tk} cA3_{tag}.val cA4_{tag}.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl",
    ]


def emit_quads_sm(
    tk: int, f: int, bw: int, hsym: str, L: int, deg: int, oid: int, is_rows: bool, use_pairs: bool
) -> list[str]:
    tag = f"{tk}_{f}_{oid}"
    lines = emit_a1_to_a7(tk, f, bw, hsym, L, oid, is_rows)
    if is_rows:
        c1_arg = f"⟨cA1_{tag}.val, cA1_{tag}.eq.trans (buildOrbitInputRowsSM_eq {hsym} specL{L} (indFn ind_{f}_{oid}))⟩"
        hword_expr = f"{hsym}.toCondHist.word"
        mkq_head = f"mkQuadsSMRowsFrom (H := {hsym}) valid_L{L} cA1_{tag} cTw_{tag}"
    else:
        c1_arg = f"cA1_{tag}"
        hword_expr = f"{hsym}.word"
        mkq_head = f"mkQuadsSMFrom (by decide) valid_L{L} cA1_{tag} cTw_{tag}"

    lines.append(
        f"noncomputable def cTw_{tag} : CacheVal (buildTower7SM specL{L} {tk} cA1_{tag}.val) "
        f":= mkTower7SMC {c1_arg} cA2_{tag} cA3_{tag} cA4_{tag} cA5_{tag} cA6_{tag} cA7_{tag}"
    )

    if use_pairs:
        assert deg % 2 == 0
        np = deg // 2
        val_elems: list[str] = []
        have_lines: list[str] = []
        rw_names: list[str] = []
        for pi in range(np):
            r0, r1 = 2 * pi, 2 * pi + 1
            pn = f"cP{pi}_{tag}"
            lines.append("set_option maxRecDepth 100000 in")
            lines.append("set_option maxHeartbeats 0 in")
            lines.append(
                f"noncomputable def {pn} : CacheVal (quadPairSM {tk} cTw_{tag}.val {r0} {r1}) "
                f":= by refine ⟨?v, ?c⟩; case c => reduce; rfl"
            )
            val_elems.extend([f"{pn}.val.1", f"{pn}.val.2"])
            have_lines.append(
                f"      have h{pi} : {pn}.val = (quadAtSM {tk} cTw_{tag}.val {r0}, quadAtSM {tk} cTw_{tag}.val {r1}) "
                f":= {pn}.eq.trans (quadPairSM_eq ..)"
            )
            rw_names.append(f"h{pi}")
        target_elems = [f"quadAtSM {tk} cTw_{tag}.val {r}" for r in range(deg)]
        lines.append(
            f"noncomputable def cQ_{tag} : CacheVal (computeOrbitQuads {tk} {f} {bw} {hword_expr} specL{L} (indFn ind_{f}_{oid})) :="
        )
        lines.append(f"  {mkq_head}")
        lines.append(f"    [{', '.join(val_elems)}] (by")
        lines.extend(have_lines)
        lines.append(f"      change _ = [{', '.join(target_elems)}]")
        lines.append(f"      rw [{', '.join(rw_names)}])")
    else:
        val_elems = []
        rw_names = []
        for r in range(deg):
            rn = f"cR{r}_{tag}"
            lines.append("set_option maxRecDepth 100000 in")
            lines.append("set_option maxHeartbeats 0 in")
            lines.append(
                f"noncomputable def {rn} : CacheVal (quadAtSM {tk} cTw_{tag}.val {r}) "
                f":= by refine ⟨?v, ?c⟩; case c => reduce; rfl"
            )
            val_elems.append(f"{rn}.val")
            rw_names.append(f"{rn}.eq")
        target_elems = [f"quadAtSM {tk} cTw_{tag}.val {r}" for r in range(deg)]
        lines.append(
            f"noncomputable def cQ_{tag} : CacheVal (computeOrbitQuads {tk} {f} {bw} {hword_expr} specL{L} (indFn ind_{f}_{oid})) :="
        )
        lines.append(f"  {mkq_head}")
        lines.append(f"    [{', '.join(val_elems)}] (by")
        lines.append(f"      change _ = [{', '.join(target_elems)}]")
        lines.append(f"      rw [{', '.join(rw_names)}])")
    return lines


def should_split_env(tk: int, deg: int) -> bool:
    if tk == 0:
        return True
    if tk == 1:
        return deg >= 2 if SPLIT_TK1_D2 else deg >= 4
    if tk == 2:
        return deg >= 4
    return deg >= 6


def build_v2_orb_files(cert: dict, fixed_helpers: Path) -> tuple[dict[str, str], dict[str, int]]:
    cond_info = build_cond_info(fixed_helpers)
    order_blocks = compute_order_blocks(cert)

    direct_needed: set[tuple[int, int, int]] = set()
    env_needed: set[tuple[int, int, int]] = set()
    per_row_needed: set[tuple[int, int, int]] = set()
    for q_str, m in cert["moduli"].items():
        q = int(q_str)
        tk = R_TO_TK[m["R"]]
        for f in range(3, q + 1):
            if q % f == 0 and str(f) in cert["conductors"]:
                for o in cert["conductors"][str(f)]["orbits"]:
                    key = (tk, f, o["orbit_id"])
                    if m["mode"] == "direct_per_class":
                        direct_needed.add(key)
                    else:
                        env_needed.add(key)
                        if not m.get("uniform_all_8_bands_pass", True) and key != (2, 3, 0):
                            per_row_needed.add(key)

    stats: dict[str, int] = defaultdict(int)
    orb_files: dict[str, str] = {}

    for bi in range(1, 49):
        mod_nm = f"Orb{bi:02d}"
        orig_txt = (fixed_helpers / f"{mod_nm}.lean").read_text(encoding="utf-8")
        orig_imps = [ln.strip() for ln in orig_txt.splitlines() if ln.startswith("import ")]
        orig_decls = re.findall(r"noncomputable def ((dir|env)Orb_(\d+)_(\d+)_(\d+))", orig_txt)

        ordered_keys: list[tuple[int, int, int]] = []
        key_kinds: dict[tuple[int, int, int], list[str]] = defaultdict(list)
        for full, kind, tk_s, f_s, oid_s in orig_decls:
            key = (int(tk_s), int(f_s), int(oid_s))
            if key not in key_kinds:
                ordered_keys.append(key)
            key_kinds[key].append(kind)

        lines: list[str] = list(orig_imps)
        lines += ["", "namespace Task4791Bundle", "open Task4791Tiers Task4791Specs Task4791Tables"]

        for key in ordered_keys:
            tk, f, oid = key
            kinds = key_kinds[key]
            hsym, bw = cond_info[(tk, f)]
            o = cert["conductors"][str(f)]["orbits"][oid]
            L = o["L"]
            deg = o["deg"]
            tag = f"{tk}_{f}_{oid}"
            is_rows = (tk, f) in ROWS_CONDS
            R = TK_TO_R[tk]

            if "dir" in kinds:
                assert not is_rows
                use_pairs = tk == 3 and deg >= 2 and deg % 2 == 0
                lines.extend(emit_quads_sm(tk, f, bw, hsym, L, deg, oid, False, use_pairs))
                lines.append(f"noncomputable def dirOrb_{tag} : DirectOrbit {tk} :=")
                lines.append(
                    f"  mkDirectOrbitC {hsym} (by decide) (by decide) specL{L} valid_L{L} {L} "
                    f"(indFn ind_{f}_{oid}) (by decide +kernel) cQ_{tag}"
                )
                stats["direct_pair" if use_pairs else "direct_single"] += 1

            if "env" in kinds:
                th_entry = cert["orbit_thetas"][f"{f}:{oid}:{R}"]
                if "dir" in kinds:
                    th_u = fmt_int_list(th_entry["theta_uniform"])
                    lines.append("set_option maxRecDepth 100000 in")
                    lines.append("set_option maxHeartbeats 0 in")
                    lines.append(f"noncomputable def envOrb_{tag} : EnvOrbit {tk} :=")
                    lines.append(
                        f"  mkEnvOrbitUniformOfDirect (by decide) dirOrb_{tag} rowsL{L} {th_u} (by decide +kernel)"
                    )
                    stats["env_of_direct"] += 1
                elif key in per_row_needed:
                    assert not is_rows
                    th_rows = fmt_rows(th_entry["theta_by_row"])
                    if deg >= 4:
                        lines.extend(emit_quads_sm(tk, f, bw, hsym, L, deg, oid, False, False))
                        lines.append("set_option maxRecDepth 100000 in")
                        lines.append("set_option maxHeartbeats 0 in")
                        lines.append(f"noncomputable def envOrb_{tag} : EnvOrbit {tk} :=")
                        lines.append(
                            f"  mkEnvOrbitFromQuadsC {hsym} (by decide) (by decide) specL{L} valid_L{L} {L} "
                            f"(indFn ind_{f}_{oid}) (by decide +kernel)"
                        )
                        lines.append(f"    cQ_{tag} rowsL{L} {th_rows} (by decide +kernel)")
                        stats["per_row_split_single"] += 1
                    else:
                        lines.append("set_option maxRecDepth 100000 in")
                        lines.append("set_option maxHeartbeats 0 in")
                        lines.append(f"noncomputable def envOrb_{tag} : EnvOrbit {tk} :=")
                        lines.append(
                            f"  mkEnvOrbitSM {hsym} (by decide) (by decide) specL{L} valid_L{L} {L} "
                            f"(indFn ind_{f}_{oid}) (by decide +kernel)"
                        )
                        lines.append(f"    rowsL{L} {th_rows} (by decide +kernel)")
                        stats["per_row_sm"] += 1
                else:
                    th_u = fmt_int_list(th_entry["theta_uniform"])
                    if not should_split_env(tk, deg):
                        mk_fn = "mkEnvOrbitUniformRowsSM" if is_rows else "mkEnvOrbitUniformSM"
                        lines.append("set_option maxRecDepth 100000 in")
                        lines.append("set_option maxHeartbeats 0 in")
                        lines.append(f"noncomputable def envOrb_{tag} : EnvOrbit {tk} :=")
                        lines.append(
                            f"  {mk_fn} {hsym} (by decide) (by decide) specL{L} valid_L{L} {L} "
                            f"(indFn ind_{f}_{oid}) (by decide +kernel)"
                        )
                        lines.append(f"    rowsL{L} {th_u} (by decide +kernel)")
                        stats["uni_sm"] += 1
                    else:
                        packed = pack_blocks(order_blocks[L], MAX_BLK_TARGET[tk])
                        if packed is not None:
                            lines.extend(emit_a1_to_a7(tk, f, bw, hsym, L, oid, is_rows))
                            lines.append(
                                f"noncomputable def tw_{tag} : Tower7SM := "
                                f"⟨cA1_{tag}.val, cA2_{tag}.val, cA3_{tag}.val, cA4_{tag}.val, "
                                f"cA5_{tag}.val, cA6_{tag}.val, cA7_{tag}.val⟩"
                            )
                            lines.append(f"def th_{tag} : List ℕ := {th_u}")
                            blk_names: list[str] = []
                            p_names: list[str] = []
                            for idx, (cs, rs) in enumerate(packed):
                                bn = f"blk_{tag}_{idx}"
                                blk_names.append(bn)
                                row_exprs = ", ".join(f"rowsL{L}.getD {ri} []" for ri in rs)
                                lines.append(
                                    f"def {bn} : List ℕ × List (List ℤ) := ({fmt_int_list(cs)}, [{row_exprs}])"
                                )
                            lines.append(
                                f"def blks_{tag} : List (List ℕ × List (List ℤ)) := [{', '.join(blk_names)}]"
                            )
                            for idx, bn in enumerate(blk_names):
                                pn = f"p_{tag}_{idx}"
                                p_names.append(pn)
                                lines.append("set_option maxRecDepth 100000 in")
                                lines.append("set_option maxHeartbeats 0 in")
                                lines.append(
                                    f"private theorem {pn} : checkBlockSM {tk} {deg} (wbsValOf {tk}) (biasValOf {tk}) "
                                    f"tw_{tag} {bn}.1 {bn}.2 th_{tag} = true := by decide +kernel"
                                )
                            mk_fn = "mkEnvOrbitBlocksSMRows" if is_rows else "mkEnvOrbitBlocksSM"
                            lines.append(f"noncomputable def envOrb_{tag} : EnvOrbit {tk} :=")
                            lines.append(
                                f"  {mk_fn} {hsym} (by decide) (by decide) specL{L} valid_L{L} {L} "
                                f"(indFn ind_{f}_{oid}) (by decide +kernel)"
                            )
                            lines.append(
                                f"    cA1_{tag} cA2_{tag} cA3_{tag} cA4_{tag} cA5_{tag} cA6_{tag} cA7_{tag}"
                            )
                            lines.append(
                                f"    rowsL{L} th_{tag} blks_{tag} rfl (by decide +kernel) tw_{tag} rfl (by"
                            )
                            lines.append("      intro blk hblk")
                            lines.append(
                                f"      simp only [blks_{tag}, List.mem_cons, List.not_mem_nil, or_false] at hblk"
                            )
                            if len(p_names) == 1:
                                lines.append(f"      subst hblk; exact {p_names[0]})")
                            else:
                                lines.append("      rcases hblk with " + " | ".join(["rfl"] * len(p_names)))
                                for idx, pn in enumerate(p_names):
                                    suf = ")" if idx == len(p_names) - 1 else ""
                                    lines.append(f"      · exact {pn}{suf}")
                            stats["uni_blocks"] += 1
                        else:
                            use_pairs = tk == 3 and deg % 2 == 0
                            lines.extend(emit_quads_sm(tk, f, bw, hsym, L, deg, oid, is_rows, use_pairs))
                            mk_fn = "mkEnvOrbitUniformFromQuadsCRows" if is_rows else "mkEnvOrbitUniformFromQuadsC"
                            lines.append("set_option maxRecDepth 100000 in")
                            lines.append("set_option maxHeartbeats 0 in")
                            lines.append(f"noncomputable def envOrb_{tag} : EnvOrbit {tk} :=")
                            lines.append(
                                f"  {mk_fn} {hsym} (by decide) (by decide) specL{L} valid_L{L} {L} "
                                f"(indFn ind_{f}_{oid}) (by decide +kernel)"
                            )
                            lines.append(f"    cQ_{tag} rowsL{L} {th_u} (by decide +kernel)")
                            stats["uni_quad_pair" if use_pairs else "uni_quad_single"] += 1

        lines.append("end Task4791Bundle")
        out_txt = "\n".join(lines) + "\n"

        new_decls = re.findall(r"noncomputable def ((?:dir|env)Orb_\d+_\d+_\d+)", out_txt)
        orig_names = [d[0] for d in orig_decls]
        assert new_decls == orig_names, f"{mod_nm} decl mismatch: {new_decls} vs {orig_names}"
        orb_files[f"{mod_nm}.lean"] = out_txt

    return orb_files, dict(stats)


def stage_and_validate(out_root: Path, files: dict[str, bytes], entry_rel: str, expected_stmt: str) -> dict:
    manifest, sha = validate_bundle(files, entry_rel, expected_statement=expected_stmt)
    if out_root.exists():
        shutil.rmtree(out_root)
    repo_root = Path(r"<LOCAL_PATH>")
    modules = {rel.removeprefix("lean/").removesuffix(".lean").replace("/", ".") for rel in files}
    entry_mod = entry_rel.removeprefix("lean/").removesuffix(".lean").replace("/", ".")
    gap = {"module": entry_mod, "imports": ["Conjectures.Goldbach.GmUnsmoothPsiAp"]}
    guard_fails = 0
    for rel, raw in sorted(files.items()):
        dest = out_root / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(raw)
        try:
            local_check_proof(raw, gap, repo_root, bundle_modules=modules, require_theorem=(rel == entry_rel))
        except SystemExit as exc:
            guard_fails += 1
            print(f"GUARD FAIL in {rel}: {exc}", file=sys.stderr)
    assert guard_fails == 0, f"{guard_fails} files failed local_check_proof"
    sizes = sorted(((len(raw), rel) for rel, raw in files.items()), reverse=True)
    return {
        "out_root": str(out_root),
        "file_count": len(files),
        "total_bytes": sum(len(raw) for raw in files.values()),
        "max_file_bytes": sizes[0][0],
        "max_file_rel": sizes[0][1],
        "top5": [(rel.split("/")[-1], sz) for sz, rel in sizes[:5]],
        "guard_fails": guard_fails,
        "source_sha256": sha,
    }


def main() -> None:
    cert = json.loads(CERT_JSON.read_text(encoding="utf-8"))
    fixed_helpers = FIXED_BUNDLE / "lean" / "Conjectures" / "Cuts" / "Task4791bc7b846a11d507c88136"
    fixed_entry = FIXED_BUNDLE / "lean" / "Conjectures" / "Cuts" / "Task4791bc7b846a11d507c88136.lean"

    orb_files, stats = build_v2_orb_files(cert, fixed_helpers)

    files_4791: dict[str, bytes] = {
        "lean/Conjectures/Cuts/Task4791bc7b846a11d507c88136.lean": fixed_entry.read_bytes()
    }
    for p in sorted(fixed_helpers.glob("*.lean")):
        rel = f"lean/Conjectures/Cuts/Task4791bc7b846a11d507c88136/{p.name}"
        if p.name in MODIFIED_BASES:
            raw = (OPT_SRC_HELPERS / p.name).read_bytes()
        elif p.name in orb_files:
            raw = orb_files[p.name].encode("utf-8")
        else:
            raw = p.read_bytes()
        files_4791[rel] = raw

    files_6e0f: dict[str, bytes] = {}
    for rel, raw in files_4791.items():
        if rel == "lean/Conjectures/Cuts/Task4791bc7b846a11d507c88136.lean":
            continue
        txt = raw.decode("utf-8").replace(OLD_MOD + ".", NEW_MOD + ".")
        assert OLD_MOD not in txt, f"Leftover OLD_MOD in {rel}"
        new_rel = rel.replace("Task4791bc7b846a11d507c88136", "Task6e0f1bf5168b5b9e6f14218d")
        files_6e0f[new_rel] = txt.encode("utf-8")
    entry_6e_txt = ENTRY_6E.read_text(encoding="utf-8").replace(OLD_MOD + ".", NEW_MOD + ".")
    assert OLD_MOD not in entry_6e_txt
    files_6e0f["lean/Conjectures/Cuts/Task6e0f1bf5168b5b9e6f14218d.lean"] = entry_6e_txt.encode("utf-8")

    r4791 = stage_and_validate(
        OPT_V2 / "bundle_4791bc7b",
        files_4791,
        "lean/Conjectures/Cuts/Task4791bc7b846a11d507c88136.lean",
        FROZEN_4791,
    )
    r6e0f = stage_and_validate(
        OPT_V2 / "bundle_6e0f1bf5",
        files_6e0f,
        "lean/Conjectures/Cuts/Task6e0f1bf5168b5b9e6f14218d.lean",
        FROZEN_6E0F,
    )
    print(json.dumps({"stats": stats, "bundle_4791bc7b": r4791, "bundle_6e0f1bf5": r6e0f}, indent=2))


if __name__ == "__main__":
    main()
