#!/usr/bin/env python3
"""Generate and validate both 128-file opt_v3 Goldbach cut bundles (4791bc7b & 6e0f1bf5)."""
from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import sys
from collections import defaultdict
from pathlib import Path

ROOT_SCRATCH = Path(os.environ.get("GOLDBACH_WORK_DIR", str(Path(__file__).resolve().parent.parent / "work")))
FIXED_BUNDLE = ROOT_SCRATCH / "bundle_4791bc7b_fixed"
OPT_V3 = ROOT_SCRATCH / "opt_v3"
V3_SRC_HELPERS = OPT_V3 / "src" / "Conjectures" / "Cuts" / "Task4791bc7b846a11d507c88136"
CERT_JSON = ROOT_SCRATCH / "gen_4791bc7b" / "cert_payload_26.json"
ENTRY_6E = ROOT_SCRATCH / "test_6e0f1bf5_entry.lean"
CLI_DIR = Path(os.environ.get("GOLDBACH_CLI_DIR", str(Path(__file__).resolve().parent.parent / "goldbach-proofs-cli")))

sys.path.insert(0, str(CLI_DIR))
sys.path.insert(0, str(Path(__file__).resolve().parent))
from goldbach_cli.archive_submit import validate_bundle
from goldbach_cli.lean_guard import local_check_proof
import gen_opt_v2_bundles as g2

OLD_MOD = g2.OLD_MOD
NEW_MOD = g2.NEW_MOD
R_TO_TK = g2.R_TO_TK
TK_TO_R = g2.TK_TO_R
ROWS_CONDS = g2.ROWS_CONDS
FROZEN_4791 = g2.FROZEN_4791
FROZEN_6E0F = g2.FROZEN_6E0F

MODIFIED_BASES = {"BaseCDMom.lean", "BaseCDAPI.lean", "BaseCDRows.lean"}
ADDED_BASES = {"BaseCDModAPI.lean"}
MAX_BLK_PACK = {0: 1, 1: 2, 2: 2, 3: 2}


def should_use_tw_uniform(tk: int, deg: int) -> bool:
    if tk == 0:
        return deg >= 2
    if tk == 1:
        return deg >= 4
    if tk == 2:
        return deg >= 4
    return deg >= 6


def emit_a1_to_a7_split3_234(
    tk: int, f: int, bw: int, hsym: str, L: int, deg: int, oid: int, is_rows: bool
) -> list[str]:
    assert deg % 3 == 0
    k = deg // 3
    tag = f"{tk}_{f}_{oid}"
    a1_expr = (
        f"buildOrbitInputRowsSM {tk} {f} {bw} {hsym}.rows specL{L} (indFn ind_{f}_{oid})"
        if is_rows else
        f"buildOrbitInputSM {tk} {f} {bw} {hsym}.word specL{L} (indFn ind_{f}_{oid})"
    )
    lines = [
        "set_option maxRecDepth 100000 in",
        "set_option maxHeartbeats 0 in",
        f"noncomputable def cA1_{tag} : CacheVal ({a1_expr}) := by refine ⟨?v, ?c⟩; case c => reduce; rfl",
    ]
    split_specs = [
        ("2", f"evalSqSM specL{L} (tierPrec {tk} 2) cA1_{tag}.val", f"towerA2SM specL{L} {tk} cA1_{tag}.val", "mkTowerA2FromEval"),
        ("3", f"evalMulSML specL{L} (tierPrec {tk} 3) cA1_{tag}.val (trimVecL (tierPrec {tk} 3) cA2_{tag}.val)", f"towerA3SM specL{L} {tk} cA1_{tag}.val cA2_{tag}.val", "mkTowerA3FromEval"),
        ("4", f"evalSqF specL{L} (tierPrec {tk} 4) (trimVecL (tierPrec {tk} 4) cA2_{tag}.val)", f"towerA4 specL{L} {tk} cA2_{tag}.val", "mkTowerA4FromEval"),
    ]
    for p, ev_expr, tw_ty, mk_fn in split_specs:
        lines += [
            "set_option maxRecDepth 100000 in",
            "set_option maxHeartbeats 0 in",
            f"noncomputable def cEv{p}_{tag} : CacheVal ({ev_expr}) := by refine ⟨?v, ?c⟩; case c => reduce; rfl",
            "set_option maxRecDepth 100000 in",
            "set_option maxHeartbeats 0 in",
            f"noncomputable def cI{p}_0_{tag} : CacheVal (interpSliceF specL{L} (tierPrec {tk} {p}) 0 {k} cEv{p}_{tag}.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl",
            "set_option maxRecDepth 100000 in",
            "set_option maxHeartbeats 0 in",
            f"noncomputable def cI{p}_1_{tag} : CacheVal (interpSliceF specL{L} (tierPrec {tk} {p}) {k} {k} cEv{p}_{tag}.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl",
            "set_option maxRecDepth 100000 in",
            "set_option maxHeartbeats 0 in",
            f"noncomputable def cI{p}_2_{tag} : CacheVal (interpSliceF specL{L} (tierPrec {tk} {p}) {2*k} {k} cEv{p}_{tag}.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl",
            f"noncomputable def cA{p}_{tag} : CacheVal ({tw_ty}) := {mk_fn} cEv{p}_{tag} (mkInterp3 (by decide) cI{p}_0_{tag} cI{p}_1_{tag} cI{p}_2_{tag})",
        ]
    lines += [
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
    return lines


def build_v3_orb_files(cert: dict, fixed_helpers: Path) -> tuple[dict[str, str], dict[str, int]]:
    cond_info = g2.build_cond_info(fixed_helpers)
    order_blocks = g2.compute_order_blocks(cert)

    per_row_needed: set[tuple[int, int, int]] = set()
    for q_str, m in cert["moduli"].items():
        q = int(q_str)
        tk = R_TO_TK[m["R"]]
        if m["mode"] != "direct_per_class" and not m.get("uniform_all_8_bands_pass", True):
            for f in range(3, q + 1):
                if q % f == 0 and str(f) in cert["conductors"]:
                    for o in cert["conductors"][str(f)]["orbits"]:
                        key = (tk, f, o["orbit_id"])
                        if key != (2, 3, 0):
                            per_row_needed.add(key)

    stats: dict[str, int] = defaultdict(int)
    orb_files: dict[str, str] = {}

    for bi in range(1, 49):
        mod_nm = f"Orb{bi:02d}"
        orig_txt = (fixed_helpers / f"{mod_nm}.lean").read_text(encoding="utf-8")
        orig_imps = [ln.strip() for ln in orig_txt.splitlines() if ln.startswith("import ")]

        new_imps: list[str] = []
        for imp in orig_imps:
            if imp.endswith(".BaseCDAPI"):
                imp = imp[: -len(".BaseCDAPI")] + ".BaseCDRows"
            if imp not in new_imps:
                new_imps.append(imp)
        if "hist524_9" in orig_txt:
            prim_imp = f"import {OLD_MOD}.BaseCDPrim"
            if prim_imp not in new_imps:
                new_imps.append(prim_imp)
            assert mod_nm in ("Orb38", "Orb39"), f"Unexpected BaseCDPrim usage in {mod_nm}"
        else:
            assert all("BaseCDPrim" not in imp for imp in new_imps), f"Unexpected BaseCDPrim import in {mod_nm}"

        orig_decls = re.findall(r"noncomputable def ((dir|env)Orb_(\d+)_(\d+)_(\d+))", orig_txt)
        ordered_keys: list[tuple[int, int, int]] = []
        key_kinds: dict[tuple[int, int, int], list[str]] = defaultdict(list)
        for full, kind, tk_s, f_s, oid_s in orig_decls:
            key = (int(tk_s), int(f_s), int(oid_s))
            if key not in key_kinds:
                ordered_keys.append(key)
            key_kinds[key].append(kind)

        lines: list[str] = list(new_imps)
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
                lines.extend(g2.emit_quads_sm(tk, f, bw, hsym, L, deg, oid, False, use_pairs))
                lines.append(f"noncomputable def dirOrb_{tag} : DirectOrbit {tk} :=")
                lines.append(
                    f"  mkDirectOrbitC {hsym} (by decide) (by decide) specL{L} valid_L{L} {L} "
                    f"(indFn ind_{f}_{oid}) (by decide +kernel) cQ_{tag}"
                )
                stats["direct_pair" if use_pairs else "direct_single"] += 1

            if "env" in kinds:
                th_entry = cert["orbit_thetas"][f"{f}:{oid}:{R}"]
                if "dir" in kinds:
                    th_u = g2.fmt_int_list(th_entry["theta_uniform"])
                    lines.append("set_option maxRecDepth 100000 in")
                    lines.append("set_option maxHeartbeats 0 in")
                    lines.append(f"noncomputable def envOrb_{tag} : EnvOrbit {tk} :=")
                    lines.append(
                        f"  mkEnvOrbitUniformOfDirect (by decide) dirOrb_{tag} rowsL{L} {th_u} (by decide +kernel)"
                    )
                    stats["env_of_direct"] += 1
                elif key in per_row_needed:
                    assert not is_rows
                    th_rows = g2.fmt_rows(th_entry["theta_by_row"])
                    if deg >= 4:
                        lines.extend(g2.emit_a1_to_a7(tk, f, bw, hsym, L, oid, False))
                        lines.append(
                            f"noncomputable def tw_{tag} : Tower7SM := "
                            f"⟨cA1_{tag}.val, cA2_{tag}.val, cA3_{tag}.val, cA4_{tag}.val, "
                            f"cA5_{tag}.val, cA6_{tag}.val, cA7_{tag}.val⟩"
                        )
                        lines.append("set_option maxRecDepth 100000 in")
                        lines.append("set_option maxHeartbeats 0 in")
                        lines.append(f"noncomputable def envOrb_{tag} : EnvOrbit {tk} :=")
                        lines.append(
                            f"  mkEnvOrbitFromTwMod {hsym} (by decide) (by decide) specL{L} valid_L{L} {L} "
                            f"(indFn ind_{f}_{oid}) (by decide +kernel)"
                        )
                        lines.append(f"    cA1_{tag} cA2_{tag} cA3_{tag} cA4_{tag} cA5_{tag} cA6_{tag} cA7_{tag}")
                        lines.append(f"    rowsL{L} {th_rows} tw_{tag} rfl (by decide +kernel)")
                        stats["per_row_tw_mod"] += 1
                    else:
                        lines.append("set_option maxRecDepth 100000 in")
                        lines.append("set_option maxHeartbeats 0 in")
                        lines.append(f"noncomputable def envOrb_{tag} : EnvOrbit {tk} :=")
                        lines.append(
                            f"  mkEnvOrbitMod {hsym} (by decide) (by decide) specL{L} valid_L{L} {L} "
                            f"(indFn ind_{f}_{oid}) (by decide +kernel)"
                        )
                        lines.append(f"    rowsL{L} {th_rows} (by decide +kernel)")
                        stats["per_row_pure_mod"] += 1
                else:
                    th_u = g2.fmt_int_list(th_entry["theta_uniform"])
                    comps = order_blocks.get(L, [])
                    if not should_use_tw_uniform(tk, deg):
                        mk_fn = "mkEnvOrbitUniformRowsMod" if is_rows else "mkEnvOrbitUniformMod"
                        lines.append("set_option maxRecDepth 100000 in")
                        lines.append("set_option maxHeartbeats 0 in")
                        lines.append(f"noncomputable def envOrb_{tag} : EnvOrbit {tk} :=")
                        lines.append(
                            f"  {mk_fn} {hsym} (by decide) (by decide) specL{L} valid_L{L} {L} "
                            f"(indFn ind_{f}_{oid}) (by decide +kernel)"
                        )
                        lines.append(f"    rowsL{L} {th_u} (by decide +kernel)")
                        stats["uni_pure_mod"] += 1
                    elif len(comps) > 1:
                        blks = g2.pack_blocks(comps, MAX_BLK_PACK[tk]) or comps
                        if deg == 18:
                            lines.extend(emit_a1_to_a7_split3_234(tk, f, bw, hsym, L, deg, oid, is_rows))
                            stats["uni_split3_blocks_mod"] += 1
                        else:
                            lines.extend(g2.emit_a1_to_a7(tk, f, bw, hsym, L, oid, is_rows))
                            stats["uni_tw_blocks_mod"] += 1
                        lines.append(
                            f"noncomputable def tw_{tag} : Tower7SM := "
                            f"⟨cA1_{tag}.val, cA2_{tag}.val, cA3_{tag}.val, cA4_{tag}.val, "
                            f"cA5_{tag}.val, cA6_{tag}.val, cA7_{tag}.val⟩"
                        )
                        lines.append(f"def th_{tag} : List ℕ := {th_u}")
                        blk_names: list[str] = []
                        p_names: list[str] = []
                        for idx, (cs, rs) in enumerate(blks):
                            bn = f"blk_{tag}_{idx}"
                            blk_names.append(bn)
                            row_exprs = ", ".join(f"rowsL{L}.getD {ri} []" for ri in rs)
                            lines.append(
                                f"def {bn} : List ℕ × List (List ℤ) := ({g2.fmt_int_list(cs)}, [{row_exprs}])"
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
                                f"private theorem {pn} : checkBlockMod {tk} {deg} (wbsModValOf {tk}) "
                                f"tw_{tag} {bn}.1 {bn}.2 th_{tag} = true := by decide +kernel"
                            )
                            lines.append(
                                f"private def _sync_{tag}_{idx} : PLift (checkBlockMod {tk} {deg} (wbsModValOf {tk}) "
                                f"tw_{tag} {bn}.1 {bn}.2 th_{tag} = true) := ⟨{pn}⟩"
                            )
                        mk_fn = "mkEnvOrbitBlocksRowsMod" if is_rows else "mkEnvOrbitBlocksMod"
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
                    else:
                        lines.extend(g2.emit_a1_to_a7(tk, f, bw, hsym, L, oid, is_rows))
                        lines.append(
                            f"noncomputable def tw_{tag} : Tower7SM := "
                            f"⟨cA1_{tag}.val, cA2_{tag}.val, cA3_{tag}.val, cA4_{tag}.val, "
                            f"cA5_{tag}.val, cA6_{tag}.val, cA7_{tag}.val⟩"
                        )
                        mk_fn = "mkEnvOrbitUniformFromTwRowsMod" if is_rows else "mkEnvOrbitUniformFromTwMod"
                        lines.append("set_option maxRecDepth 100000 in")
                        lines.append("set_option maxHeartbeats 0 in")
                        lines.append(f"noncomputable def envOrb_{tag} : EnvOrbit {tk} :=")
                        lines.append(
                            f"  {mk_fn} {hsym} (by decide) (by decide) specL{L} valid_L{L} {L} "
                            f"(indFn ind_{f}_{oid}) (by decide +kernel)"
                        )
                        lines.append(
                            f"    cA1_{tag} cA2_{tag} cA3_{tag} cA4_{tag} cA5_{tag} cA6_{tag} cA7_{tag}"
                        )
                        lines.append(f"    rowsL{L} {th_u} tw_{tag} rfl (by decide +kernel)")
                        stats["uni_tw_mod"] += 1

        lines.append("end Task4791Bundle")
        out_txt = "\n".join(lines) + "\n"

        new_decls = re.findall(r"noncomputable def ((?:dir|env)Orb_\d+_\d+_\d+)", out_txt)
        orig_names = [d[0] for d in orig_decls]
        assert new_decls == orig_names, f"{mod_nm} decl mismatch: {new_decls} vs {orig_names}"
        orb_files[f"{mod_nm}.lean"] = out_txt

    return orb_files, dict(stats)


def build_v3_mod_files(fixed_helpers: Path) -> dict[str, str]:
    mod_files: dict[str, str] = {}
    old_imp = f"import {OLD_MOD}.BaseCDAPI"
    new_imp = f"import {OLD_MOD}.BaseCDModAPI"
    for i in range(1, 16):
        nm = f"Mod{i:02d}.lean"
        txt = (fixed_helpers / nm).read_text(encoding="utf-8")
        assert old_imp in txt, f"Missing {old_imp} in {nm}"
        new_txt = txt.replace(old_imp, new_imp, 1)
        assert new_txt.replace(new_imp, old_imp, 1) == txt
        mod_files[nm] = new_txt
    return mod_files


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

    orb_files, stats = build_v3_orb_files(cert, fixed_helpers)
    mod_files = build_v3_mod_files(fixed_helpers)

    files_4791: dict[str, bytes] = {
        "lean/Conjectures/Cuts/Task4791bc7b846a11d507c88136.lean": fixed_entry.read_bytes()
    }
    untouched_count = 1  # entry theorem
    for p in sorted(fixed_helpers.glob("*.lean")):
        rel = f"lean/Conjectures/Cuts/Task4791bc7b846a11d507c88136/{p.name}"
        if p.name in MODIFIED_BASES:
            raw = (V3_SRC_HELPERS / p.name).read_bytes()
        elif p.name in orb_files:
            raw = orb_files[p.name].encode("utf-8")
        elif p.name in mod_files:
            raw = mod_files[p.name].encode("utf-8")
        else:
            raw = p.read_bytes()
            untouched_count += 1
        files_4791[rel] = raw

    for added in sorted(ADDED_BASES):
        rel = f"lean/Conjectures/Cuts/Task4791bc7b846a11d507c88136/{added}"
        files_4791[rel] = (V3_SRC_HELPERS / added).read_bytes()

    assert len(files_4791) == 128, f"Expected 128 files, got {len(files_4791)}"
    assert untouched_count == 61, f"Expected 61 untouched (15 Mods have 1-line BaseCDModAPI import), got {untouched_count}"

    # Verify all 61 untouched upstream files are byte-for-byte identical to FIXED_BUNDLE
    for rel, raw in files_4791.items():
        nm = rel.split("/")[-1]
        if nm not in MODIFIED_BASES and nm not in ADDED_BASES and nm not in orb_files and nm not in mod_files:
            orig = (FIXED_BUNDLE / rel).read_bytes()
            assert raw == orig, f"Upstream file modified: {rel}"

    # Count cP / cR / cA / PLift stats across all 48 Orbs
    tot_cP = sum(len(re.findall(r"noncomputable def cP\d+_", t)) for t in orb_files.values())
    tot_cR = sum(len(re.findall(r"noncomputable def cR\d+_", t)) for t in orb_files.values())
    tot_cA = sum(len(re.findall(r"noncomputable def cA1_", t)) for t in orb_files.values())
    tot_plift = sum(len(re.findall(r"private def _sync_", t)) for t in orb_files.values())
    tot_pthm = sum(len(re.findall(r"private theorem p_", t)) for t in orb_files.values())
    assert tot_plift == tot_pthm, f"PLift barrier mismatch: {tot_plift} vs {tot_pthm}"

    # Verify zero BaseCDPrim in non-Orb38/39 Orbs
    prim_orbs = sorted(nm for nm, t in orb_files.items() if "BaseCDPrim" in t)
    assert prim_orbs == ["Orb38.lean", "Orb39.lean"], f"Unexpected BaseCDPrim orbs: {prim_orbs}"

    # Stage 6e0f1bf5 bundle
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
        OPT_V3 / "bundle_4791bc7b",
        files_4791,
        "lean/Conjectures/Cuts/Task4791bc7b846a11d507c88136.lean",
        FROZEN_4791,
    )
    r6e0f = stage_and_validate(
        OPT_V3 / "bundle_6e0f1bf5",
        files_6e0f,
        "lean/Conjectures/Cuts/Task6e0f1bf5168b5b9e6f14218d.lean",
        FROZEN_6E0F,
    )

    # Also copy generated Mod01..15 and Orb01..48 into scratch/opt_v3/src for Unit 3 compilation!
    for nm, txt in {**orb_files, **mod_files}.items():
        (V3_SRC_HELPERS / nm).write_text(txt, encoding="utf-8")
    (OPT_V3 / "src" / "Conjectures" / "Cuts" / "Task4791bc7b846a11d507c88136.lean").write_bytes(
        fixed_entry.read_bytes()
    )

    out = {
        "stats": stats,
        "orb_cache_counts": {
            "cA1": tot_cA,
            "cP_direct_only": tot_cP,
            "cR_direct_only": tot_cR,
            "private_theorems": tot_pthm,
            "plift_barriers": tot_plift,
            "prim_orbs": prim_orbs,
            "untouched_upstream_files": untouched_count,
        },
        "bundle_4791bc7b": r4791,
        "bundle_6e0f1bf5": r6e0f,
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
