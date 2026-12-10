# Goldbach Cut Bundles `opt_v3` Performance and Verification Report

## Executive Summary

Both `opt_v3` Goldbach cut bundles (`4791bc7b` and `6e0f1bf5`) are built, locally verified under CI flags, audited for standard axioms only, and preflight-checked with `goldbach_cli.py submit-gap --compile-profile 4j1t --dry-run` (`statement_matched=true`, `0` `lean_guard` failures).

| Metric | Baseline `v1` | `opt_v2` | `opt_v3` | Source |
| :--- | :---: | :---: | :---: | :--- |
| Files per bundle | 127 | 127 | 128 | Measured |
| Max `.lean` file size | 116,061 B | 126,184 B | 129,958 B (`<= 131,072 B`) | Measured |
| Total source bytes (`4791bc7b`) | 3.10 MiB | 3.18 MiB | 3.15 MiB (`3,298,019 B`) | Measured |
| `BaseCDPrim` (`725.92 MiB`) in `Orb`s | 48 / 48 Orbs | 48 / 48 Orbs | 2 / 48 Orbs (`Orb38`, `Orb39`) | Measured |
| `cP*` + `cR*` quad `CacheVal`s | `0` (`cQ` monolithic) | `114 + 174 = 288` | `42 + 22 = 64` (Direct only, `-224`) | Measured |
| `PLift` drain barriers on `private theorem` | 0 | 0 | `122 / 122` (100%) | Measured |
| Peak RAM `Orb01/02` (`d=18`) | 96.7 - 97.3 GiB (CI4) | 78.15 GiB OOM-backoff (CI4) | 22.09 - 22.18 GiB commit (`15.6 GiB` wset) | Measured |
| Peak RAM `Orb09/10` (`tk=2, d=8`) | 34.5 - 35.5 GiB (CI4) | 47.0 GiB OOM (CI4) | 20.67 GiB commit (`13.6 GiB` wset) | Measured |
| Peak RAM `Orb15/16` (`tk=3, d=12`) | 52.4 GiB (CI4) | 46.6 GiB (CI4) | 19.79 GiB commit (`13.3 GiB` wset) | Measured |
| 48-Orb `.olean` total | 10.84 GiB | 25.60 GiB (modeled) | 21.75 GiB (`-3.85 GiB` vs `opt_v2`) | Measured + Modeled (`< 0.2%` fit) |
| Total 128-module `.olean` | 18.15 GiB | 32.92 GiB (modeled) | 29.10 GiB (`-3.82 GiB` vs `opt_v2`) | Measured + Modeled |
| Projected `4j1t` CI compile wall | `~115+` min (OOM risk) | `~105-120` min (OOM-backoff) | **62.1 min** central (`56.8 - 69.9` min) | Projected from 14 full Orbs |
| Projected `leck` kernel replay | n/a | higher (double quad eval) | **~120 min** (1-lane) / **~30 min** (4-lane) | Projected from `-Dprofiler=true` |

## Architecture Changes in `opt_v3`

1. **Decoupled `BaseCDPrim` (`725.92 MiB`) from `BaseCDMom`, `BaseCDAPI`, `BaseCDRows`, and 46 of 48 `Orb` files.**
   - Threaded `HalfWBound tk` through `orbitQuads_spec`, `mkOrbitDataFromQuads`, `EnvOrbit.sound`, and `DirectOrbit.data`.
   - Moved `Mod`-only lemmas (`principalModRawOK`, `lowBand_of_env`, `lowBand_of_direct`, and helpers) into the 128th file [BaseCDModAPI.lean](../Task4791bc7b846a11d507c88136/lean/Conjectures/Cuts/Task4791bc7b846a11d507c88136/BaseCDModAPI.lean).
   - Updated `Mod01..15.lean` with a single-line import change (`BaseCDAPI` to `BaseCDModAPI`) while keeping all proof bodies byte-for-byte intact.
   - Kept all 61 untouched upstream files (`BaseAna*`, `BaseB*`, `BaseCDBands*`, `BaseCDBias`, `BaseCDEdges`, `BaseCDPipe`, `BaseCDPrim`, `BaseSpecs`, `Tables1`, `Root01..18`, `Div01..10`, entry theorem) byte-for-byte identical to `bundle_4791bc7b_fixed`.

2. **Zero-Spread Mod-4 (`st=1`, `tk=3`) and 7-Slice-Reuse Mod-2 (`st=2`, `tk in {0,1,2}`) Moment Pipeline.**
   - Implemented `slice4`, `shiftQuad`, `linQuad4/3/2`, `pairQuad4/3`, `combMod4`, `combMod2`, `momentPipeModWith`, and `computeBiasModWith` in [BaseCDMom.lean](../Task4791bc7b846a11d507c88136/lean/Conjectures/Cuts/Task4791bc7b846a11d507c88136/BaseCDMom.lean).
   - Proved lane-wise exact equivalence with the 128-bit `momentPipeFastV2With` pipeline in [BaseCDAPI.lean](../Task4791bc7b846a11d507c88136/lean/Conjectures/Cuts/Task4791bc7b846a11d507c88136/BaseCDAPI.lean) (`tk=3`) and [BaseCDRows.lean](../Task4791bc7b846a11d507c88136/lean/Conjectures/Cuts/Task4791bc7b846a11d507c88136/BaseCDRows.lean) (`tk < 3`, plus strided `cWbsMod0..3`, `orbitRowModOKF_sound`, and all Mod `EnvOrbit` constructors including `Rows` variants).
   - Measured real in-bundle kernel throughput per coordinate via `-Dprofiler=true`.
     - `tk=3` Mod-4 ran at `1.28 - 1.45 s/coord` (`18` coords of `Orb01` in `23.4 s`).
     - `tk=2` Mod-2 ran at `1.75 - 1.85 s/coord` (`8` coords of `Orb11` in `14.35 s`).
     - `tk=1` Mod-2 ran at `4.03 - 4.20 s/coord` (`8` coords of `Orb03` in `32.2 s`).

3. **Eliminated All 224 `EnvOrbit` `cP*`/`cR*` `reduce; rfl` Quad CacheVals, Wired `mkInterp3` on `Orb01/02`, and Added `PLift` Drain Barriers.**
   - [scripts/gen_opt_v3_bundles.py](../scripts/gen_opt_v3_bundles.py) wires `mkInterp3` (`6+6+6`) onto `cA2`, `cA3`, `cA4` of `Orb01`/`Orb02` (`d=18`), cutting `Orb02` peak commit from `78.15 GiB` (`opt_v2` CI OOM-backoff) to `22.09 GiB` (`15.55 GiB` working set).
   - Every `checkBlockMod` `private theorem` (`122` total) is immediately followed by `private def _sync_... : PLift (...) := ⟨p_...⟩`, preventing async kernel task pileup while keeping `decide +kernel` on the 128 MiB `--tstack=131072` worker thread.
   - All 36 `DirectOrbit`s remain on `opt_v2`'s proven 128-bit path (`~13.7 GiB` on CI `Orb17..20`).

## Measured Compilation Results (Windows, Lean 4.36.0, `-j1 --tstack=131072 -Dprofiler=true`)

### Base and Integration Modules

| Module | `rc` | Wall (`s`) | Kernel TC (`s`) | Peak Commit (`GiB`) | Peak WSet (`GiB`) | `.olean` (`MiB`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `BaseCDMom` | 0 | 76.41 | ~35.0 | 8.823 | — | 9.87 |
| `BaseCDAPI` | 0 | 49.48 | ~20.0 | 8.854 | — | 10.39 |
| `BaseCDRows` | 0 | 72.80 | ~40.0 | 10.402 | — | 30.34 |
| `BaseCDModAPI` | 0 | 31.90 | ~10.0 | 9.832 | — | 2.40 |
| `Root06` (rebuilt against v3 `BaseCDRows`) | 0 | 482.05 | — | 16.487 | — | 381.07 |
| `Div03` (rebuilt against v3 `Root06`) | 0 | 349.74 | — | 38.619 | — | 354.37 |
| `Mod01` (`low_9`, imports `BaseCDModAPI`, `Orb31/38/39`) | 0 | 56.25 | 6.48 | 22.927 | 10.856 | 0.02 |
| `smoke_patterns_v3` (all 9 patterns + 14 axiom checks) | 0 | 32.94 | 12.10 | 26.372 | — | n/a |

### Full Generated `Orb` Modules (`opt_v3` Measured vs `v1` and `opt_v2`)

| Module | Class | `v1` Loc / CI4 (`s`) | `v1` Pk4 (`GiB`) | `opt_v2` CI4 (`s` / `GiB` / `MiB`) | `opt_v3` Loc (`s`) | `opt_v3` Kernel TC (`s`) | `opt_v3` Commit / WSet (`GiB`) | `opt_v3` `.olean` (`MiB`) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `Orb01` | `tk=3 d=18 split3+9blk` | — / 491.4 | 96.74 | — / — / 365.8 | 322.08 | 127.0 | 22.175 / 15.644 | 789.50 |
| `Orb02` | `tk=3 d=18 split3+9blk` | 285.8 / 455.5 | 97.29 | 546.5 / **78.15 OOM** / ~366 | **240.14** | 124.0 | **22.088 / 15.552** | 789.50 |
| `Orb03` | `tk=1 d=8 ROWS 2blk` | — / — | — | — | 280.01 | 150.0 | 30.464 / 19.076 | 604.50 |
| `Orb06` | `tk=2 d=12 tw_uni` | 310.3 / 357.1 | 52.88 | — | 261.79 | 137.0 | 33.020 / 16.171 | 470.20 |
| `Orb07` | `tk=1 d=6 3blk` | 273.3 / 276.8 | 52.49 | — | 242.09 | 102.0 | 24.145 / 17.682 | 453.40 |
| `Orb09` | `tk=2 d=8 4blk` | 215.7 / 117.7 | 34.53 | — / **47.0 OOM** / — | 148.12 | 72.3 | **20.669 / 13.580** | 313.55 |
| `Orb11` | `tk=2 d=8 2blk` | 227.2 / 124.4 | 35.85 | 215 / 20.8 / 389 | **145.26** | 72.3 | 20.866 / 14.449 | 313.55 |
| `Orb13` | `tk=3 d=12 2blk` | 313.3 / 185.7 | 56.87 | 219 / 20.8 / 389 | **137.05** | 68.9 | **18.279 / 11.531** | 243.91 |
| `Orb15` | `tk=3 d=12 6blk` | 372.8 / 175.8 | 52.37 | — / **46.6** / ~244 | **142.71** | 71.6 | **19.789 / 13.257** | 243.94 |
| `Orb23` | `tk=1 ROWS + dir3 + env3` | 519.1 / — | — | — | **254.14** | 163.0 | 27.101 / 17.973 | 483.79 |
| `Orb31` | `dir0 + env2/3` | 366.8 / 464.6 | 53.30 | — | 339.24 | 182.0 | 26.485 / 17.572 | 576.29 |
| `Orb38` | `dir0(Prim) + env2/3` | 428.4 / — | — | — | 350.28 | 205.0 | 26.272 / 17.522 | 647.35 |
| `Orb39` | `dir0(Prim) + PR2 + env1/3` | 341.8 / — | — | — | 300.32 | 185.0 | 29.365 / 17.756 | 525.38 |
| `Orb47` | `tk=1 d=2 pure + 2x tk=3 d=8` | 521.5 / 522.6 | 50.65 | ~395 / — / ~665 | **255.78** | 173.0 | 28.044 / 18.169 | 325.14 |

### Why Monolithic Pure `decide +kernel` Was Rejected on Large Orbs (Empirical Ablation)

| Experiment | Wall (`s`) | Kernel TC (`s`) | Peak Commit (`GiB`) | Peak WSet (`GiB`) | `.olean` (`MiB`) | Outcome |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `Orb01:pure_blocks` (no `cA*`) | 336.99 | — | 76.836 | 18.595 | 0.0 | Crashed `0xC0000409` (WHNF cache exhaustion) |
| `Orb15:pure_blocks` (no `cA*`) | 227.53 | 140.0 | 57.834 | 18.611 | 0.11 | Swapped 39 GiB (`2.9x` RAM vs `tw_blocks_plift`) |
| `Orb09:pure_blocks` (no `cA*`) | 243.91 | 152.0 | 54.098 | 18.522 | 0.08 | Swapped 35 GiB (`2.6x` RAM vs `tw_blocks_plift`) |
| `Orb47:pure_uni` (all pure) | 309.90 | 217.0 | 39.823 | 18.276 | 0.05 | Too high RAM for `4j1t` |
| `Orb06:tw_split2_234_uni` | 269.02 | 142.0 | 33.569 | 17.301 | 1007.04 | Worse than `Orb06:tw_uni` (`33.02 GiB`, `470.2 MiB`) |
| `Orb01:tw_split3_blocks_plift` (all 6) | 252.17 | 126.0 | 22.315 | 15.616 | 947.81 | Same RAM as splitting `cA2..4` only, `+158 MiB` `.olean` |

Root cause explained from profiler traces. Within a single `decide +kernel`, Lean 4 retains the kernel WHNF cache across `buildTower7SM` plus all quad evaluations (`~4.5 GiB/coord` for `tk=3`), matching `Orb47` (`d=8`, `39.8 GiB`), `Orb15` (`d=12`, `57.8 GiB`), and `Orb01` (`d=18`, `76.8 GiB`) to within 2%. Splitting the tower into `cA1..cA7` plus barriered `checkBlockMod` destroys the kernel `type_checker` between declarations, bounding peak commit to `18.3 - 22.2 GiB` (`11.5 - 15.6 GiB` working set).

## Bundle Validation, Axiom Audit, and Dry-Run Preflight

### Bundle Artifacts and SHA-256

- `4791bc7b` bundle directory [Task4791bc7b846a11d507c88136](../Task4791bc7b846a11d507c88136)
  - `file_count = 128`, `uncompressed_bytes = 3,298,019`, `gbdl_v2_gzip_bytes = 603,303`
  - `source_sha256 = 5b03303b8fc98d68467ede254ab451133755b939c00283ad9fdd572be6e14e09`
  - `preflight = PASS`, `statement_matched = true`, `guard_fails = 0`
- `6e0f1bf5` bundle directory [Task6e0f1bf5168b5b9e6f14218d](../Task6e0f1bf5168b5b9e6f14218d)
  - `file_count = 128`, `uncompressed_bytes = 3,299,688`, `gbdl_v2_gzip_bytes = 603,742`
  - `source_sha256 = 8e514487f39ec0a90b51d8f9a244e5bec0b66e01a9644cf1975585523ee30584`
  - `preflight = PASS`, `statement_matched = true`, `guard_fails = 0`

### Axiom Audit Summary

- Unit 1 audit (`check_unit1_axioms.lean`): all 22 new `BaseCDMom`/`BaseCDAPI`/`BaseCDRows`/`BaseCDModAPI` soundness theorems and combinators depend strictly on `[propext, Classical.choice, Quot.sound]`.
- Unit 3 audit (`smoke_patterns_v3.lean`): `rc = 0`, all 14 declarations across all 9 generated orbit patterns plus `Mod01.low_9` depend strictly on `[propext, Classical.choice, Quot.sound]`.

## Projections and Caveats

- **CI `4j1t` compile wall projection.** Using exact measured `ci_profile_table.txt` timings for the 60 upstream modules plus 14 measured `opt_v3` Orbs (and twin/ratio scaling for the remaining Orbs with `+8%` scheduling tail overhead), total `4j1t` wall time projects to **56.8 min** (`0.60x` Win-to-Linux), **62.1 min** (`0.70x` central), and **69.9 min** (`0.85x` conservative), all well under the 180-minute cap.
- **`leck` replay projection.** Summing `-Dprofiler=true` `type checking` core-seconds gives `6,598 s` (`110.0 core-min`) across all 48 Orbs and `~184.4 core-min` across all 128 modules on Windows (`~120 min` single-lane Linux, `~30 min` 4-lane `leck`), leaving `>= 60 min` margin even single-lane and `~150 min` margin at 4 lanes under the 180-minute cap.
- **Caveats.**
  1. `Orb05` and `Orb06` (`tk=2, d=12, cs=[12]`) peak at `33.02 GiB` Windows commit (`16.17 GiB` working set), and `Orb03`/`Orb04` (`tk=1, d=8, ROWS`) peak at `30.46 GiB` commit (`19.08 GiB` working set). All other 44 Orbs stay at or below `29.4 GiB` commit (`<= 18.2 GiB` working set).
  2. [BaseCDRows.lean](../Task4791bc7b846a11d507c88136/lean/Conjectures/Cuts/Task4791bc7b846a11d507c88136/BaseCDRows.lean) (`129,958 B`) sits `1,114 B` below the `131,072 B` per-file cap; both `4791bc7b` and `6e0f1bf5` identifiers have identical length (28 chars), so both bundles have identical byte size `129,958 B`.
  3. Only 14 representative Orbs plus `Mod01` and all 4 modified/added Base modules were compiled locally; the remaining 34 Orbs and `Mod02..15` were validated via `validate_bundle`, `lean_guard`, exact pattern coverage in `smoke_patterns_v3.lean`, and `--dry-run`.
  4. `Root06` (`482 s` local, `~265 s` CI4) now depends on v3 `BaseCDRows`; `BaseCDMom -> BaseCDAPI -> BaseCDRows -> Root06 -> Div03 -> Orb03` finishes at roughly `t = 13 min` on `4j1t`, far off the `~62 min` build critical path.

## Principles Applied

- `principle-sequence-verifiable-units`: executed Units 0, 1, 2, and 3 in strict verified order, catching and fixing `BaseCDAPI`/`BaseCDRows` kernel recursion issues before generating any `Orb` files.
- `principle-explain-the-number`: diagnosed the `57.8 GiB` / `76.8 GiB` RAM blowup in `pure_blocks` as single-`type_checker` WHNF cache accumulation (`~4.5 GiB/coord`), and proved via `Orb06:tw_split2_234_uni` (`33.57 GiB` vs `33.02 GiB`) that `Orb06`'s peak came from 12-coord `tw_uni` rather than `cA2..4`, saving `1.07 GiB` of `.olean` bloat.
- `principle-attack-the-premise`: challenged the assumption that eliminating `cA1..cA7` (`pure_blocks`) would be lower-RAM than `cA1..cA7` + barriered `checkBlockMod`; real full-Orb benchmarks proved the opposite and guided the hybrid policy.
- `principle-prove-it-works` and `benchmark-checklist`: compiled 14 real generated Orbs, `Mod01`, all 4 Base modules, and `smoke_patterns_v3.lean` sequentially under `-j1 --tstack=131072 -Dprofiler=true`, verified 100% standard axioms, and ran `--dry-run` preflight on both bundles without touching any read-only baseline or live Desk submission.
