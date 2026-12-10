# Goldbach High-Score Verified Proofs Dissection & `opt_v4` 10x-100x Redesign Report

## 1. Executive Verdict

All 30 multi-file verified Cut proofs in `CGandGameEngineLearner/goldbach-proofs` (`CGandGameEngineLearner/goldbach-proofs/lean/Conjectures/Cuts/`) were audited across three parallel `research` subagents and compared directly against our `opt_v3` CI v4 telemetry ([ci-v4-telemetry-summary.md](./ci-v4-telemetry-summary.md), which timed out at `106/128` on `4791bc7b` and `107/128` on `6e0f1bf5` after 180 min).

**Core finding (`principle-attack-the-premise`, source and log verified):**
1. **Zero `CacheVal` across all 30 merged multi-file Cuts.** Our `opt_v3` serialized `1,723` `CacheVal` definitions (`916` in `Orb*`, `599` in `Root*`) via `reduce; rfl`, writing **`29 GiB` of `.olean`s** (`400` to `790 MiB` per `Orb`, `725.9 MiB` in `BaseCDPrim`, `381.1 MiB` in `Root06`). That single design premise caused **`71` to `80.4 s` pure `import` latency** per `Orb`, doubled CPU via `MetaM.reduce` + kernel `rfl` (`101s` interpretation + `127s` kernel TC on `Orb01`), blew per-process RAM to `35` to `64 GiB`, and triggered `5` to `7` `OOM-BACKOFF` retries plus `2.0x` zram thrashing slowdown on `4j1t`.
2. **Immediate scope elimination on `6e0f1bf5` (`psi`, `5,643` pts).** Already-merged `main` theorems `Task0ad539d62a93ecfbfe274a9d`, `Task1e6f865cb896baafce502f88`, `Taskce118ba595c8acdefcfb4802`, and `Task6a9f17c7684bbd0ea37dee19` completely prove **12 of the 26 odd composite moduli** (`9, 15, 21, 25, 27, 33, 35, 39, 45, 49, 51, 105`) AND **all `x > 10^13`**. Only **14 moduli** (`55, 57, 63, 65, 69, 75, 77, 81, 85, 87, 91, 93, 95, 99`) remain on `[10^12, 8.60e12..9.07e12]`, AND `Task0ad539d6`'s `SharedBand` (`Q9Hist`, `Q25Hist`, `Q49Hist`) + `Task1e6f865c/Analytic.lean` (`FourPole2`, valid for all `3 <= d <= 99`) are directly reusable.
3. **10x to 100x reduction path for BOTH `6e0f1bf5` and `4791bc7b`.** Combining `Task1e6f865c`'s `C_2 x C_m` (generalized to `C_r x C_m` + radix-3 `q=81`), `stride = 4`, `conv => rhs; whnf` / `decide +kernel` bare-`Nat` streaming (`JointClassGate2`, `cubicTest2`), `Taskce118ba5`'s Good-Thomas CRT FFT + 240-bit SWAR, `Task526c9b49`'s progressive coarsening + `cond prev.isEmpty []` GC barriers, and `Taska31d`'s `forceNat` + `PLift` eliminates `CacheVal`, cuts `.olean` by `>100x` (`29 GiB` to `< 150 MiB`), cuts peak RAM by `5x-10x` (`35-64 GiB` to `< 6-8 GiB`, zero zram thrashing on `4j1t`), and cuts total CI v4 compile time from `~195 min` to **`15-25 min` (`6e0f1bf5`)** and **`30-45 min` (`4791bc7b`)**.

---

## 2. Comparative Matrix of Typical High-Score Verified Proofs

### A. Same-Scale `x >= 10^12` Verified Champions vs `opt_v3`

| Metric | `Task1e6f865c` (`3..51` non-PP, `psi`) | `Task0ad539d6` (`9,25,27,49`, `psi`) | `Task526c9b49` (`2^k <= 64`, `theta`) | `Taskce118ba5` (`q=105`, `psi`) | `opt_v3` `Task4791bc7b` (`9..105`, `theta`) |
|---|---|---|---|---|---|
| **Files (total)** | `65` | `64` | `127` | **`1`** | `128` |
| **Total source** | **`1.88 MiB`** | `4.73 MiB` | `4.51 MiB` | **`0.93 MiB`** | `3.14 MiB` |
| **`CacheVal` count** | **`0`** | **`0`** | **`0`** | **`0`** | **`1,723`** |
| **`reduce; rfl` count** | **`0`** (`whnf=3,344`) | `5,530` (bare `Nat`) | `1,029` | `0` | `1,842` (polymorphic `List Nat`) |
| **`decide +kernel`** | `680` | `4,861` | `384` | pure SWAR | `1,321` |
| **Wheel / `B` / `k`** | `43`-wheel, `10^9`, `k=1..7` | `43`-wheel, `10^9`, `k=1..7` | `37`-wheel, `5e8`, `k=1..8` | `q=105` CRT | `47`-rough (`wheel43`), `10^9`, `k=1..7` |
| **Numeric `x` cutoff** | `9.00e12` | `9.04e12..9.43e12` | `11.9e12..13.6e12` | `2.90e13` | `10.0e12..11.2e12` |
| **Grid `stride` & `cc`** | `stride=4`, `72k..288k` | `stride=4`, `72k..294k` | `ws in {8,16}`, `81k..684k` | 2,048-lane SIMD | `stride in {1,2}`, `155k..633k` |
| **Group algebra** | `C_2 x C_m`, `phi(d) <= 8` (`<=15` pts) | Cyclic `C_{phi}`, `phi(d) <= 12` | `C_2 x C_{2^k}` WHT + Negacyclic | `C_2xC_2xC_4xC_3` Good-Thomas FFT | Conductor orbits, `phi(d) <= 18` (`35` pts, `6.5e64` matrix) |

### B. Verified `10^10..10^11` Pure-Kernel & Odd-Composite Champions

| Upstream Task | Scope | Files / Source | Key Counts | Core Technique |
|---|---|---|---|---|
| `Taska31d1c02` | Odd prime `3..105` | `61` / `5.43 MiB` | `CacheVal=0`, `reduce=0`, `dk=322`, `PLift=167`, `Nat.pow=218` | Linnik `k<=3`, 2-shard parallel `Rough` checkpoints (`deltaStateCop`, `rough_join_eq`), `forceNat` in-kernel recompute, SWAR XOR butterflies |
| `Task08dc0ebd` | Odd comp `3..105` | `62` / `4.40 MiB` | `CacheVal=0`, `conv => = 6660`, `packTree=27`, `packWin=37` | Shared `Hist16/BankA..E` 256-leaf `BankTree`, early `unpackWin` (64 rows -> 4x24-bit moments), `O08DHalf` Klein-4/Walsh (`63..99`), `qi/qw/q5/q9Ops` (`55,57,75,95,105`) |
| `Taskf260ade7` | Odd prime `3..52` | `64` / `2.34 MiB` | `CacheVal=0`, `dk=699`, `PLift=699`, `Nat.pow=199` | `W9` wheel, `WheelCert.certRange` 3-op zero-carry guard, 8-row `buildFineH1Slab_eq`, `summarizeTail_butterfly`, `GroupRing` `mulNT`/`sqNT` |
| `Task3b988bfb` | Odd `3..105` | `106` / `5.99 MiB` | `CacheVal=0`, `PLift=265`, `conv => = 6660` | Hybrid router importing `Taska31d` + `A524/` + `T08/` |
| `Taska27ac046` | Even `4\|q<=105` | `64` / `6.05 MiB` | `CacheVal=0`, `packTree=47`, `packWin=37` | `CoreEval1..5` + `Hist16/17` + 2-adic `q8Ops`/`q16Ops` |
| `Task10797a62` | `68 <= q <= 105`, `>=8e9` | `43` / `2.75 MiB` | `CacheVal=0` | `foldCellFast` (`% (2^(8q) - 1)` cyclic wrap), `M3SplitCyclic` 2D Kronecker, shared sparse buckets |
| `Task847f14d5` & `Task69c32d27` | Global `psi`/`theta` `>=10^12` | `51`/`54` / `1.85 MiB` | `CacheVal=0` | `Exec2Coarse` (`cbin = bin/4`), `PsiSubThetaTight` (`0.988 sqrt x <= psi - theta <= 1.023 sqrt x`), zero raw coarse chunks in `.olean` |

---

## 3. Top 10 Engineering Mechanisms Explaining the 10x-100x Gap

1. **Eliminate `CacheVal` (`reduce; rfl` on `List Nat`) completely.**
   - `opt_v3` writes `cA1..7`, `cEv2..4` (`35` words each!), `cI2..4`, and `Root*` slices into `.olean` (`29 GiB` total), causing `71-80.4s` pure import latency and `>80 GiB` baseline RSS.
   - Replace with `Task1e6f865c`'s `private noncomputable def ... : {v : Nat // v = ...} := by refine ⟨?v, ?c⟩; case c => conv => rhs; whnf` (on single-`Nat` packed layers `box2..7`) OR `Taska31d`'s `noncomputable def` + `forceNat` + `PLift (... = true) := ⟨by decide +kernel⟩` (zero `.olean` literals).
2. **Import already-merged upstream Cuts & shared sieve histograms (`Task0ad539d6` + `Task1e6f865c` + `Task6a9f17c7`).**
   - For `6e0f1bf5`: eliminates `12/26` moduli + `x > 10^13` + ALL sieving (`Q9Hist`, `Q25Hist`, `Q49Hist`, `refScalar` already built up to `9.04e12..9.43e12`!).
   - For `4791bc7b`: `43^8 = 11.688e12 > 11.2e12`, so `43`-wheel `k=1..7` still covers all `highCut q <= 11.2e12`, and `BaseAna1..4` (`resPenNum q`, `highCut = 10.0e12..11.2e12`) already beats `Task526c9b49`'s uniform `1.008 sqrt x` (`11.9e12..13.6e12`) analytically.
3. **Invariant-factor `C_r x C_m` + Radix-3 `q=81` Algebra (eliminating Toom-35 `6.5e64` Vandermonde blowup).**
   - Exact invariant factors for the 14 uncovered `6e0f1bf5` moduli:
     - `C_2 x C_m` verbatim from `Task1e6f865c` (`9` moduli): `55` (`C_2 x C_20`, `phi(d)<=8`), `57` (`C_2 x C_18`, `<=6`), `69` (`C_2 x C_22`, `<=10`), `75` (`C_2 x C_20`, `<=8`), `77` (`C_2 x C_30`, `<=8`), `87` (`C_2 x C_28`, `<=12`), `93` (`C_2 x C_30`, `<=8`), `95` (`C_2 x C_36`, `<=12`), `99` (`C_2 x C_30`, `<=8`).
     - Rank-2 small-exponent (`4` moduli): `63` (`C_6 x C_6`, **`phi(d)<=2`**, `3` pts!), `65` (`C_4 x C_12`, **`<=4`**, `7` pts!), `85` (`C_4 x C_16`, `<=8`, `15` pts), `91` (`C_6 x C_12`, **`<=4`**, `7` pts!). (And `105` for `4791bc7b`: `C_2 x C_2 x C_12`, **`<=4`**, `7` pts!)
     - Single high-order cyclic case `81` (`C_54`): either radix-3 RNS `Phi_54(X) = Phi_18(X^3)` (`3` blocks of degree `6`, `11` pts!) or `R=65k`/`131k` (`stride=4`) without caching `cEv*`/`cI*`.
4. **Coarser log-grid (`stride = 4`, `cc = 72k..288k` instead of `stride = 1..2`, `cc = 633k`).**
   - Shrinks word bit-lengths by `>2.2x` (`<= 10.6 MiB` at `R=131k`, `<= 20.4 MiB` at `R=262k`, vs `opt_v3`'s `40.93 MiB`).
5. **Progressive coarsening of higher Linnik layers (`Task526c9b49/EngineA3..A4`, `Task847f14d5/Exec2Coarse`).**
   - Coarsen `k = 5, 6, 7` by `4x, 16x, 64x` (`coarsenTruncChunkZ`), and collapse `k = 5, 6, 7` into single-`Nat` packed boxes (`box5, box6, box7` in `Task1e6f865c`).
6. **Zero moment-word caching via `JointClassGate2` streaming (`Task1e6f865c/BridgeAndCheck.lean:629-739`).**
   - Cache ONLY 2 scalar words (`lower`, `upper`), stream one residue class `c` per `decide +kernel` gate (`gate_c : {_u : PUnit // run2 ... = true}`), freeing temporaries between classes.
7. **Cubic / Quadratic Envelope Knot Checking (`Task1e6f865c/cubicTest2`, `Task526c9b49/checkQuadWide`).**
   - Replace dense 152,840-cell loops with 32-page cubic knot envelopes (~448 checks) or 240-bit `L in {128, 256, 512}` SIMD quadratic Taylor enclosures (`3.8-15 KiB` per word).
8. **3-stripe / 4-stripe Mersenne moment extraction (`Task526c9b49/lowSumsFast44`, `Task1e6f865c/JointMoments`, `Task10797a62/foldCellFast`).**
   - Extract `(sum f_i, sum i f_i)` via `mod (2^(k*w) - 1)^2` in 2 `% /` pairs and fold cyclic indices via `% (2^(W*g) - 1)`.
9. **Sequential kernel GC barriers (`cond prev.isEmpty []` in `Task526c9b49`, `PLift` in `Taska31d`/`Taskf260`).**
   - Prevent simultaneous multi-chunk WHNF graph accumulation inside a single `type_checker`.
10. **Micro-operators (`Nat.pow x 2` `1.42x`, `BinTree`/`curveLeaf` `55-64x` over `List.getD`, `packTree` `2.9x`, `forceNat`, `noncomputable def` preventing `ExtractClosed`, `expandPow2` bit-spreading).**

---

## 4. Analytic Cutoff Floor Verification (Why Numeric `[10^12, 8.6e12..11.2e12]` Cannot Be Eliminated Analytically)

- Exact 4-pole GRH explicit-formula floor (`GmUnsmoothPsiAp`, `c = 4*phi`):
  - For `psi` (`6e0f1bf5`): `8.596e12` (`q=91`) to `9.065e12` (`q=81`) across all 14 remaining moduli. At `x = 10^12`, 4-pole error is `24.94..26.29 sqrt x` vs budget `10.77 sqrt x` (`14.2..15.5 sqrt x` deficit). Subtracting low zeros (`|Im rho| <= 20`) recovers at most `1.7..4.8 sqrt x`.
  - For `theta` (`4791bc7b`): target margin is tighter by `1.939 sqrt x` at `10^12` (`1.794 sqrt x` at `10^13`) plus prime-power quadratic-root penalty `resPenNum q / 10^6 * sqrt x in [0.119, 0.567] sqrt x`. Thus `opt_v3`'s `BaseAnaDefs` (`highCut = 10.0e12..11.2e12`) is already near the analytic optimum and MUST be preserved for `4791bc7b`.
- **Critical implication (`principle-attack-the-premise`):** Upstream `psi` cuts (`Task1e6f865c`, `Task0ad539d6`, `Task6a9f17c7`) CANNOT directly imply `4791bc7b` (`-log x` vs `-2.06..2.51 sqrt x`), so **`6e0f1bf5` should be split off immediately onto the 14-modulus `import`-accelerated track**, while **`4791bc7b` runs on the same zero-`CacheVal` `opt_v4` engine** extended to `10.0e12..11.2e12`.

---

## 5. Source Pointers (Verified Upstream Locations)

- Upstream repository: `https://github.com/CGandGameEngineLearner/goldbach-proofs` (`lean/Conjectures/Cuts/`)
  - `Task1e6f865cb896baafce502f88/` (`GroupC2Cm.lean`, `AlgebraC2Cm.lean`, `BridgeAndCheck.lean`, `Analytic.lean`, `Q15Blocks.lean`, `Q51FacC1.lean`, `Q51Checks.lean`)
  - `Task0ad539d62a93ecfbfe274a9d/` (`Parameters.lean`, `Wheel.lean`, `Mesh.lean`, `FactorAlgebra.lean`, `CellCheck.lean`, `HistogramTools.lean`, `SlabData.lean`, `High.lean`)
  - `Task526c9b49614d44d25300ea64/` (`Analytic4.lean`, `EngineA3.lean`, `EngineA4.lean`, `EngineB09.lean`, `EngineB.lean`, `K0S34s0A.lean`, `K34Walk.lean`)
  - `Taskce118ba595c8acdefcfb4802.lean` (`Ap105Tiles`, `Ap105Fourier.NatEngine`, `Ap105LaneWords`, `Ap105CheckLaw`)
  - `Task6a9f17c7684bbd0ea37dee19.lean` (`x > 10^13` and `q = 105`)
  - `Taska31d1c027f364c492c7a3a4d/` (`Defs.lean`, `RoughEngine0.lean`, `ConvEngine4..11.lean`, `Rough0.lean`, `Conv0.lean`)
  - `Task08dc0ebd61425ffb63ee7960/` (`External.lean`, `Hist16/`, `CoreEval3..5.lean`, `Product.lean`, `ModCommon2.lean`, `Calc65A.lean`)
- Local `opt_v3` telemetry: [ci-v4-telemetry-summary.md](./ci-v4-telemetry-summary.md)
- Local `opt_v3` verification report: [perf-report-opt-v3.md](./perf-report-opt-v3.md)
