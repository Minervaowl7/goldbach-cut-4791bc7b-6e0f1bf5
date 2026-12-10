# `opt_v4` Zero-`CacheVal` Redesign Roadmap

This roadmap captures the concrete next-generation (`opt_v4`) architecture derived from auditing all 30 multi-file verified Cut proofs in [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) against our live `opt_v3` CI v4 telemetry. See [upstream-highscore-dissection.md](./upstream-highscore-dissection.md) for full comparative citations.

## Target Tasks

| Task ID | Theorem Target | Analytic High-Band |
|---|---|---|
| `L-goldbach-cut-6e0f1bf5168b5b9e6f14218d` | Odd composite `3 <= q <= 105`, `x >= 10^12`, `|psi(x; q, a) - x / phi(q)| <= x / (3360 log x)` | `8.60e12 .. 9.07e12` (4-pole GRH explicit formula) |
| `L-goldbach-cut-4791bc7b846a11d507c88136` | Odd composite `3 <= q <= 105`, `x >= 10^12`, `|theta(x; q, a) - x / phi(q)| <= x / (3360 log x) - (log 4 * sqrt x + 2 x^(1/3) log x)` | `10.0e12 .. 11.2e12` (`BaseAna1..4` quadratic-root `resPenNum`) |

## Track 1: `6e0f1bf5` (`psi`) via Upstream Import Reuse + 14-Modulus Zero-`CacheVal` Engine

1. **Eliminate 12 of 26 moduli, all `x > 10^13`, and all prime sieving via direct imports from `goldbach-proofs` `main`:**
   - `Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d`: proves `q in {9, 25, 27, 49}` (`x >= 10^12`) and provides precompiled 43-wheel `SharedBand` prime histograms (`Q9Hist`, `Q25Hist`, `Q49Hist`) plus `refScalar9/25/49` up to `9.04e12..9.43e12`.
   - `Conjectures.Cuts.Task1e6f865cb896baafce502f88`: proves `q in {15, 21, 33, 35, 39, 45, 51}` (`x >= 10^12`) and provides `Analytic.lean` (`FourPole2` + `tail_bound_of_grh`) valid for all `3 <= d <= 99` above `9.00e12`.
   - `Conjectures.Cuts.Task6a9f17c7684bbd0ea37dee19`: proves `q = 105` (`x >= 10^12`) and all `x > 10^13` for all odd composite `3 <= q <= 105`.
2. **Certify only the remaining 14 moduli on `[10^12, 9.00e12]`:**
   - 9 moduli use `Task1e6f865c`'s `C_2 x C_m` algebra directly (`55, 57, 69, 75, 77, 87, 93, 95, 99`, max `phi(d) <= 12`).
   - 4 rank-2 small-exponent moduli use `C_r x C_m` (`63 = C_6 x C_6` with `phi(d) <= 2`, `65 = C_4 x C_12` with `<= 4`, `85 = C_4 x C_16` with `<= 8`, `91 = C_6 x C_12` with `<= 4`).
   - 1 cyclic modulus (`81 = C_54`) uses radix-3 RNS `Phi_54(X) = Phi_18(X^3)` (3 blocks of degree 6, 11 evaluation points) instead of 35-point Toom-Cook (`~6.5e64` Vandermonde blowup).
3. **Zero-`CacheVal` Lean 4 kernel discipline:**
   - Replace `CacheVal` (`reduce; rfl` on `List Nat`) with `private noncomputable def ... : {v : Nat // v = ...} := by refine ⟨?v, ?c⟩; case c => conv => rhs; whnf` on single-`Nat` packed layers (`box2..7`), or `noncomputable def` + `forceNat` + `PLift (... = true) := ⟨by decide +kernel⟩`.
   - Stream residue checks one class at a time (`JointClassGate2`, caching only `lower` and `upper` scalar words) with `cubicTest2` 32-page cubic knot envelopes.
   - Target on CI v4 `4j1t`: `<= 90` files, `< 15 MiB` `.olean` per file, `< 8 GiB` peak RAM per worker, `15 - 25 min` compile + `~5 min` `leck` replay.

## Track 2: `4791bc7b` (`theta`) on the Same Zero-`CacheVal` Engine

1. Keep `opt_v3`'s tighter analytic high-band (`BaseAnaDefs` / `BaseAna1..4`, quadratic-root `resPenNum` giving `highCut = 10.0e12..11.2e12`). Because `43^8 = 11.688e12 > 11.2e12`, a 43-wheel with `k = 1..7` still covers all 26 moduli up to `highCut`.
2. Reuse the Track 1 zero-`CacheVal` `C_r x C_m` + radix-3 `q = 81` + `stride = 4` engine across all 26 moduli, adding `Task526c9b49`'s progressive coarsening (`k = 5, 6, 7`), `240`-bit `checkQuadWide` SIMD, `cond prev.isEmpty []` kernel GC barriers, and `BinTree` table lookups.
3. Target on CI v4 `4j1t`: `<= 128` files, `< 15 MiB` `.olean` per file, `< 10 GiB` peak RAM per worker (zero zram thrashing), `30 - 45 min` compile + `< 15 min` `leck` replay.

## Tooling Note: LF vs CRLF Static Guard Quirk

When validating multi-file Lean bundles on Windows before submitting to Goldbach CI v4, always normalize every `.lean` file to LF (`\n`). Local `lean_guard.py` does not flag CRLF (`\r\n`), whereas the server static guard rejects CRLF and reports line-1 `import ...\r` as `'import' word is forbidden outside top import header`.
