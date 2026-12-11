# Goldbach Cuts `4791bc7b` & `6e0f1bf5` (Lean 4.36.0)

Open-source Lean 4.36.0 formalization research for two explicit Chebyshev prime-counting problems over all 26 odd composite moduli $3 \le q \le 105$ for $x \ge 10^{12}$ (from [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs)).

本仓库公开以下两道 Goldbach 切分题的完整 128 文件 Lean 4.36.0 证明源码（`opt_v3` 版本）、生成器脚本、本地核验与 CI v4 逐模块性能数据，以及面向 180 分钟编译上限的进一步优化思路，供社区直接研究与改进。

---

## The Two Problems

### 1. `L-goldbach-cut-4791bc7b846a11d507c88136` (Explicit $\theta(x; q, a)$ Bound)

For every odd composite integer $q$ with $3 \le q \le 105$, every $a < q$ with $\gcd(a, q) = 1$, and every integer $x \ge 10^{12}$:

$$\left|\sum_{\substack{p \le x,\; p \text{ prime} \\ p \equiv a \pmod q}} \log p - \frac{x}{\varphi(q)}\right| \le \frac{x}{3360 \log x} - \left(\log 4 \cdot \sqrt{x} + 2 x^{1/3} \log x\right)$$

- Entry theorem: [Task4791bc7b846a11d507c88136.lean](Task4791bc7b846a11d507c88136/lean/Conjectures/Cuts/Task4791bc7b846a11d507c88136.lean)
- Full 128-file proof tree: [Task4791bc7b846a11d507c88136/](Task4791bc7b846a11d507c88136/)

### 2. `L-goldbach-cut-6e0f1bf5168b5b9e6f14218d` (Explicit $\psi(x; q, a)$ Bound)

For every odd composite integer $q$ with $3 \le q \le 105$, every $a < q$ with $\gcd(a, q) = 1$, and every integer $x \ge 10^{12}$:

$$\left|\sum_{\substack{n \le x \\ n \equiv a \pmod q}} \Lambda(n) - \frac{x}{\varphi(q)}\right| \le \frac{x}{3360 \log x}$$

- Entry theorem: [Task6e0f1bf5168b5b9e6f14218d.lean](Task6e0f1bf5168b5b9e6f14218d/lean/Conjectures/Cuts/Task6e0f1bf5168b5b9e6f14218d.lean)
- Full 128-file proof tree: [Task6e0f1bf5168b5b9e6f14218d/](Task6e0f1bf5168b5b9e6f14218d/)

---

## Repository Structure

| Path | Contents |
| :--- | :--- |
| [Task4791bc7b846a11d507c88136/](Task4791bc7b846a11d507c88136/) | 128 LF-only `.lean` files (`3.15 MiB` total, max file `129,958 B <= 131,072 B`), zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only. |
| [Task6e0f1bf5168b5b9e6f14218d/](Task6e0f1bf5168b5b9e6f14218d/) | 128 LF-only `.lean` files (`3.15 MiB` total, max file `129,958 B <= 131,072 B`), zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only. |
| [scripts/gen_opt_v3_bundles.py](scripts/gen_opt_v3_bundles.py) | Generator that emits the 128-file `opt_v3` proof trees (with shared helpers in [scripts/gen_opt_v2_bundles.py](scripts/gen_opt_v2_bundles.py)). |
| [docs/verification-and-perf.md](docs/verification-and-perf.md) | Local Lean 4.36.0 profiling (`-j1 --tstack=131072 -Dprofiler=true`), axiom audit, and `pure_blocks` vs `CacheVal` memory ablation. |
| [docs/ci-v4-telemetry.md](docs/ci-v4-telemetry.md) | Live Goldbach CI v4 per-module build timings, peak RAM/zram, `.olean` sizes, and `OOM-BACKOFF` records (`106/128` on `4791bc7b`, `107/128` on `6e0f1bf5`). |
| [docs/optimization-notes.md](docs/optimization-notes.md) | Concrete next steps to bring both proofs well under the 180-minute CI cap (`6e0f1bf5` upstream import reuse for 12/26 moduli + zero-`CacheVal` redesign for both). |
| [docs/theta-4791-v10-layout.md](docs/theta-4791-v10-layout.md), [scripts/theta_4791_v10/](scripts/theta_4791_v10/) | Layout-only rework of the `4791bc7b` `opt_v3` bundle that passed Goldbach CI v4 (accepted 2026-12-11, merged in `goldbach-proofs` #9953): max module peak 79.1 → 33.9 GiB, Leck replay `-j1` → `-j4` (4,633 s). Scripts, measurements and lessons. |

---

## Proof Architecture (`opt_v3`)

Both bundles cover all 26 odd composite moduli `{9, 15, 21, 25, 27, 33, 35, 39, 45, 49, 51, 55, 57, 63, 65, 69, 75, 77, 81, 85, 87, 91, 93, 95, 99, 105}` via two halves:

1. **Analytic High-Band (`BaseAnaDefs`, `BaseAna1..4`):**
   - Uses modulus-specific quadratic-root prime-power penalties (`resPenNum q`, from `0.119 sqrt x` for `q = 81` to `0.567 sqrt x` for `q = 15`) and a 4-pole GRH explicit-formula cover to prove the exact $\theta$ (and hence $\psi$) bound for all $x \ge X_{\mathrm{cut}}(q)$, where $X_{\mathrm{cut}}(q) \in [10.0 \times 10^{12},\, 11.2 \times 10^{12}]$.
2. **Pure-Kernel Low-Band (`BaseCD*`, `Root01..18`, `Div01..10`, `Orb01..48`, `Mod01..15`):**
   - 47-rough wheel (`wheel43`, 14 primes `2..43`, $47^8 = 2.38 \times 10^{13}$) with Linnik $k = 1..7$ decomposition and 4 exponential log-grid tiers (`R in {524288, 262144, 131072, 65536}`).
   - Conductor-orbit cyclotomic Toom-Cook towers (`BaseToom1..2`, `BaseSpecs`) with `Nat.pow _ 2` squaring, Zero-Spread Mod-4 (`tk = 3`) and 7-Slice-Reuse Mod-2 (`tk < 3`) moment pipelines (`BaseCDMom`, `BaseCDAPI`, `BaseCDRows`), decoupled `BaseCDModAPI` (keeping `BaseCDPrim` out of `46/48` Orbs), `mkInterp3` (`6+6+6`) splitting on `Orb01/02`, and `122` `PLift` async-kernel drain barriers.

---

## Current Status & Bottleneck (Honest Benchmark Summary)

- **Mathematical soundness:** Complete, zero `sorry`, verified locally on Lean `v4.36.0` across all modified Base modules, `Root06`, `Div03`, `Mod01`, 14 representative full `Orb` modules, and axiom checks (`[propext, Classical.choice, Quot.sound]` only).
- **CI v4 status:** On Goldbach CI v4 (`16` vCPU, `64 GiB RAM + 64 GiB zram`, `compile_profile=4j1t`, `180 min` compile cap), `Task4791bc7b` completed **`106/128`** modules (`Orb01..43`) and `Task6e0f1bf5` completed **`107/128`** modules before hitting the 180-minute compile cap (full module-by-module table in [docs/ci-v4-telemetry.md](docs/ci-v4-telemetry.md)).
- **Identified bottleneck for next iteration ([docs/optimization-notes.md](docs/optimization-notes.md)):**
  1. `opt_v3` materializes `1,723` `CacheVal` (`reduce; rfl`) intermediates across `Root*` and `Orb*`, creating `~29 GiB` of `.olean`s (`400 - 790 MiB` per `Orb`), `71 - 80 s` pure `import` latency, and `35 - 64 GiB` worker peaks that cause `4j/1t` zram thrashing (`2.0x` slowdown vs `2j/1t`).
  2. For `6e0f1bf5`, already-merged upstream modules (`Task0ad539d6`, `Task1e6f865c`, `Task6a9f17c7`) cover 12/26 moduli, all $x > 10^{13}$, and precompiled 43-wheel histograms, leaving only 14 moduli (`55..99`) on $[10^{12}, 9.0 \times 10^{12}]$.
  3. Replacing `CacheVal` + 35-point Toom-Cook (`q = 81`) with `conv => rhs; whnf` single-`Nat` boxes, `C_r x C_m` + radix-3 RNS algebra, `stride = 4`, and per-class streaming (`JointClassGate2` / 240-bit SIMD) is the direct path to bringing both tasks well inside the 180-minute CI cap.

---

## Building Locally

Drop either `Task4791bc7b846a11d507c88136/lean/Conjectures/...` or `Task6e0f1bf5168b5b9e6f14218d/lean/Conjectures/...` into a Lean `v4.36.0` checkout of [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) (with Mathlib cache via `lake exe cache get`):

```bash
lake env lean -j1 --tstack=131072 -Dprofiler=true \
  Conjectures/Cuts/Task4791bc7b846a11d507c88136/BaseCDMom.lean
```

## License

MIT License. See [LICENSE](LICENSE).
