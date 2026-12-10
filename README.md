# lean4-kernel-compute-lab

Empirical research, benchmarks, Agent Skills, and full Lean 4.36.0 pure-kernel computational proof bundles for large-scale analytic number theory (`10^10` to `10^13` explicit Chebyshev `psi(x; q, a)` and `theta(x; q, a)` bounds under GRH).

大规模 Lean 4.36.0 纯内核数值证明实验库：包含可复用 Agent 技能、本地微基准实测、[`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) 30 套已过审高分多文件证明的深度拆解报告，以及针对奇合数模 `3 <= q <= 105`、$x \ge 10^{12}$ 切分任务的完整 128 文件 `opt_v3` Lean 源码与 `opt_v4` 零 `CacheVal` 重构路线图。

## What Is Inside

| Path | Description |
| :--- | :--- |
| [skill/lean4-kernel-compute/](skill/lean4-kernel-compute/SKILL.md) | Reusable Agent Skill for pure-kernel Lean 4 compute (`SKILL.md`, Lean 4.36.0 micro-benchmarks, elaboration/simp rules, and copy-paste kernel templates). |
| [docs/upstream-highscore-dissection.md](docs/upstream-highscore-dissection.md) | Architectural and kernel-memory audit of 30 verified multi-file Cut proofs (`Task1e6f865c`, `Task0ad539d6`, `Task526c9b49`, `Taskce118ba5`, `Taska31d1c02`, `Task08dc0ebd`, `Taskf260ade7`, `Task3b988bfb`, `Taska27ac046`, `Task10797a62`, `Task847f14d5`, `Task69c32d27`). |
| [docs/perf-report-opt-v3.md](docs/perf-report-opt-v3.md) | Local Lean 4.36.0 (`-j1 --tstack=131072 -Dprofiler=true`) benchmarks, `pure_blocks` vs `CacheVal` ablation study, and standard-axiom audit for `opt_v3`. |
| [docs/ci-v4-telemetry-summary.md](docs/ci-v4-telemetry-summary.md) | Per-module Goldbach CI v4 telemetry (`106/128` on `4791bc7b`, `107/128` on `6e0f1bf5`) documenting `.olean` bloat, `OOM-BACKOFF` events, and `4j/1t` vs `2j/1t` zram thrashing. |
| [docs/opt-v4-roadmap.md](docs/opt-v4-roadmap.md) | Concrete `opt_v4` zero-`CacheVal` redesign roadmap for cutting compile time and `.olean` footprint by 10x to 100x. |
| [scripts/gen_opt_v3_bundles.py](scripts/gen_opt_v3_bundles.py) | Generator for the 128-file `opt_v3` bundles (paired with [scripts/gen_opt_v2_bundles.py](scripts/gen_opt_v2_bundles.py)). |
| [bundles/opt_v3_4791bc7b/](bundles/opt_v3_4791bc7b/) | Complete 128-file, LF-only, zero-`sorry`, standard-axiom Lean 4.36.0 proof bundle for `Task4791bc7b846a11d507c88136` (`theta(x; q, a)` with `-(log 4 * sqrt x + 2 x^(1/3) log x)` margin). |
| [bundles/opt_v3_6e0f1bf5/](bundles/opt_v3_6e0f1bf5/) | Complete 128-file, LF-only, zero-`sorry`, standard-axiom Lean 4.36.0 proof bundle for `Task6e0f1bf5168b5b9e6f14218d` (`psi(x; q, a)`). |

## Key Empirical Findings (Lean 4.36.0)

### 1. Micro-Benchmarks (Measured on Lean 4.36.0)

Full reproduction code and measurements live in [skill/lean4-kernel-compute/references/benchmarks-v4.36.0.md](skill/lean4-kernel-compute/references/benchmarks-v4.36.0.md).

- **`Nat.pow x 2` vs `x * x`:** `1.42x - 1.43x` speedup (`-30%` wall time) on `2^21` to `2^23`-bit GMP `Nat` squaring by hitting `mpn_sqr`.
- **`BinTree` vs `List.getD` / `Array.getD`:** `55x - 64x` faster than `List.getD` and `90x - 103x` faster than `Array.getD` inside kernel reduction.
- **Balanced `packTree` vs linear fold:** `~2.9x` faster bit-packing in kernel WHNF.
- **`decide +kernel` vs `reduce; rfl`:** `~2.0x` faster wall time and `6.2x` smaller `.olean` output.
- **`noncomputable def` / parameterized `onesMask`:** Prevents LCNF `ExtractClosed` from materializing multi-MB bitmasks into `.olean` files.

### 2. Why `opt_v3` Missed the 180-Minute CI v4 Cap (and How Upstream Proofs Beat It by 10x-100x)

The `opt_v3` bundles are mathematically complete and use only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with `BaseCDMom` Zero-Spread Mod-4/Mod-2 pipelines (`1.28 - 1.45 s/coord` at `tk=3`), decoupled `BaseCDModAPI`, and `122` `PLift` drain barriers. On Goldbach CI v4 (`16` vCPU, `64 GiB RAM + 64 GiB zram`, `4j1t`, `180 min` compile cap), they finished `106/128` (`4791bc7b`) and `107/128` (`6e0f1bf5`) before timing out.

Auditing all 30 merged multi-file Cut proofs in `CGandGameEngineLearner/goldbach-proofs` pinpointed the exact bottleneck gap:

1. **`CacheVal` (`reduce; rfl` on `List Nat`) = `1,723` vs `0`.** Every single one of the 30 merged upstream multi-file Cuts has `0` `CacheVal` definitions. `opt_v3` serialized `1,723` `CacheVal` intermediates (`916` in `Orb*`, `599` in `Root*`), creating `~29 GiB` of `.olean`s (`400 - 790 MiB` per `Orb`). That caused `71 - 80.4 s` pure `import` latency per `Orb`, doubled work via MetaM `reduce` plus kernel `rfl`, pushed worker peaks to `35 - 64 GiB`, and triggered `5 - 7` `OOM-BACKOFF` retries plus `2.0x` zram thrashing slowdown (`Orb21`: `356 s` at `2j/1t` vs `727 s` at `4j/1t`).
2. **Oversized Toom-Cook vs group-factorized algebra.** On `q = 81` (`C_54`), `opt_v3`'s 35-point Toom-Cook (`specL54`) creates Vandermonde coefficients near `6.5e64` (`>215` extra bits per limb). Upstream champions (`Task1e6f865c`, `Task08dc0ebd`, `Taskce118ba5`) factor `(Z/qZ)^x` into `C_2 x C_m` / `C_r x C_m` / Good-Thomas CRT FFT, keeping max cyclotomic degree `phi(d) <= 4..8` (and radix-3 RNS `Phi_54(X) = Phi_18(X^3)` for `q = 81`).
3. **Grid density and streaming checks.** Upstream `10^12` proofs (`Task0ad539d6`, `Task1e6f865c`) use `stride = 4` (`cc = 72k..288k` vs `opt_v3`'s `stride = 1..2`, `cc = 155k..633k`), pack layers into single-`Nat` boxes via `conv => rhs; whnf`, and stream residue checks one class at a time (`JointClassGate2`, `cubicTest2` cubic knot envelopes, or `Task526c9b49`'s 240-bit `checkQuadWide` SIMD).
4. **Direct upstream reuse for `6e0f1bf5` (`psi`).** Already-merged `Task0ad539d6`, `Task1e6f865c`, and `Task6a9f17c7` cover 12 of the 26 odd composite moduli plus all `x > 10^13` and precompiled 43-wheel histograms (`Q9Hist`, `Q25Hist`, `Q49Hist`), leaving only 14 moduli (`55..99`) on `[10^12, 9.00e12]`.

## Using the Agent Skill

Copy `skill/lean4-kernel-compute/` into your project's `.agents/skills/lean4-kernel-compute/` directory (compatible with Antigravity, Claude Code, Codex, Cursor, and Gemini CLI).

## Compiling the `opt_v3` Bundles

Each directory under `bundles/opt_v3_4791bc7b/` and `bundles/opt_v3_6e0f1bf5/` is laid out as a drop-in overlay for [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) on Lean `v4.36.0` (with Mathlib cache primed via `lake exe cache get`):

```bash
# Inside a clean checkout of CGandGameEngineLearner/goldbach-proofs/lean
# Copy bundles/opt_v3_4791bc7b/lean/Conjectures/... into lean/Conjectures/...
lake env lean -j1 --tstack=131072 -Dprofiler=true \
  Conjectures/Cuts/Task4791bc7b846a11d507c88136/BaseCDMom.lean
```

Note that `opt_v3` compiles cleanly module-by-module on Lean 4.36.0 (verified locally across all modified Base modules, `Root06`, `Div03`, `Mod01`, 14 full `Orb` modules, and `106-107/128` modules on CI v4), but is published here specifically as a **research artifact and baseline** for the `opt_v4` zero-`CacheVal` redesign described in [docs/opt-v4-roadmap.md](docs/opt-v4-roadmap.md).

## License

MIT License. See [LICENSE](LICENSE).
