# Lean 4.36.0 empirical micro-benchmarks

All measurements below were collected on the pinned local toolchain to separate verified Lean 4.36.0 behavior from folklore.

## Environment and methodology

- **Toolchain.** `Lean (version 4.36.0, x86_64-w64-windows-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- **Host.** 16-core x86_64 Windows 11 (`10.0.26300`), 31.5 GiB RAM (background host load `43%` to `64%` CPU; mitigated by strictly alternating trials).
- **Protocol.** Every comparison compiled fresh `.lean` files with `lean.exe -R <dir> -o <file>.olean`. Each case ran 1 separate `-Dprofiler=true` diagnostic run (excluded from reported wall times) to capture the phase limiter, followed by 5 alternating unprofiled trials (`A, B, A, B, ...`) timed with Python `time.perf_counter()` and polled at 10 ms via `psutil` for Peak RSS and Peak Commit. Every run checked `rc == 0` and verified a non-trivial exact equality result so no computation was dead-code eliminated.
- **Process startup floor.** Pure-`Init` baseline (`0` iterations) measured `0.810s` to `0.905s` wall (`import` `540 to 660ms`, `initialization` `~45ms`, `interpretation` `~120ms`). Experiment 5 imported `Mathlib.Tactic.DefEqTransformations`, raising the 0-iteration baseline floor to `2.499s`.

---

## 1. Big-int squaring (`x * x` vs `Nat.pow x 2`)

Input `y` is forced to a reduced WHNF numeral via `load` before squaring and perturbed by `k + 1` each iteration to prevent `m_whnf_cache` reuse.

| Bit width | Iters | Variant | Wall median [min..max] | Net compute (minus floor) | Profiler `type checking` | Peak RSS | Verdict |
|---|---:|---|---:|---:|---:|---:|---|
| `2^21` (2.1M bits) | 160 | `y * y` | `2.455s` `[2.405..2.534]` | `1.594s` | `1.71s` | `441 MiB` | Baseline |
| `2^21` (2.1M bits) | 160 | `Nat.pow y 2` | `1.996s` `[1.932..2.099]` | `1.135s` | `1.20s` | `443 MiB` | **-29.8% kernel (`1.43x`)** |
| `2^22` (4.2M bits) | 100 | `y * y` | `2.971s` `[2.796..3.408]` | `2.066s` | `2.23s` | `473 MiB` | Baseline |
| `2^22` (4.2M bits) | 100 | `Nat.pow y 2` | `2.373s` `[2.108..2.398]` | `1.468s` | `1.57s` | `468 MiB` | **-29.6% kernel (`1.42x`)** |
| `2^23` (8.4M bits) | 60 | `y * y` | `3.940s` `[3.565..4.210]` | `3.130s` | `2.91s` | `513 MiB` | Baseline |
| `2^23` (8.4M bits) | 60 | `Nat.pow y 2` | `2.937s` `[2.826..3.067]` | `2.127s` | `2.05s` | `510 MiB` | **-29.6% kernel (`1.42x`)** |

**Limiter.** In Lean's kernel C++ `nat_mul`, the two operands of `y * y` are unpacked into separate local `mpz` wrappers (`&a != &b`), so GMP `mpz_mul` runs full `mpn_mul`. `Nat.pow y 2` invokes `mpz_pow_ui(r, y, 2)`, dispatching directly to GMP `mpn_sqr` (saving one forward FFT in the multi-million-bit regime, matching the theoretical `~1/3` speedup).

---

## 2. Large bitmask constant and LCNF `ExtractClosed` `.olean` bloat

All 10 variants apply a `2,000,000`-bit mask (`250 KiB` raw binary) and verify `applyMask 123456789 = 123456789` via `decide +kernel`.

| Variant | Lean pattern | `.olean` bytes | Size | Status |
|---|---|---:|---:|---|
| `exp2a` | `def bigMask := (1 <<< 2000000) - 1` | `262,616 B` | `256.5 KiB` | Bloats |
| `exp2b` | `def applyMask x := x &&& ((1 <<< 2000000) - 1)` | `261,672 B` | `255.5 KiB` | Bloats |
| `exp2f` | `def bigMask (_ : Unit) := (1 <<< 2000000) - 1` | `265,080 B` | `258.9 KiB` | **Still bloats** |
| `exp2h` | `abbrev onesMask n := (1 <<< n) - 1` called with `2000000` | `264,352 B` | `258.2 KiB` | **Still bloats** |
| `exp2i` | `@[inline] def onesMask n := (1 <<< n) - 1` called with `2000000` | `264,248 B` | `258.1 KiB` | **Still bloats** |
| `exp2c` | Plain `def onesMask n := (1 <<< n) - 1` called with `2000000` in `def` | `14,336 B` | `14.0 KiB` | **Safe (`18.3x` smaller)** |
| `exp2d` | `@[noinline] def onesMask n` called with `2000000` in `def` | `14,480 B` | `14.1 KiB` | Safe (attr banned by Goldbach guard) |
| `exp2e` | `def onesMask n` + `def applyMask n x := x &&& onesMask n` | `13,824 B` | `13.5 KiB` | **Safe (`19.0x` smaller)** |
| `exp2g` | `noncomputable def bigMask := (1 <<< 2000000) - 1` | `8,768 B` | `8.6 KiB` | **Safe (skips LCNF)** |
| `exp2j` | `(1 <<< 2000000) - 1` inside `theorem` only | `7,336 B` | `7.2 KiB` | **Safe (`Prop` skips LCNF)** |

**Folklore correction.** A `Unit → Nat` thunk (`exp2f`) does NOT prevent `ExtractClosed` on Lean 4.36.0 because `(1 <<< 2000000) - 1` contains no free variables inside the function body and gets hoisted anyway. Similarly, `abbrev` (`exp2h`) and `@[inline]` (`exp2i`) are inlined before `ExtractClosed`. A plain non-inlined `def onesMask (n : Nat) : Nat := (1 <<< n) - 1` defeats `ExtractClosed` cleanly with zero attributes.

---

## 3. Recursion control (`termination_by` vs `2^64` fuel `Nat.rec`)

Variable-stride non-structural loop (`dec = (acc' &&& 1) + 1`, `N = 20,000`, `~13,333` iterations) under `decide +kernel`.

| Variant | Underlying Lean 4.36.0 kernel term | Wall median [min..max] | Peak RSS | `.olean` bytes | Outcome |
|---|---|---:|---:|---:|---|
| `Fuel 2^64` literal (`18446744073709551616`) | Structural `Nat.rec` | `2.923s` `[2.871..3.092]` | `525 MiB` | `46,192 B` | **Pass, smallest `.olean`** |
| `Fuel 2^64` shift (`1 <<< 64`) | Structural `Nat.rec` | `3.028s` `[2.833..3.151]` | `525 MiB` | `46,840 B` | Pass (lazy unroll, zero OOM) |
| `termination_by n; decreasing_by exact Nat.sub_lt ...` | `WellFounded.Nat.fix` | `2.906s` `[2.700..2.987]` | `518 MiB` | `59,272 B` | Pass (`1.28x` `.olean`, `@[irreducible]`) |
| `termination_by n; decreasing_by omega` | `WellFounded.Nat.fix` | `2.917s` `[2.738..3.146]` | `521 MiB` | `88,704 B` | Pass (`1.92x` `.olean`, `@[irreducible]`) |
| `termination_by (n, acc)` (`Prod.Lex`, `N = 50`) | Generic `WellFounded.fix` (`_proof_1.fix`) | `rc = 1` | `262 MiB` | `0 B` | **Stuck at step 0** (`Reduction got stuck at (loopLex 50 1).beq ...`) |

**Folklore correction.** Lean 4.36.0 compiles a single-`Nat` `termination_by n` into `WellFounded.Nat.fix` (`WellFounded.Nat.fix.go h F (WellFounded.Nat.eager (h x + 1)) x ⋯`), an internal fuel loop whose runtime matches explicit `2^64` fuel. It still pays `1.28x` to `1.92x` `.olean` bloat and emits an `@[irreducible]` wrapper. Any multi-argument `Prod.Lex` measure falls back to generic `WellFounded.fix` over an opaque `_proof_1` theorem and fails to reduce in `decide +kernel` even at `N = 50`. Explicit `2^64` fuel unrolls lazily without OOM and works uniformly for all loop shapes.

---

## 4. Data structures in kernel (`decide +kernel`)

### 4A. Static lookup in a `4,096`-entry table (`depth = 12`)

| Variant | Lookups | Wall median [min..max] | Peak RSS | `.olean` bytes | Net throughput vs `List.getD` |
|---|---:|---:|---:|---:|---|
| `Array.getD` | 150 | `24.181s` `[22.774..25.315]` | `5,133 MiB` | `152,848 B` | **`0.62x` (worse than `List`)** |
| `List.getD` | 150 | `15.238s` `[14.665..16.110]` | `3,123 MiB` | `150,192 B` | `1.0x` baseline (timed out `>30s` at 1,000 lookups) |
| `BinTree` | 150 | `1.112s` `[1.073..1.154]` | `296 MiB` | `149,712 B` | **`~55x` faster than `List`, `~90x` faster than `Array`** |
| `BinTree` | 10,000 | `15.722s` `[15.274..17.774]` | `2,048 MiB` | `149,712 B` | **`~64x` higher throughput than `List`, `~103x` vs `Array`** |

**Limiter.** Lean's kernel has no C++ `Array` primitive. `Array.getD` reduces via `Array.toList`, `Array.size`, and `dite` bounds proofs on every access, making it `1.6x` slower and `1.64x` heavier in RAM than `List.getD`.

### 4B. Packing chunks into one `Nat`

| Workload | Variant | Wall median [min..max] | Peak RSS | Net speedup vs `foldl` |
|---|---|---:|---:|---|
| `2,048 x 32-bit` (`65.5k` bits) x 4 | `packFoldl` | `3.076s` `[2.912..3.167]` | `564 MiB` | `1.0x` |
| `2,048 x 32-bit` (`65.5k` bits) x 4 | `packTreeList` | `2.789s` `[2.764..2.956]` | `482 MiB` | `1.15x` |
| `2,048 x 32-bit` (`65.5k` bits) x 4 | `packTreeFn` (direct index fn) | `1.959s` `[1.925..2.033]` | `418 MiB` | **`2.0x` net** |
| `4,096 x 64-bit` (`262k` bits) x 2 | `packFoldl` | `5.674s` `[5.053..6.133]` | `832 MiB` | `1.0x` |
| `4,096 x 64-bit` (`262k` bits) x 2 | `packTreeList` | `4.583s` `[4.101..4.702]` | `530 MiB` | `1.29x` (`-36%` RSS) |
| `4,096 x 64-bit` (`262k` bits) x 2 | `packTreeFn` (direct index fn) | `2.501s` `[2.440..2.675]` | `466 MiB` | **`2.9x` net (`-44%` RSS)** |
| `8,192 x 32-bit` (`262k` bits) x 4 | `packFoldl` | `TIMEOUT (>30s)` | n/a | Quadratic blowup |

---

## 5. Reduction tactics (`reduce; rfl` vs `conv => rhs; reduce` vs `decide +kernel`)

Workload computes a `2^22`-bit (`4.2M`-bit, `512 KiB` raw) `Nat` via iterative squaring + masking with `import Mathlib.Tactic.DefEqTransformations` (0-iteration floor `2.499s`, `555 MiB` RSS, `1,246 MiB` Commit, `100,440 B` `.olean`).

### 5A. Equality verification (`50` squarings)

| Variant | Wall median [min..max] | Net compute | Profiler MetaM + kernel | Peak Commit | `.olean` bytes |
|---|---:|---:|---|---:|---:|
| `decide +kernel` | `3.129s` `[2.914..3.382]` | **`0.630s`** | `0.5ms` tactic + `676ms` kernel (1 eval) | `1,371 MiB` | `100,952 B` |
| `reduce; rfl` | `3.752s` `[3.636..4.360]` | `1.253s` | `684ms` MetaM + `680ms` kernel (2 evals) | `1,372 MiB` | `99,992 B` |
| `conv => rhs; reduce` | `3.948s` `[3.667..4.180]` | `1.449s` | `660ms` MetaM + `675ms` kernel (2 evals) | `1,372 MiB` | `102,760 B` |

### 5B. `CacheVal` materialization of a `4.2M`-bit (`512 KiB`) `Nat` (`40` squarings)

| Variant | Wall median [min..max] | Net compute | Profiler MetaM + kernel | `.olean` bytes |
|---|---:|---:|---|---:|
| `CacheVal` via `reduce; rfl` | `3.860s` `[3.528..4.008]` | `1.361s` | `631ms` MetaM + `735ms` kernel | `624,800 B` (**`+524 KiB`**) |
| `CacheVal` via `conv => rhs; reduce` | `3.606s` `[3.487..3.844]` | `1.107s` | `650ms` MetaM + `722ms` kernel | `627,560 B` (**`+527 KiB`**) |
| Direct `decide +kernel` (no `CacheVal`) | `2.954s` `[2.709..3.021]` | **`0.455s`** | `0.5ms` tactic + `575ms` kernel | **`100,992 B` (`6.2x` smaller)** |

**Source-verified nuance.** In `Mathlib/Tactic/DefEqTransformations.lean:118-119`, `reduce` calls `Meta.reduce e (skipTypes := false) (skipProofs := false)` followed by `mvarId.change (checkDefEq := true)`. Core Lean 4's `conv => rhs; reduce` requires no Mathlib import, restricts reduction to `rhs` with `skipTypes := true, skipProofs := true`, and auto-closes via `rfl`. Still, both evaluate twice (MetaM + kernel) and write every materialized `CacheVal` literal verbatim into `.olean`. Use `decide +kernel` for verification and avoid `CacheVal` on multi-megabyte `Nat`s.
