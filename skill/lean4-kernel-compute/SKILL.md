---
name: lean4-kernel-compute
description: >-
  Optimize large-scale Lean 4 pure-kernel computations (10^10 to 10^13
  verification, decide +kernel, GMP Nat arithmetic, .olean bloat, multi-file
  DAG sharding, CI OOM/timeout, leck replay) and general Lean 4 elaboration
  performance (simp, isDefEq, WHNF, typeclass synthesis, maxHeartbeats
  timeouts). Use when designing, profiling, or fixing compute-heavy Lean 4
  proofs or slow Mathlib elaboration.
---

# Lean 4 pure-kernel compute and elaboration optimization

Use this skill for two complementary bottleneck domains on Lean 4.36.0. Pure-kernel computation is bound by GMP arithmetic, kernel WHNF reduction, LCNF constant extraction, and `.olean` serialization. Analytic and bridge proofs are bound by MetaM elaboration, `simp`, `isDefEq`, and typeclass synthesis.

## 1. Trust boundary and dual-track architecture

Keep every verified declaration inside Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Never use `native_decide`, `bv_decide`, `unsafe`, `extern`, `implemented_by`, or custom axioms.

Split heavy verification into two tracks:

1. **External certificate generation.** Compute witness tables, spline envelopes, orbit thresholds, or block decompositions offline in Python/C/Rust.
2. **Minimal kernel checker plus proved soundness bridge.** Write a pure `Bool`-returning checker `checkCertFast` over `Nat`/inductive trees, prove `checkCertFast_sound : checkCertFast c = true → TargetSpec c`, and discharge the target via `checkCertFast_sound cert (by decide +kernel)`.

Keep the hot checker free of proof terms, `Subtype`, `Fin`, `Quot.sound`, `Eq.rec`, and `cast`. Keep Goldbach static-guard rules in mind for `Conjectures.*` submissions. Avoid non-`@[simp]` attributes (`@[irreducible]`, `@[noinline]`, `@[inline]`), `opaque`, and bare file-global `set_option`.

## 2. Profiling-first workflow

Measure the actual limiter before editing code.

1. Run a single-file profile with `-Dprofiler=true` (or declaration-scoped `set_option profiler true in`) or `LEAN_PROFILE=1`. Use LSP `lean_profile_proof` when an interactive language server is available.
2. Read the cumulative phase breakdown and route by the dominant phase:
   - **`import` / `initialization` dominates.** Trim unused imports (draft against targeted `Mathlib.<Mod>` modules before switching to full `import Mathlib`).
   - **`elaboration` / `tactic execution` / `simp` / `typeclass inference` dominates.** Apply elaboration rules in [elaboration-and-simp.md](references/elaboration-and-simp.md) (`set_option trace.Meta.isDefEq true in`, `set_option trace.Meta.synthInstance true in`, `simp only`, freezing definitions, monomorphization).
   - **`compilation (LCNF)` or `.olean serialization` dominates, or `.olean` exceeds 30 MiB.** Check for closed large shifts lifted by LCNF `ExtractClosed` or `CacheVal` materialization of multi-megabyte `Nat` literals.
   - **`type checking` dominates.** Apply Gen-3 kernel compute rules in Sections 3 to 6.

General elaboration rules and Gen-3 kernel rules have two explicit boundaries. Never mark a kernel-reduced computation function `@[irreducible]`, because kernel `decide +kernel` must unfold it cleanly. Never define a large bitmask helper as `abbrev` or `@[inline]`, because LCNF inlines it before `ExtractClosed` and writes the full bitmask into `.olean`.

## 3. Architecture selection decision tree

Choose the algorithmic representation before writing Lean code:

- **Dense bitvectors, lane-parallel arithmetic, or short polynomial convolutions (`<= 10^8` bits per `Nat`).** Use SWAR Kronecker packing. Enforce inter-lane safety with the 3-op XOR carry check `((a ^^^ b ^^^ (a + b)) &&& carryMask) == 0` and single-mask `mBC` guard bits `(x &&& mBC) == 0`. Stay well below `LEAN_NAT_MAX_SIZE = 2^30 - 64` bits.
- **Multi-coordinate transforms whose Kronecker width exceeds a single-`Nat` budget (e.g., `θ(x; q, a)` or `ψ(x; q, a)` orbit towers).** Use a Cyclotomic Tower with Toom-Cook or multi-radix FFT, strict `load` evaluation barriers, and `Nat.pow x 2` for squaring steps.
- **Continuous analytic bounds (`log`, `√x`, prime sums over `[X0, X1]`).** Discretize into an offline certificate verified by a 48-bit integer spline or coarse-bin sandwich in kernel.
- **Large sieve or prime-power decompositions.** Apply Linnik `k = 1, 2, 3` rough-number decomposition so each rough layer operates on compact CRT or wheel bitmasks instead of one dense sieve.

## 4. Micro-operator and GMP/LCNF rules (measured on Lean 4.36.0)

Every rule below was measured with 5 alternating trials plus `-Dprofiler=true` on local `Lean 4.36.0` (`commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). Full tables, ranges, and profiler outputs live in [benchmarks-v4.36.0.md](references/benchmarks-v4.36.0.md).

| Technique | Measured Lean 4.36.0 result | Operational rule |
|---|---|---|
| Big-int squaring (`Nat.pow x 2` vs `x * x`) | `-29.6%` to `-29.8%` kernel time (`1.42x` faster) across `2^21` to `2^23` bits | Write `Nat.pow x 2` on strict `load`-evaluated `Nat`s and bridge via `Nat.pow_two`. |
| Bitmask `ExtractClosed` (`2,000,000`-bit mask) | Plain `def onesMask (n) := (1 <<< n) - 1` yields `14.0 KiB` `.olean` vs `256.5 KiB` closed `def` (`18.3x` smaller); `Unit -> Nat` thunk (`258.9 KiB`), `abbrev` (`258.2 KiB`), and `@[inline]` (`258.1 KiB`) still blow up | Define `def onesMask (n : Nat) : Nat := (1 <<< n) - 1` as a plain `def` (or mark closed helpers `noncomputable def`). |
| Kernel loop recursion (`termination_by` vs `2^64` Fuel `Nat.rec`) | Single-`Nat` `termination_by n` compiles to `WellFounded.Nat.fix` (matches Fuel speed `2.91s` vs `2.92s` at 13.3k iters, but bloats `.olean` `1.92x` with `omega` and marks `@[irreducible]`); `Prod.Lex` `termination_by (n, acc)` gets completely stuck at step 0 in `decide +kernel`; `2^64` Fuel (`18446744073709551616`) lazily unrolls with zero OOM | Use structural `Nat.rec` with `2^64` literal fuel for all non-structural kernel loops. |
| Table lookup in kernel (`4,096` entries) | `BinTree` is `~55x` faster net than `List.getD` and `~90x` faster than `Array.getD` (`1.11s / 296 MiB` vs `15.24s / 3.1 GiB` vs `24.18s / 5.1 GiB` for 150 lookups); `Array.getD` is `1.6x` slower than `List.getD` | Replace `List.getD` and `Array.getD` in kernel paths with a balanced `BinTree`. |
| Chunk packing (`4,096 x 64-bit` = `262 KiB`) | Direct index-function `packTree` is `2.9x` faster net and uses `44%` less RSS than linear `foldl` (`2.50s / 466 MiB` vs `5.67s / 832 MiB`; `foldl` times out `>30s` at `8,192 x 32-bit x 4`) | Pack wide bitvectors with divide-and-conquer `packTree` directly from an index function, avoiding intermediate `List` allocation. |
| Reduction tactics (`4.2M`-bit `Nat`, 50 squarings) | `decide +kernel` runs once in kernel (`0.63s` net, `101 KiB` `.olean`); both `reduce; rfl` (`1.25s` net) and `conv => rhs; reduce` (`1.45s` net) evaluate twice (MetaM + kernel); `CacheVal` materialization serializes the full raw `Nat` into `.olean` (`+524 KiB` per 4.2M-bit `Nat`) | Use `decide +kernel` for all boolean and equality checks. Reserve `CacheVal` with core `conv => rhs; reduce` strictly for small shared constants (`<< 15 MiB` total `.olean`). |

Always force intermediate large `Nat`s to WHNF numerals before reuse via `def load (x : Nat) (f : Nat → α) : α := if Nat.beq x 0 then f 0 else f x`, because kernel `let` bindings are lazy and otherwise duplicate GMP work across multiple uses.

## 5. Anti-pattern quick reference

| Symptom | Root cause | Positive replacement |
|---|---|---|
| Big-int squaring `~40%` slower than expected | `x * x` passes two distinct local `mpz` wrappers to `mpz_mul`, bypassing GMP `mpn_sqr` | Use `load x fun x => Nat.pow x 2` and bridge with `Nat.pow_two`. |
| Kernel lookup OOMs or crawls at `>100` entries | `Array.getD` reduces via `Array.toList` + bounds proofs; `List.getD` walks linearly | Store static tables in balanced `BinTree` with O(log N) bit/half indexing. |
| Packing many chunks into a `Nat` stalls | Linear `foldl` / `foldr` copies an O(N)-word GMP integer N times (`O(N^2)`) | Use balanced `packTree` with `leafD` batching directly over an index function. |
| `decide +kernel` gets stuck on `f ...` | Multi-argument `termination_by` emits generic `WellFounded.fix` over opaque `_proof_1`, or hot path carries `Quot.sound`/`Eq.rec`/`cast`/`Subtype` | Rewrite loop as structural `Nat.rec` with `2^64` fuel; strip proofs and `Subtype`/`Fin` out of the checker. |
| Single `.olean` balloons to tens/hundreds of MiB | LCNF `ExtractClosed` lifted a closed `1 <<< N`, `abbrev`/`@[inline]` mask, or `Unit -> Nat` thunk; or `CacheVal` materialized giant `Nat`s | Use plain `def onesMask (n) := (1 <<< n) - 1` or `noncomputable def`; verify directly with `decide +kernel` instead of caching giant literals. |
| `reduce; rfl` doubles runtime and spikes RAM | `Mathlib`'s `reduce` runs `Meta.reduce (skipTypes := false, skipProofs := false)` + `isDefEq`, then kernel re-evaluates | Use `decide +kernel` for verification; if materializing a small `CacheVal`, use core `conv => rhs; reduce`. |
| Peak RAM climbs monotonically to `50 to 100 GiB` across theorems | Unbarriered async `decide +kernel` burst accumulates `m_whnf_cache` across parallel workers | Insert shallow `PLift` drain barriers (`def barrier : PLift (P₁ ∧ ... ∧ Pₖ) := ⟨⟨h₁, ..., hₖ⟩⟩`) every batch of heavy theorems, referencing only already-proved theorems. |
| Multi-file build sits idle then times out | One heavy `Base` module (`>200s`) blocks all downstream leaves | Split heavy `Base` theorems into independent parallel leaf modules so the DAG stays wide and shallow. |
| Analytic/bridge proof hits `maxHeartbeats` timeout | Bare `simp`/`simpa`, polymorphic WHNF unfolding (`eLpNorm`/`MemLp`/integrals), nested lemma calls, or combinatorial typeclass synthesis | Apply [elaboration-and-simp.md](references/elaboration-and-simp.md) (`simp only`, explicit parameters, focused `have` helpers, `generalize` or `@[irreducible]`, and monomorphization). |

## 6. Multi-file sharding, `.olean` budget, and DAG balance

Design multi-file proof bundles around hard per-module budgets:

- **Module count and source caps.** Target `40 to 100` balanced modules (within Goldbach submission limits of `<= 128` files, `<= 128 KiB` per file, `<= 16 MiB` total source).
- **`.olean` size cap.** Keep every `.olean` **`<= 15 to 30 MiB`**. Giant `.olean` files (`200 to 725 MiB`) inflate deserialization RAM across every downstream importer and cause zram swap thrashing.
- **Wall time and RAM per module.** Target **`<= 400 to 600s` wall** and **`<= 16 to 32 GiB` peak RAM** per module so single modules never approach CI compile timeouts.
- **DAG width over depth.** Keep shared `Base` modules lightweight (`< 60s` wall, `< 15 MiB` `.olean`). Move independent verification batches (`endpoint_*`, `bounds_*`, orbit blocks) into parallel leaves.
- **Async drain barriers.** Place shallow `PLift` barriers between batches of heavy `decide +kernel` theorems. Never execute `decide +kernel` or `reduce` inside a `def` or `PLift` body (which runs synchronously on the Linux 8 MiB main thread).
- **CI concurrency profiles.** Use `4j1t` (4 jobs x 1 thread) when per-module peak RAM stays `<= 16 GiB` to maximize throughput. Drop to `2j2t` or `2j1t` when per-module peak RAM exceeds `30 GiB` to prevent zram thrashing.

For MetaM exponentiation thresholds, `Elab.async false` 8 MiB main-thread stack traps, local `.olean` cache masking, `precheck.py`, and Windows Job Object memory-wall testing (`mem_gate.py`), consult [lean-ci-memory-precommit](../../../toolkit/skills/lean-ci-memory-precommit/SKILL.md).

## 7. Mandatory pre-submit verification checklist

Verify every item against the real build artifacts before submission:

1. **Strict compiler flags.** Compile cleanly with `-DautoImplicit=false -DrelaxedAutoImplicit=false` and zero `sorry`/`admit`.
2. **Axiom audit.** Confirm `#print axioms` on entry theorems contains only a subset of `[propext, Classical.choice, Quot.sound]`.
3. **Profiler check.** Run `-Dprofiler=true` on the slowest modules to confirm no unbudgeted `elaboration`, `simp`, `typeclass inference`, or double-evaluation `reduce` hotspot remains.
4. **`.olean` size audit.** Confirm max `.olean` across all modules is `<= 30 MiB` (prefer `<= 15 MiB`).
5. **Wall, RAM, and DAG check.** Confirm every module fits within `<= 400 to 600s` wall and target RAM budget, and no single `Base` module stalls the critical path.
6. **Kernel replay and stack safety.** Run `leck` replay (`goldbach_cli.py leck check ...`), confirm zero `Elab.async false` or heavy `PLift` bodies, and test with production stack flags (`--tstack=131072` for worker threads where applicable).

## 8. Disclosed references

Load these sibling files only when the matching branch applies:

- [references/templates.md](references/templates.md) contains copy-ready, compile-verified Lean 4.36.0 skeletons for `load`, `Nat.pow x 2`, `onesMask`, 3-op XOR and `mBC` SWAR guards, `packTree`, `BinTree`, `2^64` Fuel `Nat.rec`, `conv => rhs; reduce`, `PLift` drain barriers, and dual-track bridge theorems.
- [references/benchmarks-v4.36.0.md](references/benchmarks-v4.36.0.md) holds the full reproducible Lean 4.36.0 micro-benchmark methodology, 5-trial median and range tables, profiler limiters, and empirical folklore corrections.
- [references/elaboration-and-simp.md](references/elaboration-and-simp.md) covers general Lean 4 elaboration, `simp`, `isDefEq`, WHNF freezing, helper splitting, and typeclass synthesis optimization (adapted from `cameronfreer/lean4-skills`, MIT license, with Goldbach static-guard alternatives).
