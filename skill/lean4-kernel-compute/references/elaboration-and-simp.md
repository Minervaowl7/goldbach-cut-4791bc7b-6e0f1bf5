# Lean 4 elaboration, `simp`, `isDefEq`, and typeclass performance guide

Adapted from `cameronfreer/lean4-skills` (`plugins/lean4/skills/lean4/references/performance-optimization.md`, MIT license), extended with Goldbach static-guard alternatives and Gen-3 pure-kernel boundaries.

Use this reference when `-Dprofiler=true` shows time spent in `elaboration`, `tactic execution`, `simp`, `typeclass inference`, or `isDefEq` rather than kernel GMP reduction.

## 1. Profile and trace before editing

Identify the exact slow tactic or typeclass query before refactoring:

```lean
-- Declaration-scoped timing profile (preferred CLI fallback when LSP lean_profile_proof is unavailable)
set_option profiler true in
theorem slow_lemma ... := by ...

-- Per-tactic heartbeat and step tracing
set_option trace.profiler true in
theorem slow_lemma ... := by ...

-- Diagnose WHNF / definitional equality blowups
set_option trace.Meta.isDefEq true in
theorem slow_lemma ... := by ...

-- Diagnose slow or looping typeclass synthesis
set_option trace.Meta.synthInstance true in
theorem slow_lemma ... := by ...
```

Use `set_option maxHeartbeats N in` (and `set_option synthInstance.maxHeartbeats N in` or `set_option synthInstance.maxSize N in`) only as a scoped single-declaration diagnostic knob while profiling. Never apply `set_option maxHeartbeats 0` file-globally, because it hides runaway WHNF unfolding across the entire module.

## 2. Tactic and `simp` hygiene

| Slow tactic | Root cause | Positive replacement |
|---|---|---|
| Bare `simp`, `simp [*]`, `simpa`, `simp_all` | Searches the entire Mathlib simp database on every subterm | Run `simp?` once, then lock the minimal list with `simp only [h1, h2]` or `simpa only [...] using ...`. |
| `dsimp` after unfolding large `let` chains | Expands all definitions transparently into `m_whnf_cache` | Use `dsimp only [...]` or `extract_lets`. |
| `simp [f]` to unfold one definition | Triggers full simp traversal and fails on `@[irreducible]` defs | Use `rw [f]` or `unfold f` at the exact target site. |
| `exact?` / `apply?` / `aesop` | Broad global lemma search | Replace with the explicit lemma application. |
| `ring` / `linarith` / `nlinarith` / `field_simp` on large goals | Exponential term expansion across many hypotheses | Break into small intermediate `have` bounds, pass explicit hypotheses to `nlinarith [h1, h2]`, and close each step separately. |
| `decide` on medium/large computations | Evaluates in MetaM `whnf` instead of kernel | Use `decide +kernel` for pure computations, or prove structurally. |

## 3. Pattern 1: prevent WHNF unfolding of complex definitions

When complex definitions (such as `Finset.sum`, `LSeries.term`, integrals, `eLpNorm`, `MemLp`, `Integrable`, or `ContinuousOn`) sit inside polymorphic combinators, Lean's type checker unfolds them during `isDefEq` and chases typeclass instances through every inner layer.

### General Lean 4 / Mathlib pattern (`@[irreducible]` wrapper)

1. Wrap the complex expression in an `@[irreducible] def` with explicit parameters (avoid relying on `section` `variable`s inside `@[irreducible]` wrappers).
2. Pre-prove normal (non-irreducible) helper lemmas (`Measurable`, boundedness, `MemLp`, integrability) once by manually unfolding with `rw [wrapper]`.
3. Pin polymorphic parameters explicitly (`(p := (2 : ℝ≥0∞))`, `(μ := μ)`, `(p := 2) (q := 2)` on Hölder) and bind repeated complex terms once with `let`.

```lean
@[irreducible]
def blockAvgFrozen {Ω : Type*} (f : ℝ → ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  fun ω ↦ blockAvg f X 0 n ω

lemma blockAvgFrozen_eq {Ω : Type*} (f : ℝ → ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) :
    blockAvg f X 0 n = blockAvgFrozen f X n := by
  rw [blockAvgFrozen]
```

### Goldbach static-guard-safe alternative (`Conjectures.*` files)

Goldbach's static guard bans `@[irreducible]`, `irreducible_def`, and `opaque`. Achieve the same MetaM isolation with guard-compliant syntax:

1. Abstract large terms before tactics with `generalize hX : bigDef = X at *`.
2. Pin polymorphic type parameters explicitly at every call site (for example, `integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2)` and `(μ := volume)` on `Continuous.intervalIntegrable`).
3. Pre-prove standalone helper lemmas over concrete types and call them with `exact` / `refine` instead of re-elaborating the same bound inline.
4. Bind repeated subexpressions once with `let` so Lean elaborates them once.

## 4. Pattern 2: break nested lemma applications into focused helpers

Nesting 3 or more applications of a complex lemma inside one tactic block compounds unification cost and triggers deterministic timeouts even when each call is individually cheap.

1. Give each application its own named `have` helper with an explicit type signature.
2. Combine the helpers in a final shallow `calc` or `rw [h1, h2, h3]` chain.

```lean
have h_step1 : IntermediateA := by exact complex_lemma ...
have h_step2 : IntermediateB := by exact complex_lemma ...
have h_step3 : IntermediateC := by exact complex_lemma ...
calc TargetLHS
    = _ := by rw [h_step1]
  _ = TargetRHS := by rw [h_step2, h_step3]
```

## 5. Pattern 3: monomorphization and typeclass synthesis hygiene

When a theorem **declaration itself** times out before reaching the proof body, the limiter is combinatorial typeclass synthesis across generic parameters.

1. **Specialize first, generalize later.** Replace 15+ generic typeclass parameters with concrete types (`ℝ`, `ℂ`, `ℕ`, `EuclideanSpace ℝ (Fin 2)`), prove the theorem cleanly, and generalize only if downstream callers require polymorphism.
2. **Cache local instances cleanly.** Use `haveI` / `letI` once at the top of a proof when introducing a local `NeZero`, `Fact`, or `IsProbabilityMeasure` instance instead of re-synthesizing it inside every subgoal.
3. **Avoid excessive `maxSynthPendingDepth` increases.** If `set_option trace.Meta.synthInstance true in` shows deep diamond loops, pin the concrete type or pass the instance explicitly (`@lemma _ inst ...`) rather than widening synthesis depth.

## 6. Boundary with Gen-3 pure-kernel compute rules

| Situation | Elaboration rule (`MetaM`) | Gen-3 kernel rule (`decide +kernel`) |
|---|---|---|
| Preventing unfolding of analytic defs | Use `@[irreducible]` (general) or `generalize` (Goldbach) | Never mark kernel-reduced compute functions `@[irreducible]`; `decide +kernel` must unfold them. |
| Short alias for a type or expression | `abbrev P := EuclideanSpace ℝ (Fin 2)` is fine for types | Never use `abbrev` or `@[inline]` for large bitmask helpers (`(1 <<< N) - 1`), because LCNF inlines them before `ExtractClosed` and bloats `.olean`. |
| `let` bindings | `let` shares elaboration of analytic terms | Inside kernel `Nat` loops, bare `let` is lazy; use strict `load x fun x => ...` to avoid duplicate GMP evaluation. |
| Large numeric checks | Avoid `decide` in MetaM | Use `decide +kernel` (never `native_decide`). |
