# Compile-verified Lean 4.36.0 pure-kernel templates

Every code block below is extracted verbatim from a single self-contained file compiled under `Lean (version 4.36.0, x86_64-w64-windows-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)` with `-DautoImplicit=false -DrelaxedAutoImplicit=false`, zero Mathlib imports, `exit 0`, zero warnings, and strictly standard axioms (`[propext, Classical.choice, Quot.sound]`).

## 0. Strict kernel evaluation barrier (`load`)

Kernel `let` bindings are lazy. Force a large intermediate `Nat` to a reduced WHNF numeral before reusing it across multiple branches or arithmetic operations.

```lean
def load {α : Type} (x : Nat) (f : Nat → α) : α :=
  if Nat.beq x 0 then f 0 else f x

theorem load_eq {α : Type} (x : Nat) (f : Nat → α) : load x f = f x := by
  unfold load
  split
  · next h => rw [Nat.beq_eq.mp h]
  · rfl
```

## 1. GMP squaring (`Nat.pow x 2`) and `Nat.pow_two` bridge

Use `Nat.pow x 2` instead of `x * x` so Lean's kernel calls GMP `mpz_pow_ui` (`mpn_sqr`, `~30%` faster on multi-million-bit integers).

```lean
def sqModMask (x mask : Nat) : Nat :=
  load (Nat.pow x 2) fun sq => sq &&& mask

theorem sqModMask_eq (x mask : Nat) : sqModMask x mask = (x * x) &&& mask := by
  rw [sqModMask, load_eq, show Nat.pow x 2 = x ^ 2 from rfl, Nat.pow_two]

theorem sqModMask_demo : sqModMask 123456789 0xffffffff = (123456789 * 123456789) &&& 0xffffffff := by
  decide +kernel
```

## 2. LCNF-safe bitmask (`onesMask`)

Define `onesMask` as a plain `def`. Do not mark it `abbrev` or `@[inline]`, and do not wrap a closed shift in `Unit → Nat`; all three still trigger LCNF `ExtractClosed` `.olean` bloat on Lean 4.36.0. Verified `0 B` `.olean` delta between `onesMask 2000000` and `onesMask 40`.

```lean
def onesMask (n : Nat) : Nat := (1 <<< n) - 1

theorem onesMask_eq (n : Nat) : onesMask n = 2 ^ n - 1 := by
  simp only [onesMask, Nat.shiftLeft_eq, Nat.one_mul]

def maskBig (x : Nat) : Nat := x &&& onesMask 2000000

theorem maskBig_demo : maskBig 987654321 = 987654321 := by
  decide +kernel
```

## 3. 3-op XOR carry-free check and `mBC` multi-lane guard

Certify zero carries into lane-boundary bits in 3 GMP operations (`^^^`, `+`, `&&&`), and certify lane guard bits in 1 GMP `&&&`.

```lean
def noCarryAt (a b carryMask : Nat) : Bool :=
  ((a ^^^ b ^^^ (a + b)) &&& carryMask) == 0

def lanesSafe (x mBC : Nat) : Bool :=
  (x &&& mBC) == 0

theorem noCarryAt_bit_false {a b m k : Nat}
    (h : noCarryAt a b m = true) (hm : m.testBit k = true) :
    (a + b).testBit k = (a.testBit k ^^ b.testBit k) := by
  unfold noCarryAt at h
  have hz : ((a ^^^ b ^^^ (a + b)) &&& m) = 0 := beq_iff_eq.mp h
  have htb : ((a ^^^ b ^^^ (a + b)) &&& m).testBit k = false := by
    rw [hz]; exact Nat.zero_testBit k
  rw [Nat.testBit_and, hm, Bool.and_true, Nat.testBit_xor, Nat.testBit_xor] at htb
  cases ha : a.testBit k <;> cases hb : b.testBit k <;> cases hab : (a + b).testBit k <;>
    simp_all

theorem lanesSafe_testBit {x mBC k : Nat}
    (h : lanesSafe x mBC = true) (hm : mBC.testBit k = true) :
    x.testBit k = false := by
  unfold lanesSafe at h
  have hz : x &&& mBC = 0 := beq_iff_eq.mp h
  have htb : (x &&& mBC).testBit k = false := by
    rw [hz]; exact Nat.zero_testBit k
  rw [Nat.testBit_and, hm, Bool.and_true] at htb
  exact htb

theorem swar_add_no_overflow :
    let mBC := 0x80808080
    let a   := 0x3f2a1507
    let b   := 0x20153a40
    lanesSafe a mBC = true ∧ lanesSafe b mBC = true ∧
    lanesSafe (a + b) mBC = true ∧ noCarryAt a b mBC = true := by
  decide +kernel
```

## 4. Balanced divide-and-conquer packer (`packTree` with `leafD`)

Avoid `O(N^2)` GMP bit-copying from linear `foldl` and avoid allocating intermediate `List` nodes by packing directly from an index function `f : Nat → Nat`.

```lean
def packLeaf (w : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, base =>
    load (packLeaf w f n (base + 1)) fun hi =>
      f base + (hi <<< w)

def packTree (w leafD : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | d, base =>
    if d ≤ leafD then
      packLeaf w f (1 <<< d) base
    else
      match d with
      | 0 => f base
      | d' + 1 =>
        let half := 1 <<< d'
        load (packTree w leafD f d' base) fun lo =>
        load (packTree w leafD f d' (base + half)) fun hi =>
          lo + (hi <<< (w * half))

theorem packLeaf_add (w : Nat) (f : Nat → Nat) :
    ∀ n m base,
      packLeaf w f (n + m) base =
        packLeaf w f n base + (packLeaf w f m (base + n) <<< (w * n))
  | 0, m, base => by
    simp only [Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.shiftLeft_zero, packLeaf]
  | n + 1, m, base => by
    rw [Nat.succ_add]
    simp only [packLeaf, load_eq]
    rw [packLeaf_add w f n m (base + 1)]
    have hidx : base + 1 + n = base + (n + 1) := by omega
    rw [hidx]
    simp only [Nat.shiftLeft_eq, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.mul_succ,
      Nat.add_assoc]

theorem packTree_eq_packLeaf (w leafD : Nat) (f : Nat → Nat) :
    ∀ d base, packTree w leafD f d base = packLeaf w f (1 <<< d) base
  | 0, base => by
    unfold packTree
    simp only [Nat.zero_le, ite_true]
  | d + 1, base => by
    unfold packTree
    split
    · rfl
    · simp only [load_eq]
      rw [packTree_eq_packLeaf w leafD f d base, packTree_eq_packLeaf w leafD f d (base + (1 <<< d))]
      have h2 : 1 <<< (d + 1) = (1 <<< d) + (1 <<< d) := by
        simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ, Nat.mul_two]
      rw [h2, packLeaf_add]

theorem packTree_demo :
    packTree 16 2 (fun i => i + 1) 4 0 = packLeaf 16 (fun i => i + 1) 16 0 := by
  decide +kernel
```

## 5. Balanced binary tree static lookup (`BinTree`)

Gives `O(log N)` lookup in kernel WHNF without `List.getD` linear scans or `Array.getD` bounds-proof overhead.

```lean
inductive BinTree where
  | leaf (v : Nat)
  | node (l r : BinTree)

def mkTree (f : Nat → Nat) : Nat → Nat → BinTree
  | 0, base => BinTree.leaf (f base)
  | d + 1, base => BinTree.node (mkTree f d base) (mkTree f d (base + (1 <<< d)))

def treeGet : Nat → BinTree → Nat → Nat
  | _, BinTree.leaf v, _ => v
  | 0, BinTree.node l _, _ => treeGet 0 l 0
  | d + 1, BinTree.node l r, idx =>
    let half := 1 <<< d
    if idx < half then treeGet d l idx else treeGet d r (idx - half)

theorem treeGet_mkTree (f : Nat → Nat) :
    ∀ d base idx, idx < 2 ^ d → treeGet d (mkTree f d base) idx = f (base + idx)
  | 0, base, idx, h => by
    have h0 : idx = 0 := by omega
    subst h0
    simp only [mkTree, treeGet, Nat.add_zero]
  | d + 1, base, idx, h => by
    simp only [mkTree, treeGet]
    have hpow : 1 <<< d = 2 ^ d := by simp only [Nat.shiftLeft_eq, Nat.one_mul]
    rw [hpow]
    split
    · next hlt => exact treeGet_mkTree f d base idx hlt
    · next hge =>
      have hsub : idx - 2 ^ d < 2 ^ d := by
        have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
        omega
      rw [treeGet_mkTree f d (base + 2 ^ d) (idx - 2 ^ d) hsub]
      congr 1
      omega

theorem treeGet_demo :
    treeGet 10 (mkTree (fun i => i * 7 + 3) 10 0) 731 = 731 * 7 + 3 := by
  decide +kernel
```

## 6. Large-literal fuel (`2^64`) structural `Nat.rec` loop

Lean 4.36.0 lazily unrolls `18446744073709551616` (`2^64`) fuel with zero OOM, avoids `WellFounded.fix` stuck reduction on multi-variable measures, avoids `omega` `.olean` bloat, and supports direct structural induction on `fuel`.

```lean
def stepLoop (n acc : Nat) : Nat :=
  ((acc * 1103515245 + 12345 + n) ^^^ (acc >>> 7)) &&& 0x7fffffff

def runFuel : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    if n = 0 then acc
    else
      load (stepLoop n acc) fun acc' =>
        let dec := (acc' &&& 1) + 1
        runFuel fuel (n - dec) acc'

theorem runFuel_bound : ∀ fuel n acc, acc < 0x80000000 → runFuel fuel n acc < 0x80000000
  | 0, _, _, hacc => hacc
  | fuel + 1, n, acc, hacc => by
    unfold runFuel
    split
    · exact hacc
    · rw [load_eq]
      apply runFuel_bound fuel
      unfold stepLoop
      have hle : (((acc * 1103515245 + 12345 + n) ^^^ (acc >>> 7)) &&& 0x7fffffff) ≤ 0x7fffffff :=
        Nat.and_le_right
      omega

theorem runFuel_demo : runFuel 18446744073709551616 5000 1 < 0x80000000 := by
  decide +kernel
```

## 7. `conv => rhs; reduce`, shallow `PLift` drain barrier, and dual-track bridge

Use `conv => rhs; reduce` (core Lean 4, zero Mathlib import, automatically closes `?v = rhs` via `rfl`) only for compact shared values. Use `PLift` solely as a shallow synchronization barrier referencing already-proved `theorem`s, never running `decide +kernel` inside `def`/`PLift`.

```lean
structure CacheVal {α : Type} (x : α) where
  val : α
  eq : val = x

noncomputable def smallCached : CacheVal (runFuel 18446744073709551616 30 1) := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; reduce

def checkCertFast (n bound : Nat) : Bool :=
  runFuel 18446744073709551616 n 1 < bound

theorem checkCertFast_sound (n bound : Nat) (h : checkCertFast n bound = true) :
    runFuel 18446744073709551616 n 1 < bound := by
  unfold checkCertFast at h
  exact decide_eq_true_eq.mp h

theorem cert_chunk_0 : runFuel 18446744073709551616 1000 1 < 0x80000000 :=
  checkCertFast_sound 1000 0x80000000 (by decide +kernel)

theorem cert_chunk_1 : runFuel 18446744073709551616 2000 1 < 0x80000000 :=
  checkCertFast_sound 2000 0x80000000 (by decide +kernel)

def drainBarrier_0 : PLift (
    (runFuel 18446744073709551616 1000 1 < 0x80000000) ∧
    (runFuel 18446744073709551616 2000 1 < 0x80000000)) :=
  ⟨⟨cert_chunk_0, cert_chunk_1⟩⟩
```

## Verification receipt

Compiled as a single file with:

```powershell
lean.exe -R <dir> -DautoImplicit=false -DrelaxedAutoImplicit=false -o verify_templates.olean verify_templates.lean
```

Result: `EXIT=0`, zero warnings, zero errors. `#print axioms` on all 17 declarations returned either `does not depend on any axioms` (`packTree_demo`, `treeGet_demo`) or a subset of `[propext, Classical.choice, Quot.sound]`. Replacing `onesMask 2000000` with `onesMask 40` produced identical `.olean` byte sizes (`520,848 B` vs `520,848 B`, `0 B` delta).
