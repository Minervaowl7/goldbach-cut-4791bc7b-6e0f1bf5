-- 在递归之前规约商和剩余类，避免把未计算的算术表达式层层传下去。
def stepFast (q p z : ℕ) (f : ℕ → ℕ → ℕ) (a n : ℕ) : ℕ :=
  if Nat.ble p n then
    Nat.sub (f a n) (Nat.casesOn (Nat.div n p) 0 fun m =>
      Nat.casesOn (Nat.mod (Nat.mul a z) q) (f 0 m.succ) (fun b => f b.succ m.succ))
  else f a n

theorem extendFast {q w p z : ℕ} {f : ℕ → ℕ → ℕ} (hq : 0 < q) (hp : p.Prime) (cw : p.Coprime w)
    (cq : p.Coprime q) (hz : UnitInv q p z) (hf : RankCorrect q w f) :
    RankCorrect q (w * p) (stepFast q p z f) := by
  intro a ha hc n
  rw [Rank.extend hq hp cw cq hz hf a ha hc n]
  unfold step stepFast
  simp only [Nat.ble_eq, ← Nat.not_lt]
  by_cases hlt : n < p
  · simp only [hlt, not_true_eq_false, ite_false, Nat.div_eq_of_lt hlt]
    have cop : (Nat.mod (a * z) q).Coprime q := (hz ⟨a, ha⟩ hc).1
    rw [← hf (Nat.mod (a * z) q) (Nat.mod_lt _ hq) cop 0]
    simp [count, points]
  · simp only [hlt, not_false_eq_true, ite_true]
    change f a n - f (Nat.mod (a * z) q) (n / p) =
      f a n - Nat.casesOn (n / p) 0 (fun m =>
        Nat.casesOn (Nat.mod (a * z) q) (f 0 m.succ) (fun b => f b.succ m.succ))
    have hpos := (Nat.le_div_iff_mul_le hp.pos).2 (show 1 * p ≤ n by simpa using Nat.le_of_not_lt hlt)
    cases hd : n / p with
    | zero => omega
    | succ m => cases Nat.mod (a * z) q <;> rfl
