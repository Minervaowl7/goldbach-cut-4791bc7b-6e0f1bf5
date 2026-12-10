import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseAna4
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Mod01
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Mod02
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Mod03
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Mod04
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Mod05
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Mod06
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Mod07
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Mod08
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Mod09
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Mod10
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Mod11
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Mod12
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Mod13
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Mod14
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Mod15

namespace Task4791Entry

theorem psiAP_nat_eq_mesh_psi (q a n : ℕ) :
    Conjectures.Goldbach.GmUnsmoothPsiApAux.psiAP (n : ℝ) q a = Low43.Mesh.psi q a n := by
  unfold Conjectures.Goldbach.GmUnsmoothPsiApAux.psiAP Low43.Mesh.psi
  rw [Nat.floor_natCast]
  have hsub : (Finset.Icc 1 n).filter (fun k => Nat.ModEq q k a) ⊆
      (Finset.range (n + 1)).filter (fun k => Nat.mod k q = Nat.mod a q) := by
    intro k hk
    obtain ⟨hI, hmod⟩ := Finset.mem_filter.mp hk
    obtain ⟨_, hkn⟩ := Finset.mem_Icc.mp hI
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmod⟩
  refine Finset.sum_subset hsub ?_
  intro k hk hnot
  obtain ⟨hr, hmod⟩ := Finset.mem_filter.mp hk
  have hkn : k ≤ n := by have := Finset.mem_range.mp hr; omega
  have hk0 : k = 0 := by
    by_contra hnz
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hkn⟩, hmod⟩)
  subst hk0
  simp

theorem lowBand_of_psi {q : ℕ} (hq : q ∈ Task4791Analytic.oddComps105)
    (h : Task4791Bridge.LowBandPsiOK q) :
    ∀ a < q, a.Coprime q → ∀ x : ℕ, 10 ^ 12 ≤ x → x ≤ Task4791Analytic.highCut q →
      |Task4791Analytic.thetaAP x q a - (x : ℝ) / (q.totient : ℝ)| ≤
        Task4791Analytic.rhsTheta (x : ℝ) := fun a ha hcop x hxLo hxHi => by
  obtain ⟨hlo, hhi⟩ := h a ha hcop x hxLo hxHi
  exact Task4791Analytic.theta_of_psi_low hq ha hcop hxLo
    (by rw [psiAP_nat_eq_mesh_psi]; exact hlo)
    (by rw [psiAP_nat_eq_mesh_psi]; exact hhi)

theorem theta_all_odd_comps (x1 x2 x3 : ℕ)
    (h3 : 3 ≤ x1) (hle105 : x1 ≤ 105) (hodd : Odd x1) (hnp : ¬Nat.Prime x1)
    (hlt : x2 < x1) (hcop : x2.Coprime x1) (hx12 : 10 ^ 12 ≤ x3) :
    |Task4791Analytic.thetaAP x3 x1 x2 - (x3 : ℝ) / (x1.totient : ℝ)| ≤
      Task4791Analytic.rhsTheta (x3 : ℝ) := by
  have hmem : x1 ∈ Task4791Analytic.oddComps105 :=
    Task4791Analytic.mem_oddComps105 h3 hle105 hodd hnp
  by_cases hx : Task4791Analytic.highCut x1 ≤ x3
  · exact Task4791Analytic.theta_high_band hmem hlt hcop hx
  · have hle : x3 ≤ Task4791Analytic.highCut x1 := by omega
    have hmem' := hmem
    simp only [Task4791Analytic.oddComps105, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lowBand_of_psi hmem' Task4791Bundle.low_9 x2 hlt hcop x3 hx12 hle
    · exact lowBand_of_psi hmem' Task4791Bundle.low_15 x2 hlt hcop x3 hx12 hle
    · exact lowBand_of_psi hmem' Task4791Bundle.low_21 x2 hlt hcop x3 hx12 hle
    · exact lowBand_of_psi hmem' Task4791Bundle.low_25 x2 hlt hcop x3 hx12 hle
    · exact lowBand_of_psi hmem' Task4791Bundle.low_27 x2 hlt hcop x3 hx12 hle
    · exact lowBand_of_psi hmem' Task4791Bundle.low_33 x2 hlt hcop x3 hx12 hle
    · exact lowBand_of_psi hmem' Task4791Bundle.low_35 x2 hlt hcop x3 hx12 hle
    · exact lowBand_of_psi hmem' Task4791Bundle.low_39 x2 hlt hcop x3 hx12 hle
    · exact lowBand_of_psi hmem' Task4791Bundle.low_45 x2 hlt hcop x3 hx12 hle
    · exact lowBand_of_psi hmem' Task4791Bundle.low_49 x2 hlt hcop x3 hx12 hle
    · exact lowBand_of_psi hmem' Task4791Bundle.low_51 x2 hlt hcop x3 hx12 hle
    · exact lowBand_of_psi hmem' Task4791Bundle.low_55 x2 hlt hcop x3 hx12 hle
    · exact lowBand_of_psi hmem' Task4791Bundle.low_57 x2 hlt hcop x3 hx12 hle
    · exact lowBand_of_psi hmem' Task4791Bundle.low_63 x2 hlt hcop x3 hx12 hle
    · exact lowBand_of_psi hmem' Task4791Bundle.low_65 x2 hlt hcop x3 hx12 hle
    · exact lowBand_of_psi hmem' Task4791Bundle.low_69 x2 hlt hcop x3 hx12 hle
    · exact lowBand_of_psi hmem' Task4791Bundle.low_75 x2 hlt hcop x3 hx12 hle
    · exact lowBand_of_psi hmem' Task4791Bundle.low_77 x2 hlt hcop x3 hx12 hle
    · exact lowBand_of_psi hmem' Task4791Bundle.low_81 x2 hlt hcop x3 hx12 hle
    · exact lowBand_of_psi hmem' Task4791Bundle.low_85 x2 hlt hcop x3 hx12 hle
    · exact lowBand_of_psi hmem' Task4791Bundle.low_87 x2 hlt hcop x3 hx12 hle
    · exact lowBand_of_psi hmem' Task4791Bundle.low_91 x2 hlt hcop x3 hx12 hle
    · exact lowBand_of_psi hmem' Task4791Bundle.low_93 x2 hlt hcop x3 hx12 hle
    · exact lowBand_of_psi hmem' Task4791Bundle.low_95 x2 hlt hcop x3 hx12 hle
    · exact lowBand_of_psi hmem' Task4791Bundle.low_99 x2 hlt hcop x3 hx12 hle
    · exact lowBand_of_psi hmem' Task4791Bundle.low_105 x2 hlt hcop x3 hx12 hle

end Task4791Entry

theorem Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → ¬Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 h3 hle105 hodd hnp hlt hcop hx12
  have hmem : x1 ∈ Task4791Analytic.oddComps105 :=
    Task4791Analytic.mem_oddComps105 h3 hle105 hodd hnp
  have hth := Task4791Entry.theta_all_odd_comps x1 x2 x3 h3 hle105 hodd hnp hlt hcop hx12
  obtain ⟨hdiff_nn, hdiff_le⟩ := Task4791Analytic.psi_sub_theta_ap_bounds hmem hlt hcop hx12
  obtain ⟨_, _, _, _, _, _, _, _, _, hres600, _⟩ := Task4791Analytic.oddComps105_props x1 hmem
  have hpsi_eq : (∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1,
      ArithmeticFunction.vonMangoldt x11) = Conjectures.Goldbach.GmUnsmoothPsiApAux.psiAP (x3 : ℝ) x1 x2 := by
    rw [Task4791Entry.psiAP_nat_eq_mesh_psi]
    rfl
  rw [hpsi_eq]
  have hx1 : (1 : ℝ) ≤ (x3 : ℝ) := by exact_mod_cast (by omega : 1 ≤ x3)
  have hlog_nn : 0 ≤ Real.log (x3 : ℝ) := Real.log_nonneg hx1
  have hsq_nn : 0 ≤ Real.sqrt (x3 : ℝ) := Real.sqrt_nonneg _
  have hcbrt_nn : 0 ≤ (2 : ℝ) * (x3 : ℝ) ^ (1 / 3 : ℝ) * Real.log (x3 : ℝ) := by positivity
  have hlog4_ge : (1 : ℝ) ≤ Real.log (4 : ℝ) := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9, h4]
  have hpen_le : (Task4791Analytic.resPenNum x1 : ℝ) / 1000000 ≤ Real.log (4 : ℝ) := by
    have h1 : (Task4791Analytic.resPenNum x1 : ℝ) ≤ 600000 := by exact_mod_cast hres600
    linarith only [h1, hlog4_ge]
  have hpen_mul : (Task4791Analytic.resPenNum x1 : ℝ) / 1000000 * Real.sqrt (x3 : ℝ) ≤
      Real.log (4 : ℝ) * Real.sqrt (x3 : ℝ) :=
    mul_le_mul_of_nonneg_right hpen_le hsq_nn
  have hlog4_mul_nn : 0 ≤ Real.log (4 : ℝ) * Real.sqrt (x3 : ℝ) := by nlinarith
  unfold Task4791Analytic.rhsTheta at hth
  rcases abs_le.mp hth with ⟨hlo, hhi⟩
  rw [abs_le]
  exact ⟨by linarith only [hlo, hdiff_nn, hlog4_mul_nn, hcbrt_nn],
         by linarith only [hhi, hdiff_le, hpen_mul, hcbrt_nn]⟩
