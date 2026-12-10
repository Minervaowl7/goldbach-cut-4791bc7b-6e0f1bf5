import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDRows
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div06
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root02
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root15
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root18
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_1_21_1 : CacheVal (buildOrbitInputSM 1 21 8 h_1_21.word specL6 (indFn ind_21_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_21_1 : CacheVal (towerA2SM specL6 1 cA1_1_21_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_21_1 : CacheVal (towerA3SM specL6 1 cA1_1_21_1.val cA2_1_21_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_21_1 : CacheVal (towerA4 specL6 1 cA2_1_21_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_21_1 : CacheVal (towerA5 specL6 1 cA2_1_21_1.val cA3_1_21_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_21_1 : CacheVal (towerA6 specL6 1 cA3_1_21_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_21_1 : CacheVal (towerA7 specL6 1 cA3_1_21_1.val cA4_1_21_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_1_21_1 : CacheVal (buildTower7SM specL6 1 cA1_1_21_1.val) := mkTower7SMC cA1_1_21_1 cA2_1_21_1 cA3_1_21_1 cA4_1_21_1 cA5_1_21_1 cA6_1_21_1 cA7_1_21_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR0_1_21_1 : CacheVal (quadAtSM 1 cTw_1_21_1.val 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR1_1_21_1 : CacheVal (quadAtSM 1 cTw_1_21_1.val 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_1_21_1 : CacheVal (computeOrbitQuads 1 21 8 h_1_21.word specL6 (indFn ind_21_1)) :=
  mkQuadsSMFrom (by decide) valid_L6 cA1_1_21_1 cTw_1_21_1
    [cR0_1_21_1.val, cR1_1_21_1.val] (by
      change _ = [quadAtSM 1 cTw_1_21_1.val 0, quadAtSM 1 cTw_1_21_1.val 1]
      rw [cR0_1_21_1.eq, cR1_1_21_1.eq])
noncomputable def dirOrb_1_21_1 : DirectOrbit 1 :=
  mkDirectOrbitC h_1_21 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_21_1) (by decide +kernel) cQ_1_21_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_1_21_2 : CacheVal (buildOrbitInputSM 1 21 8 h_1_21.word specL2 (indFn ind_21_2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_21_2 : CacheVal (towerA2SM specL2 1 cA1_1_21_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_21_2 : CacheVal (towerA3SM specL2 1 cA1_1_21_2.val cA2_1_21_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_21_2 : CacheVal (towerA4 specL2 1 cA2_1_21_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_21_2 : CacheVal (towerA5 specL2 1 cA2_1_21_2.val cA3_1_21_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_21_2 : CacheVal (towerA6 specL2 1 cA3_1_21_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_21_2 : CacheVal (towerA7 specL2 1 cA3_1_21_2.val cA4_1_21_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_1_21_2 : CacheVal (buildTower7SM specL2 1 cA1_1_21_2.val) := mkTower7SMC cA1_1_21_2 cA2_1_21_2 cA3_1_21_2 cA4_1_21_2 cA5_1_21_2 cA6_1_21_2 cA7_1_21_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR0_1_21_2 : CacheVal (quadAtSM 1 cTw_1_21_2.val 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_1_21_2 : CacheVal (computeOrbitQuads 1 21 8 h_1_21.word specL2 (indFn ind_21_2)) :=
  mkQuadsSMFrom (by decide) valid_L2 cA1_1_21_2 cTw_1_21_2
    [cR0_1_21_2.val] (by
      change _ = [quadAtSM 1 cTw_1_21_2.val 0]
      rw [cR0_1_21_2.eq])
noncomputable def dirOrb_1_21_2 : DirectOrbit 1 :=
  mkDirectOrbitC h_1_21 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_21_2) (by decide +kernel) cQ_1_21_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_5_0 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_5 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_5_0) (by decide +kernel)
    rowsL4 [96905336, 121461644, 133681255, 105656463, 153008796, 101027729, 151453298, 124126320] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_35_4 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_35 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_35_4) (by decide +kernel)
    rowsL6 [129245412, 146522546, 151828879, 197937050, 149588314, 267203220, 228842236, 177499408] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_77_3 : CacheVal (buildOrbitInputSM 3 77 8 h_3_77.word specL30 (indFn ind_77_3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_77_3 : CacheVal (towerA2SM specL30 3 cA1_3_77_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_77_3 : CacheVal (towerA3SM specL30 3 cA1_3_77_3.val cA2_3_77_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_77_3 : CacheVal (towerA4 specL30 3 cA2_3_77_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_77_3 : CacheVal (towerA5 specL30 3 cA2_3_77_3.val cA3_3_77_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_77_3 : CacheVal (towerA6 specL30 3 cA3_3_77_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_77_3 : CacheVal (towerA7 specL30 3 cA3_3_77_3.val cA4_3_77_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_77_3 : Tower7SM := ⟨cA1_3_77_3.val, cA2_3_77_3.val, cA3_3_77_3.val, cA4_3_77_3.val, cA5_3_77_3.val, cA6_3_77_3.val, cA7_3_77_3.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_77_3 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_77 (by decide) (by decide) specL30 valid_L30 30 (indFn ind_77_3) (by decide +kernel)
    cA1_3_77_3 cA2_3_77_3 cA3_3_77_3 cA4_3_77_3 cA5_3_77_3 cA6_3_77_3 cA7_3_77_3
    rowsL30 [267087812, 325809617, 363971591, 375706641, 389040859, 352098044, 436577552, 478391818] tw_3_77_3 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_77_8 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_77 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_77_8) (by decide +kernel)
    rowsL2 [77619536, 104786849, 77951960, 53712263, 66003364, 64033078, 69253732, 99465321] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_99_2 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_99 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_99_2) (by decide +kernel)
    rowsL6 [151431559, 133486985, 143603184, 84330965, 88052029, 101667234, 121502310, 106284729] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_99_3 : CacheVal (buildOrbitInputSM 3 99 8 h_3_99.word specL30 (indFn ind_99_3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_99_3 : CacheVal (towerA2SM specL30 3 cA1_3_99_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_99_3 : CacheVal (towerA3SM specL30 3 cA1_3_99_3.val cA2_3_99_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_99_3 : CacheVal (towerA4 specL30 3 cA2_3_99_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_99_3 : CacheVal (towerA5 specL30 3 cA2_3_99_3.val cA3_3_99_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_99_3 : CacheVal (towerA6 specL30 3 cA3_3_99_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_99_3 : CacheVal (towerA7 specL30 3 cA3_3_99_3.val cA4_3_99_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_99_3 : Tower7SM := ⟨cA1_3_99_3.val, cA2_3_99_3.val, cA3_3_99_3.val, cA4_3_99_3.val, cA5_3_99_3.val, cA6_3_99_3.val, cA7_3_99_3.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_99_3 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_99 (by decide) (by decide) specL30 valid_L30 30 (indFn ind_99_3) (by decide +kernel)
    cA1_3_99_3 cA2_3_99_3 cA3_3_99_3 cA4_3_99_3 cA5_3_99_3 cA6_3_99_3 cA7_3_99_3
    rowsL30 [404593385, 332476106, 344059444, 409356672, 422349774, 380634267, 338639977, 433656445] tw_3_99_3 rfl (by decide +kernel)
end Task4791Bundle
