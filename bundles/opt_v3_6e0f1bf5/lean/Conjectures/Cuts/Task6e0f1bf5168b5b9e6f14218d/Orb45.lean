import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDRows
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div03
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root02
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root14
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root15
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root18
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_5_1 : EnvOrbit 1 :=
  mkEnvOrbitUniformMod h_1_5 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_5_1) (by decide +kernel)
    rowsL2 [134605869, 134476060, 155163709, 126450449, 109289496, 202588588, 137347575, 171983674] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_1_21_0 : CacheVal (buildOrbitInputSM 1 21 8 h_1_21.word specL6 (indFn ind_21_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_21_0 : CacheVal (towerA2SM specL6 1 cA1_1_21_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_21_0 : CacheVal (towerA3SM specL6 1 cA1_1_21_0.val cA2_1_21_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_21_0 : CacheVal (towerA4 specL6 1 cA2_1_21_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_21_0 : CacheVal (towerA5 specL6 1 cA2_1_21_0.val cA3_1_21_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_21_0 : CacheVal (towerA6 specL6 1 cA3_1_21_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_21_0 : CacheVal (towerA7 specL6 1 cA3_1_21_0.val cA4_1_21_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_1_21_0 : CacheVal (buildTower7SM specL6 1 cA1_1_21_0.val) := mkTower7SMC cA1_1_21_0 cA2_1_21_0 cA3_1_21_0 cA4_1_21_0 cA5_1_21_0 cA6_1_21_0 cA7_1_21_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR0_1_21_0 : CacheVal (quadAtSM 1 cTw_1_21_0.val 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR1_1_21_0 : CacheVal (quadAtSM 1 cTw_1_21_0.val 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_1_21_0 : CacheVal (computeOrbitQuads 1 21 8 h_1_21.word specL6 (indFn ind_21_0)) :=
  mkQuadsSMFrom (by decide) valid_L6 cA1_1_21_0 cTw_1_21_0
    [cR0_1_21_0.val, cR1_1_21_0.val] (by
      change _ = [quadAtSM 1 cTw_1_21_0.val 0, quadAtSM 1 cTw_1_21_0.val 1]
      rw [cR0_1_21_0.eq, cR1_1_21_0.eq])
noncomputable def dirOrb_1_21_0 : DirectOrbit 1 :=
  mkDirectOrbitC h_1_21 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_21_0) (by decide +kernel) cQ_1_21_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_69_2 : CacheVal (buildOrbitInputSM 3 69 8 h_3_69.word specL2 (indFn ind_69_2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_69_2 : CacheVal (towerA2SM specL2 3 cA1_3_69_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_69_2 : CacheVal (towerA3SM specL2 3 cA1_3_69_2.val cA2_3_69_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_69_2 : CacheVal (towerA4 specL2 3 cA2_3_69_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_69_2 : CacheVal (towerA5 specL2 3 cA2_3_69_2.val cA3_3_69_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_69_2 : CacheVal (towerA6 specL2 3 cA3_3_69_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_69_2 : CacheVal (towerA7 specL2 3 cA3_3_69_2.val cA4_3_69_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_69_2 : CacheVal (buildTower7SM specL2 3 cA1_3_69_2.val) := mkTower7SMC cA1_3_69_2 cA2_3_69_2 cA3_3_69_2 cA4_3_69_2 cA5_3_69_2 cA6_3_69_2 cA7_3_69_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR0_3_69_2 : CacheVal (quadAtSM 3 cTw_3_69_2.val 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_69_2 : CacheVal (computeOrbitQuads 3 69 8 h_3_69.word specL2 (indFn ind_69_2)) :=
  mkQuadsSMFrom (by decide) valid_L2 cA1_3_69_2 cTw_3_69_2
    [cR0_3_69_2.val] (by
      change _ = [quadAtSM 3 cTw_3_69_2.val 0]
      rw [cR0_3_69_2.eq])
noncomputable def dirOrb_3_69_2 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_69 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_69_2) (by decide +kernel) cQ_3_69_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_77_1 : CacheVal (buildOrbitInputSM 3 77 8 h_3_77.word specL30 (indFn ind_77_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_77_1 : CacheVal (towerA2SM specL30 3 cA1_3_77_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_77_1 : CacheVal (towerA3SM specL30 3 cA1_3_77_1.val cA2_3_77_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_77_1 : CacheVal (towerA4 specL30 3 cA2_3_77_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_77_1 : CacheVal (towerA5 specL30 3 cA2_3_77_1.val cA3_3_77_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_77_1 : CacheVal (towerA6 specL30 3 cA3_3_77_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_77_1 : CacheVal (towerA7 specL30 3 cA3_3_77_1.val cA4_3_77_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_77_1 : Tower7SM := ⟨cA1_3_77_1.val, cA2_3_77_1.val, cA3_3_77_1.val, cA4_3_77_1.val, cA5_3_77_1.val, cA6_3_77_1.val, cA7_3_77_1.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_77_1 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_77 (by decide) (by decide) specL30 valid_L30 30 (indFn ind_77_1) (by decide +kernel)
    cA1_3_77_1 cA2_3_77_1 cA3_3_77_1 cA4_3_77_1 cA5_3_77_1 cA6_3_77_1 cA7_3_77_1
    rowsL30 [398730546, 400978564, 397428841, 370075179, 356168156, 300685805, 335379434, 379916758] tw_3_77_1 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_77_2 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_77 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_77_2) (by decide +kernel)
    rowsL6 [95794027, 83680427, 112247193, 79433097, 130354924, 121220379, 109067240, 96516967] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_95_3 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_95 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_95_3) (by decide +kernel)
    rowsL12 [194108248, 279488508, 232554477, 215363116, 289182317, 315160963, 224744411, 204207212] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_95_4 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_95 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_95_4) (by decide +kernel)
    rowsL4 [136845821, 92714445, 103902766, 121672811, 134518387, 128738575, 148990518, 97740968] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_95_9 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_95 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_95_9) (by decide +kernel)
    rowsL2 [73178516, 68142088, 76942567, 74775159, 69616569, 90661781, 102245161, 86147520] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_99_1 : CacheVal (buildOrbitInputSM 3 99 8 h_3_99.word specL30 (indFn ind_99_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_99_1 : CacheVal (towerA2SM specL30 3 cA1_3_99_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_99_1 : CacheVal (towerA3SM specL30 3 cA1_3_99_1.val cA2_3_99_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_99_1 : CacheVal (towerA4 specL30 3 cA2_3_99_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_99_1 : CacheVal (towerA5 specL30 3 cA2_3_99_1.val cA3_3_99_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_99_1 : CacheVal (towerA6 specL30 3 cA3_3_99_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_99_1 : CacheVal (towerA7 specL30 3 cA3_3_99_1.val cA4_3_99_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_99_1 : Tower7SM := ⟨cA1_3_99_1.val, cA2_3_99_1.val, cA3_3_99_1.val, cA4_3_99_1.val, cA5_3_99_1.val, cA6_3_99_1.val, cA7_3_99_1.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_99_1 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_99 (by decide) (by decide) specL30 valid_L30 30 (indFn ind_99_1) (by decide +kernel)
    cA1_3_99_1 cA2_3_99_1 cA3_3_99_1 cA4_3_99_1 cA5_3_99_1 cA6_3_99_1 cA7_3_99_1
    rowsL30 [395189804, 287185022, 400756115, 377587857, 470616741, 421247635, 438612647, 410559505] tw_3_99_1 rfl (by decide +kernel)
end Task4791Bundle
