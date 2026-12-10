import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDRows
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div04
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root06
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root12
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root14
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root16
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_1_75_2 : CacheVal (buildOrbitInputRowsSM 1 75 8 h_1_75.rows specL10 (indFn ind_75_2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_75_2 : CacheVal (towerA2SM specL10 1 cA1_1_75_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_75_2 : CacheVal (towerA3SM specL10 1 cA1_1_75_2.val cA2_1_75_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_75_2 : CacheVal (towerA4 specL10 1 cA2_1_75_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_75_2 : CacheVal (towerA5 specL10 1 cA2_1_75_2.val cA3_1_75_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_75_2 : CacheVal (towerA6 specL10 1 cA3_1_75_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_75_2 : CacheVal (towerA7 specL10 1 cA3_1_75_2.val cA4_1_75_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_1_75_2 : Tower7SM := ⟨cA1_1_75_2.val, cA2_1_75_2.val, cA3_1_75_2.val, cA4_1_75_2.val, cA5_1_75_2.val, cA6_1_75_2.val, cA7_1_75_2.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_75_2 : EnvOrbit 1 :=
  mkEnvOrbitUniformFromTwRowsMod h_1_75 (by decide) (by decide) specL10 valid_L10 10 (indFn ind_75_2) (by decide +kernel)
    cA1_1_75_2 cA2_1_75_2 cA3_1_75_2 cA4_1_75_2 cA5_1_75_2 cA6_1_75_2 cA7_1_75_2
    rowsL10 [544483841, 636035256, 510666803, 681819426, 949207049, 797405208, 701001558, 598723769] tw_1_75_2 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_17_2 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_17 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_17_2) (by decide +kernel)
    rowsL4 [184122936, 166021535, 137468012, 176210111, 200490755, 144855285, 134834873, 146902134] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_63_5 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_63 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_63_5) (by decide +kernel)
    rowsL6 [314610569, 261455182, 255358894, 273019014, 308319937, 288937186, 252550152, 243057343] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_65_3 : CacheVal (buildOrbitInputSM 3 65 8 h_3_65.word specL12 (indFn ind_65_3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_65_3 : CacheVal (towerA2SM specL12 3 cA1_3_65_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_65_3 : CacheVal (towerA3SM specL12 3 cA1_3_65_3.val cA2_3_65_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_65_3 : CacheVal (towerA4 specL12 3 cA2_3_65_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_65_3 : CacheVal (towerA5 specL12 3 cA2_3_65_3.val cA3_3_65_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_65_3 : CacheVal (towerA6 specL12 3 cA3_3_65_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_65_3 : CacheVal (towerA7 specL12 3 cA3_3_65_3.val cA4_3_65_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_65_3 : CacheVal (buildTower7SM specL12 3 cA1_3_65_3.val) := mkTower7SMC cA1_3_65_3 cA2_3_65_3 cA3_3_65_3 cA4_3_65_3 cA5_3_65_3 cA6_3_65_3 cA7_3_65_3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3_65_3 : CacheVal (quadPairSM 3 cTw_3_65_3.val 0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP1_3_65_3 : CacheVal (quadPairSM 3 cTw_3_65_3.val 2 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_65_3 : CacheVal (computeOrbitQuads 3 65 8 h_3_65.word specL12 (indFn ind_65_3)) :=
  mkQuadsSMFrom (by decide) valid_L12 cA1_3_65_3 cTw_3_65_3
    [cP0_3_65_3.val.1, cP0_3_65_3.val.2, cP1_3_65_3.val.1, cP1_3_65_3.val.2] (by
      have h0 : cP0_3_65_3.val = (quadAtSM 3 cTw_3_65_3.val 0, quadAtSM 3 cTw_3_65_3.val 1) := cP0_3_65_3.eq.trans (quadPairSM_eq ..)
      have h1 : cP1_3_65_3.val = (quadAtSM 3 cTw_3_65_3.val 2, quadAtSM 3 cTw_3_65_3.val 3) := cP1_3_65_3.eq.trans (quadPairSM_eq ..)
      change _ = [quadAtSM 3 cTw_3_65_3.val 0, quadAtSM 3 cTw_3_65_3.val 1, quadAtSM 3 cTw_3_65_3.val 2, quadAtSM 3 cTw_3_65_3.val 3]
      rw [h0, h1])
noncomputable def dirOrb_3_65_3 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_65 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_65_3) (by decide +kernel) cQ_3_65_3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_65_4 : CacheVal (buildOrbitInputSM 3 65 8 h_3_65.word specL4 (indFn ind_65_4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_65_4 : CacheVal (towerA2SM specL4 3 cA1_3_65_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_65_4 : CacheVal (towerA3SM specL4 3 cA1_3_65_4.val cA2_3_65_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_65_4 : CacheVal (towerA4 specL4 3 cA2_3_65_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_65_4 : CacheVal (towerA5 specL4 3 cA2_3_65_4.val cA3_3_65_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_65_4 : CacheVal (towerA6 specL4 3 cA3_3_65_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_65_4 : CacheVal (towerA7 specL4 3 cA3_3_65_4.val cA4_3_65_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_65_4 : CacheVal (buildTower7SM specL4 3 cA1_3_65_4.val) := mkTower7SMC cA1_3_65_4 cA2_3_65_4 cA3_3_65_4 cA4_3_65_4 cA5_3_65_4 cA6_3_65_4 cA7_3_65_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3_65_4 : CacheVal (quadPairSM 3 cTw_3_65_4.val 0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_65_4 : CacheVal (computeOrbitQuads 3 65 8 h_3_65.word specL4 (indFn ind_65_4)) :=
  mkQuadsSMFrom (by decide) valid_L4 cA1_3_65_4 cTw_3_65_4
    [cP0_3_65_4.val.1, cP0_3_65_4.val.2] (by
      have h0 : cP0_3_65_4.val = (quadAtSM 3 cTw_3_65_4.val 0, quadAtSM 3 cTw_3_65_4.val 1) := cP0_3_65_4.eq.trans (quadPairSM_eq ..)
      change _ = [quadAtSM 3 cTw_3_65_4.val 0, quadAtSM 3 cTw_3_65_4.val 1]
      rw [h0])
noncomputable def dirOrb_3_65_4 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_65 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_65_4) (by decide +kernel) cQ_3_65_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_65_11 : CacheVal (buildOrbitInputSM 3 65 8 h_3_65.word specL2 (indFn ind_65_11)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_65_11 : CacheVal (towerA2SM specL2 3 cA1_3_65_11.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_65_11 : CacheVal (towerA3SM specL2 3 cA1_3_65_11.val cA2_3_65_11.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_65_11 : CacheVal (towerA4 specL2 3 cA2_3_65_11.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_65_11 : CacheVal (towerA5 specL2 3 cA2_3_65_11.val cA3_3_65_11.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_65_11 : CacheVal (towerA6 specL2 3 cA3_3_65_11.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_65_11 : CacheVal (towerA7 specL2 3 cA3_3_65_11.val cA4_3_65_11.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_65_11 : CacheVal (buildTower7SM specL2 3 cA1_3_65_11.val) := mkTower7SMC cA1_3_65_11 cA2_3_65_11 cA3_3_65_11 cA4_3_65_11 cA5_3_65_11 cA6_3_65_11 cA7_3_65_11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR0_3_65_11 : CacheVal (quadAtSM 3 cTw_3_65_11.val 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_65_11 : CacheVal (computeOrbitQuads 3 65 8 h_3_65.word specL2 (indFn ind_65_11)) :=
  mkQuadsSMFrom (by decide) valid_L2 cA1_3_65_11 cTw_3_65_11
    [cR0_3_65_11.val] (by
      change _ = [quadAtSM 3 cTw_3_65_11.val 0]
      rw [cR0_3_65_11.eq])
noncomputable def dirOrb_3_65_11 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_65 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_65_11) (by decide +kernel) cQ_3_65_11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_87_2 : CacheVal (buildOrbitInputSM 3 87 8 h_3_87.word specL14 (indFn ind_87_2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_87_2 : CacheVal (towerA2SM specL14 3 cA1_3_87_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_87_2 : CacheVal (towerA3SM specL14 3 cA1_3_87_2.val cA2_3_87_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_87_2 : CacheVal (towerA4 specL14 3 cA2_3_87_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_87_2 : CacheVal (towerA5 specL14 3 cA2_3_87_2.val cA3_3_87_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_87_2 : CacheVal (towerA6 specL14 3 cA3_3_87_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_87_2 : CacheVal (towerA7 specL14 3 cA3_3_87_2.val cA4_3_87_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_87_2 : Tower7SM := ⟨cA1_3_87_2.val, cA2_3_87_2.val, cA3_3_87_2.val, cA4_3_87_2.val, cA5_3_87_2.val, cA6_3_87_2.val, cA7_3_87_2.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_87_2 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_87 (by decide) (by decide) specL14 valid_L14 14 (indFn ind_87_2) (by decide +kernel)
    cA1_3_87_2 cA2_3_87_2 cA3_3_87_2 cA4_3_87_2 cA5_3_87_2 cA6_3_87_2 cA7_3_87_2
    rowsL14 [287202617, 313840950, 337100043, 320634731, 338646467, 326442259, 362923753, 388234964] tw_3_87_2 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_87_3 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_87 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_87_3) (by decide +kernel)
    rowsL4 [137396209, 126892996, 91376512, 111461715, 131580130, 130252131, 128375789, 123241047] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_87_4 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_87 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_87_4) (by decide +kernel)
    rowsL2 [91404857, 115205819, 72646254, 89863240, 102898970, 46176637, 77840663, 92656719] (by decide +kernel)
end Task4791Bundle
