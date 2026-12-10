import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDRows
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div04
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div07
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div09
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root05
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root12
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root14
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_1_45_2 : CacheVal (buildOrbitInputSM 1 45 8 h_1_45.word specL12 (indFn ind_45_2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_45_2 : CacheVal (towerA2SM specL12 1 cA1_1_45_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_45_2 : CacheVal (towerA3SM specL12 1 cA1_1_45_2.val cA2_1_45_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_45_2 : CacheVal (towerA4 specL12 1 cA2_1_45_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_45_2 : CacheVal (towerA5 specL12 1 cA2_1_45_2.val cA3_1_45_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_45_2 : CacheVal (towerA6 specL12 1 cA3_1_45_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_45_2 : CacheVal (towerA7 specL12 1 cA3_1_45_2.val cA4_1_45_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_1_45_2 : Tower7SM := ⟨cA1_1_45_2.val, cA2_1_45_2.val, cA3_1_45_2.val, cA4_1_45_2.val, cA5_1_45_2.val, cA6_1_45_2.val, cA7_1_45_2.val⟩
def th_1_45_2 : List ℕ := [1006199901, 949865931, 701550227, 653908231, 732826252, 704845299, 878769782, 853837675]
def blk_1_45_2_0 : List ℕ × List (List ℤ) := ([0, 2], [rowsL12.getD 0 [], rowsL12.getD 2 [], rowsL12.getD 4 []])
def blk_1_45_2_1 : List ℕ × List (List ℤ) := ([1, 3], [rowsL12.getD 1 [], rowsL12.getD 3 [], rowsL12.getD 5 []])
def blks_1_45_2 : List (List ℕ × List (List ℤ)) := [blk_1_45_2_0, blk_1_45_2_1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_1_45_2_0 : checkBlockMod 1 4 (wbsModValOf 1) tw_1_45_2 blk_1_45_2_0.1 blk_1_45_2_0.2 th_1_45_2 = true := by decide +kernel
private def _sync_1_45_2_0 : PLift (checkBlockMod 1 4 (wbsModValOf 1) tw_1_45_2 blk_1_45_2_0.1 blk_1_45_2_0.2 th_1_45_2 = true) := ⟨p_1_45_2_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_1_45_2_1 : checkBlockMod 1 4 (wbsModValOf 1) tw_1_45_2 blk_1_45_2_1.1 blk_1_45_2_1.2 th_1_45_2 = true := by decide +kernel
private def _sync_1_45_2_1 : PLift (checkBlockMod 1 4 (wbsModValOf 1) tw_1_45_2 blk_1_45_2_1.1 blk_1_45_2_1.2 th_1_45_2 = true) := ⟨p_1_45_2_1⟩
noncomputable def envOrb_1_45_2 : EnvOrbit 1 :=
  mkEnvOrbitBlocksMod h_1_45 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_45_2) (by decide +kernel)
    cA1_1_45_2 cA2_1_45_2 cA3_1_45_2 cA4_1_45_2 cA5_1_45_2 cA6_1_45_2 cA7_1_45_2
    rowsL12 th_1_45_2 blks_1_45_2 rfl (by decide +kernel) tw_1_45_2 rfl (by
      intro blk hblk
      simp only [blks_1_45_2, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl
      · exact p_1_45_2_0
      · exact p_1_45_2_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_13_3 : EnvOrbit 2 :=
  mkEnvOrbitMod h_2_13 (by decide) (by decide) specL3 valid_L3 3 (indFn ind_13_3) (by decide +kernel)
    rowsL3 [[133025751, 205720173, 198518714, 93726870, 118112285, 135441842, 148505700, 156151170], [103254646, 140380329, 126290124, 127793222, 141904686, 101325599, 122164606, 150507318], [75358828, 130957481, 135176271, 134527365, 166469800, 143064735, 112636565, 108927082]] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_63_3 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_63 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_63_3) (by decide +kernel)
    rowsL6 [162030650, 168899491, 173525771, 270139941, 261889876, 358246726, 346284448, 213542890] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_23_2 : CacheVal (buildOrbitInputSM 3 23 16 h_3_23.word specL2 (indFn ind_23_2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_23_2 : CacheVal (towerA2SM specL2 3 cA1_3_23_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_23_2 : CacheVal (towerA3SM specL2 3 cA1_3_23_2.val cA2_3_23_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_23_2 : CacheVal (towerA4 specL2 3 cA2_3_23_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_23_2 : CacheVal (towerA5 specL2 3 cA2_3_23_2.val cA3_3_23_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_23_2 : CacheVal (towerA6 specL2 3 cA3_3_23_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_23_2 : CacheVal (towerA7 specL2 3 cA3_3_23_2.val cA4_3_23_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_23_2 : CacheVal (buildTower7SM specL2 3 cA1_3_23_2.val) := mkTower7SMC cA1_3_23_2 cA2_3_23_2 cA3_3_23_2 cA4_3_23_2 cA5_3_23_2 cA6_3_23_2 cA7_3_23_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR0_3_23_2 : CacheVal (quadAtSM 3 cTw_3_23_2.val 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_23_2 : CacheVal (computeOrbitQuads 3 23 16 h_3_23.word specL2 (indFn ind_23_2)) :=
  mkQuadsSMFrom (by decide) valid_L2 cA1_3_23_2 cTw_3_23_2
    [cR0_3_23_2.val] (by
      change _ = [quadAtSM 3 cTw_3_23_2.val 0]
      rw [cR0_3_23_2.eq])
noncomputable def dirOrb_3_23_2 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_23 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_23_2) (by decide +kernel) cQ_3_23_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_29_2 : CacheVal (buildOrbitInputSM 3 29 16 h_3_29.word specL7 (indFn ind_29_2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_29_2 : CacheVal (towerA2SM specL7 3 cA1_3_29_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_29_2 : CacheVal (towerA3SM specL7 3 cA1_3_29_2.val cA2_3_29_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_29_2 : CacheVal (towerA4 specL7 3 cA2_3_29_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_29_2 : CacheVal (towerA5 specL7 3 cA2_3_29_2.val cA3_3_29_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_29_2 : CacheVal (towerA6 specL7 3 cA3_3_29_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_29_2 : CacheVal (towerA7 specL7 3 cA3_3_29_2.val cA4_3_29_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_29_2 : Tower7SM := ⟨cA1_3_29_2.val, cA2_3_29_2.val, cA3_3_29_2.val, cA4_3_29_2.val, cA5_3_29_2.val, cA6_3_29_2.val, cA7_3_29_2.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_29_2 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_29 (by decide) (by decide) specL7 valid_L7 7 (indFn ind_29_2) (by decide +kernel)
    cA1_3_29_2 cA2_3_29_2 cA3_3_29_2 cA4_3_29_2 cA5_3_29_2 cA6_3_29_2 cA7_3_29_2
    rowsL7 [214403778, 185803767, 201216935, 214408895, 223028408, 238069145, 217527010, 212348401] tw_3_29_2 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_29_3 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_29 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_29_3) (by decide +kernel)
    rowsL4 [88700889, 119624961, 147372700, 100201111, 79131582, 122579454, 180317986, 153893024] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_29_4 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_29 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_29_4) (by decide +kernel)
    rowsL2 [43827160, 49147725, 68394089, 68660003, 78968172, 52272925, 50084593, 46528273] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_65_0 : CacheVal (buildOrbitInputSM 3 65 8 h_3_65.word specL12 (indFn ind_65_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_65_0 : CacheVal (towerA2SM specL12 3 cA1_3_65_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_65_0 : CacheVal (towerA3SM specL12 3 cA1_3_65_0.val cA2_3_65_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_65_0 : CacheVal (towerA4 specL12 3 cA2_3_65_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_65_0 : CacheVal (towerA5 specL12 3 cA2_3_65_0.val cA3_3_65_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_65_0 : CacheVal (towerA6 specL12 3 cA3_3_65_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_65_0 : CacheVal (towerA7 specL12 3 cA3_3_65_0.val cA4_3_65_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_65_0 : CacheVal (buildTower7SM specL12 3 cA1_3_65_0.val) := mkTower7SMC cA1_3_65_0 cA2_3_65_0 cA3_3_65_0 cA4_3_65_0 cA5_3_65_0 cA6_3_65_0 cA7_3_65_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3_65_0 : CacheVal (quadPairSM 3 cTw_3_65_0.val 0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP1_3_65_0 : CacheVal (quadPairSM 3 cTw_3_65_0.val 2 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_65_0 : CacheVal (computeOrbitQuads 3 65 8 h_3_65.word specL12 (indFn ind_65_0)) :=
  mkQuadsSMFrom (by decide) valid_L12 cA1_3_65_0 cTw_3_65_0
    [cP0_3_65_0.val.1, cP0_3_65_0.val.2, cP1_3_65_0.val.1, cP1_3_65_0.val.2] (by
      have h0 : cP0_3_65_0.val = (quadAtSM 3 cTw_3_65_0.val 0, quadAtSM 3 cTw_3_65_0.val 1) := cP0_3_65_0.eq.trans (quadPairSM_eq ..)
      have h1 : cP1_3_65_0.val = (quadAtSM 3 cTw_3_65_0.val 2, quadAtSM 3 cTw_3_65_0.val 3) := cP1_3_65_0.eq.trans (quadPairSM_eq ..)
      change _ = [quadAtSM 3 cTw_3_65_0.val 0, quadAtSM 3 cTw_3_65_0.val 1, quadAtSM 3 cTw_3_65_0.val 2, quadAtSM 3 cTw_3_65_0.val 3]
      rw [h0, h1])
noncomputable def dirOrb_3_65_0 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_65 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_65_0) (by decide +kernel) cQ_3_65_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_65_9 : CacheVal (buildOrbitInputSM 3 65 8 h_3_65.word specL4 (indFn ind_65_9)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_65_9 : CacheVal (towerA2SM specL4 3 cA1_3_65_9.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_65_9 : CacheVal (towerA3SM specL4 3 cA1_3_65_9.val cA2_3_65_9.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_65_9 : CacheVal (towerA4 specL4 3 cA2_3_65_9.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_65_9 : CacheVal (towerA5 specL4 3 cA2_3_65_9.val cA3_3_65_9.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_65_9 : CacheVal (towerA6 specL4 3 cA3_3_65_9.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_65_9 : CacheVal (towerA7 specL4 3 cA3_3_65_9.val cA4_3_65_9.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_65_9 : CacheVal (buildTower7SM specL4 3 cA1_3_65_9.val) := mkTower7SMC cA1_3_65_9 cA2_3_65_9 cA3_3_65_9 cA4_3_65_9 cA5_3_65_9 cA6_3_65_9 cA7_3_65_9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3_65_9 : CacheVal (quadPairSM 3 cTw_3_65_9.val 0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_65_9 : CacheVal (computeOrbitQuads 3 65 8 h_3_65.word specL4 (indFn ind_65_9)) :=
  mkQuadsSMFrom (by decide) valid_L4 cA1_3_65_9 cTw_3_65_9
    [cP0_3_65_9.val.1, cP0_3_65_9.val.2] (by
      have h0 : cP0_3_65_9.val = (quadAtSM 3 cTw_3_65_9.val 0, quadAtSM 3 cTw_3_65_9.val 1) := cP0_3_65_9.eq.trans (quadPairSM_eq ..)
      change _ = [quadAtSM 3 cTw_3_65_9.val 0, quadAtSM 3 cTw_3_65_9.val 1]
      rw [h0])
noncomputable def dirOrb_3_65_9 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_65 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_65_9) (by decide +kernel) cQ_3_65_9
end Task4791Bundle
