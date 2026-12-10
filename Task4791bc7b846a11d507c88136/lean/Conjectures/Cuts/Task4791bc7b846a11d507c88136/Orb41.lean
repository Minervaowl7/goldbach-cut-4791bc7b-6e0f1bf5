import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div02
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div08
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div09
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root12
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root16
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_1_7_1 : CacheVal (buildOrbitInputSM 1 7 16 h_1_7.word specL3 (indFn ind_7_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_7_1 : CacheVal (towerA2SM specL3 1 cA1_1_7_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_7_1 : CacheVal (towerA3SM specL3 1 cA1_1_7_1.val cA2_1_7_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_7_1 : CacheVal (towerA4 specL3 1 cA2_1_7_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_7_1 : CacheVal (towerA5 specL3 1 cA2_1_7_1.val cA3_1_7_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_7_1 : CacheVal (towerA6 specL3 1 cA3_1_7_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_7_1 : CacheVal (towerA7 specL3 1 cA3_1_7_1.val cA4_1_7_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_1_7_1 : CacheVal (buildTower7SM specL3 1 cA1_1_7_1.val) := mkTower7SMC cA1_1_7_1 cA2_1_7_1 cA3_1_7_1 cA4_1_7_1 cA5_1_7_1 cA6_1_7_1 cA7_1_7_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR0_1_7_1 : CacheVal (quadAtSM 1 cTw_1_7_1.val 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR1_1_7_1 : CacheVal (quadAtSM 1 cTw_1_7_1.val 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_1_7_1 : CacheVal (computeOrbitQuads 1 7 16 h_1_7.word specL3 (indFn ind_7_1)) :=
  mkQuadsSMFrom (by decide) valid_L3 cA1_1_7_1 cTw_1_7_1
    [cR0_1_7_1.val, cR1_1_7_1.val] (by
      change _ = [quadAtSM 1 cTw_1_7_1.val 0, quadAtSM 1 cTw_1_7_1.val 1]
      rw [cR0_1_7_1.eq, cR1_1_7_1.eq])
noncomputable def dirOrb_1_7_1 : DirectOrbit 1 :=
  mkDirectOrbitC h_1_7 (by decide) (by decide) specL3 valid_L3 3 (indFn ind_7_1) (by decide +kernel) cQ_1_7_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_63_8 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_63 (by decide) (by decide) specL3 valid_L3 3 (indFn ind_63_8) (by decide +kernel)
    rowsL3 [228953195, 270382541, 216559470, 177270889, 150092431, 180111048, 304312016, 258639255] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_3_0 : CacheVal (buildOrbitInputSM 3 3 16 h_3_3.word specL2 (indFn ind_3_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_3_0 : CacheVal (towerA2SM specL2 3 cA1_3_3_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_3_0 : CacheVal (towerA3SM specL2 3 cA1_3_3_0.val cA2_3_3_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_3_0 : CacheVal (towerA4 specL2 3 cA2_3_3_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_3_0 : CacheVal (towerA5 specL2 3 cA2_3_3_0.val cA3_3_3_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_3_0 : CacheVal (towerA6 specL2 3 cA3_3_3_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_3_0 : CacheVal (towerA7 specL2 3 cA3_3_3_0.val cA4_3_3_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_3_0 : CacheVal (buildTower7SM specL2 3 cA1_3_3_0.val) := mkTower7SMC cA1_3_3_0 cA2_3_3_0 cA3_3_3_0 cA4_3_3_0 cA5_3_3_0 cA6_3_3_0 cA7_3_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR0_3_3_0 : CacheVal (quadAtSM 3 cTw_3_3_0.val 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_3_0 : CacheVal (computeOrbitQuads 3 3 16 h_3_3.word specL2 (indFn ind_3_0)) :=
  mkQuadsSMFrom (by decide) valid_L2 cA1_3_3_0 cTw_3_3_0
    [cR0_3_3_0.val] (by
      change _ = [quadAtSM 3 cTw_3_3_0.val 0]
      rw [cR0_3_3_0.eq])
noncomputable def dirOrb_3_3_0 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_3 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_3_0) (by decide +kernel) cQ_3_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_3_0 : EnvOrbit 3 :=
  mkEnvOrbitUniformOfDirect (by decide) dirOrb_3_3_0 rowsL2 [34832306, 31302559, 29477283, 34789619, 33368912, 43243676, 39251519, 42267746] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_17_0 : CacheVal (buildOrbitInputSM 3 17 16 h_3_17.word specL16 (indFn ind_17_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_17_0 : CacheVal (towerA2SM specL16 3 cA1_3_17_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_17_0 : CacheVal (towerA3SM specL16 3 cA1_3_17_0.val cA2_3_17_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_17_0 : CacheVal (towerA4 specL16 3 cA2_3_17_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_17_0 : CacheVal (towerA5 specL16 3 cA2_3_17_0.val cA3_3_17_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_17_0 : CacheVal (towerA6 specL16 3 cA3_3_17_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_17_0 : CacheVal (towerA7 specL16 3 cA3_3_17_0.val cA4_3_17_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_17_0 : Tower7SM := ⟨cA1_3_17_0.val, cA2_3_17_0.val, cA3_3_17_0.val, cA4_3_17_0.val, cA5_3_17_0.val, cA6_3_17_0.val, cA7_3_17_0.val⟩
def th_3_17_0 : List ℕ := [238518190, 226808928, 238153928, 265743025, 287319075, 259835697, 206859935, 275410004]
def blk_3_17_0_0 : List ℕ × List (List ℤ) := ([0, 1], [rowsL16.getD 0 [], rowsL16.getD 1 []])
def blk_3_17_0_1 : List ℕ × List (List ℤ) := ([2, 3], [rowsL16.getD 2 [], rowsL16.getD 3 []])
def blk_3_17_0_2 : List ℕ × List (List ℤ) := ([4, 5], [rowsL16.getD 4 [], rowsL16.getD 5 []])
def blk_3_17_0_3 : List ℕ × List (List ℤ) := ([6, 7], [rowsL16.getD 6 [], rowsL16.getD 7 []])
def blks_3_17_0 : List (List ℕ × List (List ℤ)) := [blk_3_17_0_0, blk_3_17_0_1, blk_3_17_0_2, blk_3_17_0_3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_17_0_0 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_17_0 blk_3_17_0_0.1 blk_3_17_0_0.2 th_3_17_0 = true := by decide +kernel
private def _sync_3_17_0_0 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_17_0 blk_3_17_0_0.1 blk_3_17_0_0.2 th_3_17_0 = true) := ⟨p_3_17_0_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_17_0_1 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_17_0 blk_3_17_0_1.1 blk_3_17_0_1.2 th_3_17_0 = true := by decide +kernel
private def _sync_3_17_0_1 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_17_0 blk_3_17_0_1.1 blk_3_17_0_1.2 th_3_17_0 = true) := ⟨p_3_17_0_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_17_0_2 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_17_0 blk_3_17_0_2.1 blk_3_17_0_2.2 th_3_17_0 = true := by decide +kernel
private def _sync_3_17_0_2 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_17_0 blk_3_17_0_2.1 blk_3_17_0_2.2 th_3_17_0 = true) := ⟨p_3_17_0_2⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_17_0_3 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_17_0 blk_3_17_0_3.1 blk_3_17_0_3.2 th_3_17_0 = true := by decide +kernel
private def _sync_3_17_0_3 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_17_0 blk_3_17_0_3.1 blk_3_17_0_3.2 th_3_17_0 = true) := ⟨p_3_17_0_3⟩
noncomputable def envOrb_3_17_0 : EnvOrbit 3 :=
  mkEnvOrbitBlocksMod h_3_17 (by decide) (by decide) specL16 valid_L16 16 (indFn ind_17_0) (by decide +kernel)
    cA1_3_17_0 cA2_3_17_0 cA3_3_17_0 cA4_3_17_0 cA5_3_17_0 cA6_3_17_0 cA7_3_17_0
    rowsL16 th_3_17_0 blks_3_17_0 rfl (by decide +kernel) tw_3_17_0 rfl (by
      intro blk hblk
      simp only [blks_3_17_0, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl | rfl
      · exact p_3_17_0_0
      · exact p_3_17_0_1
      · exact p_3_17_0_2
      · exact p_3_17_0_3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_17_2 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_17 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_17_2) (by decide +kernel)
    rowsL4 [94274626, 87778137, 73086183, 98134508, 107851121, 76851966, 75131028, 80438420] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_17_3 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_17 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_17_3) (by decide +kernel)
    rowsL2 [42880710, 48937377, 45385856, 48059744, 66836064, 43198777, 54553128, 61573091] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_85_1 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_85 (by decide) (by decide) specL8 valid_L8 8 (indFn ind_85_1) (by decide +kernel)
    rowsL8 [155935038, 157037619, 167979890, 187227797, 177260791, 188859229, 203739039, 163384114] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_85_7 : CacheVal (buildOrbitInputSM 3 85 8 h_3_85.word specL16 (indFn ind_85_7)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_85_7 : CacheVal (towerA2SM specL16 3 cA1_3_85_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_85_7 : CacheVal (towerA3SM specL16 3 cA1_3_85_7.val cA2_3_85_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_85_7 : CacheVal (towerA4 specL16 3 cA2_3_85_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_85_7 : CacheVal (towerA5 specL16 3 cA2_3_85_7.val cA3_3_85_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_85_7 : CacheVal (towerA6 specL16 3 cA3_3_85_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_85_7 : CacheVal (towerA7 specL16 3 cA3_3_85_7.val cA4_3_85_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_85_7 : Tower7SM := ⟨cA1_3_85_7.val, cA2_3_85_7.val, cA3_3_85_7.val, cA4_3_85_7.val, cA5_3_85_7.val, cA6_3_85_7.val, cA7_3_85_7.val⟩
def th_3_85_7 : List ℕ := [407228770, 369767805, 395147040, 379827877, 379165780, 412620343, 330346014, 354371073]
def blk_3_85_7_0 : List ℕ × List (List ℤ) := ([0, 1], [rowsL16.getD 0 [], rowsL16.getD 1 []])
def blk_3_85_7_1 : List ℕ × List (List ℤ) := ([2, 3], [rowsL16.getD 2 [], rowsL16.getD 3 []])
def blk_3_85_7_2 : List ℕ × List (List ℤ) := ([4, 5], [rowsL16.getD 4 [], rowsL16.getD 5 []])
def blk_3_85_7_3 : List ℕ × List (List ℤ) := ([6, 7], [rowsL16.getD 6 [], rowsL16.getD 7 []])
def blks_3_85_7 : List (List ℕ × List (List ℤ)) := [blk_3_85_7_0, blk_3_85_7_1, blk_3_85_7_2, blk_3_85_7_3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_85_7_0 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_7 blk_3_85_7_0.1 blk_3_85_7_0.2 th_3_85_7 = true := by decide +kernel
private def _sync_3_85_7_0 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_7 blk_3_85_7_0.1 blk_3_85_7_0.2 th_3_85_7 = true) := ⟨p_3_85_7_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_85_7_1 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_7 blk_3_85_7_1.1 blk_3_85_7_1.2 th_3_85_7 = true := by decide +kernel
private def _sync_3_85_7_1 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_7 blk_3_85_7_1.1 blk_3_85_7_1.2 th_3_85_7 = true) := ⟨p_3_85_7_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_85_7_2 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_7 blk_3_85_7_2.1 blk_3_85_7_2.2 th_3_85_7 = true := by decide +kernel
private def _sync_3_85_7_2 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_7 blk_3_85_7_2.1 blk_3_85_7_2.2 th_3_85_7 = true) := ⟨p_3_85_7_2⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_85_7_3 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_7 blk_3_85_7_3.1 blk_3_85_7_3.2 th_3_85_7 = true := by decide +kernel
private def _sync_3_85_7_3 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_7 blk_3_85_7_3.1 blk_3_85_7_3.2 th_3_85_7 = true) := ⟨p_3_85_7_3⟩
noncomputable def envOrb_3_85_7 : EnvOrbit 3 :=
  mkEnvOrbitBlocksMod h_3_85 (by decide) (by decide) specL16 valid_L16 16 (indFn ind_85_7) (by decide +kernel)
    cA1_3_85_7 cA2_3_85_7 cA3_3_85_7 cA4_3_85_7 cA5_3_85_7 cA6_3_85_7 cA7_3_85_7
    rowsL16 th_3_85_7 blks_3_85_7 rfl (by decide +kernel) tw_3_85_7 rfl (by
      intro blk hblk
      simp only [blks_3_85_7, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl | rfl
      · exact p_3_85_7_0
      · exact p_3_85_7_1
      · exact p_3_85_7_2
      · exact p_3_85_7_3)
end Task4791Bundle
