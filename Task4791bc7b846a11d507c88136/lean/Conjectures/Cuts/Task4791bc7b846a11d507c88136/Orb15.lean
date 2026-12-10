import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root18
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_95_0 : CacheVal (buildOrbitInputSM 3 95 8 h_3_95.word specL36 (indFn ind_95_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_95_0 : CacheVal (towerA2SM specL36 3 cA1_3_95_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_95_0 : CacheVal (towerA3SM specL36 3 cA1_3_95_0.val cA2_3_95_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_95_0 : CacheVal (towerA4 specL36 3 cA2_3_95_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_95_0 : CacheVal (towerA5 specL36 3 cA2_3_95_0.val cA3_3_95_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_95_0 : CacheVal (towerA6 specL36 3 cA3_3_95_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_95_0 : CacheVal (towerA7 specL36 3 cA3_3_95_0.val cA4_3_95_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_95_0 : Tower7SM := ⟨cA1_3_95_0.val, cA2_3_95_0.val, cA3_3_95_0.val, cA4_3_95_0.val, cA5_3_95_0.val, cA6_3_95_0.val, cA7_3_95_0.val⟩
def th_3_95_0 : List ℕ := [360572086, 412792855, 435258907, 392807208, 419481502, 414715672, 377901397, 430358695]
def blk_3_95_0_0 : List ℕ × List (List ℤ) := ([0, 6], [rowsL36.getD 0 [], rowsL36.getD 6 [], rowsL36.getD 12 []])
def blk_3_95_0_1 : List ℕ × List (List ℤ) := ([1, 7], [rowsL36.getD 1 [], rowsL36.getD 7 [], rowsL36.getD 13 []])
def blk_3_95_0_2 : List ℕ × List (List ℤ) := ([2, 8], [rowsL36.getD 2 [], rowsL36.getD 8 [], rowsL36.getD 14 []])
def blk_3_95_0_3 : List ℕ × List (List ℤ) := ([3, 9], [rowsL36.getD 3 [], rowsL36.getD 9 [], rowsL36.getD 15 []])
def blk_3_95_0_4 : List ℕ × List (List ℤ) := ([4, 10], [rowsL36.getD 4 [], rowsL36.getD 10 [], rowsL36.getD 16 []])
def blk_3_95_0_5 : List ℕ × List (List ℤ) := ([5, 11], [rowsL36.getD 5 [], rowsL36.getD 11 [], rowsL36.getD 17 []])
def blks_3_95_0 : List (List ℕ × List (List ℤ)) := [blk_3_95_0_0, blk_3_95_0_1, blk_3_95_0_2, blk_3_95_0_3, blk_3_95_0_4, blk_3_95_0_5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_95_0_0 : checkBlockMod 3 12 (wbsModValOf 3) tw_3_95_0 blk_3_95_0_0.1 blk_3_95_0_0.2 th_3_95_0 = true := by decide +kernel
private def _sync_3_95_0_0 : PLift (checkBlockMod 3 12 (wbsModValOf 3) tw_3_95_0 blk_3_95_0_0.1 blk_3_95_0_0.2 th_3_95_0 = true) := ⟨p_3_95_0_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_95_0_1 : checkBlockMod 3 12 (wbsModValOf 3) tw_3_95_0 blk_3_95_0_1.1 blk_3_95_0_1.2 th_3_95_0 = true := by decide +kernel
private def _sync_3_95_0_1 : PLift (checkBlockMod 3 12 (wbsModValOf 3) tw_3_95_0 blk_3_95_0_1.1 blk_3_95_0_1.2 th_3_95_0 = true) := ⟨p_3_95_0_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_95_0_2 : checkBlockMod 3 12 (wbsModValOf 3) tw_3_95_0 blk_3_95_0_2.1 blk_3_95_0_2.2 th_3_95_0 = true := by decide +kernel
private def _sync_3_95_0_2 : PLift (checkBlockMod 3 12 (wbsModValOf 3) tw_3_95_0 blk_3_95_0_2.1 blk_3_95_0_2.2 th_3_95_0 = true) := ⟨p_3_95_0_2⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_95_0_3 : checkBlockMod 3 12 (wbsModValOf 3) tw_3_95_0 blk_3_95_0_3.1 blk_3_95_0_3.2 th_3_95_0 = true := by decide +kernel
private def _sync_3_95_0_3 : PLift (checkBlockMod 3 12 (wbsModValOf 3) tw_3_95_0 blk_3_95_0_3.1 blk_3_95_0_3.2 th_3_95_0 = true) := ⟨p_3_95_0_3⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_95_0_4 : checkBlockMod 3 12 (wbsModValOf 3) tw_3_95_0 blk_3_95_0_4.1 blk_3_95_0_4.2 th_3_95_0 = true := by decide +kernel
private def _sync_3_95_0_4 : PLift (checkBlockMod 3 12 (wbsModValOf 3) tw_3_95_0 blk_3_95_0_4.1 blk_3_95_0_4.2 th_3_95_0 = true) := ⟨p_3_95_0_4⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_95_0_5 : checkBlockMod 3 12 (wbsModValOf 3) tw_3_95_0 blk_3_95_0_5.1 blk_3_95_0_5.2 th_3_95_0 = true := by decide +kernel
private def _sync_3_95_0_5 : PLift (checkBlockMod 3 12 (wbsModValOf 3) tw_3_95_0 blk_3_95_0_5.1 blk_3_95_0_5.2 th_3_95_0 = true) := ⟨p_3_95_0_5⟩
noncomputable def envOrb_3_95_0 : EnvOrbit 3 :=
  mkEnvOrbitBlocksMod h_3_95 (by decide) (by decide) specL36 valid_L36 36 (indFn ind_95_0) (by decide +kernel)
    cA1_3_95_0 cA2_3_95_0 cA3_3_95_0 cA4_3_95_0 cA5_3_95_0 cA6_3_95_0 cA7_3_95_0
    rowsL36 th_3_95_0 blks_3_95_0 rfl (by decide +kernel) tw_3_95_0 rfl (by
      intro blk hblk
      simp only [blks_3_95_0, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl
      · exact p_3_95_0_0
      · exact p_3_95_0_1
      · exact p_3_95_0_2
      · exact p_3_95_0_3
      · exact p_3_95_0_4
      · exact p_3_95_0_5)
end Task4791Bundle
