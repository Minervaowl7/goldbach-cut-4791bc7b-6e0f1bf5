import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root03
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_1_27_0 : CacheVal (buildOrbitInputSM 1 27 8 h_1_27.word specL18 (indFn ind_27_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_27_0 : CacheVal (towerA2SM specL18 1 cA1_1_27_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_27_0 : CacheVal (towerA3SM specL18 1 cA1_1_27_0.val cA2_1_27_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_27_0 : CacheVal (towerA4 specL18 1 cA2_1_27_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_27_0 : CacheVal (towerA5 specL18 1 cA2_1_27_0.val cA3_1_27_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_27_0 : CacheVal (towerA6 specL18 1 cA3_1_27_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_27_0 : CacheVal (towerA7 specL18 1 cA3_1_27_0.val cA4_1_27_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_1_27_0 : Tower7SM := ⟨cA1_1_27_0.val, cA2_1_27_0.val, cA3_1_27_0.val, cA4_1_27_0.val, cA5_1_27_0.val, cA6_1_27_0.val, cA7_1_27_0.val⟩
def th_1_27_0 : List ℕ := [906567155, 1253882049, 1249727189, 990364238, 809906882, 686695604, 839066303, 999265276]
def blk_1_27_0_0 : List ℕ × List (List ℤ) := ([0, 3], [rowsL18.getD 0 [], rowsL18.getD 3 [], rowsL18.getD 6 []])
def blk_1_27_0_1 : List ℕ × List (List ℤ) := ([1, 4], [rowsL18.getD 1 [], rowsL18.getD 4 [], rowsL18.getD 7 []])
def blk_1_27_0_2 : List ℕ × List (List ℤ) := ([2, 5], [rowsL18.getD 2 [], rowsL18.getD 5 [], rowsL18.getD 8 []])
def blks_1_27_0 : List (List ℕ × List (List ℤ)) := [blk_1_27_0_0, blk_1_27_0_1, blk_1_27_0_2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_1_27_0_0 : checkBlockMod 1 6 (wbsModValOf 1) tw_1_27_0 blk_1_27_0_0.1 blk_1_27_0_0.2 th_1_27_0 = true := by decide +kernel
private def _sync_1_27_0_0 : PLift (checkBlockMod 1 6 (wbsModValOf 1) tw_1_27_0 blk_1_27_0_0.1 blk_1_27_0_0.2 th_1_27_0 = true) := ⟨p_1_27_0_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_1_27_0_1 : checkBlockMod 1 6 (wbsModValOf 1) tw_1_27_0 blk_1_27_0_1.1 blk_1_27_0_1.2 th_1_27_0 = true := by decide +kernel
private def _sync_1_27_0_1 : PLift (checkBlockMod 1 6 (wbsModValOf 1) tw_1_27_0 blk_1_27_0_1.1 blk_1_27_0_1.2 th_1_27_0 = true) := ⟨p_1_27_0_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_1_27_0_2 : checkBlockMod 1 6 (wbsModValOf 1) tw_1_27_0 blk_1_27_0_2.1 blk_1_27_0_2.2 th_1_27_0 = true := by decide +kernel
private def _sync_1_27_0_2 : PLift (checkBlockMod 1 6 (wbsModValOf 1) tw_1_27_0 blk_1_27_0_2.1 blk_1_27_0_2.2 th_1_27_0 = true) := ⟨p_1_27_0_2⟩
noncomputable def envOrb_1_27_0 : EnvOrbit 1 :=
  mkEnvOrbitBlocksMod h_1_27 (by decide) (by decide) specL18 valid_L18 18 (indFn ind_27_0) (by decide +kernel)
    cA1_1_27_0 cA2_1_27_0 cA3_1_27_0 cA4_1_27_0 cA5_1_27_0 cA6_1_27_0 cA7_1_27_0
    rowsL18 th_1_27_0 blks_1_27_0 rfl (by decide +kernel) tw_1_27_0 rfl (by
      intro blk hblk
      simp only [blks_1_27_0, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl
      · exact p_1_27_0_0
      · exact p_1_27_0_1
      · exact p_1_27_0_2)
end Task4791Bundle
