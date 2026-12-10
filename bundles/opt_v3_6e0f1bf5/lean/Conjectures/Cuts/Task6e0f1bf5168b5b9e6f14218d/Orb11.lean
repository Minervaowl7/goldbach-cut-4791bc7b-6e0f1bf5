import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDRows
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root10
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_2_55_0 : CacheVal (buildOrbitInputSM 2 55 8 h_2_55.word specL20 (indFn ind_55_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_55_0 : CacheVal (towerA2SM specL20 2 cA1_2_55_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_55_0 : CacheVal (towerA3SM specL20 2 cA1_2_55_0.val cA2_2_55_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_55_0 : CacheVal (towerA4 specL20 2 cA2_2_55_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_55_0 : CacheVal (towerA5 specL20 2 cA2_2_55_0.val cA3_2_55_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_55_0 : CacheVal (towerA6 specL20 2 cA3_2_55_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_55_0 : CacheVal (towerA7 specL20 2 cA3_2_55_0.val cA4_2_55_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_55_0 : Tower7SM := ⟨cA1_2_55_0.val, cA2_2_55_0.val, cA3_2_55_0.val, cA4_2_55_0.val, cA5_2_55_0.val, cA6_2_55_0.val, cA7_2_55_0.val⟩
def th_2_55_0 : List ℕ := [450420510, 481523461, 492640693, 498199625, 470049348, 609040251, 592356765, 540473253]
def blk_2_55_0_0 : List ℕ × List (List ℤ) := ([0, 2, 4, 6], [rowsL20.getD 0 [], rowsL20.getD 2 [], rowsL20.getD 4 [], rowsL20.getD 6 [], rowsL20.getD 8 []])
def blk_2_55_0_1 : List ℕ × List (List ℤ) := ([1, 3, 5, 7], [rowsL20.getD 1 [], rowsL20.getD 3 [], rowsL20.getD 5 [], rowsL20.getD 7 [], rowsL20.getD 9 []])
def blks_2_55_0 : List (List ℕ × List (List ℤ)) := [blk_2_55_0_0, blk_2_55_0_1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_55_0_0 : checkBlockMod 2 8 (wbsModValOf 2) tw_2_55_0 blk_2_55_0_0.1 blk_2_55_0_0.2 th_2_55_0 = true := by decide +kernel
private def _sync_2_55_0_0 : PLift (checkBlockMod 2 8 (wbsModValOf 2) tw_2_55_0 blk_2_55_0_0.1 blk_2_55_0_0.2 th_2_55_0 = true) := ⟨p_2_55_0_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_55_0_1 : checkBlockMod 2 8 (wbsModValOf 2) tw_2_55_0 blk_2_55_0_1.1 blk_2_55_0_1.2 th_2_55_0 = true := by decide +kernel
private def _sync_2_55_0_1 : PLift (checkBlockMod 2 8 (wbsModValOf 2) tw_2_55_0 blk_2_55_0_1.1 blk_2_55_0_1.2 th_2_55_0 = true) := ⟨p_2_55_0_1⟩
noncomputable def envOrb_2_55_0 : EnvOrbit 2 :=
  mkEnvOrbitBlocksMod h_2_55 (by decide) (by decide) specL20 valid_L20 20 (indFn ind_55_0) (by decide +kernel)
    cA1_2_55_0 cA2_2_55_0 cA3_2_55_0 cA4_2_55_0 cA5_2_55_0 cA6_2_55_0 cA7_2_55_0
    rowsL20 th_2_55_0 blks_2_55_0 rfl (by decide +kernel) tw_2_55_0 rfl (by
      intro blk hblk
      simp only [blks_2_55_0, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl
      · exact p_2_55_0_0
      · exact p_2_55_0_1)
end Task4791Bundle
