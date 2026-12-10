import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root10
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_2_55_1 : CacheVal (buildOrbitInputSM 2 55 8 h_2_55.word specL20 (indFn ind_55_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_55_1 : CacheVal (towerA2SM specL20 2 cA1_2_55_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_55_1 : CacheVal (towerA3SM specL20 2 cA1_2_55_1.val cA2_2_55_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_55_1 : CacheVal (towerA4 specL20 2 cA2_2_55_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_55_1 : CacheVal (towerA5 specL20 2 cA2_2_55_1.val cA3_2_55_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_55_1 : CacheVal (towerA6 specL20 2 cA3_2_55_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_55_1 : CacheVal (towerA7 specL20 2 cA3_2_55_1.val cA4_2_55_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_55_1 : Tower7SM := ⟨cA1_2_55_1.val, cA2_2_55_1.val, cA3_2_55_1.val, cA4_2_55_1.val, cA5_2_55_1.val, cA6_2_55_1.val, cA7_2_55_1.val⟩
def th_2_55_1 : List ℕ := [695869084, 547239241, 546356737, 549929507, 641871113, 700395824, 680219978, 720944514]
def blk_2_55_1_0 : List ℕ × List (List ℤ) := ([0, 2, 4, 6], [rowsL20.getD 0 [], rowsL20.getD 2 [], rowsL20.getD 4 [], rowsL20.getD 6 [], rowsL20.getD 8 []])
def blk_2_55_1_1 : List ℕ × List (List ℤ) := ([1, 3, 5, 7], [rowsL20.getD 1 [], rowsL20.getD 3 [], rowsL20.getD 5 [], rowsL20.getD 7 [], rowsL20.getD 9 []])
def blks_2_55_1 : List (List ℕ × List (List ℤ)) := [blk_2_55_1_0, blk_2_55_1_1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_55_1_0 : checkBlockMod 2 8 (wbsModValOf 2) tw_2_55_1 blk_2_55_1_0.1 blk_2_55_1_0.2 th_2_55_1 = true := by decide +kernel
private def _sync_2_55_1_0 : PLift (checkBlockMod 2 8 (wbsModValOf 2) tw_2_55_1 blk_2_55_1_0.1 blk_2_55_1_0.2 th_2_55_1 = true) := ⟨p_2_55_1_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_55_1_1 : checkBlockMod 2 8 (wbsModValOf 2) tw_2_55_1 blk_2_55_1_1.1 blk_2_55_1_1.2 th_2_55_1 = true := by decide +kernel
private def _sync_2_55_1_1 : PLift (checkBlockMod 2 8 (wbsModValOf 2) tw_2_55_1 blk_2_55_1_1.1 blk_2_55_1_1.2 th_2_55_1 = true) := ⟨p_2_55_1_1⟩
noncomputable def envOrb_2_55_1 : EnvOrbit 2 :=
  mkEnvOrbitBlocksMod h_2_55 (by decide) (by decide) specL20 valid_L20 20 (indFn ind_55_1) (by decide +kernel)
    cA1_2_55_1 cA2_2_55_1 cA3_2_55_1 cA4_2_55_1 cA5_2_55_1 cA6_2_55_1 cA7_2_55_1
    rowsL20 th_2_55_1 blks_2_55_1 rfl (by decide +kernel) tw_2_55_1 rfl (by
      intro blk hblk
      simp only [blks_2_55_1, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl
      · exact p_2_55_1_0
      · exact p_2_55_1_1)
end Task4791Bundle
