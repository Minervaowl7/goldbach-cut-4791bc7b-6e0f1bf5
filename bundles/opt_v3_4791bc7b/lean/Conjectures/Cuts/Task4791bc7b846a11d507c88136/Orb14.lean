import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root16
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_87_0 : CacheVal (buildOrbitInputSM 3 87 8 h_3_87.word specL28 (indFn ind_87_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_87_0 : CacheVal (towerA2SM specL28 3 cA1_3_87_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_87_0 : CacheVal (towerA3SM specL28 3 cA1_3_87_0.val cA2_3_87_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_87_0 : CacheVal (towerA4 specL28 3 cA2_3_87_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_87_0 : CacheVal (towerA5 specL28 3 cA2_3_87_0.val cA3_3_87_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_87_0 : CacheVal (towerA6 specL28 3 cA3_3_87_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_87_0 : CacheVal (towerA7 specL28 3 cA3_3_87_0.val cA4_3_87_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_87_0 : Tower7SM := ⟨cA1_3_87_0.val, cA2_3_87_0.val, cA3_3_87_0.val, cA4_3_87_0.val, cA5_3_87_0.val, cA6_3_87_0.val, cA7_3_87_0.val⟩
def th_3_87_0 : List ℕ := [346805423, 368608611, 359756891, 316822010, 385117836, 395784796, 406512912, 397499722]
def blk_3_87_0_0 : List ℕ × List (List ℤ) := ([0, 2, 4, 6, 8, 10], [rowsL28.getD 0 [], rowsL28.getD 2 [], rowsL28.getD 4 [], rowsL28.getD 6 [], rowsL28.getD 8 [], rowsL28.getD 10 [], rowsL28.getD 12 []])
def blk_3_87_0_1 : List ℕ × List (List ℤ) := ([1, 3, 5, 7, 9, 11], [rowsL28.getD 1 [], rowsL28.getD 3 [], rowsL28.getD 5 [], rowsL28.getD 7 [], rowsL28.getD 9 [], rowsL28.getD 11 [], rowsL28.getD 13 []])
def blks_3_87_0 : List (List ℕ × List (List ℤ)) := [blk_3_87_0_0, blk_3_87_0_1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_87_0_0 : checkBlockMod 3 12 (wbsModValOf 3) tw_3_87_0 blk_3_87_0_0.1 blk_3_87_0_0.2 th_3_87_0 = true := by decide +kernel
private def _sync_3_87_0_0 : PLift (checkBlockMod 3 12 (wbsModValOf 3) tw_3_87_0 blk_3_87_0_0.1 blk_3_87_0_0.2 th_3_87_0 = true) := ⟨p_3_87_0_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_87_0_1 : checkBlockMod 3 12 (wbsModValOf 3) tw_3_87_0 blk_3_87_0_1.1 blk_3_87_0_1.2 th_3_87_0 = true := by decide +kernel
private def _sync_3_87_0_1 : PLift (checkBlockMod 3 12 (wbsModValOf 3) tw_3_87_0 blk_3_87_0_1.1 blk_3_87_0_1.2 th_3_87_0 = true) := ⟨p_3_87_0_1⟩
noncomputable def envOrb_3_87_0 : EnvOrbit 3 :=
  mkEnvOrbitBlocksMod h_3_87 (by decide) (by decide) specL28 valid_L28 28 (indFn ind_87_0) (by decide +kernel)
    cA1_3_87_0 cA2_3_87_0 cA3_3_87_0 cA4_3_87_0 cA5_3_87_0 cA6_3_87_0 cA7_3_87_0
    rowsL28 th_3_87_0 blks_3_87_0 rfl (by decide +kernel) tw_3_87_0 rfl (by
      intro blk hblk
      simp only [blks_3_87_0, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl
      · exact p_3_87_0_0
      · exact p_3_87_0_1)
end Task4791Bundle
