import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root03
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_1_27_1 : CacheVal (buildOrbitInputSM 1 27 8 h_1_27.word specL9 (indFn ind_27_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_27_1 : CacheVal (towerA2SM specL9 1 cA1_1_27_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_27_1 : CacheVal (towerA3SM specL9 1 cA1_1_27_1.val cA2_1_27_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_27_1 : CacheVal (towerA4 specL9 1 cA2_1_27_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_27_1 : CacheVal (towerA5 specL9 1 cA2_1_27_1.val cA3_1_27_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_27_1 : CacheVal (towerA6 specL9 1 cA3_1_27_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_27_1 : CacheVal (towerA7 specL9 1 cA3_1_27_1.val cA4_1_27_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_1_27_1 : Tower7SM := ⟨cA1_1_27_1.val, cA2_1_27_1.val, cA3_1_27_1.val, cA4_1_27_1.val, cA5_1_27_1.val, cA6_1_27_1.val, cA7_1_27_1.val⟩
def th_1_27_1 : List ℕ := [670089391, 627321772, 780419808, 669340003, 854166962, 579549561, 740506629, 682819378]
def blk_1_27_1_0 : List ℕ × List (List ℤ) := ([0, 3], [rowsL9.getD 0 [], rowsL9.getD 3 [], rowsL9.getD 6 []])
def blk_1_27_1_1 : List ℕ × List (List ℤ) := ([1, 4], [rowsL9.getD 1 [], rowsL9.getD 4 [], rowsL9.getD 7 []])
def blk_1_27_1_2 : List ℕ × List (List ℤ) := ([2, 5], [rowsL9.getD 2 [], rowsL9.getD 5 [], rowsL9.getD 8 []])
def blks_1_27_1 : List (List ℕ × List (List ℤ)) := [blk_1_27_1_0, blk_1_27_1_1, blk_1_27_1_2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_1_27_1_0 : checkBlockMod 1 6 (wbsModValOf 1) tw_1_27_1 blk_1_27_1_0.1 blk_1_27_1_0.2 th_1_27_1 = true := by decide +kernel
private def _sync_1_27_1_0 : PLift (checkBlockMod 1 6 (wbsModValOf 1) tw_1_27_1 blk_1_27_1_0.1 blk_1_27_1_0.2 th_1_27_1 = true) := ⟨p_1_27_1_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_1_27_1_1 : checkBlockMod 1 6 (wbsModValOf 1) tw_1_27_1 blk_1_27_1_1.1 blk_1_27_1_1.2 th_1_27_1 = true := by decide +kernel
private def _sync_1_27_1_1 : PLift (checkBlockMod 1 6 (wbsModValOf 1) tw_1_27_1 blk_1_27_1_1.1 blk_1_27_1_1.2 th_1_27_1 = true) := ⟨p_1_27_1_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_1_27_1_2 : checkBlockMod 1 6 (wbsModValOf 1) tw_1_27_1 blk_1_27_1_2.1 blk_1_27_1_2.2 th_1_27_1 = true := by decide +kernel
private def _sync_1_27_1_2 : PLift (checkBlockMod 1 6 (wbsModValOf 1) tw_1_27_1 blk_1_27_1_2.1 blk_1_27_1_2.2 th_1_27_1 = true) := ⟨p_1_27_1_2⟩
noncomputable def envOrb_1_27_1 : EnvOrbit 1 :=
  mkEnvOrbitBlocksMod h_1_27 (by decide) (by decide) specL9 valid_L9 9 (indFn ind_27_1) (by decide +kernel)
    cA1_1_27_1 cA2_1_27_1 cA3_1_27_1 cA4_1_27_1 cA5_1_27_1 cA6_1_27_1 cA7_1_27_1
    rowsL9 th_1_27_1 blks_1_27_1 rfl (by decide +kernel) tw_1_27_1 rfl (by
      intro blk hblk
      simp only [blks_1_27_1, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl
      · exact p_1_27_1_0
      · exact p_1_27_1_1
      · exact p_1_27_1_2)
end Task4791Bundle
