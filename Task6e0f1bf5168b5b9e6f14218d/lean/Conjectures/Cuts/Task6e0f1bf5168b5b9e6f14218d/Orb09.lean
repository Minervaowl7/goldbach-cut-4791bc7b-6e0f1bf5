import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDRows
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div04
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_2_17_0 : CacheVal (buildOrbitInputSM 2 17 16 h_2_17.word specL16 (indFn ind_17_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_17_0 : CacheVal (towerA2SM specL16 2 cA1_2_17_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_17_0 : CacheVal (towerA3SM specL16 2 cA1_2_17_0.val cA2_2_17_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_17_0 : CacheVal (towerA4 specL16 2 cA2_2_17_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_17_0 : CacheVal (towerA5 specL16 2 cA2_2_17_0.val cA3_2_17_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_17_0 : CacheVal (towerA6 specL16 2 cA3_2_17_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_17_0 : CacheVal (towerA7 specL16 2 cA3_2_17_0.val cA4_2_17_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_17_0 : Tower7SM := ⟨cA1_2_17_0.val, cA2_2_17_0.val, cA3_2_17_0.val, cA4_2_17_0.val, cA5_2_17_0.val, cA6_2_17_0.val, cA7_2_17_0.val⟩
def th_2_17_0 : List ℕ := [468938609, 430194318, 474967472, 504105722, 542991881, 498485862, 394230545, 519759486]
def blk_2_17_0_0 : List ℕ × List (List ℤ) := ([0, 1], [rowsL16.getD 0 [], rowsL16.getD 1 []])
def blk_2_17_0_1 : List ℕ × List (List ℤ) := ([2, 3], [rowsL16.getD 2 [], rowsL16.getD 3 []])
def blk_2_17_0_2 : List ℕ × List (List ℤ) := ([4, 5], [rowsL16.getD 4 [], rowsL16.getD 5 []])
def blk_2_17_0_3 : List ℕ × List (List ℤ) := ([6, 7], [rowsL16.getD 6 [], rowsL16.getD 7 []])
def blks_2_17_0 : List (List ℕ × List (List ℤ)) := [blk_2_17_0_0, blk_2_17_0_1, blk_2_17_0_2, blk_2_17_0_3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_17_0_0 : checkBlockMod 2 8 (wbsModValOf 2) tw_2_17_0 blk_2_17_0_0.1 blk_2_17_0_0.2 th_2_17_0 = true := by decide +kernel
private def _sync_2_17_0_0 : PLift (checkBlockMod 2 8 (wbsModValOf 2) tw_2_17_0 blk_2_17_0_0.1 blk_2_17_0_0.2 th_2_17_0 = true) := ⟨p_2_17_0_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_17_0_1 : checkBlockMod 2 8 (wbsModValOf 2) tw_2_17_0 blk_2_17_0_1.1 blk_2_17_0_1.2 th_2_17_0 = true := by decide +kernel
private def _sync_2_17_0_1 : PLift (checkBlockMod 2 8 (wbsModValOf 2) tw_2_17_0 blk_2_17_0_1.1 blk_2_17_0_1.2 th_2_17_0 = true) := ⟨p_2_17_0_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_17_0_2 : checkBlockMod 2 8 (wbsModValOf 2) tw_2_17_0 blk_2_17_0_2.1 blk_2_17_0_2.2 th_2_17_0 = true := by decide +kernel
private def _sync_2_17_0_2 : PLift (checkBlockMod 2 8 (wbsModValOf 2) tw_2_17_0 blk_2_17_0_2.1 blk_2_17_0_2.2 th_2_17_0 = true) := ⟨p_2_17_0_2⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_17_0_3 : checkBlockMod 2 8 (wbsModValOf 2) tw_2_17_0 blk_2_17_0_3.1 blk_2_17_0_3.2 th_2_17_0 = true := by decide +kernel
private def _sync_2_17_0_3 : PLift (checkBlockMod 2 8 (wbsModValOf 2) tw_2_17_0 blk_2_17_0_3.1 blk_2_17_0_3.2 th_2_17_0 = true) := ⟨p_2_17_0_3⟩
noncomputable def envOrb_2_17_0 : EnvOrbit 2 :=
  mkEnvOrbitBlocksMod h_2_17 (by decide) (by decide) specL16 valid_L16 16 (indFn ind_17_0) (by decide +kernel)
    cA1_2_17_0 cA2_2_17_0 cA3_2_17_0 cA4_2_17_0 cA5_2_17_0 cA6_2_17_0 cA7_2_17_0
    rowsL16 th_2_17_0 blks_2_17_0 rfl (by decide +kernel) tw_2_17_0 rfl (by
      intro blk hblk
      simp only [blks_2_17_0, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl | rfl
      · exact p_2_17_0_0
      · exact p_2_17_0_1
      · exact p_2_17_0_2
      · exact p_2_17_0_3)
end Task4791Bundle
