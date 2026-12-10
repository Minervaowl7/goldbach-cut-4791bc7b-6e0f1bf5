import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root15
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_81_0 : CacheVal (buildOrbitInputSM 3 81 8 h_3_81.word specL54 (indFn ind_81_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cEv2_3_81_0 : CacheVal (evalSqSM specL54 (tierPrec 3 2) cA1_3_81_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI2_0_3_81_0 : CacheVal (interpSliceF specL54 (tierPrec 3 2) 0 6 cEv2_3_81_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI2_1_3_81_0 : CacheVal (interpSliceF specL54 (tierPrec 3 2) 6 6 cEv2_3_81_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI2_2_3_81_0 : CacheVal (interpSliceF specL54 (tierPrec 3 2) 12 6 cEv2_3_81_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA2_3_81_0 : CacheVal (towerA2SM specL54 3 cA1_3_81_0.val) := mkTowerA2FromEval cEv2_3_81_0 (mkInterp3 (by decide) cI2_0_3_81_0 cI2_1_3_81_0 cI2_2_3_81_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cEv3_3_81_0 : CacheVal (evalMulSML specL54 (tierPrec 3 3) cA1_3_81_0.val (trimVecL (tierPrec 3 3) cA2_3_81_0.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI3_0_3_81_0 : CacheVal (interpSliceF specL54 (tierPrec 3 3) 0 6 cEv3_3_81_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI3_1_3_81_0 : CacheVal (interpSliceF specL54 (tierPrec 3 3) 6 6 cEv3_3_81_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI3_2_3_81_0 : CacheVal (interpSliceF specL54 (tierPrec 3 3) 12 6 cEv3_3_81_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA3_3_81_0 : CacheVal (towerA3SM specL54 3 cA1_3_81_0.val cA2_3_81_0.val) := mkTowerA3FromEval cEv3_3_81_0 (mkInterp3 (by decide) cI3_0_3_81_0 cI3_1_3_81_0 cI3_2_3_81_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cEv4_3_81_0 : CacheVal (evalSqF specL54 (tierPrec 3 4) (trimVecL (tierPrec 3 4) cA2_3_81_0.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI4_0_3_81_0 : CacheVal (interpSliceF specL54 (tierPrec 3 4) 0 6 cEv4_3_81_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI4_1_3_81_0 : CacheVal (interpSliceF specL54 (tierPrec 3 4) 6 6 cEv4_3_81_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI4_2_3_81_0 : CacheVal (interpSliceF specL54 (tierPrec 3 4) 12 6 cEv4_3_81_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA4_3_81_0 : CacheVal (towerA4 specL54 3 cA2_3_81_0.val) := mkTowerA4FromEval cEv4_3_81_0 (mkInterp3 (by decide) cI4_0_3_81_0 cI4_1_3_81_0 cI4_2_3_81_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_81_0 : CacheVal (towerA5 specL54 3 cA2_3_81_0.val cA3_3_81_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_81_0 : CacheVal (towerA6 specL54 3 cA3_3_81_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_81_0 : CacheVal (towerA7 specL54 3 cA3_3_81_0.val cA4_3_81_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_81_0 : Tower7SM := ⟨cA1_3_81_0.val, cA2_3_81_0.val, cA3_3_81_0.val, cA4_3_81_0.val, cA5_3_81_0.val, cA6_3_81_0.val, cA7_3_81_0.val⟩
def th_3_81_0 : List ℕ := [665266988, 678360618, 525218349, 798127477, 841314385, 852410990, 659106364, 618324393]
def blk_3_81_0_0 : List ℕ × List (List ℤ) := ([0, 9], [rowsL54.getD 0 [], rowsL54.getD 9 [], rowsL54.getD 18 []])
def blk_3_81_0_1 : List ℕ × List (List ℤ) := ([1, 10], [rowsL54.getD 1 [], rowsL54.getD 10 [], rowsL54.getD 19 []])
def blk_3_81_0_2 : List ℕ × List (List ℤ) := ([2, 11], [rowsL54.getD 2 [], rowsL54.getD 11 [], rowsL54.getD 20 []])
def blk_3_81_0_3 : List ℕ × List (List ℤ) := ([3, 12], [rowsL54.getD 3 [], rowsL54.getD 12 [], rowsL54.getD 21 []])
def blk_3_81_0_4 : List ℕ × List (List ℤ) := ([4, 13], [rowsL54.getD 4 [], rowsL54.getD 13 [], rowsL54.getD 22 []])
def blk_3_81_0_5 : List ℕ × List (List ℤ) := ([5, 14], [rowsL54.getD 5 [], rowsL54.getD 14 [], rowsL54.getD 23 []])
def blk_3_81_0_6 : List ℕ × List (List ℤ) := ([6, 15], [rowsL54.getD 6 [], rowsL54.getD 15 [], rowsL54.getD 24 []])
def blk_3_81_0_7 : List ℕ × List (List ℤ) := ([7, 16], [rowsL54.getD 7 [], rowsL54.getD 16 [], rowsL54.getD 25 []])
def blk_3_81_0_8 : List ℕ × List (List ℤ) := ([8, 17], [rowsL54.getD 8 [], rowsL54.getD 17 [], rowsL54.getD 26 []])
def blks_3_81_0 : List (List ℕ × List (List ℤ)) := [blk_3_81_0_0, blk_3_81_0_1, blk_3_81_0_2, blk_3_81_0_3, blk_3_81_0_4, blk_3_81_0_5, blk_3_81_0_6, blk_3_81_0_7, blk_3_81_0_8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_81_0_0 : checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_0 blk_3_81_0_0.1 blk_3_81_0_0.2 th_3_81_0 = true := by decide +kernel
private def _sync_3_81_0_0 : PLift (checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_0 blk_3_81_0_0.1 blk_3_81_0_0.2 th_3_81_0 = true) := ⟨p_3_81_0_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_81_0_1 : checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_0 blk_3_81_0_1.1 blk_3_81_0_1.2 th_3_81_0 = true := by decide +kernel
private def _sync_3_81_0_1 : PLift (checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_0 blk_3_81_0_1.1 blk_3_81_0_1.2 th_3_81_0 = true) := ⟨p_3_81_0_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_81_0_2 : checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_0 blk_3_81_0_2.1 blk_3_81_0_2.2 th_3_81_0 = true := by decide +kernel
private def _sync_3_81_0_2 : PLift (checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_0 blk_3_81_0_2.1 blk_3_81_0_2.2 th_3_81_0 = true) := ⟨p_3_81_0_2⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_81_0_3 : checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_0 blk_3_81_0_3.1 blk_3_81_0_3.2 th_3_81_0 = true := by decide +kernel
private def _sync_3_81_0_3 : PLift (checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_0 blk_3_81_0_3.1 blk_3_81_0_3.2 th_3_81_0 = true) := ⟨p_3_81_0_3⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_81_0_4 : checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_0 blk_3_81_0_4.1 blk_3_81_0_4.2 th_3_81_0 = true := by decide +kernel
private def _sync_3_81_0_4 : PLift (checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_0 blk_3_81_0_4.1 blk_3_81_0_4.2 th_3_81_0 = true) := ⟨p_3_81_0_4⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_81_0_5 : checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_0 blk_3_81_0_5.1 blk_3_81_0_5.2 th_3_81_0 = true := by decide +kernel
private def _sync_3_81_0_5 : PLift (checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_0 blk_3_81_0_5.1 blk_3_81_0_5.2 th_3_81_0 = true) := ⟨p_3_81_0_5⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_81_0_6 : checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_0 blk_3_81_0_6.1 blk_3_81_0_6.2 th_3_81_0 = true := by decide +kernel
private def _sync_3_81_0_6 : PLift (checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_0 blk_3_81_0_6.1 blk_3_81_0_6.2 th_3_81_0 = true) := ⟨p_3_81_0_6⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_81_0_7 : checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_0 blk_3_81_0_7.1 blk_3_81_0_7.2 th_3_81_0 = true := by decide +kernel
private def _sync_3_81_0_7 : PLift (checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_0 blk_3_81_0_7.1 blk_3_81_0_7.2 th_3_81_0 = true) := ⟨p_3_81_0_7⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_81_0_8 : checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_0 blk_3_81_0_8.1 blk_3_81_0_8.2 th_3_81_0 = true := by decide +kernel
private def _sync_3_81_0_8 : PLift (checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_0 blk_3_81_0_8.1 blk_3_81_0_8.2 th_3_81_0 = true) := ⟨p_3_81_0_8⟩
noncomputable def envOrb_3_81_0 : EnvOrbit 3 :=
  mkEnvOrbitBlocksMod h_3_81 (by decide) (by decide) specL54 valid_L54 54 (indFn ind_81_0) (by decide +kernel)
    cA1_3_81_0 cA2_3_81_0 cA3_3_81_0 cA4_3_81_0 cA5_3_81_0 cA6_3_81_0 cA7_3_81_0
    rowsL54 th_3_81_0 blks_3_81_0 rfl (by decide +kernel) tw_3_81_0 rfl (by
      intro blk hblk
      simp only [blks_3_81_0, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p_3_81_0_0
      · exact p_3_81_0_1
      · exact p_3_81_0_2
      · exact p_3_81_0_3
      · exact p_3_81_0_4
      · exact p_3_81_0_5
      · exact p_3_81_0_6
      · exact p_3_81_0_7
      · exact p_3_81_0_8)
end Task4791Bundle
