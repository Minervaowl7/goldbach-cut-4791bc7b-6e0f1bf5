import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDRows
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root15
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_81_1 : CacheVal (buildOrbitInputSM 3 81 8 h_3_81.word specL27 (indFn ind_81_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cEv2_3_81_1 : CacheVal (evalSqSM specL27 (tierPrec 3 2) cA1_3_81_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI2_0_3_81_1 : CacheVal (interpSliceF specL27 (tierPrec 3 2) 0 6 cEv2_3_81_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI2_1_3_81_1 : CacheVal (interpSliceF specL27 (tierPrec 3 2) 6 6 cEv2_3_81_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI2_2_3_81_1 : CacheVal (interpSliceF specL27 (tierPrec 3 2) 12 6 cEv2_3_81_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA2_3_81_1 : CacheVal (towerA2SM specL27 3 cA1_3_81_1.val) := mkTowerA2FromEval cEv2_3_81_1 (mkInterp3 (by decide) cI2_0_3_81_1 cI2_1_3_81_1 cI2_2_3_81_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cEv3_3_81_1 : CacheVal (evalMulSML specL27 (tierPrec 3 3) cA1_3_81_1.val (trimVecL (tierPrec 3 3) cA2_3_81_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI3_0_3_81_1 : CacheVal (interpSliceF specL27 (tierPrec 3 3) 0 6 cEv3_3_81_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI3_1_3_81_1 : CacheVal (interpSliceF specL27 (tierPrec 3 3) 6 6 cEv3_3_81_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI3_2_3_81_1 : CacheVal (interpSliceF specL27 (tierPrec 3 3) 12 6 cEv3_3_81_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA3_3_81_1 : CacheVal (towerA3SM specL27 3 cA1_3_81_1.val cA2_3_81_1.val) := mkTowerA3FromEval cEv3_3_81_1 (mkInterp3 (by decide) cI3_0_3_81_1 cI3_1_3_81_1 cI3_2_3_81_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cEv4_3_81_1 : CacheVal (evalSqF specL27 (tierPrec 3 4) (trimVecL (tierPrec 3 4) cA2_3_81_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI4_0_3_81_1 : CacheVal (interpSliceF specL27 (tierPrec 3 4) 0 6 cEv4_3_81_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI4_1_3_81_1 : CacheVal (interpSliceF specL27 (tierPrec 3 4) 6 6 cEv4_3_81_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cI4_2_3_81_1 : CacheVal (interpSliceF specL27 (tierPrec 3 4) 12 6 cEv4_3_81_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cA4_3_81_1 : CacheVal (towerA4 specL27 3 cA2_3_81_1.val) := mkTowerA4FromEval cEv4_3_81_1 (mkInterp3 (by decide) cI4_0_3_81_1 cI4_1_3_81_1 cI4_2_3_81_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_81_1 : CacheVal (towerA5 specL27 3 cA2_3_81_1.val cA3_3_81_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_81_1 : CacheVal (towerA6 specL27 3 cA3_3_81_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_81_1 : CacheVal (towerA7 specL27 3 cA3_3_81_1.val cA4_3_81_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_81_1 : Tower7SM := ⟨cA1_3_81_1.val, cA2_3_81_1.val, cA3_3_81_1.val, cA4_3_81_1.val, cA5_3_81_1.val, cA6_3_81_1.val, cA7_3_81_1.val⟩
def th_3_81_1 : List ℕ := [518403367, 626830990, 590645149, 424650326, 363275999, 523312709, 605018006, 494772745]
def blk_3_81_1_0 : List ℕ × List (List ℤ) := ([0, 9], [rowsL27.getD 0 [], rowsL27.getD 9 [], rowsL27.getD 18 []])
def blk_3_81_1_1 : List ℕ × List (List ℤ) := ([1, 10], [rowsL27.getD 1 [], rowsL27.getD 10 [], rowsL27.getD 19 []])
def blk_3_81_1_2 : List ℕ × List (List ℤ) := ([2, 11], [rowsL27.getD 2 [], rowsL27.getD 11 [], rowsL27.getD 20 []])
def blk_3_81_1_3 : List ℕ × List (List ℤ) := ([3, 12], [rowsL27.getD 3 [], rowsL27.getD 12 [], rowsL27.getD 21 []])
def blk_3_81_1_4 : List ℕ × List (List ℤ) := ([4, 13], [rowsL27.getD 4 [], rowsL27.getD 13 [], rowsL27.getD 22 []])
def blk_3_81_1_5 : List ℕ × List (List ℤ) := ([5, 14], [rowsL27.getD 5 [], rowsL27.getD 14 [], rowsL27.getD 23 []])
def blk_3_81_1_6 : List ℕ × List (List ℤ) := ([6, 15], [rowsL27.getD 6 [], rowsL27.getD 15 [], rowsL27.getD 24 []])
def blk_3_81_1_7 : List ℕ × List (List ℤ) := ([7, 16], [rowsL27.getD 7 [], rowsL27.getD 16 [], rowsL27.getD 25 []])
def blk_3_81_1_8 : List ℕ × List (List ℤ) := ([8, 17], [rowsL27.getD 8 [], rowsL27.getD 17 [], rowsL27.getD 26 []])
def blks_3_81_1 : List (List ℕ × List (List ℤ)) := [blk_3_81_1_0, blk_3_81_1_1, blk_3_81_1_2, blk_3_81_1_3, blk_3_81_1_4, blk_3_81_1_5, blk_3_81_1_6, blk_3_81_1_7, blk_3_81_1_8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_81_1_0 : checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_1 blk_3_81_1_0.1 blk_3_81_1_0.2 th_3_81_1 = true := by decide +kernel
private def _sync_3_81_1_0 : PLift (checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_1 blk_3_81_1_0.1 blk_3_81_1_0.2 th_3_81_1 = true) := ⟨p_3_81_1_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_81_1_1 : checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_1 blk_3_81_1_1.1 blk_3_81_1_1.2 th_3_81_1 = true := by decide +kernel
private def _sync_3_81_1_1 : PLift (checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_1 blk_3_81_1_1.1 blk_3_81_1_1.2 th_3_81_1 = true) := ⟨p_3_81_1_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_81_1_2 : checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_1 blk_3_81_1_2.1 blk_3_81_1_2.2 th_3_81_1 = true := by decide +kernel
private def _sync_3_81_1_2 : PLift (checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_1 blk_3_81_1_2.1 blk_3_81_1_2.2 th_3_81_1 = true) := ⟨p_3_81_1_2⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_81_1_3 : checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_1 blk_3_81_1_3.1 blk_3_81_1_3.2 th_3_81_1 = true := by decide +kernel
private def _sync_3_81_1_3 : PLift (checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_1 blk_3_81_1_3.1 blk_3_81_1_3.2 th_3_81_1 = true) := ⟨p_3_81_1_3⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_81_1_4 : checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_1 blk_3_81_1_4.1 blk_3_81_1_4.2 th_3_81_1 = true := by decide +kernel
private def _sync_3_81_1_4 : PLift (checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_1 blk_3_81_1_4.1 blk_3_81_1_4.2 th_3_81_1 = true) := ⟨p_3_81_1_4⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_81_1_5 : checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_1 blk_3_81_1_5.1 blk_3_81_1_5.2 th_3_81_1 = true := by decide +kernel
private def _sync_3_81_1_5 : PLift (checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_1 blk_3_81_1_5.1 blk_3_81_1_5.2 th_3_81_1 = true) := ⟨p_3_81_1_5⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_81_1_6 : checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_1 blk_3_81_1_6.1 blk_3_81_1_6.2 th_3_81_1 = true := by decide +kernel
private def _sync_3_81_1_6 : PLift (checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_1 blk_3_81_1_6.1 blk_3_81_1_6.2 th_3_81_1 = true) := ⟨p_3_81_1_6⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_81_1_7 : checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_1 blk_3_81_1_7.1 blk_3_81_1_7.2 th_3_81_1 = true := by decide +kernel
private def _sync_3_81_1_7 : PLift (checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_1 blk_3_81_1_7.1 blk_3_81_1_7.2 th_3_81_1 = true) := ⟨p_3_81_1_7⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_81_1_8 : checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_1 blk_3_81_1_8.1 blk_3_81_1_8.2 th_3_81_1 = true := by decide +kernel
private def _sync_3_81_1_8 : PLift (checkBlockMod 3 18 (wbsModValOf 3) tw_3_81_1 blk_3_81_1_8.1 blk_3_81_1_8.2 th_3_81_1 = true) := ⟨p_3_81_1_8⟩
noncomputable def envOrb_3_81_1 : EnvOrbit 3 :=
  mkEnvOrbitBlocksMod h_3_81 (by decide) (by decide) specL27 valid_L27 27 (indFn ind_81_1) (by decide +kernel)
    cA1_3_81_1 cA2_3_81_1 cA3_3_81_1 cA4_3_81_1 cA5_3_81_1 cA6_3_81_1 cA7_3_81_1
    rowsL27 th_3_81_1 blks_3_81_1 rfl (by decide +kernel) tw_3_81_1 rfl (by
      intro blk hblk
      simp only [blks_3_81_1, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p_3_81_1_0
      · exact p_3_81_1_1
      · exact p_3_81_1_2
      · exact p_3_81_1_3
      · exact p_3_81_1_4
      · exact p_3_81_1_5
      · exact p_3_81_1_6
      · exact p_3_81_1_7
      · exact p_3_81_1_8)
end Task4791Bundle
