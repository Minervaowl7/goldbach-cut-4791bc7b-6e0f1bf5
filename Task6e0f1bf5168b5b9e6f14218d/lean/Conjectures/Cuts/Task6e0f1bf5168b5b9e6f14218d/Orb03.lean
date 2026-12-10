import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDRows
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div03
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_1_25_0 : CacheVal (buildOrbitInputRowsSM 1 25 16 h_1_25.rows specL20 (indFn ind_25_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_25_0 : CacheVal (towerA2SM specL20 1 cA1_1_25_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_25_0 : CacheVal (towerA3SM specL20 1 cA1_1_25_0.val cA2_1_25_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_25_0 : CacheVal (towerA4 specL20 1 cA2_1_25_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_25_0 : CacheVal (towerA5 specL20 1 cA2_1_25_0.val cA3_1_25_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_25_0 : CacheVal (towerA6 specL20 1 cA3_1_25_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_25_0 : CacheVal (towerA7 specL20 1 cA3_1_25_0.val cA4_1_25_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_1_25_0 : Tower7SM := ⟨cA1_1_25_0.val, cA2_1_25_0.val, cA3_1_25_0.val, cA4_1_25_0.val, cA5_1_25_0.val, cA6_1_25_0.val, cA7_1_25_0.val⟩
def th_1_25_0 : List ℕ := [1281070952, 1058608855, 729438864, 938458434, 1093942690, 841038908, 1234904770, 1263210175]
def blk_1_25_0_0 : List ℕ × List (List ℤ) := ([0, 2, 4, 6], [rowsL20.getD 0 [], rowsL20.getD 2 [], rowsL20.getD 4 [], rowsL20.getD 6 [], rowsL20.getD 8 []])
def blk_1_25_0_1 : List ℕ × List (List ℤ) := ([1, 3, 5, 7], [rowsL20.getD 1 [], rowsL20.getD 3 [], rowsL20.getD 5 [], rowsL20.getD 7 [], rowsL20.getD 9 []])
def blks_1_25_0 : List (List ℕ × List (List ℤ)) := [blk_1_25_0_0, blk_1_25_0_1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_1_25_0_0 : checkBlockMod 1 8 (wbsModValOf 1) tw_1_25_0 blk_1_25_0_0.1 blk_1_25_0_0.2 th_1_25_0 = true := by decide +kernel
private def _sync_1_25_0_0 : PLift (checkBlockMod 1 8 (wbsModValOf 1) tw_1_25_0 blk_1_25_0_0.1 blk_1_25_0_0.2 th_1_25_0 = true) := ⟨p_1_25_0_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_1_25_0_1 : checkBlockMod 1 8 (wbsModValOf 1) tw_1_25_0 blk_1_25_0_1.1 blk_1_25_0_1.2 th_1_25_0 = true := by decide +kernel
private def _sync_1_25_0_1 : PLift (checkBlockMod 1 8 (wbsModValOf 1) tw_1_25_0 blk_1_25_0_1.1 blk_1_25_0_1.2 th_1_25_0 = true) := ⟨p_1_25_0_1⟩
noncomputable def envOrb_1_25_0 : EnvOrbit 1 :=
  mkEnvOrbitBlocksRowsMod h_1_25 (by decide) (by decide) specL20 valid_L20 20 (indFn ind_25_0) (by decide +kernel)
    cA1_1_25_0 cA2_1_25_0 cA3_1_25_0 cA4_1_25_0 cA5_1_25_0 cA6_1_25_0 cA7_1_25_0
    rowsL20 th_1_25_0 blks_1_25_0 rfl (by decide +kernel) tw_1_25_0 rfl (by
      intro blk hblk
      simp only [blks_1_25_0, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl
      · exact p_1_25_0_0
      · exact p_1_25_0_1)
end Task4791Bundle
