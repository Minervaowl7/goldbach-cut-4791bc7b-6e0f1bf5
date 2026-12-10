import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDRows
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div01
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div04
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div06
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root17
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_0_5_1 : EnvOrbit 0 :=
  mkEnvOrbitUniformMod h_0_5 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_5_1) (by decide +kernel)
    rowsL2 [258330436, 260067150, 300216672, 232589300, 203141348, 390859637, 250519825, 320995481] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_2_19_1 : CacheVal (buildOrbitInputSM 2 19 16 h_2_19.word specL9 (indFn ind_19_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_19_1 : CacheVal (towerA2SM specL9 2 cA1_2_19_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_19_1 : CacheVal (towerA3SM specL9 2 cA1_2_19_1.val cA2_2_19_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_19_1 : CacheVal (towerA4 specL9 2 cA2_2_19_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_19_1 : CacheVal (towerA5 specL9 2 cA2_2_19_1.val cA3_2_19_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_19_1 : CacheVal (towerA6 specL9 2 cA3_2_19_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_19_1 : CacheVal (towerA7 specL9 2 cA3_2_19_1.val cA4_2_19_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_19_1 : Tower7SM := ⟨cA1_2_19_1.val, cA2_2_19_1.val, cA3_2_19_1.val, cA4_2_19_1.val, cA5_2_19_1.val, cA6_2_19_1.val, cA7_2_19_1.val⟩
def th_2_19_1 : List ℕ := [355684474, 330865651, 347800135, 344192685, 358990079, 374916797, 346379957, 307719482]
def blk_2_19_1_0 : List ℕ × List (List ℤ) := ([0, 3], [rowsL9.getD 0 [], rowsL9.getD 3 [], rowsL9.getD 6 []])
def blk_2_19_1_1 : List ℕ × List (List ℤ) := ([1, 4], [rowsL9.getD 1 [], rowsL9.getD 4 [], rowsL9.getD 7 []])
def blk_2_19_1_2 : List ℕ × List (List ℤ) := ([2, 5], [rowsL9.getD 2 [], rowsL9.getD 5 [], rowsL9.getD 8 []])
def blks_2_19_1 : List (List ℕ × List (List ℤ)) := [blk_2_19_1_0, blk_2_19_1_1, blk_2_19_1_2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_19_1_0 : checkBlockMod 2 6 (wbsModValOf 2) tw_2_19_1 blk_2_19_1_0.1 blk_2_19_1_0.2 th_2_19_1 = true := by decide +kernel
private def _sync_2_19_1_0 : PLift (checkBlockMod 2 6 (wbsModValOf 2) tw_2_19_1 blk_2_19_1_0.1 blk_2_19_1_0.2 th_2_19_1 = true) := ⟨p_2_19_1_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_19_1_1 : checkBlockMod 2 6 (wbsModValOf 2) tw_2_19_1 blk_2_19_1_1.1 blk_2_19_1_1.2 th_2_19_1 = true := by decide +kernel
private def _sync_2_19_1_1 : PLift (checkBlockMod 2 6 (wbsModValOf 2) tw_2_19_1 blk_2_19_1_1.1 blk_2_19_1_1.2 th_2_19_1 = true) := ⟨p_2_19_1_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_19_1_2 : checkBlockMod 2 6 (wbsModValOf 2) tw_2_19_1 blk_2_19_1_2.1 blk_2_19_1_2.2 th_2_19_1 = true := by decide +kernel
private def _sync_2_19_1_2 : PLift (checkBlockMod 2 6 (wbsModValOf 2) tw_2_19_1 blk_2_19_1_2.1 blk_2_19_1_2.2 th_2_19_1 = true) := ⟨p_2_19_1_2⟩
noncomputable def envOrb_2_19_1 : EnvOrbit 2 :=
  mkEnvOrbitBlocksMod h_2_19 (by decide) (by decide) specL9 valid_L9 9 (indFn ind_19_1) (by decide +kernel)
    cA1_2_19_1 cA2_2_19_1 cA3_2_19_1 cA4_2_19_1 cA5_2_19_1 cA6_2_19_1 cA7_2_19_1
    rowsL9 th_2_19_1 blks_2_19_1 rfl (by decide +kernel) tw_2_19_1 rfl (by
      intro blk hblk
      simp only [blks_2_19_1, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl
      · exact p_2_19_1_0
      · exact p_2_19_1_1
      · exact p_2_19_1_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_2_35_1 : CacheVal (buildOrbitInputSM 2 35 16 h_2_35.word specL12 (indFn ind_35_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_35_1 : CacheVal (towerA2SM specL12 2 cA1_2_35_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_35_1 : CacheVal (towerA3SM specL12 2 cA1_2_35_1.val cA2_2_35_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_35_1 : CacheVal (towerA4 specL12 2 cA2_2_35_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_35_1 : CacheVal (towerA5 specL12 2 cA2_2_35_1.val cA3_2_35_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_35_1 : CacheVal (towerA6 specL12 2 cA3_2_35_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_35_1 : CacheVal (towerA7 specL12 2 cA3_2_35_1.val cA4_2_35_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_35_1 : Tower7SM := ⟨cA1_2_35_1.val, cA2_2_35_1.val, cA3_2_35_1.val, cA4_2_35_1.val, cA5_2_35_1.val, cA6_2_35_1.val, cA7_2_35_1.val⟩
def th_2_35_1 : List ℕ := [293933942, 296544840, 431019722, 335375263, 315147632, 398820657, 338248223, 381883548]
def blk_2_35_1_0 : List ℕ × List (List ℤ) := ([0, 2], [rowsL12.getD 0 [], rowsL12.getD 2 [], rowsL12.getD 4 []])
def blk_2_35_1_1 : List ℕ × List (List ℤ) := ([1, 3], [rowsL12.getD 1 [], rowsL12.getD 3 [], rowsL12.getD 5 []])
def blks_2_35_1 : List (List ℕ × List (List ℤ)) := [blk_2_35_1_0, blk_2_35_1_1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_35_1_0 : checkBlockMod 2 4 (wbsModValOf 2) tw_2_35_1 blk_2_35_1_0.1 blk_2_35_1_0.2 th_2_35_1 = true := by decide +kernel
private def _sync_2_35_1_0 : PLift (checkBlockMod 2 4 (wbsModValOf 2) tw_2_35_1 blk_2_35_1_0.1 blk_2_35_1_0.2 th_2_35_1 = true) := ⟨p_2_35_1_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_35_1_1 : checkBlockMod 2 4 (wbsModValOf 2) tw_2_35_1 blk_2_35_1_1.1 blk_2_35_1_1.2 th_2_35_1 = true := by decide +kernel
private def _sync_2_35_1_1 : PLift (checkBlockMod 2 4 (wbsModValOf 2) tw_2_35_1 blk_2_35_1_1.1 blk_2_35_1_1.2 th_2_35_1 = true) := ⟨p_2_35_1_1⟩
noncomputable def envOrb_2_35_1 : EnvOrbit 2 :=
  mkEnvOrbitBlocksMod h_2_35 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_35_1) (by decide +kernel)
    cA1_2_35_1 cA2_2_35_1 cA3_2_35_1 cA4_2_35_1 cA5_2_35_1 cA6_2_35_1 cA7_2_35_1
    rowsL12 th_2_35_1 blks_2_35_1 rfl (by decide +kernel) tw_2_35_1 rfl (by
      intro blk hblk
      simp only [blks_2_35_1, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl
      · exact p_2_35_1_0
      · exact p_2_35_1_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_35_3 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_35 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_35_3) (by decide +kernel)
    rowsL6 [210021530, 271950282, 311590155, 265804588, 207084908, 197192342, 252986365, 250365408] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_5 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_91 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_91_5) (by decide +kernel)
    rowsL6 [137706655, 132328414, 112309977, 129824526, 99105052, 155648428, 168501464, 164870719] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_12 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_91 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_91_12) (by decide +kernel)
    rowsL12 [190557291, 200290564, 190278821, 182758224, 169100956, 168661732, 211208140, 188569837] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_15 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_91 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_91_15) (by decide +kernel)
    rowsL6 [145337288, 95861840, 92310182, 120666074, 147733580, 155853993, 145994711, 116284091] (by decide +kernel)
end Task4791Bundle
