import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDRows
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div08
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div10
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root09
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root10
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root11
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root17
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_51_2 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_51 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_51_2) (by decide +kernel)
    rowsL4 [265085698, 264406481, 181735414, 184077854, 190886649, 195591041, 296223108, 242106117] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_51_3 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_51 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_51_3) (by decide +kernel)
    rowsL2 [160125129, 137637173, 138134161, 105789514, 121685730, 115225015, 103326260, 183019738] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_2_55_3 : CacheVal (buildOrbitInputSM 2 55 8 h_2_55.word specL10 (indFn ind_55_3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_55_3 : CacheVal (towerA2SM specL10 2 cA1_2_55_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_55_3 : CacheVal (towerA3SM specL10 2 cA1_2_55_3.val cA2_2_55_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_55_3 : CacheVal (towerA4 specL10 2 cA2_2_55_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_55_3 : CacheVal (towerA5 specL10 2 cA2_2_55_3.val cA3_2_55_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_55_3 : CacheVal (towerA6 specL10 2 cA3_2_55_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_55_3 : CacheVal (towerA7 specL10 2 cA3_2_55_3.val cA4_2_55_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_55_3 : Tower7SM := ⟨cA1_2_55_3.val, cA2_2_55_3.val, cA3_2_55_3.val, cA4_2_55_3.val, cA5_2_55_3.val, cA6_2_55_3.val, cA7_2_55_3.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_55_3 : EnvOrbit 2 :=
  mkEnvOrbitUniformFromTwMod h_2_55 (by decide) (by decide) specL10 valid_L10 10 (indFn ind_55_3) (by decide +kernel)
    cA1_2_55_3 cA2_2_55_3 cA3_2_55_3 cA4_2_55_3 cA5_2_55_3 cA6_2_55_3 cA7_2_55_3
    rowsL10 [544155692, 446152810, 371368679, 266508327, 467662874, 498834832, 461271553, 481718956] tw_2_55_3 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_2_57_0 : CacheVal (buildOrbitInputSM 2 57 8 h_2_57.word specL18 (indFn ind_57_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_57_0 : CacheVal (towerA2SM specL18 2 cA1_2_57_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_57_0 : CacheVal (towerA3SM specL18 2 cA1_2_57_0.val cA2_2_57_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_57_0 : CacheVal (towerA4 specL18 2 cA2_2_57_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_57_0 : CacheVal (towerA5 specL18 2 cA2_2_57_0.val cA3_2_57_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_57_0 : CacheVal (towerA6 specL18 2 cA3_2_57_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_57_0 : CacheVal (towerA7 specL18 2 cA3_2_57_0.val cA4_2_57_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_57_0 : Tower7SM := ⟨cA1_2_57_0.val, cA2_2_57_0.val, cA3_2_57_0.val, cA4_2_57_0.val, cA5_2_57_0.val, cA6_2_57_0.val, cA7_2_57_0.val⟩
def th_2_57_0 : List ℕ := [543954803, 393507253, 318989597, 489365177, 508384458, 457451991, 348310389, 352134563]
def blk_2_57_0_0 : List ℕ × List (List ℤ) := ([0, 3], [rowsL18.getD 0 [], rowsL18.getD 3 [], rowsL18.getD 6 []])
def blk_2_57_0_1 : List ℕ × List (List ℤ) := ([1, 4], [rowsL18.getD 1 [], rowsL18.getD 4 [], rowsL18.getD 7 []])
def blk_2_57_0_2 : List ℕ × List (List ℤ) := ([2, 5], [rowsL18.getD 2 [], rowsL18.getD 5 [], rowsL18.getD 8 []])
def blks_2_57_0 : List (List ℕ × List (List ℤ)) := [blk_2_57_0_0, blk_2_57_0_1, blk_2_57_0_2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_57_0_0 : checkBlockMod 2 6 (wbsModValOf 2) tw_2_57_0 blk_2_57_0_0.1 blk_2_57_0_0.2 th_2_57_0 = true := by decide +kernel
private def _sync_2_57_0_0 : PLift (checkBlockMod 2 6 (wbsModValOf 2) tw_2_57_0 blk_2_57_0_0.1 blk_2_57_0_0.2 th_2_57_0 = true) := ⟨p_2_57_0_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_57_0_1 : checkBlockMod 2 6 (wbsModValOf 2) tw_2_57_0 blk_2_57_0_1.1 blk_2_57_0_1.2 th_2_57_0 = true := by decide +kernel
private def _sync_2_57_0_1 : PLift (checkBlockMod 2 6 (wbsModValOf 2) tw_2_57_0 blk_2_57_0_1.1 blk_2_57_0_1.2 th_2_57_0 = true) := ⟨p_2_57_0_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_57_0_2 : checkBlockMod 2 6 (wbsModValOf 2) tw_2_57_0 blk_2_57_0_2.1 blk_2_57_0_2.2 th_2_57_0 = true := by decide +kernel
private def _sync_2_57_0_2 : PLift (checkBlockMod 2 6 (wbsModValOf 2) tw_2_57_0 blk_2_57_0_2.1 blk_2_57_0_2.2 th_2_57_0 = true) := ⟨p_2_57_0_2⟩
noncomputable def envOrb_2_57_0 : EnvOrbit 2 :=
  mkEnvOrbitBlocksMod h_2_57 (by decide) (by decide) specL18 valid_L18 18 (indFn ind_57_0) (by decide +kernel)
    cA1_2_57_0 cA2_2_57_0 cA3_2_57_0 cA4_2_57_0 cA5_2_57_0 cA6_2_57_0 cA7_2_57_0
    rowsL18 th_2_57_0 blks_2_57_0 rfl (by decide +kernel) tw_2_57_0 rfl (by
      intro blk hblk
      simp only [blks_2_57_0, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl
      · exact p_2_57_0_0
      · exact p_2_57_0_1
      · exact p_2_57_0_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_9_1 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_9 (by decide) (by decide) specL3 valid_L3 3 (indFn ind_9_1) (by decide +kernel)
    rowsL3 [91661858, 77955006, 63869531, 57123549, 65243620, 91658929, 80691052, 77357438] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_11_1 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_11 (by decide) (by decide) specL5 valid_L5 5 (indFn ind_11_1) (by decide +kernel)
    rowsL5 [113591929, 104434445, 121055115, 112666500, 130173129, 130584244, 112953352, 95555027] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_0 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_91 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_91_0) (by decide +kernel)
    rowsL12 [233589030, 269049171, 270175892, 241127944, 233142970, 211754182, 216673172, 248167429] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_7 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_91 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_91_7) (by decide +kernel)
    rowsL6 [144411579, 194162329, 147586613, 163454138, 148424788, 188748465, 212741751, 191477986] (by decide +kernel)
end Task4791Bundle
