import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDRows
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div05
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div08
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div10
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root04
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root12
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_1_33_0 : CacheVal (buildOrbitInputSM 1 33 8 h_1_33.word specL10 (indFn ind_33_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_33_0 : CacheVal (towerA2SM specL10 1 cA1_1_33_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_33_0 : CacheVal (towerA3SM specL10 1 cA1_1_33_0.val cA2_1_33_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_33_0 : CacheVal (towerA4 specL10 1 cA2_1_33_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_33_0 : CacheVal (towerA5 specL10 1 cA2_1_33_0.val cA3_1_33_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_33_0 : CacheVal (towerA6 specL10 1 cA3_1_33_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_33_0 : CacheVal (towerA7 specL10 1 cA3_1_33_0.val cA4_1_33_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_1_33_0 : Tower7SM := ⟨cA1_1_33_0.val, cA2_1_33_0.val, cA3_1_33_0.val, cA4_1_33_0.val, cA5_1_33_0.val, cA6_1_33_0.val, cA7_1_33_0.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_33_0 : EnvOrbit 1 :=
  mkEnvOrbitUniformFromTwMod h_1_33 (by decide) (by decide) specL10 valid_L10 10 (indFn ind_33_0) (by decide +kernel)
    cA1_1_33_0 cA2_1_33_0 cA3_1_33_0 cA4_1_33_0 cA5_1_33_0 cA6_1_33_0 cA7_1_33_0
    rowsL10 [556144554, 578312388, 433180808, 505729565, 594096388, 628302393, 545546730, 674925972] tw_1_33_0 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_33_2 : EnvOrbit 1 :=
  mkEnvOrbitUniformMod h_1_33 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_33_2) (by decide +kernel)
    rowsL2 [144358779, 151141255, 159416104, 196959330, 197875905, 200307553, 300387307, 300569622] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_9_1 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_9 (by decide) (by decide) specL3 valid_L3 3 (indFn ind_9_1) (by decide +kernel)
    rowsL3 [179135184, 135285309, 121547403, 116295628, 116702977, 171395556, 143412835, 139506475] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_63_0 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_63 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_63_0) (by decide +kernel)
    rowsL6 [275603538, 287013087, 159181266, 162678857, 279871540, 209344504, 231992780, 216411277] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_7_2 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_7 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_7_2) (by decide +kernel)
    rowsL2 [25005702, 39296182, 48121249, 39936516, 58953469, 46182906, 49823254, 43604413] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_27_0 : CacheVal (buildOrbitInputSM 3 27 16 h_3_27.word specL18 (indFn ind_27_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_27_0 : CacheVal (towerA2SM specL18 3 cA1_3_27_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_27_0 : CacheVal (towerA3SM specL18 3 cA1_3_27_0.val cA2_3_27_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_27_0 : CacheVal (towerA4 specL18 3 cA2_3_27_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_27_0 : CacheVal (towerA5 specL18 3 cA2_3_27_0.val cA3_3_27_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_27_0 : CacheVal (towerA6 specL18 3 cA3_3_27_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_27_0 : CacheVal (towerA7 specL18 3 cA3_3_27_0.val cA4_3_27_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_27_0 : Tower7SM := ⟨cA1_3_27_0.val, cA2_3_27_0.val, cA3_3_27_0.val, cA4_3_27_0.val, cA5_3_27_0.val, cA6_3_27_0.val, cA7_3_27_0.val⟩
def th_3_27_0 : List ℕ := [224897332, 330728472, 325103912, 259629196, 215690482, 193171981, 227668320, 269804661]
def blk_3_27_0_0 : List ℕ × List (List ℤ) := ([0, 3], [rowsL18.getD 0 [], rowsL18.getD 3 [], rowsL18.getD 6 []])
def blk_3_27_0_1 : List ℕ × List (List ℤ) := ([1, 4], [rowsL18.getD 1 [], rowsL18.getD 4 [], rowsL18.getD 7 []])
def blk_3_27_0_2 : List ℕ × List (List ℤ) := ([2, 5], [rowsL18.getD 2 [], rowsL18.getD 5 [], rowsL18.getD 8 []])
def blks_3_27_0 : List (List ℕ × List (List ℤ)) := [blk_3_27_0_0, blk_3_27_0_1, blk_3_27_0_2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_27_0_0 : checkBlockMod 3 6 (wbsModValOf 3) tw_3_27_0 blk_3_27_0_0.1 blk_3_27_0_0.2 th_3_27_0 = true := by decide +kernel
private def _sync_3_27_0_0 : PLift (checkBlockMod 3 6 (wbsModValOf 3) tw_3_27_0 blk_3_27_0_0.1 blk_3_27_0_0.2 th_3_27_0 = true) := ⟨p_3_27_0_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_27_0_1 : checkBlockMod 3 6 (wbsModValOf 3) tw_3_27_0 blk_3_27_0_1.1 blk_3_27_0_1.2 th_3_27_0 = true := by decide +kernel
private def _sync_3_27_0_1 : PLift (checkBlockMod 3 6 (wbsModValOf 3) tw_3_27_0 blk_3_27_0_1.1 blk_3_27_0_1.2 th_3_27_0 = true) := ⟨p_3_27_0_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_27_0_2 : checkBlockMod 3 6 (wbsModValOf 3) tw_3_27_0 blk_3_27_0_2.1 blk_3_27_0_2.2 th_3_27_0 = true := by decide +kernel
private def _sync_3_27_0_2 : PLift (checkBlockMod 3 6 (wbsModValOf 3) tw_3_27_0 blk_3_27_0_2.1 blk_3_27_0_2.2 th_3_27_0 = true) := ⟨p_3_27_0_2⟩
noncomputable def envOrb_3_27_0 : EnvOrbit 3 :=
  mkEnvOrbitBlocksMod h_3_27 (by decide) (by decide) specL18 valid_L18 18 (indFn ind_27_0) (by decide +kernel)
    cA1_3_27_0 cA2_3_27_0 cA3_3_27_0 cA4_3_27_0 cA5_3_27_0 cA6_3_27_0 cA7_3_27_0
    rowsL18 th_3_27_0 blks_3_27_0 rfl (by decide +kernel) tw_3_27_0 rfl (by
      intro blk hblk
      simp only [blks_3_27_0, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl
      · exact p_3_27_0_0
      · exact p_3_27_0_1
      · exact p_3_27_0_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_31_4 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_31 (by decide) (by decide) specL5 valid_L5 5 (indFn ind_31_4) (by decide +kernel)
    rowsL5 [116850069, 152178933, 150183205, 150169003, 154413017, 165115862, 158805535, 151706818] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_31_6 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_31 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_31_6) (by decide +kernel)
    rowsL2 [69198675, 63421886, 52189514, 55287055, 72941553, 66721480, 82037795, 76220727] (by decide +kernel)
end Task4791Bundle
