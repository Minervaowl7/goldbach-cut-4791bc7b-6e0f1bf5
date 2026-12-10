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
noncomputable def cA1_0_3_0 : CacheVal (buildOrbitInputSM 0 3 16 h_0_3.word specL2 (indFn ind_3_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_0_3_0 : CacheVal (towerA2SM specL2 0 cA1_0_3_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_0_3_0 : CacheVal (towerA3SM specL2 0 cA1_0_3_0.val cA2_0_3_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_0_3_0 : CacheVal (towerA4 specL2 0 cA2_0_3_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_0_3_0 : CacheVal (towerA5 specL2 0 cA2_0_3_0.val cA3_0_3_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_0_3_0 : CacheVal (towerA6 specL2 0 cA3_0_3_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_0_3_0 : CacheVal (towerA7 specL2 0 cA3_0_3_0.val cA4_0_3_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_0_3_0 : CacheVal (buildTower7SM specL2 0 cA1_0_3_0.val) := mkTower7SMC cA1_0_3_0 cA2_0_3_0 cA3_0_3_0 cA4_0_3_0 cA5_0_3_0 cA6_0_3_0 cA7_0_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR0_0_3_0 : CacheVal (quadAtSM 0 cTw_0_3_0.val 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_0_3_0 : CacheVal (computeOrbitQuads 0 3 16 h_0_3.word specL2 (indFn ind_3_0)) :=
  mkQuadsSMFrom (by decide) valid_L2 cA1_0_3_0 cTw_0_3_0
    [cR0_0_3_0.val] (by
      change _ = [quadAtSM 0 cTw_0_3_0.val 0]
      rw [cR0_0_3_0.eq])
noncomputable def dirOrb_0_3_0 : DirectOrbit 0 :=
  mkDirectOrbitC h_0_3 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_3_0) (by decide +kernel) cQ_0_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_0_3_0 : EnvOrbit 0 :=
  mkEnvOrbitUniformOfDirect (by decide) dirOrb_0_3_0 rowsL2 [230225346, 190217381, 160660959, 230882491, 205938941, 310254519, 235707939, 246179305] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_2_19_0 : CacheVal (buildOrbitInputSM 2 19 16 h_2_19.word specL18 (indFn ind_19_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_19_0 : CacheVal (towerA2SM specL18 2 cA1_2_19_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_19_0 : CacheVal (towerA3SM specL18 2 cA1_2_19_0.val cA2_2_19_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_19_0 : CacheVal (towerA4 specL18 2 cA2_2_19_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_19_0 : CacheVal (towerA5 specL18 2 cA2_2_19_0.val cA3_2_19_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_19_0 : CacheVal (towerA6 specL18 2 cA3_2_19_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_19_0 : CacheVal (towerA7 specL18 2 cA3_2_19_0.val cA4_2_19_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_19_0 : Tower7SM := ⟨cA1_2_19_0.val, cA2_2_19_0.val, cA3_2_19_0.val, cA4_2_19_0.val, cA5_2_19_0.val, cA6_2_19_0.val, cA7_2_19_0.val⟩
def th_2_19_0 : List ℕ := [413079793, 438327330, 456835538, 452929938, 507829711, 452020527, 497590135, 544734732]
def blk_2_19_0_0 : List ℕ × List (List ℤ) := ([0, 3], [rowsL18.getD 0 [], rowsL18.getD 3 [], rowsL18.getD 6 []])
def blk_2_19_0_1 : List ℕ × List (List ℤ) := ([1, 4], [rowsL18.getD 1 [], rowsL18.getD 4 [], rowsL18.getD 7 []])
def blk_2_19_0_2 : List ℕ × List (List ℤ) := ([2, 5], [rowsL18.getD 2 [], rowsL18.getD 5 [], rowsL18.getD 8 []])
def blks_2_19_0 : List (List ℕ × List (List ℤ)) := [blk_2_19_0_0, blk_2_19_0_1, blk_2_19_0_2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_19_0_0 : checkBlockMod 2 6 (wbsModValOf 2) tw_2_19_0 blk_2_19_0_0.1 blk_2_19_0_0.2 th_2_19_0 = true := by decide +kernel
private def _sync_2_19_0_0 : PLift (checkBlockMod 2 6 (wbsModValOf 2) tw_2_19_0 blk_2_19_0_0.1 blk_2_19_0_0.2 th_2_19_0 = true) := ⟨p_2_19_0_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_19_0_1 : checkBlockMod 2 6 (wbsModValOf 2) tw_2_19_0 blk_2_19_0_1.1 blk_2_19_0_1.2 th_2_19_0 = true := by decide +kernel
private def _sync_2_19_0_1 : PLift (checkBlockMod 2 6 (wbsModValOf 2) tw_2_19_0 blk_2_19_0_1.1 blk_2_19_0_1.2 th_2_19_0 = true) := ⟨p_2_19_0_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_19_0_2 : checkBlockMod 2 6 (wbsModValOf 2) tw_2_19_0 blk_2_19_0_2.1 blk_2_19_0_2.2 th_2_19_0 = true := by decide +kernel
private def _sync_2_19_0_2 : PLift (checkBlockMod 2 6 (wbsModValOf 2) tw_2_19_0 blk_2_19_0_2.1 blk_2_19_0_2.2 th_2_19_0 = true) := ⟨p_2_19_0_2⟩
noncomputable def envOrb_2_19_0 : EnvOrbit 2 :=
  mkEnvOrbitBlocksMod h_2_19 (by decide) (by decide) specL18 valid_L18 18 (indFn ind_19_0) (by decide +kernel)
    cA1_2_19_0 cA2_2_19_0 cA3_2_19_0 cA4_2_19_0 cA5_2_19_0 cA6_2_19_0 cA7_2_19_0
    rowsL18 th_2_19_0 blks_2_19_0 rfl (by decide +kernel) tw_2_19_0 rfl (by
      intro blk hblk
      simp only [blks_2_19_0, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl
      · exact p_2_19_0_0
      · exact p_2_19_0_1
      · exact p_2_19_0_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_2_35_0 : CacheVal (buildOrbitInputSM 2 35 16 h_2_35.word specL12 (indFn ind_35_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_35_0 : CacheVal (towerA2SM specL12 2 cA1_2_35_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_35_0 : CacheVal (towerA3SM specL12 2 cA1_2_35_0.val cA2_2_35_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_35_0 : CacheVal (towerA4 specL12 2 cA2_2_35_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_35_0 : CacheVal (towerA5 specL12 2 cA2_2_35_0.val cA3_2_35_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_35_0 : CacheVal (towerA6 specL12 2 cA3_2_35_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_35_0 : CacheVal (towerA7 specL12 2 cA3_2_35_0.val cA4_2_35_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_35_0 : Tower7SM := ⟨cA1_2_35_0.val, cA2_2_35_0.val, cA3_2_35_0.val, cA4_2_35_0.val, cA5_2_35_0.val, cA6_2_35_0.val, cA7_2_35_0.val⟩
def th_2_35_0 : List ℕ := [293416742, 289796748, 252857816, 347285360, 273602396, 275825939, 383844022, 237490206]
def blk_2_35_0_0 : List ℕ × List (List ℤ) := ([0, 2], [rowsL12.getD 0 [], rowsL12.getD 2 [], rowsL12.getD 4 []])
def blk_2_35_0_1 : List ℕ × List (List ℤ) := ([1, 3], [rowsL12.getD 1 [], rowsL12.getD 3 [], rowsL12.getD 5 []])
def blks_2_35_0 : List (List ℕ × List (List ℤ)) := [blk_2_35_0_0, blk_2_35_0_1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_35_0_0 : checkBlockMod 2 4 (wbsModValOf 2) tw_2_35_0 blk_2_35_0_0.1 blk_2_35_0_0.2 th_2_35_0 = true := by decide +kernel
private def _sync_2_35_0_0 : PLift (checkBlockMod 2 4 (wbsModValOf 2) tw_2_35_0 blk_2_35_0_0.1 blk_2_35_0_0.2 th_2_35_0 = true) := ⟨p_2_35_0_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_35_0_1 : checkBlockMod 2 4 (wbsModValOf 2) tw_2_35_0 blk_2_35_0_1.1 blk_2_35_0_1.2 th_2_35_0 = true := by decide +kernel
private def _sync_2_35_0_1 : PLift (checkBlockMod 2 4 (wbsModValOf 2) tw_2_35_0 blk_2_35_0_1.1 blk_2_35_0_1.2 th_2_35_0 = true) := ⟨p_2_35_0_1⟩
noncomputable def envOrb_2_35_0 : EnvOrbit 2 :=
  mkEnvOrbitBlocksMod h_2_35 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_35_0) (by decide +kernel)
    cA1_2_35_0 cA2_2_35_0 cA3_2_35_0 cA4_2_35_0 cA5_2_35_0 cA6_2_35_0 cA7_2_35_0
    rowsL12 th_2_35_0 blks_2_35_0 rfl (by decide +kernel) tw_2_35_0 rfl (by
      intro blk hblk
      simp only [blks_2_35_0, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl
      · exact p_2_35_0_0
      · exact p_2_35_0_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_35_2 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_35 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_35_2) (by decide +kernel)
    rowsL4 [186967493, 136334180, 148443966, 184524958, 170767492, 161577088, 212948357, 214274095] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_35_5 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_35 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_35_5) (by decide +kernel)
    rowsL2 [106799920, 129534138, 155915253, 84878405, 119432919, 171560050, 175840372, 135543222] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_3 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_91 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_91_3) (by decide +kernel)
    rowsL6 [112580844, 130334250, 204519521, 199377965, 217590944, 185342626, 170640392, 131679807] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_10 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_91 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_91_10) (by decide +kernel)
    rowsL12 [261896574, 297232786, 285115510, 241053702, 218992050, 237552250, 275776844, 250839954] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_14 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_91 (by decide) (by decide) specL3 valid_L3 3 (indFn ind_91_14) (by decide +kernel)
    rowsL3 [123477788, 82326526, 80525708, 138815935, 134967967, 126174884, 139836357, 144655723] (by decide +kernel)
end Task4791Bundle
