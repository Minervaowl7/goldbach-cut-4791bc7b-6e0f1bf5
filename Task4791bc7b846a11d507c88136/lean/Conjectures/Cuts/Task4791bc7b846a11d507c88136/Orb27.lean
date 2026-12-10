import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div04
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div05
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div09
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div10
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root05
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root12
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_1_45_0 : CacheVal (buildOrbitInputSM 1 45 8 h_1_45.word specL12 (indFn ind_45_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_45_0 : CacheVal (towerA2SM specL12 1 cA1_1_45_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_45_0 : CacheVal (towerA3SM specL12 1 cA1_1_45_0.val cA2_1_45_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_45_0 : CacheVal (towerA4 specL12 1 cA2_1_45_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_45_0 : CacheVal (towerA5 specL12 1 cA2_1_45_0.val cA3_1_45_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_45_0 : CacheVal (towerA6 specL12 1 cA3_1_45_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_45_0 : CacheVal (towerA7 specL12 1 cA3_1_45_0.val cA4_1_45_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_1_45_0 : Tower7SM := ⟨cA1_1_45_0.val, cA2_1_45_0.val, cA3_1_45_0.val, cA4_1_45_0.val, cA5_1_45_0.val, cA6_1_45_0.val, cA7_1_45_0.val⟩
def th_1_45_0 : List ℕ := [582167886, 661540662, 559593580, 439955467, 646915458, 889405247, 725984354, 429486624]
def blk_1_45_0_0 : List ℕ × List (List ℤ) := ([0, 2], [rowsL12.getD 0 [], rowsL12.getD 2 [], rowsL12.getD 4 []])
def blk_1_45_0_1 : List ℕ × List (List ℤ) := ([1, 3], [rowsL12.getD 1 [], rowsL12.getD 3 [], rowsL12.getD 5 []])
def blks_1_45_0 : List (List ℕ × List (List ℤ)) := [blk_1_45_0_0, blk_1_45_0_1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_1_45_0_0 : checkBlockMod 1 4 (wbsModValOf 1) tw_1_45_0 blk_1_45_0_0.1 blk_1_45_0_0.2 th_1_45_0 = true := by decide +kernel
private def _sync_1_45_0_0 : PLift (checkBlockMod 1 4 (wbsModValOf 1) tw_1_45_0 blk_1_45_0_0.1 blk_1_45_0_0.2 th_1_45_0 = true) := ⟨p_1_45_0_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_1_45_0_1 : checkBlockMod 1 4 (wbsModValOf 1) tw_1_45_0 blk_1_45_0_1.1 blk_1_45_0_1.2 th_1_45_0 = true := by decide +kernel
private def _sync_1_45_0_1 : PLift (checkBlockMod 1 4 (wbsModValOf 1) tw_1_45_0 blk_1_45_0_1.1 blk_1_45_0_1.2 th_1_45_0 = true) := ⟨p_1_45_0_1⟩
noncomputable def envOrb_1_45_0 : EnvOrbit 1 :=
  mkEnvOrbitBlocksMod h_1_45 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_45_0) (by decide +kernel)
    cA1_1_45_0 cA2_1_45_0 cA3_1_45_0 cA4_1_45_0 cA5_1_45_0 cA6_1_45_0 cA7_1_45_0
    rowsL12 th_1_45_0 blks_1_45_0 rfl (by decide +kernel) tw_1_45_0 rfl (by
      intro blk hblk
      simp only [blks_1_45_0, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl
      · exact p_1_45_0_0
      · exact p_1_45_0_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_3_0 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_3 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_3_0) (by decide +kernel)
    rowsL2 [67561726, 53218145, 50235886, 64057474, 61319978, 81944467, 65929624, 72258624] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_13_2 : EnvOrbit 2 :=
  mkEnvOrbitMod h_2_13 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_13_2) (by decide +kernel)
    rowsL4 [[126240025, 162361259, 110734614, 113590616, 212488071, 224527931, 113670368, 138380184], [85107795, 104122925, 104262293, 145059864, 140477505, 110978111, 191682004, 155821755]] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_13_4 : EnvOrbit 2 :=
  mkEnvOrbitMod h_2_13 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_13_4) (by decide +kernel)
    rowsL2 [[113923995, 79636665, 81859530, 115458237, 78535175, 85362603, 112203745, 71776608]] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_63_2 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_63 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_63_2) (by decide +kernel)
    rowsL6 [194739073, 206507166, 138869239, 241775648, 207419996, 186287577, 218170655, 241935681] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_19_3 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_19 (by decide) (by decide) specL3 valid_L3 3 (indFn ind_19_3) (by decide +kernel)
    rowsL3 [77514187, 80599690, 74169747, 110357968, 112209250, 85171340, 104552648, 119007066] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_29_1 : CacheVal (buildOrbitInputSM 3 29 16 h_3_29.word specL14 (indFn ind_29_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_29_1 : CacheVal (towerA2SM specL14 3 cA1_3_29_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_29_1 : CacheVal (towerA3SM specL14 3 cA1_3_29_1.val cA2_3_29_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_29_1 : CacheVal (towerA4 specL14 3 cA2_3_29_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_29_1 : CacheVal (towerA5 specL14 3 cA2_3_29_1.val cA3_3_29_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_29_1 : CacheVal (towerA6 specL14 3 cA3_3_29_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_29_1 : CacheVal (towerA7 specL14 3 cA3_3_29_1.val cA4_3_29_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_29_1 : Tower7SM := ⟨cA1_3_29_1.val, cA2_3_29_1.val, cA3_3_29_1.val, cA4_3_29_1.val, cA5_3_29_1.val, cA6_3_29_1.val, cA7_3_29_1.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_29_1 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_29 (by decide) (by decide) specL14 valid_L14 14 (indFn ind_29_1) (by decide +kernel)
    cA1_3_29_1 cA2_3_29_1 cA3_3_29_1 cA4_3_29_1 cA5_3_29_1 cA6_3_29_1 cA7_3_29_1
    rowsL14 [184840619, 177782635, 179896185, 191714722, 229696363, 203887052, 169755166, 223515673] tw_3_29_1 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_33_1 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_33 (by decide) (by decide) specL10 valid_L10 10 (indFn ind_33_1) (by decide +kernel)
    rowsL10 [133765749, 171432947, 184744432, 176204895, 234949592, 235268843, 253261781, 177040431] (by decide +kernel)
end Task4791Bundle
