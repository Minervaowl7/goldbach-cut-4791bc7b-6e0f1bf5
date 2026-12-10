import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDRows
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div04
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div08
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div10
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root04
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root12
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root18
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_1_33_1 : CacheVal (buildOrbitInputSM 1 33 8 h_1_33.word specL10 (indFn ind_33_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_33_1 : CacheVal (towerA2SM specL10 1 cA1_1_33_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_33_1 : CacheVal (towerA3SM specL10 1 cA1_1_33_1.val cA2_1_33_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_33_1 : CacheVal (towerA4 specL10 1 cA2_1_33_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_33_1 : CacheVal (towerA5 specL10 1 cA2_1_33_1.val cA3_1_33_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_33_1 : CacheVal (towerA6 specL10 1 cA3_1_33_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_33_1 : CacheVal (towerA7 specL10 1 cA3_1_33_1.val cA4_1_33_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_1_33_1 : Tower7SM := ⟨cA1_1_33_1.val, cA2_1_33_1.val, cA3_1_33_1.val, cA4_1_33_1.val, cA5_1_33_1.val, cA6_1_33_1.val, cA7_1_33_1.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_33_1 : EnvOrbit 1 :=
  mkEnvOrbitUniformFromTwMod h_1_33 (by decide) (by decide) specL10 valid_L10 10 (indFn ind_33_1) (by decide +kernel)
    cA1_1_33_1 cA2_1_33_1 cA3_1_33_1 cA4_1_33_1 cA5_1_33_1 cA6_1_33_1 cA7_1_33_1
    rowsL10 [497255694, 610702876, 669146991, 649985268, 856535202, 903658700, 940987923, 634949114] tw_1_33_1 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_13_1 : EnvOrbit 2 :=
  mkEnvOrbitMod h_2_13 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_13_1) (by decide +kernel)
    rowsL6 [[106577190, 132351440, 115599206, 127293193, 115714899, 169562568, 176991904, 141578680], [144696767, 156821252, 172412919, 121131576, 148404657, 125342267, 145359179, 149161120], [99765871, 112817168, 135532978, 156035213, 138761960, 160403721, 205657758, 133938790]] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_63_1 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_63 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_63_1) (by decide +kernel)
    rowsL6 [395040207, 374671200, 400897690, 328017181, 291233297, 281070629, 305112320, 328940580] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_19_2 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_19 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_19_2) (by decide +kernel)
    rowsL6 [108659405, 115753941, 81720227, 103106041, 94918914, 97822658, 103817473, 86235172] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_19_4 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_19 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_19_4) (by decide +kernel)
    rowsL2 [66633603, 61165939, 56438806, 51106408, 66782790, 62890021, 63395616, 88880971] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_27_1 : CacheVal (buildOrbitInputSM 3 27 16 h_3_27.word specL9 (indFn ind_27_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_27_1 : CacheVal (towerA2SM specL9 3 cA1_3_27_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_27_1 : CacheVal (towerA3SM specL9 3 cA1_3_27_1.val cA2_3_27_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_27_1 : CacheVal (towerA4 specL9 3 cA2_3_27_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_27_1 : CacheVal (towerA5 specL9 3 cA2_3_27_1.val cA3_3_27_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_27_1 : CacheVal (towerA6 specL9 3 cA3_3_27_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_27_1 : CacheVal (towerA7 specL9 3 cA3_3_27_1.val cA4_3_27_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_27_1 : Tower7SM := ⟨cA1_3_27_1.val, cA2_3_27_1.val, cA3_3_27_1.val, cA4_3_27_1.val, cA5_3_27_1.val, cA6_3_27_1.val, cA7_3_27_1.val⟩
def th_3_27_1 : List ℕ := [170985097, 173458551, 213811081, 182275084, 235508730, 164108185, 217919296, 185586285]
def blk_3_27_1_0 : List ℕ × List (List ℤ) := ([0, 3], [rowsL9.getD 0 [], rowsL9.getD 3 [], rowsL9.getD 6 []])
def blk_3_27_1_1 : List ℕ × List (List ℤ) := ([1, 4], [rowsL9.getD 1 [], rowsL9.getD 4 [], rowsL9.getD 7 []])
def blk_3_27_1_2 : List ℕ × List (List ℤ) := ([2, 5], [rowsL9.getD 2 [], rowsL9.getD 5 [], rowsL9.getD 8 []])
def blks_3_27_1 : List (List ℕ × List (List ℤ)) := [blk_3_27_1_0, blk_3_27_1_1, blk_3_27_1_2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_27_1_0 : checkBlockMod 3 6 (wbsModValOf 3) tw_3_27_1 blk_3_27_1_0.1 blk_3_27_1_0.2 th_3_27_1 = true := by decide +kernel
private def _sync_3_27_1_0 : PLift (checkBlockMod 3 6 (wbsModValOf 3) tw_3_27_1 blk_3_27_1_0.1 blk_3_27_1_0.2 th_3_27_1 = true) := ⟨p_3_27_1_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_27_1_1 : checkBlockMod 3 6 (wbsModValOf 3) tw_3_27_1 blk_3_27_1_1.1 blk_3_27_1_1.2 th_3_27_1 = true := by decide +kernel
private def _sync_3_27_1_1 : PLift (checkBlockMod 3 6 (wbsModValOf 3) tw_3_27_1 blk_3_27_1_1.1 blk_3_27_1_1.2 th_3_27_1 = true) := ⟨p_3_27_1_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_27_1_2 : checkBlockMod 3 6 (wbsModValOf 3) tw_3_27_1 blk_3_27_1_2.1 blk_3_27_1_2.2 th_3_27_1 = true := by decide +kernel
private def _sync_3_27_1_2 : PLift (checkBlockMod 3 6 (wbsModValOf 3) tw_3_27_1 blk_3_27_1_2.1 blk_3_27_1_2.2 th_3_27_1 = true) := ⟨p_3_27_1_2⟩
noncomputable def envOrb_3_27_1 : EnvOrbit 3 :=
  mkEnvOrbitBlocksMod h_3_27 (by decide) (by decide) specL9 valid_L9 9 (indFn ind_27_1) (by decide +kernel)
    cA1_3_27_1 cA2_3_27_1 cA3_3_27_1 cA4_3_27_1 cA5_3_27_1 cA6_3_27_1 cA7_3_27_1
    rowsL9 th_3_27_1 blks_3_27_1 rfl (by decide +kernel) tw_3_27_1 rfl (by
      intro blk hblk
      simp only [blks_3_27_1, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl
      · exact p_3_27_1_0
      · exact p_3_27_1_1
      · exact p_3_27_1_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_33_0 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_33 (by decide) (by decide) specL10 valid_L10 10 (indFn ind_33_0) (by decide +kernel)
    rowsL10 [151341170, 156660102, 119133719, 138944016, 178633928, 165951947, 158453962, 204718399] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_33_2 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_33 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_33_2) (by decide +kernel)
    rowsL2 [42824303, 44168046, 45984749, 54802745, 60203518, 54758430, 83303502, 81393497] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_95_8 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_95 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_95_8) (by decide +kernel)
    rowsL6 [137774476, 138605851, 107723002, 147643792, 168239512, 96771035, 88959493, 130517539] (by decide +kernel)
end Task4791Bundle
