import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDRows
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div08
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div10
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root07
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root08
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root09
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root16
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_39_3 : EnvOrbit 2 :=
  mkEnvOrbitMod h_2_39 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_39_3) (by decide +kernel)
    rowsL6 [[140695858, 169356821, 103806447, 260956809, 259353526, 229018138, 232149887, 249424824], [240968273, 255479339, 175091008, 181951820, 185324008, 117478998, 122628663, 105003412], [197299880, 198960591, 168097175, 298474338, 310727977, 231688051, 211040724, 244287726]] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_39_4 : EnvOrbit 2 :=
  mkEnvOrbitMod h_2_39 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_39_4) (by decide +kernel)
    rowsL2 [[122532388, 128631242, 146333439, 116442862, 72446961, 103830119, 90360248, 106349753]] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_2_49_3 : CacheVal (buildOrbitInputSM 2 49 8 h_2_49.word specL7 (indFn ind_49_3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_49_3 : CacheVal (towerA2SM specL7 2 cA1_2_49_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_49_3 : CacheVal (towerA3SM specL7 2 cA1_2_49_3.val cA2_2_49_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_49_3 : CacheVal (towerA4 specL7 2 cA2_2_49_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_49_3 : CacheVal (towerA5 specL7 2 cA2_2_49_3.val cA3_2_49_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_49_3 : CacheVal (towerA6 specL7 2 cA3_2_49_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_49_3 : CacheVal (towerA7 specL7 2 cA3_2_49_3.val cA4_2_49_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_49_3 : Tower7SM := ⟨cA1_2_49_3.val, cA2_2_49_3.val, cA3_2_49_3.val, cA4_2_49_3.val, cA5_2_49_3.val, cA6_2_49_3.val, cA7_2_49_3.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_49_3 : EnvOrbit 2 :=
  mkEnvOrbitUniformFromTwMod h_2_49 (by decide) (by decide) specL7 valid_L7 7 (indFn ind_49_3) (by decide +kernel)
    cA1_2_49_3 cA2_2_49_3 cA3_2_49_3 cA4_2_49_3 cA5_2_49_3 cA6_2_49_3 cA7_2_49_3
    rowsL7 [505673803, 376943485, 394860008, 358947649, 394612946, 446053159, 466302573, 419853631] tw_2_49_3 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_2_51_1 : CacheVal (buildOrbitInputSM 2 51 8 h_2_51.word specL8 (indFn ind_51_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_51_1 : CacheVal (towerA2SM specL8 2 cA1_2_51_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_51_1 : CacheVal (towerA3SM specL8 2 cA1_2_51_1.val cA2_2_51_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_51_1 : CacheVal (towerA4 specL8 2 cA2_2_51_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_51_1 : CacheVal (towerA5 specL8 2 cA2_2_51_1.val cA3_2_51_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_51_1 : CacheVal (towerA6 specL8 2 cA3_2_51_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_51_1 : CacheVal (towerA7 specL8 2 cA3_2_51_1.val cA4_2_51_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_51_1 : Tower7SM := ⟨cA1_2_51_1.val, cA2_2_51_1.val, cA3_2_51_1.val, cA4_2_51_1.val, cA5_2_51_1.val, cA6_2_51_1.val, cA7_2_51_1.val⟩
def th_2_51_1 : List ℕ := [512804705, 295167689, 342556790, 383822933, 367886314, 437135680, 434410255, 480400572]
def blk_2_51_1_0 : List ℕ × List (List ℤ) := ([0, 1], [rowsL8.getD 0 [], rowsL8.getD 1 []])
def blk_2_51_1_1 : List ℕ × List (List ℤ) := ([2, 3], [rowsL8.getD 2 [], rowsL8.getD 3 []])
def blks_2_51_1 : List (List ℕ × List (List ℤ)) := [blk_2_51_1_0, blk_2_51_1_1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_51_1_0 : checkBlockMod 2 4 (wbsModValOf 2) tw_2_51_1 blk_2_51_1_0.1 blk_2_51_1_0.2 th_2_51_1 = true := by decide +kernel
private def _sync_2_51_1_0 : PLift (checkBlockMod 2 4 (wbsModValOf 2) tw_2_51_1 blk_2_51_1_0.1 blk_2_51_1_0.2 th_2_51_1 = true) := ⟨p_2_51_1_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_51_1_1 : checkBlockMod 2 4 (wbsModValOf 2) tw_2_51_1 blk_2_51_1_1.1 blk_2_51_1_1.2 th_2_51_1 = true := by decide +kernel
private def _sync_2_51_1_1 : PLift (checkBlockMod 2 4 (wbsModValOf 2) tw_2_51_1 blk_2_51_1_1.1 blk_2_51_1_1.2 th_2_51_1 = true) := ⟨p_2_51_1_1⟩
noncomputable def envOrb_2_51_1 : EnvOrbit 2 :=
  mkEnvOrbitBlocksMod h_2_51 (by decide) (by decide) specL8 valid_L8 8 (indFn ind_51_1) (by decide +kernel)
    cA1_2_51_1 cA2_2_51_1 cA3_2_51_1 cA4_2_51_1 cA5_2_51_1 cA6_2_51_1 cA7_2_51_1
    rowsL8 th_2_51_1 blks_2_51_1 rfl (by decide +kernel) tw_2_51_1 rfl (by
      intro blk hblk
      simp only [blks_2_51_1, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl
      · exact p_2_51_1_0
      · exact p_2_51_1_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_9_0 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_9 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_9_0) (by decide +kernel)
    rowsL6 [54140365, 69957348, 66172959, 71621464, 81331685, 76549046, 97225871, 83700440] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_11_0 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_11 (by decide) (by decide) specL10 valid_L10 10 (indFn ind_11_0) (by decide +kernel)
    rowsL10 [91426060, 107199454, 144811138, 146387140, 126703542, 140238469, 108058915, 139907482] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_11_2 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_11 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_11_2) (by decide +kernel)
    rowsL2 [39739987, 62324159, 41908763, 60511762, 60760808, 60916245, 61459494, 51701273] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_85_5 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_85 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_85_5) (by decide +kernel)
    rowsL4 [162495032, 143536226, 142353082, 158182850, 202244545, 184754361, 158353687, 147588163] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_85_8 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_85 (by decide) (by decide) specL8 valid_L8 8 (indFn ind_85_8) (by decide +kernel)
    rowsL8 [200590614, 189231074, 138636290, 177028248, 215097680, 195586234, 192521532, 249061286] (by decide +kernel)
end Task4791Bundle
