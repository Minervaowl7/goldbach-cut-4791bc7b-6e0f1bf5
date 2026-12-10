import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDRows
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div03
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div05
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div07
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div09
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div10
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root11
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root17
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_1_25_1 : CacheVal (buildOrbitInputRowsSM 1 25 16 h_1_25.rows specL10 (indFn ind_25_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_25_1 : CacheVal (towerA2SM specL10 1 cA1_1_25_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_25_1 : CacheVal (towerA3SM specL10 1 cA1_1_25_1.val cA2_1_25_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_25_1 : CacheVal (towerA4 specL10 1 cA2_1_25_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_25_1 : CacheVal (towerA5 specL10 1 cA2_1_25_1.val cA3_1_25_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_25_1 : CacheVal (towerA6 specL10 1 cA3_1_25_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_25_1 : CacheVal (towerA7 specL10 1 cA3_1_25_1.val cA4_1_25_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_1_25_1 : Tower7SM := ⟨cA1_1_25_1.val, cA2_1_25_1.val, cA3_1_25_1.val, cA4_1_25_1.val, cA5_1_25_1.val, cA6_1_25_1.val, cA7_1_25_1.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_25_1 : EnvOrbit 1 :=
  mkEnvOrbitUniformFromTwRowsMod h_1_25 (by decide) (by decide) specL10 valid_L10 10 (indFn ind_25_1) (by decide +kernel)
    cA1_1_25_1 cA2_1_25_1 cA3_1_25_1 cA4_1_25_1 cA5_1_25_1 cA6_1_25_1 cA7_1_25_1
    rowsL10 [502365121, 611931728, 343970575, 455948821, 543756713, 619452700, 466932376, 566346019] tw_1_25_1 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_7_1 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_7 (by decide) (by decide) specL3 valid_L3 3 (indFn ind_7_1) (by decide +kernel)
    rowsL3 [138384743, 100538891, 139367907, 165344610, 131278482, 146233890, 130190766, 139038137] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_7_2 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_7 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_7_2) (by decide +kernel)
    rowsL2 [50204114, 73228808, 85603688, 73973089, 101981450, 84390268, 100108676, 79664440] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_57_2 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_57 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_57_2) (by decide +kernel)
    rowsL6 [241202705, 228667178, 166806480, 179407182, 153913972, 260989805, 266928763, 263645866] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_13_2 : CacheVal (buildOrbitInputSM 3 13 16 h_3_13.word specL4 (indFn ind_13_2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_13_2 : CacheVal (towerA2SM specL4 3 cA1_3_13_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_13_2 : CacheVal (towerA3SM specL4 3 cA1_3_13_2.val cA2_3_13_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_13_2 : CacheVal (towerA4 specL4 3 cA2_3_13_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_13_2 : CacheVal (towerA5 specL4 3 cA2_3_13_2.val cA3_3_13_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_13_2 : CacheVal (towerA6 specL4 3 cA3_3_13_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_13_2 : CacheVal (towerA7 specL4 3 cA3_3_13_2.val cA4_3_13_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_13_2 : CacheVal (buildTower7SM specL4 3 cA1_3_13_2.val) := mkTower7SMC cA1_3_13_2 cA2_3_13_2 cA3_3_13_2 cA4_3_13_2 cA5_3_13_2 cA6_3_13_2 cA7_3_13_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3_13_2 : CacheVal (quadPairSM 3 cTw_3_13_2.val 0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_13_2 : CacheVal (computeOrbitQuads 3 13 16 h_3_13.word specL4 (indFn ind_13_2)) :=
  mkQuadsSMFrom (by decide) valid_L4 cA1_3_13_2 cTw_3_13_2
    [cP0_3_13_2.val.1, cP0_3_13_2.val.2] (by
      have h0 : cP0_3_13_2.val = (quadAtSM 3 cTw_3_13_2.val 0, quadAtSM 3 cTw_3_13_2.val 1) := cP0_3_13_2.eq.trans (quadPairSM_eq ..)
      change _ = [quadAtSM 3 cTw_3_13_2.val 0, quadAtSM 3 cTw_3_13_2.val 1]
      rw [h0])
noncomputable def dirOrb_3_13_2 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_13 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_13_2) (by decide +kernel) cQ_3_13_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_13_2 : EnvOrbit 3 :=
  mkEnvOrbitUniformOfDirect (by decide) dirOrb_3_13_2 rowsL4 [66332168, 84442478, 61432640, 77926821, 109188112, 121561417, 98646353, 90639617] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_17_1 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_17 (by decide) (by decide) specL8 valid_L8 8 (indFn ind_17_1) (by decide +kernel)
    rowsL8 [104492878, 124591940, 149622270, 129277016, 135157010, 149627675, 124655154, 161743371] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_19_0 : CacheVal (buildOrbitInputSM 3 19 16 h_3_19.word specL18 (indFn ind_19_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_19_0 : CacheVal (towerA2SM specL18 3 cA1_3_19_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_19_0 : CacheVal (towerA3SM specL18 3 cA1_3_19_0.val cA2_3_19_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_19_0 : CacheVal (towerA4 specL18 3 cA2_3_19_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_19_0 : CacheVal (towerA5 specL18 3 cA2_3_19_0.val cA3_3_19_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_19_0 : CacheVal (towerA6 specL18 3 cA3_3_19_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_19_0 : CacheVal (towerA7 specL18 3 cA3_3_19_0.val cA4_3_19_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_19_0 : Tower7SM := ⟨cA1_3_19_0.val, cA2_3_19_0.val, cA3_3_19_0.val, cA4_3_19_0.val, cA5_3_19_0.val, cA6_3_19_0.val, cA7_3_19_0.val⟩
def th_3_19_0 : List ℕ := [213796040, 222170808, 228138357, 228210230, 258876453, 238813333, 258517834, 293303385]
def blk_3_19_0_0 : List ℕ × List (List ℤ) := ([0, 3], [rowsL18.getD 0 [], rowsL18.getD 3 [], rowsL18.getD 6 []])
def blk_3_19_0_1 : List ℕ × List (List ℤ) := ([1, 4], [rowsL18.getD 1 [], rowsL18.getD 4 [], rowsL18.getD 7 []])
def blk_3_19_0_2 : List ℕ × List (List ℤ) := ([2, 5], [rowsL18.getD 2 [], rowsL18.getD 5 [], rowsL18.getD 8 []])
def blks_3_19_0 : List (List ℕ × List (List ℤ)) := [blk_3_19_0_0, blk_3_19_0_1, blk_3_19_0_2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_19_0_0 : checkBlockMod 3 6 (wbsModValOf 3) tw_3_19_0 blk_3_19_0_0.1 blk_3_19_0_0.2 th_3_19_0 = true := by decide +kernel
private def _sync_3_19_0_0 : PLift (checkBlockMod 3 6 (wbsModValOf 3) tw_3_19_0 blk_3_19_0_0.1 blk_3_19_0_0.2 th_3_19_0 = true) := ⟨p_3_19_0_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_19_0_1 : checkBlockMod 3 6 (wbsModValOf 3) tw_3_19_0 blk_3_19_0_1.1 blk_3_19_0_1.2 th_3_19_0 = true := by decide +kernel
private def _sync_3_19_0_1 : PLift (checkBlockMod 3 6 (wbsModValOf 3) tw_3_19_0 blk_3_19_0_1.1 blk_3_19_0_1.2 th_3_19_0 = true) := ⟨p_3_19_0_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_19_0_2 : checkBlockMod 3 6 (wbsModValOf 3) tw_3_19_0 blk_3_19_0_2.1 blk_3_19_0_2.2 th_3_19_0 = true := by decide +kernel
private def _sync_3_19_0_2 : PLift (checkBlockMod 3 6 (wbsModValOf 3) tw_3_19_0 blk_3_19_0_2.1 blk_3_19_0_2.2 th_3_19_0 = true) := ⟨p_3_19_0_2⟩
noncomputable def envOrb_3_19_0 : EnvOrbit 3 :=
  mkEnvOrbitBlocksMod h_3_19 (by decide) (by decide) specL18 valid_L18 18 (indFn ind_19_0) (by decide +kernel)
    cA1_3_19_0 cA2_3_19_0 cA3_3_19_0 cA4_3_19_0 cA5_3_19_0 cA6_3_19_0 cA7_3_19_0
    rowsL18 th_3_19_0 blks_3_19_0 rfl (by decide +kernel) tw_3_19_0 rfl (by
      intro blk hblk
      simp only [blks_3_19_0, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl
      · exact p_3_19_0_0
      · exact p_3_19_0_1
      · exact p_3_19_0_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_18 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_91 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_91_18) (by decide +kernel)
    rowsL4 [128715944, 137236185, 131784320, 134624400, 119480930, 94358813, 122964793, 146582654] (by decide +kernel)
end Task4791Bundle
