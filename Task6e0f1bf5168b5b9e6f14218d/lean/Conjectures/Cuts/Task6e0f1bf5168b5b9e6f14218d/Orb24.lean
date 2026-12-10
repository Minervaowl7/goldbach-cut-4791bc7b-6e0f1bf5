import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDRows
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div03
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div05
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div07
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div10
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root11
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root17
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_1_25_2 : CacheVal (buildOrbitInputRowsSM 1 25 16 h_1_25.rows specL5 (indFn ind_25_2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_25_2 : CacheVal (towerA2SM specL5 1 cA1_1_25_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_25_2 : CacheVal (towerA3SM specL5 1 cA1_1_25_2.val cA2_1_25_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_25_2 : CacheVal (towerA4 specL5 1 cA2_1_25_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_25_2 : CacheVal (towerA5 specL5 1 cA2_1_25_2.val cA3_1_25_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_25_2 : CacheVal (towerA6 specL5 1 cA3_1_25_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_25_2 : CacheVal (towerA7 specL5 1 cA3_1_25_2.val cA4_1_25_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_1_25_2 : Tower7SM := ⟨cA1_1_25_2.val, cA2_1_25_2.val, cA3_1_25_2.val, cA4_1_25_2.val, cA5_1_25_2.val, cA6_1_25_2.val, cA7_1_25_2.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_25_2 : EnvOrbit 1 :=
  mkEnvOrbitUniformFromTwRowsMod h_1_25 (by decide) (by decide) specL5 valid_L5 5 (indFn ind_25_2) (by decide +kernel)
    cA1_1_25_2 cA2_1_25_2 cA3_1_25_2 cA4_1_25_2 cA5_1_25_2 cA6_1_25_2 cA7_1_25_2
    rowsL5 [558914687, 514853081, 411465167, 572061125, 412709347, 648617117, 568998562, 507842461] tw_1_25_2 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_9_0 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_9 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_9_0) (by decide +kernel)
    rowsL6 [94564356, 134261953, 111091439, 131847123, 149205639, 140230493, 184123619, 156184331] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_57_3 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_57 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_57_3) (by decide +kernel)
    rowsL6 [253178122, 172046638, 246195528, 253744217, 221035448, 177067848, 199762159, 188073866] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_57_4 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_57 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_57_4) (by decide +kernel)
    rowsL2 [94328302, 113553491, 130703399, 82233376, 133996849, 171937543, 135368233, 89652131] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_13_3 : CacheVal (buildOrbitInputSM 3 13 16 h_3_13.word specL3 (indFn ind_13_3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_13_3 : CacheVal (towerA2SM specL3 3 cA1_3_13_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_13_3 : CacheVal (towerA3SM specL3 3 cA1_3_13_3.val cA2_3_13_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_13_3 : CacheVal (towerA4 specL3 3 cA2_3_13_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_13_3 : CacheVal (towerA5 specL3 3 cA2_3_13_3.val cA3_3_13_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_13_3 : CacheVal (towerA6 specL3 3 cA3_3_13_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_13_3 : CacheVal (towerA7 specL3 3 cA3_3_13_3.val cA4_3_13_3.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_13_3 : CacheVal (buildTower7SM specL3 3 cA1_3_13_3.val) := mkTower7SMC cA1_3_13_3 cA2_3_13_3 cA3_3_13_3 cA4_3_13_3 cA5_3_13_3 cA6_3_13_3 cA7_3_13_3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3_13_3 : CacheVal (quadPairSM 3 cTw_3_13_3.val 0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_13_3 : CacheVal (computeOrbitQuads 3 13 16 h_3_13.word specL3 (indFn ind_13_3)) :=
  mkQuadsSMFrom (by decide) valid_L3 cA1_3_13_3 cTw_3_13_3
    [cP0_3_13_3.val.1, cP0_3_13_3.val.2] (by
      have h0 : cP0_3_13_3.val = (quadAtSM 3 cTw_3_13_3.val 0, quadAtSM 3 cTw_3_13_3.val 1) := cP0_3_13_3.eq.trans (quadPairSM_eq ..)
      change _ = [quadAtSM 3 cTw_3_13_3.val 0, quadAtSM 3 cTw_3_13_3.val 1]
      rw [h0])
noncomputable def dirOrb_3_13_3 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_13 (by decide) (by decide) specL3 valid_L3 3 (indFn ind_13_3) (by decide +kernel) cQ_3_13_3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_13_3 : EnvOrbit 3 :=
  mkEnvOrbitUniformOfDirect (by decide) dirOrb_3_13_3 rowsL3 [71202292, 103578879, 102969657, 74467542, 91295999, 80210202, 77885927, 83631061] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_19_1 : CacheVal (buildOrbitInputSM 3 19 16 h_3_19.word specL9 (indFn ind_19_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_19_1 : CacheVal (towerA2SM specL9 3 cA1_3_19_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_19_1 : CacheVal (towerA3SM specL9 3 cA1_3_19_1.val cA2_3_19_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_19_1 : CacheVal (towerA4 specL9 3 cA2_3_19_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_19_1 : CacheVal (towerA5 specL9 3 cA2_3_19_1.val cA3_3_19_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_19_1 : CacheVal (towerA6 specL9 3 cA3_3_19_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_19_1 : CacheVal (towerA7 specL9 3 cA3_3_19_1.val cA4_3_19_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_19_1 : Tower7SM := ⟨cA1_3_19_1.val, cA2_3_19_1.val, cA3_3_19_1.val, cA4_3_19_1.val, cA5_3_19_1.val, cA6_3_19_1.val, cA7_3_19_1.val⟩
def th_3_19_1 : List ℕ := [187391467, 185124673, 178711965, 177525867, 195520738, 200433832, 181371735, 168963120]
def blk_3_19_1_0 : List ℕ × List (List ℤ) := ([0, 3], [rowsL9.getD 0 [], rowsL9.getD 3 [], rowsL9.getD 6 []])
def blk_3_19_1_1 : List ℕ × List (List ℤ) := ([1, 4], [rowsL9.getD 1 [], rowsL9.getD 4 [], rowsL9.getD 7 []])
def blk_3_19_1_2 : List ℕ × List (List ℤ) := ([2, 5], [rowsL9.getD 2 [], rowsL9.getD 5 [], rowsL9.getD 8 []])
def blks_3_19_1 : List (List ℕ × List (List ℤ)) := [blk_3_19_1_0, blk_3_19_1_1, blk_3_19_1_2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_19_1_0 : checkBlockMod 3 6 (wbsModValOf 3) tw_3_19_1 blk_3_19_1_0.1 blk_3_19_1_0.2 th_3_19_1 = true := by decide +kernel
private def _sync_3_19_1_0 : PLift (checkBlockMod 3 6 (wbsModValOf 3) tw_3_19_1 blk_3_19_1_0.1 blk_3_19_1_0.2 th_3_19_1 = true) := ⟨p_3_19_1_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_19_1_1 : checkBlockMod 3 6 (wbsModValOf 3) tw_3_19_1 blk_3_19_1_1.1 blk_3_19_1_1.2 th_3_19_1 = true := by decide +kernel
private def _sync_3_19_1_1 : PLift (checkBlockMod 3 6 (wbsModValOf 3) tw_3_19_1 blk_3_19_1_1.1 blk_3_19_1_1.2 th_3_19_1 = true) := ⟨p_3_19_1_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_19_1_2 : checkBlockMod 3 6 (wbsModValOf 3) tw_3_19_1 blk_3_19_1_2.1 blk_3_19_1_2.2 th_3_19_1 = true := by decide +kernel
private def _sync_3_19_1_2 : PLift (checkBlockMod 3 6 (wbsModValOf 3) tw_3_19_1 blk_3_19_1_2.1 blk_3_19_1_2.2 th_3_19_1 = true) := ⟨p_3_19_1_2⟩
noncomputable def envOrb_3_19_1 : EnvOrbit 3 :=
  mkEnvOrbitBlocksMod h_3_19 (by decide) (by decide) specL9 valid_L9 9 (indFn ind_19_1) (by decide +kernel)
    cA1_3_19_1 cA2_3_19_1 cA3_3_19_1 cA4_3_19_1 cA5_3_19_1 cA6_3_19_1 cA7_3_19_1
    rowsL9 th_3_19_1 blks_3_19_1 rfl (by decide +kernel) tw_3_19_1 rfl (by
      intro blk hblk
      simp only [blks_3_19_1, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl
      · exact p_3_19_1_0
      · exact p_3_19_1_1
      · exact p_3_19_1_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_31_2 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_31 (by decide) (by decide) specL10 valid_L10 10 (indFn ind_31_2) (by decide +kernel)
    rowsL10 [219641086, 179996103, 166035833, 143525567, 165623652, 186276585, 120122131, 168693162] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_19 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_91 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_91_19) (by decide +kernel)
    rowsL6 [153021241, 195070114, 242468885, 223642723, 176483048, 171891745, 135994817, 164994984] (by decide +kernel)
end Task4791Bundle
