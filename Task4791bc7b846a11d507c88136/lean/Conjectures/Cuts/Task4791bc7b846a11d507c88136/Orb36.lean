import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div07
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root10
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root11
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root17
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_55_2 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_55 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_55_2) (by decide +kernel)
    rowsL4 [150466542, 175790923, 267086836, 248208204, 183257772, 276845525, 254832260, 164771410] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_2_55_4 : CacheVal (buildOrbitInputSM 2 55 8 h_2_55.word specL10 (indFn ind_55_4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_55_4 : CacheVal (towerA2SM specL10 2 cA1_2_55_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_55_4 : CacheVal (towerA3SM specL10 2 cA1_2_55_4.val cA2_2_55_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_55_4 : CacheVal (towerA4 specL10 2 cA2_2_55_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_55_4 : CacheVal (towerA5 specL10 2 cA2_2_55_4.val cA3_2_55_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_55_4 : CacheVal (towerA6 specL10 2 cA3_2_55_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_55_4 : CacheVal (towerA7 specL10 2 cA3_2_55_4.val cA4_2_55_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_55_4 : Tower7SM := ⟨cA1_2_55_4.val, cA2_2_55_4.val, cA3_2_55_4.val, cA4_2_55_4.val, cA5_2_55_4.val, cA6_2_55_4.val, cA7_2_55_4.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_55_4 : EnvOrbit 2 :=
  mkEnvOrbitUniformFromTwMod h_2_55 (by decide) (by decide) specL10 valid_L10 10 (indFn ind_55_4) (by decide +kernel)
    cA1_2_55_4 cA2_2_55_4 cA3_2_55_4 cA4_2_55_4 cA5_2_55_4 cA6_2_55_4 cA7_2_55_4
    rowsL10 [323672366, 317906298, 206174511, 367096467, 306291280, 254979325, 244217737, 322258804] tw_2_55_4 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_55_5 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_55 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_55_5) (by decide +kernel)
    rowsL2 [138273885, 118974273, 110698233, 178103652, 186303185, 117994181, 148827551, 136908443] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_2_57_1 : CacheVal (buildOrbitInputSM 2 57 8 h_2_57.word specL18 (indFn ind_57_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_57_1 : CacheVal (towerA2SM specL18 2 cA1_2_57_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_57_1 : CacheVal (towerA3SM specL18 2 cA1_2_57_1.val cA2_2_57_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_57_1 : CacheVal (towerA4 specL18 2 cA2_2_57_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_57_1 : CacheVal (towerA5 specL18 2 cA2_2_57_1.val cA3_2_57_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_57_1 : CacheVal (towerA6 specL18 2 cA3_2_57_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_57_1 : CacheVal (towerA7 specL18 2 cA3_2_57_1.val cA4_2_57_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_57_1 : Tower7SM := ⟨cA1_2_57_1.val, cA2_2_57_1.val, cA3_2_57_1.val, cA4_2_57_1.val, cA5_2_57_1.val, cA6_2_57_1.val, cA7_2_57_1.val⟩
def th_2_57_1 : List ℕ := [502856241, 542829199, 554749553, 450666317, 613874978, 604166629, 619106966, 591214927]
def blk_2_57_1_0 : List ℕ × List (List ℤ) := ([0, 3], [rowsL18.getD 0 [], rowsL18.getD 3 [], rowsL18.getD 6 []])
def blk_2_57_1_1 : List ℕ × List (List ℤ) := ([1, 4], [rowsL18.getD 1 [], rowsL18.getD 4 [], rowsL18.getD 7 []])
def blk_2_57_1_2 : List ℕ × List (List ℤ) := ([2, 5], [rowsL18.getD 2 [], rowsL18.getD 5 [], rowsL18.getD 8 []])
def blks_2_57_1 : List (List ℕ × List (List ℤ)) := [blk_2_57_1_0, blk_2_57_1_1, blk_2_57_1_2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_57_1_0 : checkBlockMod 2 6 (wbsModValOf 2) tw_2_57_1 blk_2_57_1_0.1 blk_2_57_1_0.2 th_2_57_1 = true := by decide +kernel
private def _sync_2_57_1_0 : PLift (checkBlockMod 2 6 (wbsModValOf 2) tw_2_57_1 blk_2_57_1_0.1 blk_2_57_1_0.2 th_2_57_1 = true) := ⟨p_2_57_1_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_57_1_1 : checkBlockMod 2 6 (wbsModValOf 2) tw_2_57_1 blk_2_57_1_1.1 blk_2_57_1_1.2 th_2_57_1 = true := by decide +kernel
private def _sync_2_57_1_1 : PLift (checkBlockMod 2 6 (wbsModValOf 2) tw_2_57_1 blk_2_57_1_1.1 blk_2_57_1_1.2 th_2_57_1 = true) := ⟨p_2_57_1_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_57_1_2 : checkBlockMod 2 6 (wbsModValOf 2) tw_2_57_1 blk_2_57_1_2.1 blk_2_57_1_2.2 th_2_57_1 = true := by decide +kernel
private def _sync_2_57_1_2 : PLift (checkBlockMod 2 6 (wbsModValOf 2) tw_2_57_1 blk_2_57_1_2.1 blk_2_57_1_2.2 th_2_57_1 = true) := ⟨p_2_57_1_2⟩
noncomputable def envOrb_2_57_1 : EnvOrbit 2 :=
  mkEnvOrbitBlocksMod h_2_57 (by decide) (by decide) specL18 valid_L18 18 (indFn ind_57_1) (by decide +kernel)
    cA1_2_57_1 cA2_2_57_1 cA3_2_57_1 cA4_2_57_1 cA5_2_57_1 cA6_2_57_1 cA7_2_57_1
    rowsL18 th_2_57_1 blks_2_57_1 rfl (by decide +kernel) tw_2_57_1 rfl (by
      intro blk hblk
      simp only [blks_2_57_1, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl
      · exact p_2_57_1_0
      · exact p_2_57_1_1
      · exact p_2_57_1_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_13_0 : CacheVal (buildOrbitInputSM 3 13 16 h_3_13.word specL12 (indFn ind_13_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_13_0 : CacheVal (towerA2SM specL12 3 cA1_3_13_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_13_0 : CacheVal (towerA3SM specL12 3 cA1_3_13_0.val cA2_3_13_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_13_0 : CacheVal (towerA4 specL12 3 cA2_3_13_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_13_0 : CacheVal (towerA5 specL12 3 cA2_3_13_0.val cA3_3_13_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_13_0 : CacheVal (towerA6 specL12 3 cA3_3_13_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_13_0 : CacheVal (towerA7 specL12 3 cA3_3_13_0.val cA4_3_13_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_13_0 : CacheVal (buildTower7SM specL12 3 cA1_3_13_0.val) := mkTower7SMC cA1_3_13_0 cA2_3_13_0 cA3_3_13_0 cA4_3_13_0 cA5_3_13_0 cA6_3_13_0 cA7_3_13_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3_13_0 : CacheVal (quadPairSM 3 cTw_3_13_0.val 0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP1_3_13_0 : CacheVal (quadPairSM 3 cTw_3_13_0.val 2 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_13_0 : CacheVal (computeOrbitQuads 3 13 16 h_3_13.word specL12 (indFn ind_13_0)) :=
  mkQuadsSMFrom (by decide) valid_L12 cA1_3_13_0 cTw_3_13_0
    [cP0_3_13_0.val.1, cP0_3_13_0.val.2, cP1_3_13_0.val.1, cP1_3_13_0.val.2] (by
      have h0 : cP0_3_13_0.val = (quadAtSM 3 cTw_3_13_0.val 0, quadAtSM 3 cTw_3_13_0.val 1) := cP0_3_13_0.eq.trans (quadPairSM_eq ..)
      have h1 : cP1_3_13_0.val = (quadAtSM 3 cTw_3_13_0.val 2, quadAtSM 3 cTw_3_13_0.val 3) := cP1_3_13_0.eq.trans (quadPairSM_eq ..)
      change _ = [quadAtSM 3 cTw_3_13_0.val 0, quadAtSM 3 cTw_3_13_0.val 1, quadAtSM 3 cTw_3_13_0.val 2, quadAtSM 3 cTw_3_13_0.val 3]
      rw [h0, h1])
noncomputable def dirOrb_3_13_0 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_13 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_13_0) (by decide +kernel) cQ_3_13_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_13_0 : EnvOrbit 3 :=
  mkEnvOrbitUniformOfDirect (by decide) dirOrb_3_13_0 rowsL12 [132804320, 182647280, 135504534, 160283453, 160337102, 169742116, 138337296, 149538331] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_13_1 : CacheVal (buildOrbitInputSM 3 13 16 h_3_13.word specL6 (indFn ind_13_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_13_1 : CacheVal (towerA2SM specL6 3 cA1_3_13_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_13_1 : CacheVal (towerA3SM specL6 3 cA1_3_13_1.val cA2_3_13_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_13_1 : CacheVal (towerA4 specL6 3 cA2_3_13_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_13_1 : CacheVal (towerA5 specL6 3 cA2_3_13_1.val cA3_3_13_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_13_1 : CacheVal (towerA6 specL6 3 cA3_3_13_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_13_1 : CacheVal (towerA7 specL6 3 cA3_3_13_1.val cA4_3_13_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_13_1 : CacheVal (buildTower7SM specL6 3 cA1_3_13_1.val) := mkTower7SMC cA1_3_13_1 cA2_3_13_1 cA3_3_13_1 cA4_3_13_1 cA5_3_13_1 cA6_3_13_1 cA7_3_13_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3_13_1 : CacheVal (quadPairSM 3 cTw_3_13_1.val 0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_13_1 : CacheVal (computeOrbitQuads 3 13 16 h_3_13.word specL6 (indFn ind_13_1)) :=
  mkQuadsSMFrom (by decide) valid_L6 cA1_3_13_1 cTw_3_13_1
    [cP0_3_13_1.val.1, cP0_3_13_1.val.2] (by
      have h0 : cP0_3_13_1.val = (quadAtSM 3 cTw_3_13_1.val 0, quadAtSM 3 cTw_3_13_1.val 1) := cP0_3_13_1.eq.trans (quadPairSM_eq ..)
      change _ = [quadAtSM 3 cTw_3_13_1.val 0, quadAtSM 3 cTw_3_13_1.val 1]
      rw [h0])
noncomputable def dirOrb_3_13_1 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_13 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_13_1) (by decide +kernel) cQ_3_13_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_13_1 : EnvOrbit 3 :=
  mkEnvOrbitUniformOfDirect (by decide) dirOrb_3_13_1 rowsL6 [79643203, 83421156, 87763915, 79053900, 82782115, 88528814, 107186556, 82293325] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_13_4 : CacheVal (buildOrbitInputSM 3 13 16 h_3_13.word specL2 (indFn ind_13_4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_13_4 : CacheVal (towerA2SM specL2 3 cA1_3_13_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_13_4 : CacheVal (towerA3SM specL2 3 cA1_3_13_4.val cA2_3_13_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_13_4 : CacheVal (towerA4 specL2 3 cA2_3_13_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_13_4 : CacheVal (towerA5 specL2 3 cA2_3_13_4.val cA3_3_13_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_13_4 : CacheVal (towerA6 specL2 3 cA3_3_13_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_13_4 : CacheVal (towerA7 specL2 3 cA3_3_13_4.val cA4_3_13_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_13_4 : CacheVal (buildTower7SM specL2 3 cA1_3_13_4.val) := mkTower7SMC cA1_3_13_4 cA2_3_13_4 cA3_3_13_4 cA4_3_13_4 cA5_3_13_4 cA6_3_13_4 cA7_3_13_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR0_3_13_4 : CacheVal (quadAtSM 3 cTw_3_13_4.val 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_13_4 : CacheVal (computeOrbitQuads 3 13 16 h_3_13.word specL2 (indFn ind_13_4)) :=
  mkQuadsSMFrom (by decide) valid_L2 cA1_3_13_4 cTw_3_13_4
    [cR0_3_13_4.val] (by
      change _ = [quadAtSM 3 cTw_3_13_4.val 0]
      rw [cR0_3_13_4.eq])
noncomputable def dirOrb_3_13_4 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_13 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_13_4) (by decide +kernel) cQ_3_13_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_13_4 : EnvOrbit 3 :=
  mkEnvOrbitUniformOfDirect (by decide) dirOrb_3_13_4 rowsL2 [58548674, 40036877, 43339955, 59643613, 42970492, 47758851, 63885210, 41713458] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_2 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_91 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_91_2) (by decide +kernel)
    rowsL12 [167980370, 160175210, 185834935, 216551533, 181587089, 183482065, 229491344, 185907465] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_9 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_91 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_91_9) (by decide +kernel)
    rowsL6 [98159853, 88564873, 110397751, 111686921, 119815774, 136527652, 107967049, 106054077] (by decide +kernel)
end Task4791Bundle
