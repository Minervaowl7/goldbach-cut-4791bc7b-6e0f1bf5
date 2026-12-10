import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDRows
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div03
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div04
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root13
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root14
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_1_11_0 : CacheVal (buildOrbitInputSM 1 11 16 h_1_11.word specL10 (indFn ind_11_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_11_0 : CacheVal (towerA2SM specL10 1 cA1_1_11_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_11_0 : CacheVal (towerA3SM specL10 1 cA1_1_11_0.val cA2_1_11_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_11_0 : CacheVal (towerA4 specL10 1 cA2_1_11_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_11_0 : CacheVal (towerA5 specL10 1 cA2_1_11_0.val cA3_1_11_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_11_0 : CacheVal (towerA6 specL10 1 cA3_1_11_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_11_0 : CacheVal (towerA7 specL10 1 cA3_1_11_0.val cA4_1_11_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_1_11_0 : Tower7SM := ⟨cA1_1_11_0.val, cA2_1_11_0.val, cA3_1_11_0.val, cA4_1_11_0.val, cA5_1_11_0.val, cA6_1_11_0.val, cA7_1_11_0.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_11_0 : EnvOrbit 1 :=
  mkEnvOrbitUniformFromTwMod h_1_11 (by decide) (by decide) specL10 valid_L10 10 (indFn ind_11_0) (by decide +kernel)
    cA1_1_11_0 cA2_1_11_0 cA3_1_11_0 cA4_1_11_0 cA5_1_11_0 cA6_1_11_0 cA7_1_11_0
    rowsL10 [317181237, 382080128, 534779813, 469429744, 456281699, 529935559, 368476592, 469832336] tw_1_11_0 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_19_2 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_19 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_19_2) (by decide +kernel)
    rowsL6 [201295516, 223921662, 154378968, 197305199, 171729744, 179629189, 189887839, 154098726] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_19_4 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_19 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_19_4) (by decide +kernel)
    rowsL2 [127981320, 118504645, 102817348, 89163421, 118646280, 118278917, 113681221, 162428367] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_2_105_0 : CacheVal (buildOrbitInputSM 2 105 8 h_2_105.word specL12 (indFn ind_105_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_105_0 : CacheVal (towerA2SM specL12 2 cA1_2_105_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_105_0 : CacheVal (towerA3SM specL12 2 cA1_2_105_0.val cA2_2_105_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_105_0 : CacheVal (towerA4 specL12 2 cA2_2_105_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_105_0 : CacheVal (towerA5 specL12 2 cA2_2_105_0.val cA3_2_105_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_105_0 : CacheVal (towerA6 specL12 2 cA3_2_105_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_105_0 : CacheVal (towerA7 specL12 2 cA3_2_105_0.val cA4_2_105_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_105_0 : Tower7SM := ⟨cA1_2_105_0.val, cA2_2_105_0.val, cA3_2_105_0.val, cA4_2_105_0.val, cA5_2_105_0.val, cA6_2_105_0.val, cA7_2_105_0.val⟩
def th_2_105_0 : List ℕ := [498867345, 416627620, 453762352, 362594012, 349719859, 496270387, 524755271, 581760184]
def blk_2_105_0_0 : List ℕ × List (List ℤ) := ([0, 2], [rowsL12.getD 0 [], rowsL12.getD 2 [], rowsL12.getD 4 []])
def blk_2_105_0_1 : List ℕ × List (List ℤ) := ([1, 3], [rowsL12.getD 1 [], rowsL12.getD 3 [], rowsL12.getD 5 []])
def blks_2_105_0 : List (List ℕ × List (List ℤ)) := [blk_2_105_0_0, blk_2_105_0_1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_105_0_0 : checkBlockMod 2 4 (wbsModValOf 2) tw_2_105_0 blk_2_105_0_0.1 blk_2_105_0_0.2 th_2_105_0 = true := by decide +kernel
private def _sync_2_105_0_0 : PLift (checkBlockMod 2 4 (wbsModValOf 2) tw_2_105_0 blk_2_105_0_0.1 blk_2_105_0_0.2 th_2_105_0 = true) := ⟨p_2_105_0_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_105_0_1 : checkBlockMod 2 4 (wbsModValOf 2) tw_2_105_0 blk_2_105_0_1.1 blk_2_105_0_1.2 th_2_105_0 = true := by decide +kernel
private def _sync_2_105_0_1 : PLift (checkBlockMod 2 4 (wbsModValOf 2) tw_2_105_0 blk_2_105_0_1.1 blk_2_105_0_1.2 th_2_105_0 = true) := ⟨p_2_105_0_1⟩
noncomputable def envOrb_2_105_0 : EnvOrbit 2 :=
  mkEnvOrbitBlocksMod h_2_105 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_105_0) (by decide +kernel)
    cA1_2_105_0 cA2_2_105_0 cA3_2_105_0 cA4_2_105_0 cA5_2_105_0 cA6_2_105_0 cA7_2_105_0
    rowsL12 th_2_105_0 blks_2_105_0 rfl (by decide +kernel) tw_2_105_0 rfl (by
      intro blk hblk
      simp only [blks_2_105_0, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl
      · exact p_2_105_0_0
      · exact p_2_105_0_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_105_2 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_105 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_105_2) (by decide +kernel)
    rowsL4 [270397615, 230950976, 188855058, 260352797, 335196907, 292069016, 376300531, 369759345] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_65_5 : CacheVal (buildOrbitInputSM 3 65 8 h_3_65.word specL12 (indFn ind_65_5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_65_5 : CacheVal (towerA2SM specL12 3 cA1_3_65_5.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_65_5 : CacheVal (towerA3SM specL12 3 cA1_3_65_5.val cA2_3_65_5.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_65_5 : CacheVal (towerA4 specL12 3 cA2_3_65_5.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_65_5 : CacheVal (towerA5 specL12 3 cA2_3_65_5.val cA3_3_65_5.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_65_5 : CacheVal (towerA6 specL12 3 cA3_3_65_5.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_65_5 : CacheVal (towerA7 specL12 3 cA3_3_65_5.val cA4_3_65_5.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_65_5 : CacheVal (buildTower7SM specL12 3 cA1_3_65_5.val) := mkTower7SMC cA1_3_65_5 cA2_3_65_5 cA3_3_65_5 cA4_3_65_5 cA5_3_65_5 cA6_3_65_5 cA7_3_65_5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3_65_5 : CacheVal (quadPairSM 3 cTw_3_65_5.val 0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP1_3_65_5 : CacheVal (quadPairSM 3 cTw_3_65_5.val 2 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_65_5 : CacheVal (computeOrbitQuads 3 65 8 h_3_65.word specL12 (indFn ind_65_5)) :=
  mkQuadsSMFrom (by decide) valid_L12 cA1_3_65_5 cTw_3_65_5
    [cP0_3_65_5.val.1, cP0_3_65_5.val.2, cP1_3_65_5.val.1, cP1_3_65_5.val.2] (by
      have h0 : cP0_3_65_5.val = (quadAtSM 3 cTw_3_65_5.val 0, quadAtSM 3 cTw_3_65_5.val 1) := cP0_3_65_5.eq.trans (quadPairSM_eq ..)
      have h1 : cP1_3_65_5.val = (quadAtSM 3 cTw_3_65_5.val 2, quadAtSM 3 cTw_3_65_5.val 3) := cP1_3_65_5.eq.trans (quadPairSM_eq ..)
      change _ = [quadAtSM 3 cTw_3_65_5.val 0, quadAtSM 3 cTw_3_65_5.val 1, quadAtSM 3 cTw_3_65_5.val 2, quadAtSM 3 cTw_3_65_5.val 3]
      rw [h0, h1])
noncomputable def dirOrb_3_65_5 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_65 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_65_5) (by decide +kernel) cQ_3_65_5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_65_6 : CacheVal (buildOrbitInputSM 3 65 8 h_3_65.word specL4 (indFn ind_65_6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_65_6 : CacheVal (towerA2SM specL4 3 cA1_3_65_6.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_65_6 : CacheVal (towerA3SM specL4 3 cA1_3_65_6.val cA2_3_65_6.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_65_6 : CacheVal (towerA4 specL4 3 cA2_3_65_6.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_65_6 : CacheVal (towerA5 specL4 3 cA2_3_65_6.val cA3_3_65_6.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_65_6 : CacheVal (towerA6 specL4 3 cA3_3_65_6.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_65_6 : CacheVal (towerA7 specL4 3 cA3_3_65_6.val cA4_3_65_6.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_65_6 : CacheVal (buildTower7SM specL4 3 cA1_3_65_6.val) := mkTower7SMC cA1_3_65_6 cA2_3_65_6 cA3_3_65_6 cA4_3_65_6 cA5_3_65_6 cA6_3_65_6 cA7_3_65_6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3_65_6 : CacheVal (quadPairSM 3 cTw_3_65_6.val 0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_65_6 : CacheVal (computeOrbitQuads 3 65 8 h_3_65.word specL4 (indFn ind_65_6)) :=
  mkQuadsSMFrom (by decide) valid_L4 cA1_3_65_6 cTw_3_65_6
    [cP0_3_65_6.val.1, cP0_3_65_6.val.2] (by
      have h0 : cP0_3_65_6.val = (quadAtSM 3 cTw_3_65_6.val 0, quadAtSM 3 cTw_3_65_6.val 1) := cP0_3_65_6.eq.trans (quadPairSM_eq ..)
      change _ = [quadAtSM 3 cTw_3_65_6.val 0, quadAtSM 3 cTw_3_65_6.val 1]
      rw [h0])
noncomputable def dirOrb_3_65_6 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_65 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_65_6) (by decide +kernel) cQ_3_65_6
end Task4791Bundle
