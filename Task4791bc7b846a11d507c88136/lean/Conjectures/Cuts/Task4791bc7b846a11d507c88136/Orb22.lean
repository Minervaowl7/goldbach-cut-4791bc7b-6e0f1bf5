import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div03
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div04
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root13
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root14
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_1_11_1 : CacheVal (buildOrbitInputSM 1 11 16 h_1_11.word specL5 (indFn ind_11_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_11_1 : CacheVal (towerA2SM specL5 1 cA1_1_11_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_11_1 : CacheVal (towerA3SM specL5 1 cA1_1_11_1.val cA2_1_11_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_11_1 : CacheVal (towerA4 specL5 1 cA2_1_11_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_11_1 : CacheVal (towerA5 specL5 1 cA2_1_11_1.val cA3_1_11_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_11_1 : CacheVal (towerA6 specL5 1 cA3_1_11_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_11_1 : CacheVal (towerA7 specL5 1 cA3_1_11_1.val cA4_1_11_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_1_11_1 : Tower7SM := ⟨cA1_1_11_1.val, cA2_1_11_1.val, cA3_1_11_1.val, cA4_1_11_1.val, cA5_1_11_1.val, cA6_1_11_1.val, cA7_1_11_1.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_11_1 : EnvOrbit 1 :=
  mkEnvOrbitUniformFromTwMod h_1_11 (by decide) (by decide) specL5 valid_L5 5 (indFn ind_11_1) (by decide +kernel)
    cA1_1_11_1 cA2_1_11_1 cA3_1_11_1 cA4_1_11_1 cA5_1_11_1 cA6_1_11_1 cA7_1_11_1
    rowsL5 [411408885, 366921039, 456651750, 400375525, 456985981, 474184317, 424036163, 331015133] tw_1_11_1 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_19_3 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_19 (by decide) (by decide) specL3 valid_L3 3 (indFn ind_19_3) (by decide +kernel)
    rowsL3 [147539400, 155075560, 139029395, 209110499, 213831247, 173201578, 195244364, 231948022] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_2_105_1 : CacheVal (buildOrbitInputSM 2 105 8 h_2_105.word specL12 (indFn ind_105_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_105_1 : CacheVal (towerA2SM specL12 2 cA1_2_105_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_105_1 : CacheVal (towerA3SM specL12 2 cA1_2_105_1.val cA2_2_105_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_105_1 : CacheVal (towerA4 specL12 2 cA2_2_105_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_105_1 : CacheVal (towerA5 specL12 2 cA2_2_105_1.val cA3_2_105_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_105_1 : CacheVal (towerA6 specL12 2 cA3_2_105_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_105_1 : CacheVal (towerA7 specL12 2 cA3_2_105_1.val cA4_2_105_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_105_1 : Tower7SM := ⟨cA1_2_105_1.val, cA2_2_105_1.val, cA3_2_105_1.val, cA4_2_105_1.val, cA5_2_105_1.val, cA6_2_105_1.val, cA7_2_105_1.val⟩
def th_2_105_1 : List ℕ := [427021411, 299663737, 315781399, 409557516, 399435805, 463615253, 338164224, 220900322]
def blk_2_105_1_0 : List ℕ × List (List ℤ) := ([0, 2], [rowsL12.getD 0 [], rowsL12.getD 2 [], rowsL12.getD 4 []])
def blk_2_105_1_1 : List ℕ × List (List ℤ) := ([1, 3], [rowsL12.getD 1 [], rowsL12.getD 3 [], rowsL12.getD 5 []])
def blks_2_105_1 : List (List ℕ × List (List ℤ)) := [blk_2_105_1_0, blk_2_105_1_1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_105_1_0 : checkBlockMod 2 4 (wbsModValOf 2) tw_2_105_1 blk_2_105_1_0.1 blk_2_105_1_0.2 th_2_105_1 = true := by decide +kernel
private def _sync_2_105_1_0 : PLift (checkBlockMod 2 4 (wbsModValOf 2) tw_2_105_1 blk_2_105_1_0.1 blk_2_105_1_0.2 th_2_105_1 = true) := ⟨p_2_105_1_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_105_1_1 : checkBlockMod 2 4 (wbsModValOf 2) tw_2_105_1 blk_2_105_1_1.1 blk_2_105_1_1.2 th_2_105_1 = true := by decide +kernel
private def _sync_2_105_1_1 : PLift (checkBlockMod 2 4 (wbsModValOf 2) tw_2_105_1 blk_2_105_1_1.1 blk_2_105_1_1.2 th_2_105_1 = true) := ⟨p_2_105_1_1⟩
noncomputable def envOrb_2_105_1 : EnvOrbit 2 :=
  mkEnvOrbitBlocksMod h_2_105 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_105_1) (by decide +kernel)
    cA1_2_105_1 cA2_2_105_1 cA3_2_105_1 cA4_2_105_1 cA5_2_105_1 cA6_2_105_1 cA7_2_105_1
    rowsL12 th_2_105_1 blks_2_105_1 rfl (by decide +kernel) tw_2_105_1 rfl (by
      intro blk hblk
      simp only [blks_2_105_1, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl
      · exact p_2_105_1_0
      · exact p_2_105_1_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_105_3 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_105 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_105_3) (by decide +kernel)
    rowsL6 [227510846, 258604740, 269952112, 250946729, 271033703, 162006107, 204849325, 292540411] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_105_5 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_105 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_105_5) (by decide +kernel)
    rowsL2 [96625453, 82172510, 106545217, 115066344, 127197353, 111719164, 164980177, 193666184] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_65_7 : CacheVal (buildOrbitInputSM 3 65 8 h_3_65.word specL12 (indFn ind_65_7)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_65_7 : CacheVal (towerA2SM specL12 3 cA1_3_65_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_65_7 : CacheVal (towerA3SM specL12 3 cA1_3_65_7.val cA2_3_65_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_65_7 : CacheVal (towerA4 specL12 3 cA2_3_65_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_65_7 : CacheVal (towerA5 specL12 3 cA2_3_65_7.val cA3_3_65_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_65_7 : CacheVal (towerA6 specL12 3 cA3_3_65_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_65_7 : CacheVal (towerA7 specL12 3 cA3_3_65_7.val cA4_3_65_7.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_65_7 : CacheVal (buildTower7SM specL12 3 cA1_3_65_7.val) := mkTower7SMC cA1_3_65_7 cA2_3_65_7 cA3_3_65_7 cA4_3_65_7 cA5_3_65_7 cA6_3_65_7 cA7_3_65_7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3_65_7 : CacheVal (quadPairSM 3 cTw_3_65_7.val 0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP1_3_65_7 : CacheVal (quadPairSM 3 cTw_3_65_7.val 2 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_65_7 : CacheVal (computeOrbitQuads 3 65 8 h_3_65.word specL12 (indFn ind_65_7)) :=
  mkQuadsSMFrom (by decide) valid_L12 cA1_3_65_7 cTw_3_65_7
    [cP0_3_65_7.val.1, cP0_3_65_7.val.2, cP1_3_65_7.val.1, cP1_3_65_7.val.2] (by
      have h0 : cP0_3_65_7.val = (quadAtSM 3 cTw_3_65_7.val 0, quadAtSM 3 cTw_3_65_7.val 1) := cP0_3_65_7.eq.trans (quadPairSM_eq ..)
      have h1 : cP1_3_65_7.val = (quadAtSM 3 cTw_3_65_7.val 2, quadAtSM 3 cTw_3_65_7.val 3) := cP1_3_65_7.eq.trans (quadPairSM_eq ..)
      change _ = [quadAtSM 3 cTw_3_65_7.val 0, quadAtSM 3 cTw_3_65_7.val 1, quadAtSM 3 cTw_3_65_7.val 2, quadAtSM 3 cTw_3_65_7.val 3]
      rw [h0, h1])
noncomputable def dirOrb_3_65_7 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_65 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_65_7) (by decide +kernel) cQ_3_65_7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_65_8 : CacheVal (buildOrbitInputSM 3 65 8 h_3_65.word specL6 (indFn ind_65_8)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_65_8 : CacheVal (towerA2SM specL6 3 cA1_3_65_8.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_65_8 : CacheVal (towerA3SM specL6 3 cA1_3_65_8.val cA2_3_65_8.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_65_8 : CacheVal (towerA4 specL6 3 cA2_3_65_8.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_65_8 : CacheVal (towerA5 specL6 3 cA2_3_65_8.val cA3_3_65_8.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_65_8 : CacheVal (towerA6 specL6 3 cA3_3_65_8.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_65_8 : CacheVal (towerA7 specL6 3 cA3_3_65_8.val cA4_3_65_8.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_65_8 : CacheVal (buildTower7SM specL6 3 cA1_3_65_8.val) := mkTower7SMC cA1_3_65_8 cA2_3_65_8 cA3_3_65_8 cA4_3_65_8 cA5_3_65_8 cA6_3_65_8 cA7_3_65_8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3_65_8 : CacheVal (quadPairSM 3 cTw_3_65_8.val 0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_65_8 : CacheVal (computeOrbitQuads 3 65 8 h_3_65.word specL6 (indFn ind_65_8)) :=
  mkQuadsSMFrom (by decide) valid_L6 cA1_3_65_8 cTw_3_65_8
    [cP0_3_65_8.val.1, cP0_3_65_8.val.2] (by
      have h0 : cP0_3_65_8.val = (quadAtSM 3 cTw_3_65_8.val 0, quadAtSM 3 cTw_3_65_8.val 1) := cP0_3_65_8.eq.trans (quadPairSM_eq ..)
      change _ = [quadAtSM 3 cTw_3_65_8.val 0, quadAtSM 3 cTw_3_65_8.val 1]
      rw [h0])
noncomputable def dirOrb_3_65_8 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_65 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_65_8) (by decide +kernel) cQ_3_65_8
end Task4791Bundle
