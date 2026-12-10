import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div02
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div04
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div05
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div07
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root01
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root15
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_0_15_0 : CacheVal (buildOrbitInputSM 0 15 8 h_0_15.word specL4 (indFn ind_15_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_0_15_0 : CacheVal (towerA2SM specL4 0 cA1_0_15_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_0_15_0 : CacheVal (towerA3SM specL4 0 cA1_0_15_0.val cA2_0_15_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_0_15_0 : CacheVal (towerA4 specL4 0 cA2_0_15_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_0_15_0 : CacheVal (towerA5 specL4 0 cA2_0_15_0.val cA3_0_15_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_0_15_0 : CacheVal (towerA6 specL4 0 cA3_0_15_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_0_15_0 : CacheVal (towerA7 specL4 0 cA3_0_15_0.val cA4_0_15_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_0_15_0 : Tower7SM := ⟨cA1_0_15_0.val, cA2_0_15_0.val, cA3_0_15_0.val, cA4_0_15_0.val, cA5_0_15_0.val, cA6_0_15_0.val, cA7_0_15_0.val⟩
def th_0_15_0 : List ℕ := [668248588, 514809351, 445839070, 581228565, 445165881, 718463628, 570683880, 498805416]
def blk_0_15_0_0 : List ℕ × List (List ℤ) := ([0], [rowsL4.getD 0 []])
def blk_0_15_0_1 : List ℕ × List (List ℤ) := ([1], [rowsL4.getD 1 []])
def blks_0_15_0 : List (List ℕ × List (List ℤ)) := [blk_0_15_0_0, blk_0_15_0_1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_0_15_0_0 : checkBlockMod 0 2 (wbsModValOf 0) tw_0_15_0 blk_0_15_0_0.1 blk_0_15_0_0.2 th_0_15_0 = true := by decide +kernel
private def _sync_0_15_0_0 : PLift (checkBlockMod 0 2 (wbsModValOf 0) tw_0_15_0 blk_0_15_0_0.1 blk_0_15_0_0.2 th_0_15_0 = true) := ⟨p_0_15_0_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_0_15_0_1 : checkBlockMod 0 2 (wbsModValOf 0) tw_0_15_0 blk_0_15_0_1.1 blk_0_15_0_1.2 th_0_15_0 = true := by decide +kernel
private def _sync_0_15_0_1 : PLift (checkBlockMod 0 2 (wbsModValOf 0) tw_0_15_0 blk_0_15_0_1.1 blk_0_15_0_1.2 th_0_15_0 = true) := ⟨p_0_15_0_1⟩
noncomputable def envOrb_0_15_0 : EnvOrbit 0 :=
  mkEnvOrbitBlocksMod h_0_15 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_15_0) (by decide +kernel)
    cA1_0_15_0 cA2_0_15_0 cA3_0_15_0 cA4_0_15_0 cA5_0_15_0 cA6_0_15_0 cA7_0_15_0
    rowsL4 th_0_15_0 blks_0_15_0 rfl (by decide +kernel) tw_0_15_0 rfl (by
      intro blk hblk
      simp only [blks_0_15_0, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl
      · exact p_0_15_0_0
      · exact p_0_15_0_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_1_7_0 : CacheVal (buildOrbitInputSM 1 7 16 h_1_7.word specL6 (indFn ind_7_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_7_0 : CacheVal (towerA2SM specL6 1 cA1_1_7_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_7_0 : CacheVal (towerA3SM specL6 1 cA1_1_7_0.val cA2_1_7_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_7_0 : CacheVal (towerA4 specL6 1 cA2_1_7_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_7_0 : CacheVal (towerA5 specL6 1 cA2_1_7_0.val cA3_1_7_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_7_0 : CacheVal (towerA6 specL6 1 cA3_1_7_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_7_0 : CacheVal (towerA7 specL6 1 cA3_1_7_0.val cA4_1_7_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_1_7_0 : CacheVal (buildTower7SM specL6 1 cA1_1_7_0.val) := mkTower7SMC cA1_1_7_0 cA2_1_7_0 cA3_1_7_0 cA4_1_7_0 cA5_1_7_0 cA6_1_7_0 cA7_1_7_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR0_1_7_0 : CacheVal (quadAtSM 1 cTw_1_7_0.val 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR1_1_7_0 : CacheVal (quadAtSM 1 cTw_1_7_0.val 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_1_7_0 : CacheVal (computeOrbitQuads 1 7 16 h_1_7.word specL6 (indFn ind_7_0)) :=
  mkQuadsSMFrom (by decide) valid_L6 cA1_1_7_0 cTw_1_7_0
    [cR0_1_7_0.val, cR1_1_7_0.val] (by
      change _ = [quadAtSM 1 cTw_1_7_0.val 0, quadAtSM 1 cTw_1_7_0.val 1]
      rw [cR0_1_7_0.eq, cR1_1_7_0.eq])
noncomputable def dirOrb_1_7_0 : DirectOrbit 1 :=
  mkDirectOrbitC h_1_7 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_7_0) (by decide +kernel) cQ_1_7_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_2_17_1 : CacheVal (buildOrbitInputSM 2 17 16 h_2_17.word specL8 (indFn ind_17_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_17_1 : CacheVal (towerA2SM specL8 2 cA1_2_17_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_17_1 : CacheVal (towerA3SM specL8 2 cA1_2_17_1.val cA2_2_17_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_17_1 : CacheVal (towerA4 specL8 2 cA2_2_17_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_17_1 : CacheVal (towerA5 specL8 2 cA2_2_17_1.val cA3_2_17_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_17_1 : CacheVal (towerA6 specL8 2 cA3_2_17_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_17_1 : CacheVal (towerA7 specL8 2 cA3_2_17_1.val cA4_2_17_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_17_1 : Tower7SM := ⟨cA1_2_17_1.val, cA2_2_17_1.val, cA3_2_17_1.val, cA4_2_17_1.val, cA5_2_17_1.val, cA6_2_17_1.val, cA7_2_17_1.val⟩
def th_2_17_1 : List ℕ := [178537541, 235859018, 273069342, 240521199, 258920396, 280666176, 234070976, 285725345]
def blk_2_17_1_0 : List ℕ × List (List ℤ) := ([0, 1], [rowsL8.getD 0 [], rowsL8.getD 1 []])
def blk_2_17_1_1 : List ℕ × List (List ℤ) := ([2, 3], [rowsL8.getD 2 [], rowsL8.getD 3 []])
def blks_2_17_1 : List (List ℕ × List (List ℤ)) := [blk_2_17_1_0, blk_2_17_1_1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_17_1_0 : checkBlockMod 2 4 (wbsModValOf 2) tw_2_17_1 blk_2_17_1_0.1 blk_2_17_1_0.2 th_2_17_1 = true := by decide +kernel
private def _sync_2_17_1_0 : PLift (checkBlockMod 2 4 (wbsModValOf 2) tw_2_17_1 blk_2_17_1_0.1 blk_2_17_1_0.2 th_2_17_1 = true) := ⟨p_2_17_1_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_2_17_1_1 : checkBlockMod 2 4 (wbsModValOf 2) tw_2_17_1 blk_2_17_1_1.1 blk_2_17_1_1.2 th_2_17_1 = true := by decide +kernel
private def _sync_2_17_1_1 : PLift (checkBlockMod 2 4 (wbsModValOf 2) tw_2_17_1 blk_2_17_1_1.1 blk_2_17_1_1.2 th_2_17_1 = true) := ⟨p_2_17_1_1⟩
noncomputable def envOrb_2_17_1 : EnvOrbit 2 :=
  mkEnvOrbitBlocksMod h_2_17 (by decide) (by decide) specL8 valid_L8 8 (indFn ind_17_1) (by decide +kernel)
    cA1_2_17_1 cA2_2_17_1 cA3_2_17_1 cA4_2_17_1 cA5_2_17_1 cA6_2_17_1 cA7_2_17_1
    rowsL8 th_2_17_1 blks_2_17_1 rfl (by decide +kernel) tw_2_17_1 rfl (by
      intro blk hblk
      simp only [blks_2_17_1, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl
      · exact p_2_17_1_0
      · exact p_2_17_1_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_17_3 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_17 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_17_3) (by decide +kernel)
    rowsL2 [84560122, 86237407, 80529560, 91416254, 113254979, 74223163, 102618990, 127704431] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_21_1 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_21 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_21_1) (by decide +kernel)
    rowsL6 [179165090, 236443926, 157633125, 129455967, 152085658, 190475153, 275139755, 167593569] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_5_0 : CacheVal (buildOrbitInputSM 3 5 16 h_3_5.word specL4 (indFn ind_5_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_5_0 : CacheVal (towerA2SM specL4 3 cA1_3_5_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_5_0 : CacheVal (towerA3SM specL4 3 cA1_3_5_0.val cA2_3_5_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_5_0 : CacheVal (towerA4 specL4 3 cA2_3_5_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_5_0 : CacheVal (towerA5 specL4 3 cA2_3_5_0.val cA3_3_5_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_5_0 : CacheVal (towerA6 specL4 3 cA3_3_5_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_5_0 : CacheVal (towerA7 specL4 3 cA3_3_5_0.val cA4_3_5_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_5_0 : CacheVal (buildTower7SM specL4 3 cA1_3_5_0.val) := mkTower7SMC cA1_3_5_0 cA2_3_5_0 cA3_3_5_0 cA4_3_5_0 cA5_3_5_0 cA6_3_5_0 cA7_3_5_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3_5_0 : CacheVal (quadPairSM 3 cTw_3_5_0.val 0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_5_0 : CacheVal (computeOrbitQuads 3 5 16 h_3_5.word specL4 (indFn ind_5_0)) :=
  mkQuadsSMFrom (by decide) valid_L4 cA1_3_5_0 cTw_3_5_0
    [cP0_3_5_0.val.1, cP0_3_5_0.val.2] (by
      have h0 : cP0_3_5_0.val = (quadAtSM 3 cTw_3_5_0.val 0, quadAtSM 3 cTw_3_5_0.val 1) := cP0_3_5_0.eq.trans (quadPairSM_eq ..)
      change _ = [quadAtSM 3 cTw_3_5_0.val 0, quadAtSM 3 cTw_3_5_0.val 1]
      rw [h0])
noncomputable def dirOrb_3_5_0 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_5 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_5_0) (by decide +kernel) cQ_3_5_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_5_0 : EnvOrbit 3 :=
  mkEnvOrbitUniformOfDirect (by decide) dirOrb_3_5_0 rowsL4 [51941956, 62524997, 75501067, 58809765, 81915937, 57969226, 84032323, 65590656] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_5_1 : CacheVal (buildOrbitInputSM 3 5 16 h_3_5.word specL2 (indFn ind_5_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_5_1 : CacheVal (towerA2SM specL2 3 cA1_3_5_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_5_1 : CacheVal (towerA3SM specL2 3 cA1_3_5_1.val cA2_3_5_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_5_1 : CacheVal (towerA4 specL2 3 cA2_3_5_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_5_1 : CacheVal (towerA5 specL2 3 cA2_3_5_1.val cA3_3_5_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_5_1 : CacheVal (towerA6 specL2 3 cA3_3_5_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_5_1 : CacheVal (towerA7 specL2 3 cA3_3_5_1.val cA4_3_5_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_5_1 : CacheVal (buildTower7SM specL2 3 cA1_3_5_1.val) := mkTower7SMC cA1_3_5_1 cA2_3_5_1 cA3_3_5_1 cA4_3_5_1 cA5_3_5_1 cA6_3_5_1 cA7_3_5_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR0_3_5_1 : CacheVal (quadAtSM 3 cTw_3_5_1.val 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_5_1 : CacheVal (computeOrbitQuads 3 5 16 h_3_5.word specL2 (indFn ind_5_1)) :=
  mkQuadsSMFrom (by decide) valid_L2 cA1_3_5_1 cTw_3_5_1
    [cR0_3_5_1.val] (by
      change _ = [quadAtSM 3 cTw_3_5_1.val 0]
      rw [cR0_3_5_1.eq])
noncomputable def dirOrb_3_5_1 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_5 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_5_1) (by decide +kernel) cQ_3_5_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_5_1 : EnvOrbit 3 :=
  mkEnvOrbitUniformOfDirect (by decide) dirOrb_3_5_1 rowsL2 [38504102, 39737445, 44118096, 34811067, 32656839, 53133062, 39859043, 52964613] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_77_5 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_77 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_77_5) (by decide +kernel)
    rowsL6 [131225178, 147512494, 170633822, 167256554, 161065076, 191209019, 201617736, 191102676] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_77_7 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_77 (by decide) (by decide) specL10 valid_L10 10 (indFn ind_77_7) (by decide +kernel)
    rowsL10 [168593334, 133904779, 135331022, 145767428, 298694479, 300224003, 236122148, 228042308] (by decide +kernel)
end Task4791Bundle
