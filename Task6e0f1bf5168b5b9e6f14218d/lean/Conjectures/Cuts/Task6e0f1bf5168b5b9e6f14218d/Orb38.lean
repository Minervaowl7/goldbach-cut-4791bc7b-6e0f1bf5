import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDRows
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div04
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root12
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root17
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root18
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Tables1
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDPrim

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_0_9_0 : CacheVal (buildOrbitInputSM 0 9 8 hist524_9.word specL6 (indFn ind_9_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_0_9_0 : CacheVal (towerA2SM specL6 0 cA1_0_9_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_0_9_0 : CacheVal (towerA3SM specL6 0 cA1_0_9_0.val cA2_0_9_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_0_9_0 : CacheVal (towerA4 specL6 0 cA2_0_9_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_0_9_0 : CacheVal (towerA5 specL6 0 cA2_0_9_0.val cA3_0_9_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_0_9_0 : CacheVal (towerA6 specL6 0 cA3_0_9_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_0_9_0 : CacheVal (towerA7 specL6 0 cA3_0_9_0.val cA4_0_9_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_0_9_0 : CacheVal (buildTower7SM specL6 0 cA1_0_9_0.val) := mkTower7SMC cA1_0_9_0 cA2_0_9_0 cA3_0_9_0 cA4_0_9_0 cA5_0_9_0 cA6_0_9_0 cA7_0_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR0_0_9_0 : CacheVal (quadAtSM 0 cTw_0_9_0.val 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR1_0_9_0 : CacheVal (quadAtSM 0 cTw_0_9_0.val 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_0_9_0 : CacheVal (computeOrbitQuads 0 9 8 hist524_9.word specL6 (indFn ind_9_0)) :=
  mkQuadsSMFrom (by decide) valid_L6 cA1_0_9_0 cTw_0_9_0
    [cR0_0_9_0.val, cR1_0_9_0.val] (by
      change _ = [quadAtSM 0 cTw_0_9_0.val 0, quadAtSM 0 cTw_0_9_0.val 1]
      rw [cR0_0_9_0.eq, cR1_0_9_0.eq])
noncomputable def dirOrb_0_9_0 : DirectOrbit 0 :=
  mkDirectOrbitC hist524_9 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_9_0) (by decide +kernel) cQ_0_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_2_11_1 : CacheVal (buildOrbitInputSM 2 11 16 h_2_11.word specL5 (indFn ind_11_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_11_1 : CacheVal (towerA2SM specL5 2 cA1_2_11_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_11_1 : CacheVal (towerA3SM specL5 2 cA1_2_11_1.val cA2_2_11_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_11_1 : CacheVal (towerA4 specL5 2 cA2_2_11_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_11_1 : CacheVal (towerA5 specL5 2 cA2_2_11_1.val cA3_2_11_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_11_1 : CacheVal (towerA6 specL5 2 cA3_2_11_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_11_1 : CacheVal (towerA7 specL5 2 cA3_2_11_1.val cA4_2_11_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_11_1 : Tower7SM := ⟨cA1_2_11_1.val, cA2_2_11_1.val, cA3_2_11_1.val, cA4_2_11_1.val, cA5_2_11_1.val, cA6_2_11_1.val, cA7_2_11_1.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_11_1 : EnvOrbit 2 :=
  mkEnvOrbitUniformFromTwMod h_2_11 (by decide) (by decide) specL5 valid_L5 5 (indFn ind_11_1) (by decide +kernel)
    cA1_2_11_1 cA2_2_11_1 cA3_2_11_1 cA4_2_11_1 cA5_2_11_1 cA6_2_11_1 cA7_2_11_1
    rowsL5 [212710792, 191188932, 241060995, 215283291, 243632515, 244133989, 229994298, 168855760] tw_2_11_1 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_63_7 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_63 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_63_7) (by decide +kernel)
    rowsL6 [216406650, 186314601, 228639688, 324071464, 422140411, 329732114, 274990831, 277201879] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_1 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_91 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_91_1) (by decide +kernel)
    rowsL6 [128239137, 144931510, 113750587, 146718493, 165545452, 161115049, 154857589, 166545556] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_8 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_91 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_91_8) (by decide +kernel)
    rowsL12 [247768592, 280093027, 309008299, 316881976, 329527026, 353492029, 326971354, 274403467] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_13 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_91 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_91_13) (by decide +kernel)
    rowsL6 [74834863, 91412051, 119059912, 116752019, 144818059, 124089575, 131171240, 167070753] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_20 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_91 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_91_20) (by decide +kernel)
    rowsL2 [98178924, 90309657, 131149674, 107400855, 57904672, 80343568, 65160545, 64521354] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_95_6 : CacheVal (buildOrbitInputSM 3 95 8 h_3_95.word specL18 (indFn ind_95_6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_95_6 : CacheVal (towerA2SM specL18 3 cA1_3_95_6.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_95_6 : CacheVal (towerA3SM specL18 3 cA1_3_95_6.val cA2_3_95_6.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_95_6 : CacheVal (towerA4 specL18 3 cA2_3_95_6.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_95_6 : CacheVal (towerA5 specL18 3 cA2_3_95_6.val cA3_3_95_6.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_95_6 : CacheVal (towerA6 specL18 3 cA3_3_95_6.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_95_6 : CacheVal (towerA7 specL18 3 cA3_3_95_6.val cA4_3_95_6.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_95_6 : Tower7SM := ⟨cA1_3_95_6.val, cA2_3_95_6.val, cA3_3_95_6.val, cA4_3_95_6.val, cA5_3_95_6.val, cA6_3_95_6.val, cA7_3_95_6.val⟩
def th_3_95_6 : List ℕ := [218019798, 304041705, 265830855, 265275580, 210294545, 217933138, 313789637, 222414870]
def blk_3_95_6_0 : List ℕ × List (List ℤ) := ([0, 3], [rowsL18.getD 0 [], rowsL18.getD 3 [], rowsL18.getD 6 []])
def blk_3_95_6_1 : List ℕ × List (List ℤ) := ([1, 4], [rowsL18.getD 1 [], rowsL18.getD 4 [], rowsL18.getD 7 []])
def blk_3_95_6_2 : List ℕ × List (List ℤ) := ([2, 5], [rowsL18.getD 2 [], rowsL18.getD 5 [], rowsL18.getD 8 []])
def blks_3_95_6 : List (List ℕ × List (List ℤ)) := [blk_3_95_6_0, blk_3_95_6_1, blk_3_95_6_2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_95_6_0 : checkBlockMod 3 6 (wbsModValOf 3) tw_3_95_6 blk_3_95_6_0.1 blk_3_95_6_0.2 th_3_95_6 = true := by decide +kernel
private def _sync_3_95_6_0 : PLift (checkBlockMod 3 6 (wbsModValOf 3) tw_3_95_6 blk_3_95_6_0.1 blk_3_95_6_0.2 th_3_95_6 = true) := ⟨p_3_95_6_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_95_6_1 : checkBlockMod 3 6 (wbsModValOf 3) tw_3_95_6 blk_3_95_6_1.1 blk_3_95_6_1.2 th_3_95_6 = true := by decide +kernel
private def _sync_3_95_6_1 : PLift (checkBlockMod 3 6 (wbsModValOf 3) tw_3_95_6 blk_3_95_6_1.1 blk_3_95_6_1.2 th_3_95_6 = true) := ⟨p_3_95_6_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_95_6_2 : checkBlockMod 3 6 (wbsModValOf 3) tw_3_95_6 blk_3_95_6_2.1 blk_3_95_6_2.2 th_3_95_6 = true := by decide +kernel
private def _sync_3_95_6_2 : PLift (checkBlockMod 3 6 (wbsModValOf 3) tw_3_95_6 blk_3_95_6_2.1 blk_3_95_6_2.2 th_3_95_6 = true) := ⟨p_3_95_6_2⟩
noncomputable def envOrb_3_95_6 : EnvOrbit 3 :=
  mkEnvOrbitBlocksMod h_3_95 (by decide) (by decide) specL18 valid_L18 18 (indFn ind_95_6) (by decide +kernel)
    cA1_3_95_6 cA2_3_95_6 cA3_3_95_6 cA4_3_95_6 cA5_3_95_6 cA6_3_95_6 cA7_3_95_6
    rowsL18 th_3_95_6 blks_3_95_6 rfl (by decide +kernel) tw_3_95_6 rfl (by
      intro blk hblk
      simp only [blks_3_95_6, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl
      · exact p_3_95_6_0
      · exact p_3_95_6_1
      · exact p_3_95_6_2)
end Task4791Bundle
