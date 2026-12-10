import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div02
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root05
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root16
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_1_7_2 : CacheVal (buildOrbitInputSM 1 7 16 h_1_7.word specL2 (indFn ind_7_2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_7_2 : CacheVal (towerA2SM specL2 1 cA1_1_7_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_7_2 : CacheVal (towerA3SM specL2 1 cA1_1_7_2.val cA2_1_7_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_7_2 : CacheVal (towerA4 specL2 1 cA2_1_7_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_7_2 : CacheVal (towerA5 specL2 1 cA2_1_7_2.val cA3_1_7_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_7_2 : CacheVal (towerA6 specL2 1 cA3_1_7_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_7_2 : CacheVal (towerA7 specL2 1 cA3_1_7_2.val cA4_1_7_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_1_7_2 : CacheVal (buildTower7SM specL2 1 cA1_1_7_2.val) := mkTower7SMC cA1_1_7_2 cA2_1_7_2 cA3_1_7_2 cA4_1_7_2 cA5_1_7_2 cA6_1_7_2 cA7_1_7_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR0_1_7_2 : CacheVal (quadAtSM 1 cTw_1_7_2.val 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_1_7_2 : CacheVal (computeOrbitQuads 1 7 16 h_1_7.word specL2 (indFn ind_7_2)) :=
  mkQuadsSMFrom (by decide) valid_L2 cA1_1_7_2 cTw_1_7_2
    [cR0_1_7_2.val] (by
      change _ = [quadAtSM 1 cTw_1_7_2.val 0]
      rw [cR0_1_7_2.eq])
noncomputable def dirOrb_1_7_2 : DirectOrbit 1 :=
  mkDirectOrbitC h_1_7 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_7_2) (by decide +kernel) cQ_1_7_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_45_3 : EnvOrbit 1 :=
  mkEnvOrbitUniformMod h_1_45 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_45_3) (by decide +kernel)
    rowsL6 [390415574, 494839388, 428573052, 429527917, 453109610, 295637423, 267030204, 240478144] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_85_0 : CacheVal (buildOrbitInputSM 3 85 8 h_3_85.word specL16 (indFn ind_85_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_85_0 : CacheVal (towerA2SM specL16 3 cA1_3_85_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_85_0 : CacheVal (towerA3SM specL16 3 cA1_3_85_0.val cA2_3_85_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_85_0 : CacheVal (towerA4 specL16 3 cA2_3_85_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_85_0 : CacheVal (towerA5 specL16 3 cA2_3_85_0.val cA3_3_85_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_85_0 : CacheVal (towerA6 specL16 3 cA3_3_85_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_85_0 : CacheVal (towerA7 specL16 3 cA3_3_85_0.val cA4_3_85_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_85_0 : Tower7SM := ⟨cA1_3_85_0.val, cA2_3_85_0.val, cA3_3_85_0.val, cA4_3_85_0.val, cA5_3_85_0.val, cA6_3_85_0.val, cA7_3_85_0.val⟩
def th_3_85_0 : List ℕ := [230770356, 239815819, 240698056, 236772412, 272788122, 315385816, 276955507, 231845859]
def blk_3_85_0_0 : List ℕ × List (List ℤ) := ([0, 1], [rowsL16.getD 0 [], rowsL16.getD 1 []])
def blk_3_85_0_1 : List ℕ × List (List ℤ) := ([2, 3], [rowsL16.getD 2 [], rowsL16.getD 3 []])
def blk_3_85_0_2 : List ℕ × List (List ℤ) := ([4, 5], [rowsL16.getD 4 [], rowsL16.getD 5 []])
def blk_3_85_0_3 : List ℕ × List (List ℤ) := ([6, 7], [rowsL16.getD 6 [], rowsL16.getD 7 []])
def blks_3_85_0 : List (List ℕ × List (List ℤ)) := [blk_3_85_0_0, blk_3_85_0_1, blk_3_85_0_2, blk_3_85_0_3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_85_0_0 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_0 blk_3_85_0_0.1 blk_3_85_0_0.2 th_3_85_0 = true := by decide +kernel
private def _sync_3_85_0_0 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_0 blk_3_85_0_0.1 blk_3_85_0_0.2 th_3_85_0 = true) := ⟨p_3_85_0_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_85_0_1 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_0 blk_3_85_0_1.1 blk_3_85_0_1.2 th_3_85_0 = true := by decide +kernel
private def _sync_3_85_0_1 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_0 blk_3_85_0_1.1 blk_3_85_0_1.2 th_3_85_0 = true) := ⟨p_3_85_0_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_85_0_2 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_0 blk_3_85_0_2.1 blk_3_85_0_2.2 th_3_85_0 = true := by decide +kernel
private def _sync_3_85_0_2 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_0 blk_3_85_0_2.1 blk_3_85_0_2.2 th_3_85_0 = true) := ⟨p_3_85_0_2⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_85_0_3 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_0 blk_3_85_0_3.1 blk_3_85_0_3.2 th_3_85_0 = true := by decide +kernel
private def _sync_3_85_0_3 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_0 blk_3_85_0_3.1 blk_3_85_0_3.2 th_3_85_0 = true) := ⟨p_3_85_0_3⟩
noncomputable def envOrb_3_85_0 : EnvOrbit 3 :=
  mkEnvOrbitBlocksMod h_3_85 (by decide) (by decide) specL16 valid_L16 16 (indFn ind_85_0) (by decide +kernel)
    cA1_3_85_0 cA2_3_85_0 cA3_3_85_0 cA4_3_85_0 cA5_3_85_0 cA6_3_85_0 cA7_3_85_0
    rowsL16 th_3_85_0 blks_3_85_0 rfl (by decide +kernel) tw_3_85_0 rfl (by
      intro blk hblk
      simp only [blks_3_85_0, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl | rfl
      · exact p_3_85_0_0
      · exact p_3_85_0_1
      · exact p_3_85_0_2
      · exact p_3_85_0_3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_85_2 : CacheVal (buildOrbitInputSM 3 85 8 h_3_85.word specL16 (indFn ind_85_2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_85_2 : CacheVal (towerA2SM specL16 3 cA1_3_85_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_85_2 : CacheVal (towerA3SM specL16 3 cA1_3_85_2.val cA2_3_85_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_85_2 : CacheVal (towerA4 specL16 3 cA2_3_85_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_85_2 : CacheVal (towerA5 specL16 3 cA2_3_85_2.val cA3_3_85_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_85_2 : CacheVal (towerA6 specL16 3 cA3_3_85_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_85_2 : CacheVal (towerA7 specL16 3 cA3_3_85_2.val cA4_3_85_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_85_2 : Tower7SM := ⟨cA1_3_85_2.val, cA2_3_85_2.val, cA3_3_85_2.val, cA4_3_85_2.val, cA5_3_85_2.val, cA6_3_85_2.val, cA7_3_85_2.val⟩
def th_3_85_2 : List ℕ := [320400551, 387666075, 315315279, 301815067, 357641547, 365694763, 293821234, 470823738]
def blk_3_85_2_0 : List ℕ × List (List ℤ) := ([0, 1], [rowsL16.getD 0 [], rowsL16.getD 1 []])
def blk_3_85_2_1 : List ℕ × List (List ℤ) := ([2, 3], [rowsL16.getD 2 [], rowsL16.getD 3 []])
def blk_3_85_2_2 : List ℕ × List (List ℤ) := ([4, 5], [rowsL16.getD 4 [], rowsL16.getD 5 []])
def blk_3_85_2_3 : List ℕ × List (List ℤ) := ([6, 7], [rowsL16.getD 6 [], rowsL16.getD 7 []])
def blks_3_85_2 : List (List ℕ × List (List ℤ)) := [blk_3_85_2_0, blk_3_85_2_1, blk_3_85_2_2, blk_3_85_2_3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_85_2_0 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_2 blk_3_85_2_0.1 blk_3_85_2_0.2 th_3_85_2 = true := by decide +kernel
private def _sync_3_85_2_0 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_2 blk_3_85_2_0.1 blk_3_85_2_0.2 th_3_85_2 = true) := ⟨p_3_85_2_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_85_2_1 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_2 blk_3_85_2_1.1 blk_3_85_2_1.2 th_3_85_2 = true := by decide +kernel
private def _sync_3_85_2_1 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_2 blk_3_85_2_1.1 blk_3_85_2_1.2 th_3_85_2 = true) := ⟨p_3_85_2_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_85_2_2 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_2 blk_3_85_2_2.1 blk_3_85_2_2.2 th_3_85_2 = true := by decide +kernel
private def _sync_3_85_2_2 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_2 blk_3_85_2_2.1 blk_3_85_2_2.2 th_3_85_2 = true) := ⟨p_3_85_2_2⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_85_2_3 : checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_2 blk_3_85_2_3.1 blk_3_85_2_3.2 th_3_85_2 = true := by decide +kernel
private def _sync_3_85_2_3 : PLift (checkBlockMod 3 8 (wbsModValOf 3) tw_3_85_2 blk_3_85_2_3.1 blk_3_85_2_3.2 th_3_85_2 = true) := ⟨p_3_85_2_3⟩
noncomputable def envOrb_3_85_2 : EnvOrbit 3 :=
  mkEnvOrbitBlocksMod h_3_85 (by decide) (by decide) specL16 valid_L16 16 (indFn ind_85_2) (by decide +kernel)
    cA1_3_85_2 cA2_3_85_2 cA3_3_85_2 cA4_3_85_2 cA5_3_85_2 cA6_3_85_2 cA7_3_85_2
    rowsL16 th_3_85_2 blks_3_85_2 rfl (by decide +kernel) tw_3_85_2 rfl (by
      intro blk hblk
      simp only [blks_3_85_2, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl | rfl
      · exact p_3_85_2_0
      · exact p_3_85_2_1
      · exact p_3_85_2_2
      · exact p_3_85_2_3)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_85_3 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_85 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_85_3) (by decide +kernel)
    rowsL4 [92976110, 114538794, 106394351, 176911699, 134414216, 105147817, 94562505, 176733349] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_85_4 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_85 (by decide) (by decide) specL8 valid_L8 8 (indFn ind_85_4) (by decide +kernel)
    rowsL8 [141833791, 162805300, 250405948, 227232638, 216866086, 214922591, 284149760, 348917726] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_85_6 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_85 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_85_6) (by decide +kernel)
    rowsL4 [98623697, 124916675, 211348150, 219352778, 134298696, 128516353, 148124167, 151767186] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_85_10 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_85 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_85_10) (by decide +kernel)
    rowsL2 [53943565, 75173768, 77507299, 48640474, 55455655, 82722041, 120912330, 77720375] (by decide +kernel)
end Task4791Bundle
