import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDRows
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div01
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div04
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root12
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root16
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root17
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root18
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_0_5_0 : CacheVal (buildOrbitInputSM 0 5 16 h_0_5.word specL4 (indFn ind_5_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_0_5_0 : CacheVal (towerA2SM specL4 0 cA1_0_5_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_0_5_0 : CacheVal (towerA3SM specL4 0 cA1_0_5_0.val cA2_0_5_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_0_5_0 : CacheVal (towerA4 specL4 0 cA2_0_5_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_0_5_0 : CacheVal (towerA5 specL4 0 cA2_0_5_0.val cA3_0_5_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_0_5_0 : CacheVal (towerA6 specL4 0 cA3_0_5_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_0_5_0 : CacheVal (towerA7 specL4 0 cA3_0_5_0.val cA4_0_5_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_0_5_0 : Tower7SM := ⟨cA1_0_5_0.val, cA2_0_5_0.val, cA3_0_5_0.val, cA4_0_5_0.val, cA5_0_5_0.val, cA6_0_5_0.val, cA7_0_5_0.val⟩
def th_0_5_0 : List ℕ := [355393561, 425744760, 502825052, 373529504, 586490227, 346163032, 564409403, 443973436]
def blk_0_5_0_0 : List ℕ × List (List ℤ) := ([0], [rowsL4.getD 0 []])
def blk_0_5_0_1 : List ℕ × List (List ℤ) := ([1], [rowsL4.getD 1 []])
def blks_0_5_0 : List (List ℕ × List (List ℤ)) := [blk_0_5_0_0, blk_0_5_0_1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_0_5_0_0 : checkBlockMod 0 2 (wbsModValOf 0) tw_0_5_0 blk_0_5_0_0.1 blk_0_5_0_0.2 th_0_5_0 = true := by decide +kernel
private def _sync_0_5_0_0 : PLift (checkBlockMod 0 2 (wbsModValOf 0) tw_0_5_0 blk_0_5_0_0.1 blk_0_5_0_0.2 th_0_5_0 = true) := ⟨p_0_5_0_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_0_5_0_1 : checkBlockMod 0 2 (wbsModValOf 0) tw_0_5_0 blk_0_5_0_1.1 blk_0_5_0_1.2 th_0_5_0 = true := by decide +kernel
private def _sync_0_5_0_1 : PLift (checkBlockMod 0 2 (wbsModValOf 0) tw_0_5_0 blk_0_5_0_1.1 blk_0_5_0_1.2 th_0_5_0 = true) := ⟨p_0_5_0_1⟩
noncomputable def envOrb_0_5_0 : EnvOrbit 0 :=
  mkEnvOrbitBlocksMod h_0_5 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_5_0) (by decide +kernel)
    cA1_0_5_0 cA2_0_5_0 cA3_0_5_0 cA4_0_5_0 cA5_0_5_0 cA6_0_5_0 cA7_0_5_0
    rowsL4 th_0_5_0 blks_0_5_0 rfl (by decide +kernel) tw_0_5_0 rfl (by
      intro blk hblk
      simp only [blks_0_5_0, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl
      · exact p_0_5_0_0
      · exact p_0_5_0_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_2_11_0 : CacheVal (buildOrbitInputSM 2 11 16 h_2_11.word specL10 (indFn ind_11_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_11_0 : CacheVal (towerA2SM specL10 2 cA1_2_11_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_11_0 : CacheVal (towerA3SM specL10 2 cA1_2_11_0.val cA2_2_11_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_11_0 : CacheVal (towerA4 specL10 2 cA2_2_11_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_11_0 : CacheVal (towerA5 specL10 2 cA2_2_11_0.val cA3_2_11_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_11_0 : CacheVal (towerA6 specL10 2 cA3_2_11_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_11_0 : CacheVal (towerA7 specL10 2 cA3_2_11_0.val cA4_2_11_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_11_0 : Tower7SM := ⟨cA1_2_11_0.val, cA2_2_11_0.val, cA3_2_11_0.val, cA4_2_11_0.val, cA5_2_11_0.val, cA6_2_11_0.val, cA7_2_11_0.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_11_0 : EnvOrbit 2 :=
  mkEnvOrbitUniformFromTwMod h_2_11 (by decide) (by decide) specL10 valid_L10 10 (indFn ind_11_0) (by decide +kernel)
    cA1_2_11_0 cA2_2_11_0 cA3_2_11_0 cA4_2_11_0 cA5_2_11_0 cA6_2_11_0 cA7_2_11_0
    rowsL10 [167173252, 200931838, 275478640, 250193063, 236220901, 283562168, 213311875, 253355315] tw_2_11_0 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_11_2 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_11 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_11_2) (by decide +kernel)
    rowsL2 [73300096, 119142936, 81871594, 109716007, 122332302, 116281901, 118015799, 90141641] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_63_6 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_63 (by decide) (by decide) specL3 valid_L3 3 (indFn ind_63_6) (by decide +kernel)
    rowsL3 [123643325, 187788854, 270681186, 192929950, 181869797, 148837973, 245017847, 234841801] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_85_9 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_85 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_85_9) (by decide +kernel)
    rowsL4 [103991221, 78042204, 70987585, 137219552, 84123950, 82134144, 90467327, 97036588] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_4 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_91 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_91_4) (by decide +kernel)
    rowsL12 [169741849, 154064571, 195647800, 186804236, 213272270, 243141526, 294185335, 188358464] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_11 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_91 (by decide) (by decide) specL3 valid_L3 3 (indFn ind_91_11) (by decide +kernel)
    rowsL3 [111651783, 92669206, 98018851, 99732547, 90748034, 157689388, 169620593, 177354354] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_95_5 : CacheVal (buildOrbitInputSM 3 95 8 h_3_95.word specL18 (indFn ind_95_5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_95_5 : CacheVal (towerA2SM specL18 3 cA1_3_95_5.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_95_5 : CacheVal (towerA3SM specL18 3 cA1_3_95_5.val cA2_3_95_5.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_95_5 : CacheVal (towerA4 specL18 3 cA2_3_95_5.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_95_5 : CacheVal (towerA5 specL18 3 cA2_3_95_5.val cA3_3_95_5.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_95_5 : CacheVal (towerA6 specL18 3 cA3_3_95_5.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_95_5 : CacheVal (towerA7 specL18 3 cA3_3_95_5.val cA4_3_95_5.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_95_5 : Tower7SM := ⟨cA1_3_95_5.val, cA2_3_95_5.val, cA3_3_95_5.val, cA4_3_95_5.val, cA5_3_95_5.val, cA6_3_95_5.val, cA7_3_95_5.val⟩
def th_3_95_5 : List ℕ := [428209977, 457870902, 394765004, 269225205, 313224343, 239206780, 259149076, 280929352]
def blk_3_95_5_0 : List ℕ × List (List ℤ) := ([0, 3], [rowsL18.getD 0 [], rowsL18.getD 3 [], rowsL18.getD 6 []])
def blk_3_95_5_1 : List ℕ × List (List ℤ) := ([1, 4], [rowsL18.getD 1 [], rowsL18.getD 4 [], rowsL18.getD 7 []])
def blk_3_95_5_2 : List ℕ × List (List ℤ) := ([2, 5], [rowsL18.getD 2 [], rowsL18.getD 5 [], rowsL18.getD 8 []])
def blks_3_95_5 : List (List ℕ × List (List ℤ)) := [blk_3_95_5_0, blk_3_95_5_1, blk_3_95_5_2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_95_5_0 : checkBlockMod 3 6 (wbsModValOf 3) tw_3_95_5 blk_3_95_5_0.1 blk_3_95_5_0.2 th_3_95_5 = true := by decide +kernel
private def _sync_3_95_5_0 : PLift (checkBlockMod 3 6 (wbsModValOf 3) tw_3_95_5 blk_3_95_5_0.1 blk_3_95_5_0.2 th_3_95_5 = true) := ⟨p_3_95_5_0⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_95_5_1 : checkBlockMod 3 6 (wbsModValOf 3) tw_3_95_5 blk_3_95_5_1.1 blk_3_95_5_1.2 th_3_95_5 = true := by decide +kernel
private def _sync_3_95_5_1 : PLift (checkBlockMod 3 6 (wbsModValOf 3) tw_3_95_5 blk_3_95_5_1.1 blk_3_95_5_1.2 th_3_95_5 = true) := ⟨p_3_95_5_1⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem p_3_95_5_2 : checkBlockMod 3 6 (wbsModValOf 3) tw_3_95_5 blk_3_95_5_2.1 blk_3_95_5_2.2 th_3_95_5 = true := by decide +kernel
private def _sync_3_95_5_2 : PLift (checkBlockMod 3 6 (wbsModValOf 3) tw_3_95_5 blk_3_95_5_2.1 blk_3_95_5_2.2 th_3_95_5 = true) := ⟨p_3_95_5_2⟩
noncomputable def envOrb_3_95_5 : EnvOrbit 3 :=
  mkEnvOrbitBlocksMod h_3_95 (by decide) (by decide) specL18 valid_L18 18 (indFn ind_95_5) (by decide +kernel)
    cA1_3_95_5 cA2_3_95_5 cA3_3_95_5 cA4_3_95_5 cA5_3_95_5 cA6_3_95_5 cA7_3_95_5
    rowsL18 th_3_95_5 blks_3_95_5 rfl (by decide +kernel) tw_3_95_5 rfl (by
      intro blk hblk
      simp only [blks_3_95_5, List.mem_cons, List.not_mem_nil, or_false] at hblk
      rcases hblk with rfl | rfl | rfl
      · exact p_3_95_5_0
      · exact p_3_95_5_1
      · exact p_3_95_5_2)
end Task4791Bundle
