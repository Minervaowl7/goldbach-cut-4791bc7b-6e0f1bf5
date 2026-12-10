import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDRows
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div02
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div10
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root12
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root17
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_9_0 : EnvOrbit 1 :=
  mkEnvOrbitUniformMod h_1_9 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_9_0) (by decide +kernel)
    rowsL6 [175903078, 269489364, 218075274, 259974287, 281174205, 266503553, 339762629, 296599226] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_63_9 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_63 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_63_9) (by decide +kernel)
    rowsL6 [238363318, 188996589, 155741636, 176862096, 232488566, 228362399, 283424248, 223960040] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_31_0 : CacheVal (buildOrbitInputSM 3 31 16 h_3_31.word specL30 (indFn ind_31_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_31_0 : CacheVal (towerA2SM specL30 3 cA1_3_31_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_31_0 : CacheVal (towerA3SM specL30 3 cA1_3_31_0.val cA2_3_31_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_31_0 : CacheVal (towerA4 specL30 3 cA2_3_31_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_31_0 : CacheVal (towerA5 specL30 3 cA2_3_31_0.val cA3_3_31_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_31_0 : CacheVal (towerA6 specL30 3 cA3_3_31_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_31_0 : CacheVal (towerA7 specL30 3 cA3_3_31_0.val cA4_3_31_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_31_0 : Tower7SM := ⟨cA1_3_31_0.val, cA2_3_31_0.val, cA3_3_31_0.val, cA4_3_31_0.val, cA5_3_31_0.val, cA6_3_31_0.val, cA7_3_31_0.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_31_0 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_31 (by decide) (by decide) specL30 valid_L30 30 (indFn ind_31_0) (by decide +kernel)
    cA1_3_31_0 cA2_3_31_0 cA3_3_31_0 cA4_3_31_0 cA5_3_31_0 cA6_3_31_0 cA7_3_31_0
    rowsL30 [338436032, 333908200, 341037842, 315509054, 418550960, 419906531, 379536133, 313074821] tw_3_31_0 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_31_3 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_31 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_31_3) (by decide +kernel)
    rowsL6 [90108311, 102932871, 99637355, 156623049, 142362000, 87932176, 89724923, 111877685] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_93_0 : CacheVal (buildOrbitInputSM 3 93 8 h_3_93.word specL30 (indFn ind_93_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_93_0 : CacheVal (towerA2SM specL30 3 cA1_3_93_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_93_0 : CacheVal (towerA3SM specL30 3 cA1_3_93_0.val cA2_3_93_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_93_0 : CacheVal (towerA4 specL30 3 cA2_3_93_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_93_0 : CacheVal (towerA5 specL30 3 cA2_3_93_0.val cA3_3_93_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_93_0 : CacheVal (towerA6 specL30 3 cA3_3_93_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_93_0 : CacheVal (towerA7 specL30 3 cA3_3_93_0.val cA4_3_93_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_93_0 : Tower7SM := ⟨cA1_3_93_0.val, cA2_3_93_0.val, cA3_3_93_0.val, cA4_3_93_0.val, cA5_3_93_0.val, cA6_3_93_0.val, cA7_3_93_0.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_93_0 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_93 (by decide) (by decide) specL30 valid_L30 30 (indFn ind_93_0) (by decide +kernel)
    cA1_3_93_0 cA2_3_93_0 cA3_3_93_0 cA4_3_93_0 cA5_3_93_0 cA6_3_93_0 cA7_3_93_0
    rowsL30 [268591165, 254472913, 320156573, 283778441, 271617019, 238424044, 325158677, 326607368] tw_3_93_0 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_93_2 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_93 (by decide) (by decide) specL10 valid_L10 10 (indFn ind_93_2) (by decide +kernel)
    rowsL10 [258160155, 232582222, 232165460, 228959604, 200032006, 251690290, 237306957, 190373947] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_93_3 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_93 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_93_3) (by decide +kernel)
    rowsL6 [127630234, 130332292, 135481890, 159366031, 121148839, 131453236, 100853799, 81036220] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_93_6 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_93 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_93_6) (by decide +kernel)
    rowsL2 [77508706, 69611002, 80446580, 85870240, 72071670, 99098372, 104966790, 94709693] (by decide +kernel)
end Task4791Bundle
