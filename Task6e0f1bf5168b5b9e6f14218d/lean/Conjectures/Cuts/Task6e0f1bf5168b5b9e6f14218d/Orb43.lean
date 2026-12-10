import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDRows
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div02
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div10
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root13
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root17
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_9_1 : EnvOrbit 1 :=
  mkEnvOrbitUniformMod h_1_9 (by decide) (by decide) specL3 valid_L3 3 (indFn ind_9_1) (by decide +kernel)
    rowsL3 [345537212, 264662489, 233758448, 215235226, 222340418, 318422321, 273111604, 260980738] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_105_4 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_105 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_105_4) (by decide +kernel)
    rowsL6 [335230389, 391789414, 345563859, 365219179, 458331167, 393565545, 319025704, 154316389] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_31_1 : CacheVal (buildOrbitInputSM 3 31 16 h_3_31.word specL15 (indFn ind_31_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_31_1 : CacheVal (towerA2SM specL15 3 cA1_3_31_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_31_1 : CacheVal (towerA3SM specL15 3 cA1_3_31_1.val cA2_3_31_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_31_1 : CacheVal (towerA4 specL15 3 cA2_3_31_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_31_1 : CacheVal (towerA5 specL15 3 cA2_3_31_1.val cA3_3_31_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_31_1 : CacheVal (towerA6 specL15 3 cA3_3_31_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_31_1 : CacheVal (towerA7 specL15 3 cA3_3_31_1.val cA4_3_31_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_31_1 : Tower7SM := ⟨cA1_3_31_1.val, cA2_3_31_1.val, cA3_3_31_1.val, cA4_3_31_1.val, cA5_3_31_1.val, cA6_3_31_1.val, cA7_3_31_1.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_31_1 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_31 (by decide) (by decide) specL15 valid_L15 15 (indFn ind_31_1) (by decide +kernel)
    cA1_3_31_1 cA2_3_31_1 cA3_3_31_1 cA4_3_31_1 cA5_3_31_1 cA6_3_31_1 cA7_3_31_1
    rowsL15 [254392621, 243650834, 196215781, 245576458, 297824501, 320792016, 311145330, 266635782] tw_3_31_1 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_31_5 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_31 (by decide) (by decide) specL3 valid_L3 3 (indFn ind_31_5) (by decide +kernel)
    rowsL3 [94918592, 125950191, 91837495, 87728196, 72484170, 72179358, 107428345, 97027647] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_93_1 : CacheVal (buildOrbitInputSM 3 93 8 h_3_93.word specL30 (indFn ind_93_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_93_1 : CacheVal (towerA2SM specL30 3 cA1_3_93_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_93_1 : CacheVal (towerA3SM specL30 3 cA1_3_93_1.val cA2_3_93_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_93_1 : CacheVal (towerA4 specL30 3 cA2_3_93_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_93_1 : CacheVal (towerA5 specL30 3 cA2_3_93_1.val cA3_3_93_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_93_1 : CacheVal (towerA6 specL30 3 cA3_3_93_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_93_1 : CacheVal (towerA7 specL30 3 cA3_3_93_1.val cA4_3_93_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_93_1 : Tower7SM := ⟨cA1_3_93_1.val, cA2_3_93_1.val, cA3_3_93_1.val, cA4_3_93_1.val, cA5_3_93_1.val, cA6_3_93_1.val, cA7_3_93_1.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_93_1 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_93 (by decide) (by decide) specL30 valid_L30 30 (indFn ind_93_1) (by decide +kernel)
    cA1_3_93_1 cA2_3_93_1 cA3_3_93_1 cA4_3_93_1 cA5_3_93_1 cA6_3_93_1 cA7_3_93_1
    rowsL30 [387450968, 331165184, 286291731, 330161275, 406316000, 417051152, 370790620, 318648928] tw_3_93_1 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_93_4 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_93 (by decide) (by decide) specL10 valid_L10 10 (indFn ind_93_4) (by decide +kernel)
    rowsL10 [246396211, 211121157, 227405676, 209242268, 189853656, 201393699, 217369370, 290064175] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_93_5 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_93 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_93_5) (by decide +kernel)
    rowsL6 [131640324, 104031988, 82275796, 121231168, 135878305, 160611932, 164196304, 152377619] (by decide +kernel)
end Task4791Bundle
