import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDRows
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div02
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div03
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root15
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root18
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_1_3_0 : CacheVal (buildOrbitInputSM 1 3 16 h_1_3.word specL2 (indFn ind_3_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_3_0 : CacheVal (towerA2SM specL2 1 cA1_1_3_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_3_0 : CacheVal (towerA3SM specL2 1 cA1_1_3_0.val cA2_1_3_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_3_0 : CacheVal (towerA4 specL2 1 cA2_1_3_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_3_0 : CacheVal (towerA5 specL2 1 cA2_1_3_0.val cA3_1_3_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_3_0 : CacheVal (towerA6 specL2 1 cA3_1_3_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_3_0 : CacheVal (towerA7 specL2 1 cA3_1_3_0.val cA4_1_3_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_1_3_0 : CacheVal (buildTower7SM specL2 1 cA1_1_3_0.val) := mkTower7SMC cA1_1_3_0 cA2_1_3_0 cA3_1_3_0 cA4_1_3_0 cA5_1_3_0 cA6_1_3_0 cA7_1_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR0_1_3_0 : CacheVal (quadAtSM 1 cTw_1_3_0.val 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_1_3_0 : CacheVal (computeOrbitQuads 1 3 16 h_1_3.word specL2 (indFn ind_3_0)) :=
  mkQuadsSMFrom (by decide) valid_L2 cA1_1_3_0 cTw_1_3_0
    [cR0_1_3_0.val] (by
      change _ = [quadAtSM 1 cTw_1_3_0.val 0]
      rw [cR0_1_3_0.eq])
noncomputable def dirOrb_1_3_0 : DirectOrbit 1 :=
  mkDirectOrbitC h_1_3 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_3_0) (by decide +kernel) cQ_1_3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_3_0 : EnvOrbit 1 :=
  mkEnvOrbitUniformOfDirect (by decide) dirOrb_1_3_0 rowsL2 [121883306, 102296490, 89669711, 125462895, 106844985, 161852950, 125856883, 135823044] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_15_0 : EnvOrbit 1 :=
  mkEnvOrbitUniformMod h_1_15 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_15_0) (by decide +kernel)
    rowsL4 [338628361, 270855105, 225821897, 310219602, 236840657, 375074351, 292589081, 250419464] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_15_1 : EnvOrbit 1 :=
  mkEnvOrbitUniformMod h_1_15 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_15_1) (by decide +kernel)
    rowsL2 [203848956, 257302285, 202561629, 169010626, 156108539, 202506898, 204187050, 151332498] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_77_0 : CacheVal (buildOrbitInputSM 3 77 8 h_3_77.word specL30 (indFn ind_77_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_77_0 : CacheVal (towerA2SM specL30 3 cA1_3_77_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_77_0 : CacheVal (towerA3SM specL30 3 cA1_3_77_0.val cA2_3_77_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_77_0 : CacheVal (towerA4 specL30 3 cA2_3_77_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_77_0 : CacheVal (towerA5 specL30 3 cA2_3_77_0.val cA3_3_77_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_77_0 : CacheVal (towerA6 specL30 3 cA3_3_77_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_77_0 : CacheVal (towerA7 specL30 3 cA3_3_77_0.val cA4_3_77_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_77_0 : Tower7SM := ⟨cA1_3_77_0.val, cA2_3_77_0.val, cA3_3_77_0.val, cA4_3_77_0.val, cA5_3_77_0.val, cA6_3_77_0.val, cA7_3_77_0.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_77_0 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_77 (by decide) (by decide) specL30 valid_L30 30 (indFn ind_77_0) (by decide +kernel)
    cA1_3_77_0 cA2_3_77_0 cA3_3_77_0 cA4_3_77_0 cA5_3_77_0 cA6_3_77_0 cA7_3_77_0
    rowsL30 [314708996, 271425644, 270108267, 293859990, 295520502, 313022093, 315307562, 299642978] tw_3_77_0 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_95_2 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_95 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_95_2) (by decide +kernel)
    rowsL12 [188678509, 175649653, 161482969, 181275115, 166436911, 215939960, 186267655, 185985590] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_95_7 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_95 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_95_7) (by decide +kernel)
    rowsL6 [153801495, 213281163, 198639829, 154758587, 174636837, 182847649, 166738841, 120416874] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_99_0 : CacheVal (buildOrbitInputSM 3 99 8 h_3_99.word specL30 (indFn ind_99_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_99_0 : CacheVal (towerA2SM specL30 3 cA1_3_99_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_99_0 : CacheVal (towerA3SM specL30 3 cA1_3_99_0.val cA2_3_99_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_99_0 : CacheVal (towerA4 specL30 3 cA2_3_99_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_99_0 : CacheVal (towerA5 specL30 3 cA2_3_99_0.val cA3_3_99_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_99_0 : CacheVal (towerA6 specL30 3 cA3_3_99_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_99_0 : CacheVal (towerA7 specL30 3 cA3_3_99_0.val cA4_3_99_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_99_0 : Tower7SM := ⟨cA1_3_99_0.val, cA2_3_99_0.val, cA3_3_99_0.val, cA4_3_99_0.val, cA5_3_99_0.val, cA6_3_99_0.val, cA7_3_99_0.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_99_0 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_99 (by decide) (by decide) specL30 valid_L30 30 (indFn ind_99_0) (by decide +kernel)
    cA1_3_99_0 cA2_3_99_0 cA3_3_99_0 cA4_3_99_0 cA5_3_99_0 cA6_3_99_0 cA7_3_99_0
    rowsL30 [380496084, 357434977, 263286500, 266459590, 297857481, 342971560, 337386152, 304777913] tw_3_99_0 rfl (by decide +kernel)
end Task4791Bundle
