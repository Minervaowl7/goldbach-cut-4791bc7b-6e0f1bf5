import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div03
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div04
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div05
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div06
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root15
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDPrim

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_0_9_1 : CacheVal (buildOrbitInputSM 0 9 8 hist524_9.word specL3 (indFn ind_9_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_0_9_1 : CacheVal (towerA2SM specL3 0 cA1_0_9_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_0_9_1 : CacheVal (towerA3SM specL3 0 cA1_0_9_1.val cA2_0_9_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_0_9_1 : CacheVal (towerA4 specL3 0 cA2_0_9_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_0_9_1 : CacheVal (towerA5 specL3 0 cA2_0_9_1.val cA3_0_9_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_0_9_1 : CacheVal (towerA6 specL3 0 cA3_0_9_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_0_9_1 : CacheVal (towerA7 specL3 0 cA3_0_9_1.val cA4_0_9_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_0_9_1 : CacheVal (buildTower7SM specL3 0 cA1_0_9_1.val) := mkTower7SMC cA1_0_9_1 cA2_0_9_1 cA3_0_9_1 cA4_0_9_1 cA5_0_9_1 cA6_0_9_1 cA7_0_9_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR0_0_9_1 : CacheVal (quadAtSM 0 cTw_0_9_1.val 0) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cR1_0_9_1 : CacheVal (quadAtSM 0 cTw_0_9_1.val 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_0_9_1 : CacheVal (computeOrbitQuads 0 9 8 hist524_9.word specL3 (indFn ind_9_1)) :=
  mkQuadsSMFrom (by decide) valid_L3 cA1_0_9_1 cTw_0_9_1
    [cR0_0_9_1.val, cR1_0_9_1.val] (by
      change _ = [quadAtSM 0 cTw_0_9_1.val 0, quadAtSM 0 cTw_0_9_1.val 1]
      rw [cR0_0_9_1.eq, cR1_0_9_1.eq])
noncomputable def dirOrb_0_9_1 : DirectOrbit 0 :=
  mkDirectOrbitC hist524_9 (by decide) (by decide) specL3 valid_L3 3 (indFn ind_9_1) (by decide +kernel) cQ_0_9_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_5_0 : EnvOrbit 1 :=
  mkEnvOrbitUniformMod h_1_5 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_5_0) (by decide +kernel)
    rowsL4 [187601233, 232903838, 260110242, 191725213, 303645519, 191828504, 292917423, 224553579] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_11_2 : EnvOrbit 1 :=
  mkEnvOrbitUniformMod h_1_11 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_11_2) (by decide +kernel)
    rowsL2 [144147439, 230603831, 156234148, 206377457, 220563887, 225472157, 226246807, 170889183] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_5_1 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_5 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_5_1) (by decide +kernel)
    rowsL2 [73840322, 70572424, 82746281, 63383311, 62060900, 103504353, 71691334, 91849050] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_2_13_0 : CacheVal (buildOrbitInputSM 2 13 16 h_2_13.word specL12 (indFn ind_13_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_13_0 : CacheVal (towerA2SM specL12 2 cA1_2_13_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_13_0 : CacheVal (towerA3SM specL12 2 cA1_2_13_0.val cA2_2_13_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_13_0 : CacheVal (towerA4 specL12 2 cA2_2_13_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_13_0 : CacheVal (towerA5 specL12 2 cA2_2_13_0.val cA3_2_13_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_13_0 : CacheVal (towerA6 specL12 2 cA3_2_13_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_13_0 : CacheVal (towerA7 specL12 2 cA3_2_13_0.val cA4_2_13_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_13_0 : Tower7SM := ⟨cA1_2_13_0.val, cA2_2_13_0.val, cA3_2_13_0.val, cA4_2_13_0.val, cA5_2_13_0.val, cA6_2_13_0.val, cA7_2_13_0.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_13_0 : EnvOrbit 2 :=
  mkEnvOrbitFromTwMod h_2_13 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_13_0) (by decide +kernel)
    cA1_2_13_0 cA2_2_13_0 cA3_2_13_0 cA4_2_13_0 cA5_2_13_0 cA6_2_13_0 cA7_2_13_0
    rowsL12 [[261759876, 147469690, 233945945, 200675446, 159547781, 228148702, 258452517, 286310741], [210883916, 201383584, 176628770, 301744823, 300374280, 285676090, 139086614, 179994198], [159928363, 156294034, 195130455, 256723750, 271117910, 320322313, 160221234, 226657640], [248415279, 353294653, 227947700, 166791126, 214860290, 240648787, 238366380, 211892004], [262157962, 201459584, 190840125, 217900950, 268168508, 214063846, 233313104, 162949443], [231105693, 252502684, 156399901, 276189021, 258795947, 282771071, 187853402, 137934374]] tw_2_13_0 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_21_0 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_21 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_21_0) (by decide +kernel)
    rowsL6 [133375894, 154323301, 132094463, 135289101, 186987381, 164367030, 200190722, 174117555] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_21_2 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_21 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_21_2) (by decide +kernel)
    rowsL2 [98817863, 94914601, 53814480, 80981069, 137505608, 121225222, 81734612, 80131706] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_77_6 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_77 (by decide) (by decide) specL10 valid_L10 10 (indFn ind_77_6) (by decide +kernel)
    rowsL10 [200994818, 151443070, 213228989, 211298864, 144413754, 163410517, 157118046, 171418396] (by decide +kernel)
end Task4791Bundle
