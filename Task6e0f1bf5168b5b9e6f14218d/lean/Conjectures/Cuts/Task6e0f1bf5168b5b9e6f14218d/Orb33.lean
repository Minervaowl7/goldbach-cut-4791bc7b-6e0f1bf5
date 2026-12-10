import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDRows
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root01
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root07
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root08
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root17
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_0_15_1 : EnvOrbit 0 :=
  mkEnvOrbitUniformMod h_0_15 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_15_1) (by decide +kernel)
    rowsL2 [386086655, 515468060, 397407850, 323081762, 283493062, 378055846, 392398063, 383753938] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_2_39_0 : CacheVal (buildOrbitInputSM 2 39 8 h_2_39.word specL12 (indFn ind_39_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_39_0 : CacheVal (towerA2SM specL12 2 cA1_2_39_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_39_0 : CacheVal (towerA3SM specL12 2 cA1_2_39_0.val cA2_2_39_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_39_0 : CacheVal (towerA4 specL12 2 cA2_2_39_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_39_0 : CacheVal (towerA5 specL12 2 cA2_2_39_0.val cA3_2_39_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_39_0 : CacheVal (towerA6 specL12 2 cA3_2_39_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_39_0 : CacheVal (towerA7 specL12 2 cA3_2_39_0.val cA4_2_39_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_39_0 : Tower7SM := ⟨cA1_2_39_0.val, cA2_2_39_0.val, cA3_2_39_0.val, cA4_2_39_0.val, cA5_2_39_0.val, cA6_2_39_0.val, cA7_2_39_0.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_39_0 : EnvOrbit 2 :=
  mkEnvOrbitFromTwMod h_2_39 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_39_0) (by decide +kernel)
    cA1_2_39_0 cA2_2_39_0 cA3_2_39_0 cA4_2_39_0 cA5_2_39_0 cA6_2_39_0 cA7_2_39_0
    rowsL12 [[272245140, 272297559, 169927521, 285948042, 236213801, 308205616, 322201970, 281610848], [150484906, 272661660, 232200137, 266607405, 176840780, 172699115, 268529829, 268948316], [233756028, 292491115, 211526347, 208204584, 182273300, 162902507, 166265529, 282059338], [137313659, 177026041, 272406436, 289899069, 170544013, 206750163, 186677152, 211771728], [299213109, 358088344, 233876752, 191869761, 181510383, 347220297, 355707557, 194521753], [121814958, 273885828, 170785363, 177433319, 195406848, 137220514, 369996119, 324383414]] tw_2_39_0 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_39_1 : EnvOrbit 2 :=
  mkEnvOrbitMod h_2_39 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_39_1) (by decide +kernel)
    rowsL6 [[231700916, 149790848, 112933247, 173449331, 181439659, 123635187, 140956063, 160319071], [170969701, 172014487, 146322880, 120261706, 128951717, 215388651, 232631414, 246946452], [231850083, 251731140, 138058817, 184105989, 143981326, 163037223, 211064135, 219724404]] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_2_49_2 : CacheVal (buildOrbitInputSM 2 49 8 h_2_49.word specL14 (indFn ind_49_2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_49_2 : CacheVal (towerA2SM specL14 2 cA1_2_49_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_49_2 : CacheVal (towerA3SM specL14 2 cA1_2_49_2.val cA2_2_49_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_49_2 : CacheVal (towerA4 specL14 2 cA2_2_49_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_49_2 : CacheVal (towerA5 specL14 2 cA2_2_49_2.val cA3_2_49_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_49_2 : CacheVal (towerA6 specL14 2 cA3_2_49_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_49_2 : CacheVal (towerA7 specL14 2 cA3_2_49_2.val cA4_2_49_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_49_2 : Tower7SM := ⟨cA1_2_49_2.val, cA2_2_49_2.val, cA3_2_49_2.val, cA4_2_49_2.val, cA5_2_49_2.val, cA6_2_49_2.val, cA7_2_49_2.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_49_2 : EnvOrbit 2 :=
  mkEnvOrbitUniformFromTwMod h_2_49 (by decide) (by decide) specL14 valid_L14 14 (indFn ind_49_2) (by decide +kernel)
    cA1_2_49_2 cA2_2_49_2 cA3_2_49_2 cA4_2_49_2 cA5_2_49_2 cA6_2_49_2 cA7_2_49_2
    rowsL14 [612273138, 717141206, 661423884, 695539684, 532127193, 437983581, 594762114, 580641070] tw_2_49_2 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_6 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_91 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_91_6) (by decide +kernel)
    rowsL6 [125848538, 144932461, 81416690, 99132615, 94686615, 149119617, 140769595, 107994897] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_16 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_91 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_91_16) (by decide +kernel)
    rowsL12 [169943991, 213039155, 212018999, 232262410, 179740989, 158699070, 235963122, 143376948] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_91_17 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_91 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_91_17) (by decide +kernel)
    rowsL6 [101389908, 126078267, 136758459, 129249242, 111464253, 130093280, 125311214, 132844295] (by decide +kernel)
end Task4791Bundle
