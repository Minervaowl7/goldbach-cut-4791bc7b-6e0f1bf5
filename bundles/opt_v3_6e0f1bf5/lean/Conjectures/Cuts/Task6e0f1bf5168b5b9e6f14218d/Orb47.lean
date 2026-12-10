import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDRows
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div05
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Div08
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root05
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root07
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root15
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root18
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_45_1 : EnvOrbit 1 :=
  mkEnvOrbitUniformMod h_1_45 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_45_1) (by decide +kernel)
    rowsL6 [470171289, 420942923, 359255136, 320963150, 580048483, 610568142, 349391931, 365281520] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_7_0 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_7 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_7_0) (by decide +kernel)
    rowsL6 [156969426, 136534620, 121638035, 112647089, 177044582, 122376032, 151359713, 160794208] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_39_2 : EnvOrbit 2 :=
  mkEnvOrbitMod h_2_39 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_39_2) (by decide +kernel)
    rowsL4 [[131278696, 101064469, 129880349, 172724665, 255189336, 277145919, 135034882, 117706931], [224382168, 129385198, 102571492, 179344300, 126726373, 190226822, 173846674, 217756035]] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_7_0 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_7 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_7_0) (by decide +kernel)
    rowsL6 [80693053, 74974221, 60515565, 66812013, 97742179, 64736817, 83469526, 84860705] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_7_1 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_7 (by decide) (by decide) specL3 valid_L3 3 (indFn ind_7_1) (by decide +kernel)
    rowsL3 [69262633, 52595421, 76920333, 85536911, 71286053, 80305191, 69163078, 71255367] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_77_4 : CacheVal (buildOrbitInputSM 3 77 8 h_3_77.word specL15 (indFn ind_77_4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_77_4 : CacheVal (towerA2SM specL15 3 cA1_3_77_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_77_4 : CacheVal (towerA3SM specL15 3 cA1_3_77_4.val cA2_3_77_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_77_4 : CacheVal (towerA4 specL15 3 cA2_3_77_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_77_4 : CacheVal (towerA5 specL15 3 cA2_3_77_4.val cA3_3_77_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_77_4 : CacheVal (towerA6 specL15 3 cA3_3_77_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_77_4 : CacheVal (towerA7 specL15 3 cA3_3_77_4.val cA4_3_77_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_77_4 : Tower7SM := ⟨cA1_3_77_4.val, cA2_3_77_4.val, cA3_3_77_4.val, cA4_3_77_4.val, cA5_3_77_4.val, cA6_3_77_4.val, cA7_3_77_4.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_77_4 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_77 (by decide) (by decide) specL15 valid_L15 15 (indFn ind_77_4) (by decide +kernel)
    cA1_3_77_4 cA2_3_77_4 cA3_3_77_4 cA4_3_77_4 cA5_3_77_4 cA6_3_77_4 cA7_3_77_4
    rowsL15 [267477856, 289563040, 263966348, 261932536, 247454921, 265278293, 306431335, 414098815] tw_3_77_4 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_99_4 : CacheVal (buildOrbitInputSM 3 99 8 h_3_99.word specL15 (indFn ind_99_4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_99_4 : CacheVal (towerA2SM specL15 3 cA1_3_99_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_99_4 : CacheVal (towerA3SM specL15 3 cA1_3_99_4.val cA2_3_99_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_99_4 : CacheVal (towerA4 specL15 3 cA2_3_99_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_99_4 : CacheVal (towerA5 specL15 3 cA2_3_99_4.val cA3_3_99_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_99_4 : CacheVal (towerA6 specL15 3 cA3_3_99_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_99_4 : CacheVal (towerA7 specL15 3 cA3_3_99_4.val cA4_3_99_4.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_99_4 : Tower7SM := ⟨cA1_3_99_4.val, cA2_3_99_4.val, cA3_3_99_4.val, cA4_3_99_4.val, cA5_3_99_4.val, cA6_3_99_4.val, cA7_3_99_4.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_99_4 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_99 (by decide) (by decide) specL15 valid_L15 15 (indFn ind_99_4) (by decide +kernel)
    cA1_3_99_4 cA2_3_99_4 cA3_3_99_4 cA4_3_99_4 cA5_3_99_4 cA6_3_99_4 cA7_3_99_4
    rowsL15 [307604937, 301361338, 322780603, 273433447, 366513617, 377873313, 359164122, 284805314] tw_3_99_4 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_99_5 : EnvOrbit 3 :=
  mkEnvOrbitUniformMod h_3_99 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_99_5) (by decide +kernel)
    rowsL6 [130148273, 139876447, 152977415, 142990959, 115232882, 180533518, 172906174, 165565540] (by decide +kernel)
end Task4791Bundle
