import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root08
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_2_49_0 : CacheVal (buildOrbitInputSM 2 49 8 h_2_49.word specL42 (indFn ind_49_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_49_0 : CacheVal (towerA2SM specL42 2 cA1_2_49_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_49_0 : CacheVal (towerA3SM specL42 2 cA1_2_49_0.val cA2_2_49_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_49_0 : CacheVal (towerA4 specL42 2 cA2_2_49_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_49_0 : CacheVal (towerA5 specL42 2 cA2_2_49_0.val cA3_2_49_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_49_0 : CacheVal (towerA6 specL42 2 cA3_2_49_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_49_0 : CacheVal (towerA7 specL42 2 cA3_2_49_0.val cA4_2_49_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_49_0 : Tower7SM := ⟨cA1_2_49_0.val, cA2_2_49_0.val, cA3_2_49_0.val, cA4_2_49_0.val, cA5_2_49_0.val, cA6_2_49_0.val, cA7_2_49_0.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_49_0 : EnvOrbit 2 :=
  mkEnvOrbitUniformFromTwMod h_2_49 (by decide) (by decide) specL42 valid_L42 42 (indFn ind_49_0) (by decide +kernel)
    cA1_2_49_0 cA2_2_49_0 cA3_2_49_0 cA4_2_49_0 cA5_2_49_0 cA6_2_49_0 cA7_2_49_0
    rowsL42 [840456309, 575877653, 751493509, 790698706, 834381046, 854384483, 965495192, 1059115614] tw_2_49_0 rfl (by decide +kernel)
end Task4791Bundle
