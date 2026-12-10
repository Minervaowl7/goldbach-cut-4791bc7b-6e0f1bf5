import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root08
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_2_49_1 : CacheVal (buildOrbitInputSM 2 49 8 h_2_49.word specL21 (indFn ind_49_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_2_49_1 : CacheVal (towerA2SM specL21 2 cA1_2_49_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_2_49_1 : CacheVal (towerA3SM specL21 2 cA1_2_49_1.val cA2_2_49_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_2_49_1 : CacheVal (towerA4 specL21 2 cA2_2_49_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_2_49_1 : CacheVal (towerA5 specL21 2 cA2_2_49_1.val cA3_2_49_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_2_49_1 : CacheVal (towerA6 specL21 2 cA3_2_49_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_2_49_1 : CacheVal (towerA7 specL21 2 cA3_2_49_1.val cA4_2_49_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_2_49_1 : Tower7SM := ⟨cA1_2_49_1.val, cA2_2_49_1.val, cA3_2_49_1.val, cA4_2_49_1.val, cA5_2_49_1.val, cA6_2_49_1.val, cA7_2_49_1.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_49_1 : EnvOrbit 2 :=
  mkEnvOrbitUniformFromTwMod h_2_49 (by decide) (by decide) specL21 valid_L21 21 (indFn ind_49_1) (by decide +kernel)
    cA1_2_49_1 cA2_2_49_1 cA3_2_49_1 cA4_2_49_1 cA5_2_49_1 cA6_2_49_1 cA7_2_49_1
    rowsL21 [722617455, 646623279, 644950983, 629451775, 701006846, 744583326, 758289854, 718053210] tw_2_49_1 rfl (by decide +kernel)
end Task4791Bundle
