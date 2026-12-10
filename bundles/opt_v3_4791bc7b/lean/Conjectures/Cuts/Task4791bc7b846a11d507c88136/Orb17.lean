import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div07
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_23_0 : CacheVal (buildOrbitInputSM 3 23 16 h_3_23.word specL22 (indFn ind_23_0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_23_0 : CacheVal (towerA2SM specL22 3 cA1_3_23_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_23_0 : CacheVal (towerA3SM specL22 3 cA1_3_23_0.val cA2_3_23_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_23_0 : CacheVal (towerA4 specL22 3 cA2_3_23_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_23_0 : CacheVal (towerA5 specL22 3 cA2_3_23_0.val cA3_3_23_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_23_0 : CacheVal (towerA6 specL22 3 cA3_3_23_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_23_0 : CacheVal (towerA7 specL22 3 cA3_3_23_0.val cA4_3_23_0.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_23_0 : CacheVal (buildTower7SM specL22 3 cA1_3_23_0.val) := mkTower7SMC cA1_3_23_0 cA2_3_23_0 cA3_3_23_0 cA4_3_23_0 cA5_3_23_0 cA6_3_23_0 cA7_3_23_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3_23_0 : CacheVal (quadPairSM 3 cTw_3_23_0.val 0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP1_3_23_0 : CacheVal (quadPairSM 3 cTw_3_23_0.val 2 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP2_3_23_0 : CacheVal (quadPairSM 3 cTw_3_23_0.val 4 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP3_3_23_0 : CacheVal (quadPairSM 3 cTw_3_23_0.val 6 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP4_3_23_0 : CacheVal (quadPairSM 3 cTw_3_23_0.val 8 9) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_23_0 : CacheVal (computeOrbitQuads 3 23 16 h_3_23.word specL22 (indFn ind_23_0)) :=
  mkQuadsSMFrom (by decide) valid_L22 cA1_3_23_0 cTw_3_23_0
    [cP0_3_23_0.val.1, cP0_3_23_0.val.2, cP1_3_23_0.val.1, cP1_3_23_0.val.2, cP2_3_23_0.val.1, cP2_3_23_0.val.2, cP3_3_23_0.val.1, cP3_3_23_0.val.2, cP4_3_23_0.val.1, cP4_3_23_0.val.2] (by
      have h0 : cP0_3_23_0.val = (quadAtSM 3 cTw_3_23_0.val 0, quadAtSM 3 cTw_3_23_0.val 1) := cP0_3_23_0.eq.trans (quadPairSM_eq ..)
      have h1 : cP1_3_23_0.val = (quadAtSM 3 cTw_3_23_0.val 2, quadAtSM 3 cTw_3_23_0.val 3) := cP1_3_23_0.eq.trans (quadPairSM_eq ..)
      have h2 : cP2_3_23_0.val = (quadAtSM 3 cTw_3_23_0.val 4, quadAtSM 3 cTw_3_23_0.val 5) := cP2_3_23_0.eq.trans (quadPairSM_eq ..)
      have h3 : cP3_3_23_0.val = (quadAtSM 3 cTw_3_23_0.val 6, quadAtSM 3 cTw_3_23_0.val 7) := cP3_3_23_0.eq.trans (quadPairSM_eq ..)
      have h4 : cP4_3_23_0.val = (quadAtSM 3 cTw_3_23_0.val 8, quadAtSM 3 cTw_3_23_0.val 9) := cP4_3_23_0.eq.trans (quadPairSM_eq ..)
      change _ = [quadAtSM 3 cTw_3_23_0.val 0, quadAtSM 3 cTw_3_23_0.val 1, quadAtSM 3 cTw_3_23_0.val 2, quadAtSM 3 cTw_3_23_0.val 3, quadAtSM 3 cTw_3_23_0.val 4, quadAtSM 3 cTw_3_23_0.val 5, quadAtSM 3 cTw_3_23_0.val 6, quadAtSM 3 cTw_3_23_0.val 7, quadAtSM 3 cTw_3_23_0.val 8, quadAtSM 3 cTw_3_23_0.val 9]
      rw [h0, h1, h2, h3, h4])
noncomputable def dirOrb_3_23_0 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_23 (by decide) (by decide) specL22 valid_L22 22 (indFn ind_23_0) (by decide +kernel) cQ_3_23_0
end Task4791Bundle
