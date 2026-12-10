import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div07
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_23_1 : CacheVal (buildOrbitInputSM 3 23 16 h_3_23.word specL11 (indFn ind_23_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_23_1 : CacheVal (towerA2SM specL11 3 cA1_3_23_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_23_1 : CacheVal (towerA3SM specL11 3 cA1_3_23_1.val cA2_3_23_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_23_1 : CacheVal (towerA4 specL11 3 cA2_3_23_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_23_1 : CacheVal (towerA5 specL11 3 cA2_3_23_1.val cA3_3_23_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_23_1 : CacheVal (towerA6 specL11 3 cA3_3_23_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_23_1 : CacheVal (towerA7 specL11 3 cA3_3_23_1.val cA4_3_23_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_23_1 : CacheVal (buildTower7SM specL11 3 cA1_3_23_1.val) := mkTower7SMC cA1_3_23_1 cA2_3_23_1 cA3_3_23_1 cA4_3_23_1 cA5_3_23_1 cA6_3_23_1 cA7_3_23_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3_23_1 : CacheVal (quadPairSM 3 cTw_3_23_1.val 0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP1_3_23_1 : CacheVal (quadPairSM 3 cTw_3_23_1.val 2 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP2_3_23_1 : CacheVal (quadPairSM 3 cTw_3_23_1.val 4 5) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP3_3_23_1 : CacheVal (quadPairSM 3 cTw_3_23_1.val 6 7) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP4_3_23_1 : CacheVal (quadPairSM 3 cTw_3_23_1.val 8 9) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_23_1 : CacheVal (computeOrbitQuads 3 23 16 h_3_23.word specL11 (indFn ind_23_1)) :=
  mkQuadsSMFrom (by decide) valid_L11 cA1_3_23_1 cTw_3_23_1
    [cP0_3_23_1.val.1, cP0_3_23_1.val.2, cP1_3_23_1.val.1, cP1_3_23_1.val.2, cP2_3_23_1.val.1, cP2_3_23_1.val.2, cP3_3_23_1.val.1, cP3_3_23_1.val.2, cP4_3_23_1.val.1, cP4_3_23_1.val.2] (by
      have h0 : cP0_3_23_1.val = (quadAtSM 3 cTw_3_23_1.val 0, quadAtSM 3 cTw_3_23_1.val 1) := cP0_3_23_1.eq.trans (quadPairSM_eq ..)
      have h1 : cP1_3_23_1.val = (quadAtSM 3 cTw_3_23_1.val 2, quadAtSM 3 cTw_3_23_1.val 3) := cP1_3_23_1.eq.trans (quadPairSM_eq ..)
      have h2 : cP2_3_23_1.val = (quadAtSM 3 cTw_3_23_1.val 4, quadAtSM 3 cTw_3_23_1.val 5) := cP2_3_23_1.eq.trans (quadPairSM_eq ..)
      have h3 : cP3_3_23_1.val = (quadAtSM 3 cTw_3_23_1.val 6, quadAtSM 3 cTw_3_23_1.val 7) := cP3_3_23_1.eq.trans (quadPairSM_eq ..)
      have h4 : cP4_3_23_1.val = (quadAtSM 3 cTw_3_23_1.val 8, quadAtSM 3 cTw_3_23_1.val 9) := cP4_3_23_1.eq.trans (quadPairSM_eq ..)
      change _ = [quadAtSM 3 cTw_3_23_1.val 0, quadAtSM 3 cTw_3_23_1.val 1, quadAtSM 3 cTw_3_23_1.val 2, quadAtSM 3 cTw_3_23_1.val 3, quadAtSM 3 cTw_3_23_1.val 4, quadAtSM 3 cTw_3_23_1.val 5, quadAtSM 3 cTw_3_23_1.val 6, quadAtSM 3 cTw_3_23_1.val 7, quadAtSM 3 cTw_3_23_1.val 8, quadAtSM 3 cTw_3_23_1.val 9]
      rw [h0, h1, h2, h3, h4])
noncomputable def dirOrb_3_23_1 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_23 (by decide) (by decide) specL11 valid_L11 11 (indFn ind_23_1) (by decide +kernel) cQ_3_23_1
end Task4791Bundle
