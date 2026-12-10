import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDRows
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Div06
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root06
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root12
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root14
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root16
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Specs Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_1_75_1 : CacheVal (buildOrbitInputRowsSM 1 75 8 h_1_75.rows specL10 (indFn ind_75_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_1_75_1 : CacheVal (towerA2SM specL10 1 cA1_1_75_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_1_75_1 : CacheVal (towerA3SM specL10 1 cA1_1_75_1.val cA2_1_75_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_1_75_1 : CacheVal (towerA4 specL10 1 cA2_1_75_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_1_75_1 : CacheVal (towerA5 specL10 1 cA2_1_75_1.val cA3_1_75_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_1_75_1 : CacheVal (towerA6 specL10 1 cA3_1_75_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_1_75_1 : CacheVal (towerA7 specL10 1 cA3_1_75_1.val cA4_1_75_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_1_75_1 : Tower7SM := ⟨cA1_1_75_1.val, cA2_1_75_1.val, cA3_1_75_1.val, cA4_1_75_1.val, cA5_1_75_1.val, cA6_1_75_1.val, cA7_1_75_1.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_1_75_1 : EnvOrbit 1 :=
  mkEnvOrbitUniformFromTwRowsMod h_1_75 (by decide) (by decide) specL10 valid_L10 10 (indFn ind_75_1) (by decide +kernel)
    cA1_1_75_1 cA2_1_75_1 cA3_1_75_1 cA4_1_75_1 cA5_1_75_1 cA6_1_75_1 cA7_1_75_1
    rowsL10 [759339785, 928020072, 950019580, 1300290530, 1149172690, 877154739, 856037315, 835645358] tw_1_75_1 rfl (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_15_0 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_15 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_15_0) (by decide +kernel)
    rowsL4 [173656580, 139000431, 127179314, 158031834, 123852300, 197238232, 157717913, 142937985] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_15_1 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_15 (by decide) (by decide) specL2 valid_L2 2 (indFn ind_15_1) (by decide +kernel)
    rowsL2 [104638302, 136090333, 104243306, 92221357, 84602069, 108520329, 103234816, 73684398] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_2_63_4 : EnvOrbit 2 :=
  mkEnvOrbitUniformMod h_2_63 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_63_4) (by decide +kernel)
    rowsL6 [148742988, 246327276, 201614444, 212762634, 196371827, 213036183, 222635564, 203495273] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_65_1 : CacheVal (buildOrbitInputSM 3 65 8 h_3_65.word specL12 (indFn ind_65_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_65_1 : CacheVal (towerA2SM specL12 3 cA1_3_65_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_65_1 : CacheVal (towerA3SM specL12 3 cA1_3_65_1.val cA2_3_65_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_65_1 : CacheVal (towerA4 specL12 3 cA2_3_65_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_65_1 : CacheVal (towerA5 specL12 3 cA2_3_65_1.val cA3_3_65_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_65_1 : CacheVal (towerA6 specL12 3 cA3_3_65_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_65_1 : CacheVal (towerA7 specL12 3 cA3_3_65_1.val cA4_3_65_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_65_1 : CacheVal (buildTower7SM specL12 3 cA1_3_65_1.val) := mkTower7SMC cA1_3_65_1 cA2_3_65_1 cA3_3_65_1 cA4_3_65_1 cA5_3_65_1 cA6_3_65_1 cA7_3_65_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3_65_1 : CacheVal (quadPairSM 3 cTw_3_65_1.val 0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP1_3_65_1 : CacheVal (quadPairSM 3 cTw_3_65_1.val 2 3) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_65_1 : CacheVal (computeOrbitQuads 3 65 8 h_3_65.word specL12 (indFn ind_65_1)) :=
  mkQuadsSMFrom (by decide) valid_L12 cA1_3_65_1 cTw_3_65_1
    [cP0_3_65_1.val.1, cP0_3_65_1.val.2, cP1_3_65_1.val.1, cP1_3_65_1.val.2] (by
      have h0 : cP0_3_65_1.val = (quadAtSM 3 cTw_3_65_1.val 0, quadAtSM 3 cTw_3_65_1.val 1) := cP0_3_65_1.eq.trans (quadPairSM_eq ..)
      have h1 : cP1_3_65_1.val = (quadAtSM 3 cTw_3_65_1.val 2, quadAtSM 3 cTw_3_65_1.val 3) := cP1_3_65_1.eq.trans (quadPairSM_eq ..)
      change _ = [quadAtSM 3 cTw_3_65_1.val 0, quadAtSM 3 cTw_3_65_1.val 1, quadAtSM 3 cTw_3_65_1.val 2, quadAtSM 3 cTw_3_65_1.val 3]
      rw [h0, h1])
noncomputable def dirOrb_3_65_1 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_65 (by decide) (by decide) specL12 valid_L12 12 (indFn ind_65_1) (by decide +kernel) cQ_3_65_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_65_2 : CacheVal (buildOrbitInputSM 3 65 8 h_3_65.word specL4 (indFn ind_65_2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_65_2 : CacheVal (towerA2SM specL4 3 cA1_3_65_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_65_2 : CacheVal (towerA3SM specL4 3 cA1_3_65_2.val cA2_3_65_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_65_2 : CacheVal (towerA4 specL4 3 cA2_3_65_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_65_2 : CacheVal (towerA5 specL4 3 cA2_3_65_2.val cA3_3_65_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_65_2 : CacheVal (towerA6 specL4 3 cA3_3_65_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_65_2 : CacheVal (towerA7 specL4 3 cA3_3_65_2.val cA4_3_65_2.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_65_2 : CacheVal (buildTower7SM specL4 3 cA1_3_65_2.val) := mkTower7SMC cA1_3_65_2 cA2_3_65_2 cA3_3_65_2 cA4_3_65_2 cA5_3_65_2 cA6_3_65_2 cA7_3_65_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3_65_2 : CacheVal (quadPairSM 3 cTw_3_65_2.val 0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_65_2 : CacheVal (computeOrbitQuads 3 65 8 h_3_65.word specL4 (indFn ind_65_2)) :=
  mkQuadsSMFrom (by decide) valid_L4 cA1_3_65_2 cTw_3_65_2
    [cP0_3_65_2.val.1, cP0_3_65_2.val.2] (by
      have h0 : cP0_3_65_2.val = (quadAtSM 3 cTw_3_65_2.val 0, quadAtSM 3 cTw_3_65_2.val 1) := cP0_3_65_2.eq.trans (quadPairSM_eq ..)
      change _ = [quadAtSM 3 cTw_3_65_2.val 0, quadAtSM 3 cTw_3_65_2.val 1]
      rw [h0])
noncomputable def dirOrb_3_65_2 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_65 (by decide) (by decide) specL4 valid_L4 4 (indFn ind_65_2) (by decide +kernel) cQ_3_65_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_65_10 : CacheVal (buildOrbitInputSM 3 65 8 h_3_65.word specL6 (indFn ind_65_10)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_65_10 : CacheVal (towerA2SM specL6 3 cA1_3_65_10.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_65_10 : CacheVal (towerA3SM specL6 3 cA1_3_65_10.val cA2_3_65_10.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_65_10 : CacheVal (towerA4 specL6 3 cA2_3_65_10.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_65_10 : CacheVal (towerA5 specL6 3 cA2_3_65_10.val cA3_3_65_10.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_65_10 : CacheVal (towerA6 specL6 3 cA3_3_65_10.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_65_10 : CacheVal (towerA7 specL6 3 cA3_3_65_10.val cA4_3_65_10.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cTw_3_65_10 : CacheVal (buildTower7SM specL6 3 cA1_3_65_10.val) := mkTower7SMC cA1_3_65_10 cA2_3_65_10 cA3_3_65_10 cA4_3_65_10 cA5_3_65_10 cA6_3_65_10 cA7_3_65_10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cP0_3_65_10 : CacheVal (quadPairSM 3 cTw_3_65_10.val 0 1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def cQ_3_65_10 : CacheVal (computeOrbitQuads 3 65 8 h_3_65.word specL6 (indFn ind_65_10)) :=
  mkQuadsSMFrom (by decide) valid_L6 cA1_3_65_10 cTw_3_65_10
    [cP0_3_65_10.val.1, cP0_3_65_10.val.2] (by
      have h0 : cP0_3_65_10.val = (quadAtSM 3 cTw_3_65_10.val 0, quadAtSM 3 cTw_3_65_10.val 1) := cP0_3_65_10.eq.trans (quadPairSM_eq ..)
      change _ = [quadAtSM 3 cTw_3_65_10.val 0, quadAtSM 3 cTw_3_65_10.val 1]
      rw [h0])
noncomputable def dirOrb_3_65_10 : DirectOrbit 3 :=
  mkDirectOrbitC h_3_65 (by decide) (by decide) specL6 valid_L6 6 (indFn ind_65_10) (by decide +kernel) cQ_3_65_10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA1_3_87_1 : CacheVal (buildOrbitInputSM 3 87 8 h_3_87.word specL14 (indFn ind_87_1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA2_3_87_1 : CacheVal (towerA2SM specL14 3 cA1_3_87_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA3_3_87_1 : CacheVal (towerA3SM specL14 3 cA1_3_87_1.val cA2_3_87_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA4_3_87_1 : CacheVal (towerA4 specL14 3 cA2_3_87_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA5_3_87_1 : CacheVal (towerA5 specL14 3 cA2_3_87_1.val cA3_3_87_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA6_3_87_1 : CacheVal (towerA6 specL14 3 cA3_3_87_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cA7_3_87_1 : CacheVal (towerA7 specL14 3 cA3_3_87_1.val cA4_3_87_1.val) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def tw_3_87_1 : Tower7SM := ⟨cA1_3_87_1.val, cA2_3_87_1.val, cA3_3_87_1.val, cA4_3_87_1.val, cA5_3_87_1.val, cA6_3_87_1.val, cA7_3_87_1.val⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def envOrb_3_87_1 : EnvOrbit 3 :=
  mkEnvOrbitUniformFromTwMod h_3_87 (by decide) (by decide) specL14 valid_L14 14 (indFn ind_87_1) (by decide +kernel)
    cA1_3_87_1 cA2_3_87_1 cA3_3_87_1 cA4_3_87_1 cA5_3_87_1 cA6_3_87_1 cA7_3_87_1
    rowsL14 [301690514, 363468202, 355708046, 270710670, 256767729, 271685744, 313324964, 291661893] tw_3_87_1 rfl (by decide +kernel)
end Task4791Bundle
