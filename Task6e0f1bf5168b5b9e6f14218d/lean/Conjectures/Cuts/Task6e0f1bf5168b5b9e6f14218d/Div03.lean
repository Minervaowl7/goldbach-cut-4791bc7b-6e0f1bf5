import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root04
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root05
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root06

namespace Task4791Bundle
open Task4791Tiers
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_11 : Cache (computeDivHistFast 1 33 11 8 h_1_33.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_1_11 : CondHist 1 11 16 := mkDivCond h_1_33 (by decide) (by decide) (by decide) (by decide) cH_1_11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_15 : Cache (computeDivHistFast 1 45 15 8 h_1_45.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_1_15 : CondHist 1 15 16 := mkDivCond h_1_45 (by decide) (by decide) (by decide) (by decide) cH_1_15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_5 : Cache (computeDivHistFast 1 15 5 16 h_1_15.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_1_5 : CondHist 1 5 16 := mkDivCond h_1_15 (by decide) (by decide) (by decide) (by decide) cH_1_5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_25 : CacheVal (computeDivRowsFast 1 75 25 8 h_1_75.rows) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_1_25 : CondHistRows 1 25 16 := mkDivCondRows h_1_75 (by decide) (by decide) (by decide) (by decide) cH_1_25
end Task4791Bundle
