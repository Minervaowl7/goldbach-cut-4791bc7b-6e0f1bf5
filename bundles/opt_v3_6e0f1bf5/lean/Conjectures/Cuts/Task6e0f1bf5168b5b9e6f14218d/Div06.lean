import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root13

namespace Task4791Bundle
open Task4791Tiers
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_35 : Cache (computeDivHistFast 2 105 35 8 h_2_105.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_2_35 : CondHist 2 35 16 := mkDivCond h_2_105 (by decide) (by decide) (by decide) (by decide) cH_2_35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_15 : Cache (computeDivHistFast 2 105 15 8 h_2_105.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_2_15 : CondHist 2 15 16 := mkDivCond h_2_105 (by decide) (by decide) (by decide) (by decide) cH_2_15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_5 : Cache (computeDivHistFast 2 15 5 16 h_2_15.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_2_5 : CondHist 2 5 16 := mkDivCond h_2_15 (by decide) (by decide) (by decide) (by decide) cH_2_5
end Task4791Bundle
