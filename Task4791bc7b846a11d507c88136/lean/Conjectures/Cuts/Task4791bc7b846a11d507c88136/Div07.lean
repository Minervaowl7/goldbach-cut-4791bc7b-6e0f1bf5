import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root14

namespace Task4791Bundle
open Task4791Tiers
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_13 : Cache (computeDivHistFast 3 65 13 8 h_3_65.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_3_13 : CondHist 3 13 16 := mkDivCond h_3_65 (by decide) (by decide) (by decide) (by decide) cH_3_13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_5 : Cache (computeDivHistFast 3 65 5 8 h_3_65.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_3_5 : CondHist 3 5 16 := mkDivCond h_3_65 (by decide) (by decide) (by decide) (by decide) cH_3_5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_23 : Cache (computeDivHistFast 3 69 23 8 h_3_69.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_3_23 : CondHist 3 23 16 := mkDivCond h_3_69 (by decide) (by decide) (by decide) (by decide) cH_3_23
end Task4791Bundle
