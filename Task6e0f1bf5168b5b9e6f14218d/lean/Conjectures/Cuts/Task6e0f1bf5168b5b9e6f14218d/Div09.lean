import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root16

namespace Task4791Bundle
open Task4791Tiers
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_17 : Cache (computeDivHistFast 3 85 17 8 h_3_85.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_3_17 : CondHist 3 17 16 := mkDivCond h_3_85 (by decide) (by decide) (by decide) (by decide) cH_3_17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_29 : Cache (computeDivHistFast 3 87 29 8 h_3_87.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_3_29 : CondHist 3 29 16 := mkDivCond h_3_87 (by decide) (by decide) (by decide) (by decide) cH_3_29
end Task4791Bundle
