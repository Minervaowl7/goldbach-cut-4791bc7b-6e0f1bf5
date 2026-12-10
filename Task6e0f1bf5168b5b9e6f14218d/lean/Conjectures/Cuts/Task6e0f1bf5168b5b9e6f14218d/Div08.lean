import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Root15

namespace Task4791Bundle
open Task4791Tiers
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_7 : Cache (computeDivHistFast 3 77 7 8 h_3_77.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_3_7 : CondHist 3 7 16 := mkDivCond h_3_77 (by decide) (by decide) (by decide) (by decide) cH_3_7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_27 : Cache (computeDivHistFast 3 81 27 8 h_3_81.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_3_27 : CondHist 3 27 16 := mkDivCond h_3_81 (by decide) (by decide) (by decide) (by decide) cH_3_27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_9 : Cache (computeDivHistFast 3 27 9 16 h_3_27.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_3_9 : CondHist 3 9 16 := mkDivCond h_3_27 (by decide) (by decide) (by decide) (by decide) cH_3_9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_3 : Cache (computeDivHistFast 3 9 3 16 h_3_9.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_3_3 : CondHist 3 3 16 := mkDivCond h_3_9 (by decide) (by decide) (by decide) (by decide) cH_3_3
end Task4791Bundle
