import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root12

namespace Task4791Bundle
open Task4791Tiers
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_21 : Cache (computeDivHistFast 2 63 21 8 h_2_63.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_2_21 : CondHist 2 21 16 := mkDivCond h_2_63 (by decide) (by decide) (by decide) (by decide) cH_2_21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_9 : Cache (computeDivHistFast 2 63 9 8 h_2_63.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_2_9 : CondHist 2 9 16 := mkDivCond h_2_63 (by decide) (by decide) (by decide) (by decide) cH_2_9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_7 : Cache (computeDivHistFast 2 21 7 16 h_2_21.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_2_7 : CondHist 2 7 16 := mkDivCond h_2_21 (by decide) (by decide) (by decide) (by decide) cH_2_7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_3 : Cache (computeDivHistFast 2 9 3 16 h_2_9.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_2_3 : CondHist 2 3 16 := mkDivCond h_2_9 (by decide) (by decide) (by decide) (by decide) cH_2_3
end Task4791Bundle
