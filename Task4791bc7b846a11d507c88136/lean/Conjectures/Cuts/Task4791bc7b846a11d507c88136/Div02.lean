import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root02
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root03

namespace Task4791Bundle
open Task4791Tiers
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_7 : Cache (computeDivHistFast 1 21 7 8 h_1_21.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_1_7 : CondHist 1 7 16 := mkDivCond h_1_21 (by decide) (by decide) (by decide) (by decide) cH_1_7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_9 : Cache (computeDivHistFast 1 27 9 8 h_1_27.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_1_9 : CondHist 1 9 16 := mkDivCond h_1_27 (by decide) (by decide) (by decide) (by decide) cH_1_9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_1_3 : Cache (computeDivHistFast 1 9 3 16 h_1_9.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_1_3 : CondHist 1 3 16 := mkDivCond h_1_9 (by decide) (by decide) (by decide) (by decide) cH_1_3
end Task4791Bundle
