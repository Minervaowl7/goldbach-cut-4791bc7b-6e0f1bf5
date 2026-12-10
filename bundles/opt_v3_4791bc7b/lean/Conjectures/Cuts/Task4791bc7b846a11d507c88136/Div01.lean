import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDPrim
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root01

namespace Task4791Bundle
open Task4791Tiers
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_3 : Cache (computeDivHistFast 0 9 3 8 hist524_9.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_0_3 : CondHist 0 3 16 := mkDivCond hist524_9 (by decide) (by decide) (by decide) (by decide) cH_0_3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_0_5 : Cache (computeDivHistFast 0 15 5 8 h_0_15.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_0_5 : CondHist 0 5 16 := mkDivCond h_0_15 (by decide) (by decide) (by decide) (by decide) cH_0_5
end Task4791Bundle
