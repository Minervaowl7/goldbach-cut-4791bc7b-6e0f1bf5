import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root07
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root09
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root10
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root11

namespace Task4791Bundle
open Task4791Tiers
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_13 : Cache (computeDivHistFast 2 39 13 8 h_2_39.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_2_13 : CondHist 2 13 16 := mkDivCond h_2_39 (by decide) (by decide) (by decide) (by decide) cH_2_13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_17 : Cache (computeDivHistFast 2 51 17 8 h_2_51.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_2_17 : CondHist 2 17 16 := mkDivCond h_2_51 (by decide) (by decide) (by decide) (by decide) cH_2_17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_11 : Cache (computeDivHistFast 2 55 11 8 h_2_55.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_2_11 : CondHist 2 11 16 := mkDivCond h_2_55 (by decide) (by decide) (by decide) (by decide) cH_2_11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_19 : Cache (computeDivHistFast 2 57 19 8 h_2_57.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_2_19 : CondHist 2 19 16 := mkDivCond h_2_57 (by decide) (by decide) (by decide) (by decide) cH_2_19
end Task4791Bundle
