import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root17
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Root18

namespace Task4791Bundle
open Task4791Tiers
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_31 : Cache (computeDivHistFast 3 93 31 8 h_3_93.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_3_31 : CondHist 3 31 16 := mkDivCond h_3_93 (by decide) (by decide) (by decide) (by decide) cH_3_31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_19 : Cache (computeDivHistFast 3 95 19 8 h_3_95.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_3_19 : CondHist 3 19 16 := mkDivCond h_3_95 (by decide) (by decide) (by decide) (by decide) cH_3_19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_33 : Cache (computeDivHistFast 3 99 33 8 h_3_99.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_3_33 : CondHist 3 33 16 := mkDivCond h_3_99 (by decide) (by decide) (by decide) (by decide) cH_3_33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_3_11 : Cache (computeDivHistFast 3 33 11 16 h_3_33.word) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_3_11 : CondHist 3 11 16 := mkDivCond h_3_33 (by decide) (by decide) (by decide) (by decide) cH_3_11
end Task4791Bundle
