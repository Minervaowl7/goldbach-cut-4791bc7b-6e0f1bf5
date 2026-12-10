import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDModAPI
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb17
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb18
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb19
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb20
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb28
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb41
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb45
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Bridge Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_69 : LowBandPsiOK 69 :=
  lowBand_of_direct (tk := 3) (nCells := 154722) (q := 69) (by decide) (by decide) (by decide) (by decide +kernel)
    [ (dirOrb_3_3_0, pickDirectFn 3 ind_3_0 rowsL2 mapL2),
      (dirOrb_3_23_0, pickDirectFn 23 ind_23_0 rowsL22 mapL22),
      (dirOrb_3_23_1, pickDirectFn 23 ind_23_1 rowsL11 mapL11),
      (dirOrb_3_23_2, pickDirectFn 23 ind_23_2 rowsL2 mapL2),
      (dirOrb_3_69_0, pickDirectFn 69 ind_69_0 rowsL22 mapL22),
      (dirOrb_3_69_1, pickDirectFn 69 ind_69_1 rowsL22 mapL22),
      (dirOrb_3_69_2, pickDirectFn 69 ind_69_2 rowsL2 mapL2) ]
    (by decide +kernel) (by decide +kernel)
end Task4791Bundle
