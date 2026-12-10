import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDModAPI
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb40
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb41
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb44
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb45
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb46
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb48
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Bridge Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_21 : LowBandPsiOK 21 :=
  lowBand_of_direct (tk := 1) (nCells := 309443) (q := 21) (by decide) (by decide) (by decide) (by decide +kernel)
    [ (dirOrb_1_3_0, pickDirectFn 3 ind_3_0 rowsL2 mapL2),
      (dirOrb_1_7_0, pickDirectFn 7 ind_7_0 rowsL6 mapL6),
      (dirOrb_1_7_1, pickDirectFn 7 ind_7_1 rowsL3 mapL3),
      (dirOrb_1_7_2, pickDirectFn 7 ind_7_2 rowsL2 mapL2),
      (dirOrb_1_21_0, pickDirectFn 21 ind_21_0 rowsL6 mapL6),
      (dirOrb_1_21_1, pickDirectFn 21 ind_21_1 rowsL6 mapL6),
      (dirOrb_1_21_2, pickDirectFn 21 ind_21_2 rowsL2 mapL2) ]
    (by decide +kernel) (by decide +kernel)
end Task4791Bundle
