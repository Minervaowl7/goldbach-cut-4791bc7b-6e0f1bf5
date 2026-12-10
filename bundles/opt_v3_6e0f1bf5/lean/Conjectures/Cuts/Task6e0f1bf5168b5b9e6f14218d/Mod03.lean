import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDModAPI
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb21
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb22
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb23
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb24
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb28
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb29
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb30
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb36
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb40
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Bridge Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_65 : LowBandPsiOK 65 :=
  lowBand_of_direct (tk := 3) (nCells := 152840) (q := 65) (by decide) (by decide) (by decide) (by decide +kernel)
    [ (dirOrb_3_5_0, pickDirectFn 5 ind_5_0 rowsL4 mapL4),
      (dirOrb_3_5_1, pickDirectFn 5 ind_5_1 rowsL2 mapL2),
      (dirOrb_3_13_0, pickDirectFn 13 ind_13_0 rowsL12 mapL12),
      (dirOrb_3_13_1, pickDirectFn 13 ind_13_1 rowsL6 mapL6),
      (dirOrb_3_13_2, pickDirectFn 13 ind_13_2 rowsL4 mapL4),
      (dirOrb_3_13_3, pickDirectFn 13 ind_13_3 rowsL3 mapL3),
      (dirOrb_3_13_4, pickDirectFn 13 ind_13_4 rowsL2 mapL2),
      (dirOrb_3_65_0, pickDirectFn 65 ind_65_0 rowsL12 mapL12),
      (dirOrb_3_65_1, pickDirectFn 65 ind_65_1 rowsL12 mapL12),
      (dirOrb_3_65_2, pickDirectFn 65 ind_65_2 rowsL4 mapL4),
      (dirOrb_3_65_3, pickDirectFn 65 ind_65_3 rowsL12 mapL12),
      (dirOrb_3_65_4, pickDirectFn 65 ind_65_4 rowsL4 mapL4),
      (dirOrb_3_65_5, pickDirectFn 65 ind_65_5 rowsL12 mapL12),
      (dirOrb_3_65_6, pickDirectFn 65 ind_65_6 rowsL4 mapL4),
      (dirOrb_3_65_7, pickDirectFn 65 ind_65_7 rowsL12 mapL12),
      (dirOrb_3_65_8, pickDirectFn 65 ind_65_8 rowsL6 mapL6),
      (dirOrb_3_65_9, pickDirectFn 65 ind_65_9 rowsL4 mapL4),
      (dirOrb_3_65_10, pickDirectFn 65 ind_65_10 rowsL6 mapL6),
      (dirOrb_3_65_11, pickDirectFn 65 ind_65_11 rowsL2 mapL2) ]
    (by decide +kernel) (by decide +kernel)
end Task4791Bundle
