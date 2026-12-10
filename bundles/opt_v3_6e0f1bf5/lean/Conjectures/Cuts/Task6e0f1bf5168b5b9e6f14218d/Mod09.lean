import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDModAPI
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb05
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb06
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb09
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb10
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb23
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb27
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb30
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb33
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb34
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb35
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb40
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb47
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Bridge Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_49 : LowBandPsiOK 49 :=
  lowBand_of_env (tk := 2) (nCells := 154722) (q := 49) (by decide) (by decide) (by decide) (by decide +kernel)
    [7165175574, 8686068308, 10525834329, 12385610597, 14445268586, 16676649951, 18779625199, 21124003785] (by decide +kernel)
    [ (envOrb_2_7_0, pickEnvFn 7 ind_7_0 mapL6),
      (envOrb_2_7_1, pickEnvFn 7 ind_7_1 mapL3),
      (envOrb_2_7_2, pickEnvFn 7 ind_7_2 mapL2),
      (envOrb_2_49_0, pickEnvFn 49 ind_49_0 mapL42),
      (envOrb_2_49_1, pickEnvFn 49 ind_49_1 mapL21),
      (envOrb_2_49_2, pickEnvFn 49 ind_49_2 mapL14),
      (envOrb_2_49_3, pickEnvFn 49 ind_49_3 mapL7) ]
    (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_51 : LowBandPsiOK 51 :=
  lowBand_of_env (tk := 2) (nCells := 154722) (q := 51) (by decide) (by decide) (by decide) (by decide +kernel)
    [4111467971, 5004367882, 6065080518, 7078372791, 8155141426, 9245033125, 10147805384, 11091195435] (by decide +kernel)
    [ (envOrb_2_3_0, pickEnvFn 3 ind_3_0 mapL2),
      (envOrb_2_17_0, pickEnvFn 17 ind_17_0 mapL16),
      (envOrb_2_17_1, pickEnvFn 17 ind_17_1 mapL8),
      (envOrb_2_17_2, pickEnvFn 17 ind_17_2 mapL4),
      (envOrb_2_17_3, pickEnvFn 17 ind_17_3 mapL2),
      (envOrb_2_51_0, pickEnvFn 51 ind_51_0 mapL16),
      (envOrb_2_51_1, pickEnvFn 51 ind_51_1 mapL8),
      (envOrb_2_51_2, pickEnvFn 51 ind_51_2 mapL4),
      (envOrb_2_51_3, pickEnvFn 51 ind_51_3 mapL2) ]
    (by decide +kernel)
end Task4791Bundle
