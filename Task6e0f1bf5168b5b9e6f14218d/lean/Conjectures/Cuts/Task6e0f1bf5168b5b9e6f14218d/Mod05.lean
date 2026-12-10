import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDModAPI
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb03
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb23
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb24
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb31
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb32
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb33
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb37
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb39
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb40
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb45
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Bridge Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_15 : LowBandPsiOK 15 :=
  lowBand_of_env (tk := 0) (nCells := 621346) (q := 15) (by decide) (by decide) (by decide) (by decide +kernel)
    [4456599159, 5480580481, 6806388763, 7971256379, 9302938139, 10734529631, 11958519672, 13360521933] (by decide +kernel)
    [ (envOrb_0_3_0, pickEnvFn 3 ind_3_0 mapL2),
      (envOrb_0_5_0, pickEnvFn 5 ind_5_0 mapL4),
      (envOrb_0_5_1, pickEnvFn 5 ind_5_1 mapL2),
      (envOrb_0_15_0, pickEnvFn 15 ind_15_0 mapL4),
      (envOrb_0_15_1, pickEnvFn 15 ind_15_1 mapL2) ]
    (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_25 : LowBandPsiOK 25 :=
  lowBand_of_env (tk := 1) (nCells := 310673) (q := 25) (by decide) (by decide) (by decide) (by decide +kernel)
    [5387344956, 6624258541, 8153623440, 9624958332, 11247227644, 12934317092, 14363948260, 15975947822] (by decide +kernel)
    [ (envOrb_1_5_0, pickEnvFn 5 ind_5_0 mapL4),
      (envOrb_1_5_1, pickEnvFn 5 ind_5_1 mapL2),
      (envOrb_1_25_0, pickEnvFn 25 ind_25_0 mapL20),
      (envOrb_1_25_1, pickEnvFn 25 ind_25_1 mapL10),
      (envOrb_1_25_2, pickEnvFn 25 ind_25_2 mapL5) ]
    (by decide +kernel)
end Task4791Bundle
