import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDModAPI
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb13
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb14
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb23
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb27
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb28
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb29
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb30
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb34
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb37
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb40
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb41
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb48
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Bridge Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_85 : LowBandPsiOK 85 :=
  lowBand_of_env (tk := 3) (nCells := 152840) (q := 85) (by decide) (by decide) (by decide) (by decide +kernel)
    [3927324821, 4799539296, 5839495887, 6842660298, 7900994851, 8945542332, 9804284390, 10660853805] (by decide +kernel)
    [ (envOrb_3_5_0, pickEnvFn 5 ind_5_0 mapL4),
      (envOrb_3_5_1, pickEnvFn 5 ind_5_1 mapL2),
      (envOrb_3_17_0, pickEnvFn 17 ind_17_0 mapL16),
      (envOrb_3_17_1, pickEnvFn 17 ind_17_1 mapL8),
      (envOrb_3_17_2, pickEnvFn 17 ind_17_2 mapL4),
      (envOrb_3_17_3, pickEnvFn 17 ind_17_3 mapL2),
      (envOrb_3_85_0, pickEnvFn 85 ind_85_0 mapL16),
      (envOrb_3_85_1, pickEnvFn 85 ind_85_1 mapL8),
      (envOrb_3_85_2, pickEnvFn 85 ind_85_2 mapL16),
      (envOrb_3_85_3, pickEnvFn 85 ind_85_3 mapL4),
      (envOrb_3_85_4, pickEnvFn 85 ind_85_4 mapL8),
      (envOrb_3_85_5, pickEnvFn 85 ind_85_5 mapL4),
      (envOrb_3_85_6, pickEnvFn 85 ind_85_6 mapL4),
      (envOrb_3_85_7, pickEnvFn 85 ind_85_7 mapL16),
      (envOrb_3_85_8, pickEnvFn 85 ind_85_8 mapL8),
      (envOrb_3_85_9, pickEnvFn 85 ind_85_9 mapL4),
      (envOrb_3_85_10, pickEnvFn 85 ind_85_10 mapL2) ]
    (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_87 : LowBandPsiOK 87 :=
  lowBand_of_env (tk := 3) (nCells := 154722) (q := 87) (by decide) (by decide) (by decide) (by decide +kernel)
    [4196498557, 5011051763, 5959845554, 6877145055, 7845065189, 8844420425, 9717696969, 10576144095] (by decide +kernel)
    [ (envOrb_3_3_0, pickEnvFn 3 ind_3_0 mapL2),
      (envOrb_3_29_0, pickEnvFn 29 ind_29_0 mapL28),
      (envOrb_3_29_1, pickEnvFn 29 ind_29_1 mapL14),
      (envOrb_3_29_2, pickEnvFn 29 ind_29_2 mapL7),
      (envOrb_3_29_3, pickEnvFn 29 ind_29_3 mapL4),
      (envOrb_3_29_4, pickEnvFn 29 ind_29_4 mapL2),
      (envOrb_3_87_0, pickEnvFn 87 ind_87_0 mapL28),
      (envOrb_3_87_1, pickEnvFn 87 ind_87_1 mapL14),
      (envOrb_3_87_2, pickEnvFn 87 ind_87_2 mapL14),
      (envOrb_3_87_3, pickEnvFn 87 ind_87_3 mapL4),
      (envOrb_3_87_4, pickEnvFn 87 ind_87_4 mapL2) ]
    (by decide +kernel)
end Task4791Bundle
