import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDModAPI
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb21
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb22
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb23
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb24
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb25
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb26
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb27
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb28
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb29
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb30
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb31
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb32
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb37
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb38
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb39
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb40
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb41
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb42
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb43
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb46
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Orb47
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Bridge Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_63 : LowBandPsiOK 63 :=
  lowBand_of_env (tk := 2) (nCells := 152840) (q := 63) (by decide) (by decide) (by decide) (by decide +kernel)
    [4496979477, 5544301122, 6806976527, 8031601180, 9351625566, 10692249486, 11827869749, 13051532187] (by decide +kernel)
    [ (envOrb_2_3_0, pickEnvFn 3 ind_3_0 mapL2),
      (envOrb_2_7_0, pickEnvFn 7 ind_7_0 mapL6),
      (envOrb_2_7_1, pickEnvFn 7 ind_7_1 mapL3),
      (envOrb_2_7_2, pickEnvFn 7 ind_7_2 mapL2),
      (envOrb_2_9_0, pickEnvFn 9 ind_9_0 mapL6),
      (envOrb_2_9_1, pickEnvFn 9 ind_9_1 mapL3),
      (envOrb_2_21_0, pickEnvFn 21 ind_21_0 mapL6),
      (envOrb_2_21_1, pickEnvFn 21 ind_21_1 mapL6),
      (envOrb_2_21_2, pickEnvFn 21 ind_21_2 mapL2),
      (envOrb_2_63_0, pickEnvFn 63 ind_63_0 mapL6),
      (envOrb_2_63_1, pickEnvFn 63 ind_63_1 mapL6),
      (envOrb_2_63_2, pickEnvFn 63 ind_63_2 mapL6),
      (envOrb_2_63_3, pickEnvFn 63 ind_63_3 mapL6),
      (envOrb_2_63_4, pickEnvFn 63 ind_63_4 mapL6),
      (envOrb_2_63_5, pickEnvFn 63 ind_63_5 mapL6),
      (envOrb_2_63_6, pickEnvFn 63 ind_63_6 mapL3),
      (envOrb_2_63_7, pickEnvFn 63 ind_63_7 mapL6),
      (envOrb_2_63_8, pickEnvFn 63 ind_63_8 mapL3),
      (envOrb_2_63_9, pickEnvFn 63 ind_63_9 mapL6) ]
    (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_105 : LowBandPsiOK 105 :=
  lowBand_of_env (tk := 2) (nCells := 150903) (q := 105) (by decide) (by decide) (by decide) (by decide +kernel)
    [10831513405, 13072016225, 15767665843, 18581948683, 21766319864, 25412053484, 29110942890, 33279140610] (by decide +kernel)
    [ (envOrb_2_3_0, pickEnvFn 3 ind_3_0 mapL2),
      (envOrb_2_5_0, pickEnvFn 5 ind_5_0 mapL4),
      (envOrb_2_5_1, pickEnvFn 5 ind_5_1 mapL2),
      (envOrb_2_7_0, pickEnvFn 7 ind_7_0 mapL6),
      (envOrb_2_7_1, pickEnvFn 7 ind_7_1 mapL3),
      (envOrb_2_7_2, pickEnvFn 7 ind_7_2 mapL2),
      (envOrb_2_15_0, pickEnvFn 15 ind_15_0 mapL4),
      (envOrb_2_15_1, pickEnvFn 15 ind_15_1 mapL2),
      (envOrb_2_21_0, pickEnvFn 21 ind_21_0 mapL6),
      (envOrb_2_21_1, pickEnvFn 21 ind_21_1 mapL6),
      (envOrb_2_21_2, pickEnvFn 21 ind_21_2 mapL2),
      (envOrb_2_35_0, pickEnvFn 35 ind_35_0 mapL12),
      (envOrb_2_35_1, pickEnvFn 35 ind_35_1 mapL12),
      (envOrb_2_35_2, pickEnvFn 35 ind_35_2 mapL4),
      (envOrb_2_35_3, pickEnvFn 35 ind_35_3 mapL6),
      (envOrb_2_35_4, pickEnvFn 35 ind_35_4 mapL6),
      (envOrb_2_35_5, pickEnvFn 35 ind_35_5 mapL2),
      (envOrb_2_105_0, pickEnvFn 105 ind_105_0 mapL12),
      (envOrb_2_105_1, pickEnvFn 105 ind_105_1 mapL12),
      (envOrb_2_105_2, pickEnvFn 105 ind_105_2 mapL4),
      (envOrb_2_105_3, pickEnvFn 105 ind_105_3 mapL6),
      (envOrb_2_105_4, pickEnvFn 105 ind_105_4 mapL6),
      (envOrb_2_105_5, pickEnvFn 105 ind_105_5 mapL2) ]
    (by decide +kernel)
end Task4791Bundle
