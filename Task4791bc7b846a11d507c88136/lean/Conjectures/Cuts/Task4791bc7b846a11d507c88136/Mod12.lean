import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCDModAPI
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb01
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb02
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb25
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb26
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb34
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb35
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb39
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb40
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb41
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb44
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb45
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb46
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Orb47
import Conjectures.Cuts.Task4791bc7b846a11d507c88136.Tables1

namespace Task4791Bundle
open Task4791Tiers Task4791Bridge Task4791Tables
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_77 : LowBandPsiOK 77 :=
  lowBand_of_env (tk := 3) (nCells := 152201) (q := 77) (by decide) (by decide) (by decide) (by decide +kernel)
    [4244136175, 5120917097, 6153289817, 7158365443, 8222606414, 9315756190, 10267309073, 11222273303] (by decide +kernel)
    [ (envOrb_3_7_0, pickEnvFn 7 ind_7_0 mapL6),
      (envOrb_3_7_1, pickEnvFn 7 ind_7_1 mapL3),
      (envOrb_3_7_2, pickEnvFn 7 ind_7_2 mapL2),
      (envOrb_3_11_0, pickEnvFn 11 ind_11_0 mapL10),
      (envOrb_3_11_1, pickEnvFn 11 ind_11_1 mapL5),
      (envOrb_3_11_2, pickEnvFn 11 ind_11_2 mapL2),
      (envOrb_3_77_0, pickEnvFn 77 ind_77_0 mapL30),
      (envOrb_3_77_1, pickEnvFn 77 ind_77_1 mapL30),
      (envOrb_3_77_2, pickEnvFn 77 ind_77_2 mapL6),
      (envOrb_3_77_3, pickEnvFn 77 ind_77_3 mapL30),
      (envOrb_3_77_4, pickEnvFn 77 ind_77_4 mapL15),
      (envOrb_3_77_5, pickEnvFn 77 ind_77_5 mapL6),
      (envOrb_3_77_6, pickEnvFn 77 ind_77_6 mapL10),
      (envOrb_3_77_7, pickEnvFn 77 ind_77_7 mapL10),
      (envOrb_3_77_8, pickEnvFn 77 ind_77_8 mapL2) ]
    (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem low_81 : LowBandPsiOK 81 :=
  lowBand_of_env (tk := 3) (nCells := 154722) (q := 81) (by decide) (by decide) (by decide) (by decide +kernel)
    [1982680819, 2450093784, 2984646512, 3458395342, 3880151388, 4142153230, 4087633734, 3793231049] (by decide +kernel)
    [ (envOrb_3_3_0, pickEnvFn 3 ind_3_0 mapL2),
      (envOrb_3_9_0, pickEnvFn 9 ind_9_0 mapL6),
      (envOrb_3_9_1, pickEnvFn 9 ind_9_1 mapL3),
      (envOrb_3_27_0, pickEnvFn 27 ind_27_0 mapL18),
      (envOrb_3_27_1, pickEnvFn 27 ind_27_1 mapL9),
      (envOrb_3_81_0, pickEnvFn 81 ind_81_0 mapL54),
      (envOrb_3_81_1, pickEnvFn 81 ind_81_1 mapL27) ]
    (by decide +kernel)
end Task4791Bundle
