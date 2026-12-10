import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDBands123
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseCDEdges

namespace Task4791Bundle
open Task4791Tiers
private theorem hRoot_2_105 : RootOK 2 105 := by unfold RootOK; decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_R1_0 : CacheVal (projR1RawSub 2 105 0 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_R1_1 : CacheVal (projR1RawSub 2 105 80 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_R1_2 : CacheVal (projR1RawSub 2 105 160 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_R1_3 : CacheVal (projR1RawSub 2 105 240 80 bands131k.bR1 edges64_2.eR1) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_R1_exp : CacheVal (expandRowsL 1 (320 * (1 <<< (14 - 2))) (catRowsL (1 * (1 <<< (14 - 2)) * 160) (catRowsL (1 * (1 <<< (14 - 2)) * 80) cH_2_105_R1_0.val cH_2_105_R1_1.val) (catRowsL (1 * (1 <<< (14 - 2)) * 80) cH_2_105_R1_2.val cH_2_105_R1_3.val))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_0_0 : CacheVal (projR2RawSub 2 105 0 0 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_0_1 : CacheVal (projR2RawSub 2 105 0 16 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_0_2 : CacheVal (projR2RawSub 2 105 0 32 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_0_3 : CacheVal (projR2RawSub 2 105 0 48 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_0_4 : CacheVal (projR2RawSub 2 105 0 64 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_0_5 : CacheVal (projR2RawSub 2 105 0 80 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_0_6 : CacheVal (projR2RawSub 2 105 0 96 16 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_0_7 : CacheVal (projR2RawSub 2 105 0 112 14 (bandWord bands131k 0) (edgeWord edges64_2 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_0_exp : CacheVal (expandRowsL (bandSBit 2 105 0) (126 * (1 <<< (14 - 2))) (catRowsL (bandSBit 2 105 0 * (1 <<< (14 - 2)) * 64) (catRowsL (bandSBit 2 105 0 * (1 <<< (14 - 2)) * 32) (catRowsL (bandSBit 2 105 0 * (1 <<< (14 - 2)) * 16) cH_2_105_0_0.val cH_2_105_0_1.val) (catRowsL (bandSBit 2 105 0 * (1 <<< (14 - 2)) * 16) cH_2_105_0_2.val cH_2_105_0_3.val)) (catRowsL (bandSBit 2 105 0 * (1 <<< (14 - 2)) * 32) (catRowsL (bandSBit 2 105 0 * (1 <<< (14 - 2)) * 16) cH_2_105_0_4.val cH_2_105_0_5.val) (catRowsL (bandSBit 2 105 0 * (1 <<< (14 - 2)) * 16) cH_2_105_0_6.val cH_2_105_0_7.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_1_0 : CacheVal (projR2RawSub 2 105 1 0 13 (bandWord bands131k 1) (edgeWord edges64_2 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_1_1 : CacheVal (projR2RawSub 2 105 1 13 13 (bandWord bands131k 1) (edgeWord edges64_2 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_1_exp : CacheVal (expandRowsL (bandSBit 2 105 1) (26 * (1 <<< (14 - 2))) (catRowsL (bandSBit 2 105 1 * (1 <<< (14 - 2)) * 13) cH_2_105_1_0.val cH_2_105_1_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_2_0 : CacheVal (projR2RawSub 2 105 2 0 10 (bandWord bands131k 2) (edgeWord edges64_2 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_2_1 : CacheVal (projR2RawSub 2 105 2 10 9 (bandWord bands131k 2) (edgeWord edges64_2 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_2_exp : CacheVal (expandRowsL (bandSBit 2 105 2) (19 * (1 <<< (14 - 2))) (catRowsL (bandSBit 2 105 2 * (1 <<< (14 - 2)) * 10) cH_2_105_2_0.val cH_2_105_2_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_3_0 : CacheVal (projR2RawSub 2 105 3 0 8 (bandWord bands131k 3) (edgeWord edges64_2 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_3_1 : CacheVal (projR2RawSub 2 105 3 8 8 (bandWord bands131k 3) (edgeWord edges64_2 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_3_exp : CacheVal (expandRowsL (bandSBit 2 105 3) (16 * (1 <<< (14 - 2))) (catRowsL (bandSBit 2 105 3 * (1 <<< (14 - 2)) * 8) cH_2_105_3_0.val cH_2_105_3_1.val)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_4_0 : CacheVal (projR2RawSub 2 105 4 0 7 (bandWord bands131k 4) (edgeWord edges64_2 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_4_1 : CacheVal (projR2RawSub 2 105 4 7 7 (bandWord bands131k 4) (edgeWord edges64_2 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_5_0 : CacheVal (projR2RawSub 2 105 5 0 11 (bandWord bands131k 5) (edgeWord edges64_2 5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105_6_0 : CacheVal (projR2RawSub 2 105 6 0 9 (bandWord bands131k 6) (edgeWord edges64_2 6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cH_2_105 : Cache (trimAndPackRowsL 2 (catRowsL (8 * (1 <<< (14 - 2)) * 491) (catRowsL (8 * (1 <<< (14 - 2)) * 446) (catRowsL (8 * (1 <<< (14 - 2)) * 320) cH_2_105_R1_exp.val cH_2_105_0_exp.val) (catRowsL (8 * (1 <<< (14 - 2)) * 26) cH_2_105_1_exp.val cH_2_105_2_exp.val)) (catRowsL (8 * (1 <<< (14 - 2)) * 30) (catRowsL (8 * (1 <<< (14 - 2)) * 16) cH_2_105_3_exp.val (catRowsL (bandSBit 2 105 4 * (1 <<< (14 - 2)) * 7) cH_2_105_4_0.val cH_2_105_4_1.val)) (catRowsL (8 * (1 <<< (14 - 2)) * 11) cH_2_105_5_0.val cH_2_105_6_0.val)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def h_2_105 : CondHist 2 105 8 := mkRootCondC hRoot_2_105 (catOK 541 (catOK 491 (catOK 446 (expR1 hRoot_2_105 (catOK 320 (catOK 160 (r1Chunk bands131k edges64_2 hRoot_2_105 cH_2_105_R1_0) (r1Chunk bands131k edges64_2 hRoot_2_105 cH_2_105_R1_1)) (catOK 160 (r1Chunk bands131k edges64_2 hRoot_2_105 cH_2_105_R1_2) (r1Chunk bands131k edges64_2 hRoot_2_105 cH_2_105_R1_3))) cH_2_105_R1_exp) (expR2 320 126 hRoot_2_105 (catOK 126 (catOK 64 (catOK 32 (r2Chunk 320 bands131k edges64_2 hRoot_2_105 cH_2_105_0_0) (r2Chunk 336 bands131k edges64_2 hRoot_2_105 cH_2_105_0_1)) (catOK 32 (r2Chunk 352 bands131k edges64_2 hRoot_2_105 cH_2_105_0_2) (r2Chunk 368 bands131k edges64_2 hRoot_2_105 cH_2_105_0_3))) (catOK 62 (catOK 32 (r2Chunk 384 bands131k edges64_2 hRoot_2_105 cH_2_105_0_4) (r2Chunk 400 bands131k edges64_2 hRoot_2_105 cH_2_105_0_5)) (catOK 30 (r2Chunk 416 bands131k edges64_2 hRoot_2_105 cH_2_105_0_6) (r2Chunk 432 bands131k edges64_2 hRoot_2_105 cH_2_105_0_7)))) cH_2_105_0_exp)) (catOK 45 (expR2 446 26 hRoot_2_105 (catOK 26 (r2Chunk 446 bands131k edges64_2 hRoot_2_105 cH_2_105_1_0) (r2Chunk 459 bands131k edges64_2 hRoot_2_105 cH_2_105_1_1)) cH_2_105_1_exp) (expR2 472 19 hRoot_2_105 (catOK 19 (r2Chunk 472 bands131k edges64_2 hRoot_2_105 cH_2_105_2_0) (r2Chunk 482 bands131k edges64_2 hRoot_2_105 cH_2_105_2_1)) cH_2_105_2_exp))) (catOK 50 (catOK 30 (expR2 491 16 hRoot_2_105 (catOK 16 (r2Chunk 491 bands131k edges64_2 hRoot_2_105 cH_2_105_3_0) (r2Chunk 499 bands131k edges64_2 hRoot_2_105 cH_2_105_3_1)) cH_2_105_3_exp) (castS8 (catOK 14 (r2Chunk 507 bands131k edges64_2 hRoot_2_105 cH_2_105_4_0) (r2Chunk 514 bands131k edges64_2 hRoot_2_105 cH_2_105_4_1)))) (catOK 20 (castS8 (r2Chunk 521 bands131k edges64_2 hRoot_2_105 cH_2_105_5_0)) (castS8 (r2Chunk 532 bands131k edges64_2 hRoot_2_105 cH_2_105_6_0))))) cH_2_105
end Task4791Bundle
