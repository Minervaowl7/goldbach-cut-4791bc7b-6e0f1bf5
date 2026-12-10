import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseCD3

namespace Task4791Tiers
open Finset Cyclo43.Words Cyclo43.MomentLaw Low43.LogShort Low43.BinTransfer Polynomial
open Task4791Edges Task4791Bridge Task4791Specs Task4791Rank
open Low43.HistLanes (remainder reach)
open Low43.CommonBands (repeatBits)
open Low43.HistSwap (dswap swapMask applySwaps ValidL rho tgt)
open scoped Polynomial
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_R1_0 : Cache (computeBand0R1L 0 40) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_R1_1 : Cache (computeBand0R1L 40 40) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_R1_2 : Cache (computeBand0R1L 80 40) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_R1_3 : Cache (computeBand0R1L 120 40) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_R1_4 : Cache (computeBand0R1L 160 40) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_R1_5 : Cache (computeBand0R1L 200 40) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_R1_6 : Cache (computeBand0R1L 240 40) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_R1_7 : Cache (computeBand0R1L 280 40) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_R1 : Cache ((((cB0_R1_0.val + (cB0_R1_1.val <<< (16384 * 40))) + ((cB0_R1_2.val + (cB0_R1_3.val <<< (16384 * 40))) <<< (16384 * 80))) + (((cB0_R1_4.val + (cB0_R1_5.val <<< (16384 * 40))) + ((cB0_R1_6.val + (cB0_R1_7.val <<< (16384 * 40))) <<< (16384 * 80))) <<< (16384 * 160)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_0_0 : Cache (computeBand0R2L 320 16 (bandW0 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_0_1 : Cache (computeBand0R2L 336 16 (bandW0 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_0_2 : Cache (computeBand0R2L 352 16 (bandW0 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_0_3 : Cache (computeBand0R2L 368 16 (bandW0 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_0_4 : Cache (computeBand0R2L 384 16 (bandW0 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_0_5 : Cache (computeBand0R2L 400 16 (bandW0 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_0_6 : Cache (computeBand0R2L 416 16 (bandW0 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_0_7 : Cache (computeBand0R2L 432 14 (bandW0 0)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_0 : Cache ((((cB0_0_0.val + (cB0_0_1.val <<< (16384 * bandW0 0 * 16))) + ((cB0_0_2.val + (cB0_0_3.val <<< (16384 * bandW0 0 * 16))) <<< (16384 * bandW0 0 * 32))) + (((cB0_0_4.val + (cB0_0_5.val <<< (16384 * bandW0 0 * 16))) + ((cB0_0_6.val + (cB0_0_7.val <<< (16384 * bandW0 0 * 16))) <<< (16384 * bandW0 0 * 32))) <<< (16384 * bandW0 0 * 64)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_1_0 : Cache (computeBand0R2L 446 7 (bandW0 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_1_1 : Cache (computeBand0R2L 453 7 (bandW0 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_1_2 : Cache (computeBand0R2L 460 6 (bandW0 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_1_3 : Cache (computeBand0R2L 466 6 (bandW0 1)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_1 : Cache (((cB0_1_0.val + (cB0_1_1.val <<< (16384 * bandW0 1 * 7))) + ((cB0_1_2.val + (cB0_1_3.val <<< (16384 * bandW0 1 * 6))) <<< (16384 * bandW0 1 * 14)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_2_0 : Cache (computeBand0R2L 472 5 (bandW0 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_2_1 : Cache (computeBand0R2L 477 5 (bandW0 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_2_2 : Cache (computeBand0R2L 482 5 (bandW0 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_2_3 : Cache (computeBand0R2L 487 4 (bandW0 2)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_2 : Cache (((cB0_2_0.val + (cB0_2_1.val <<< (16384 * bandW0 2 * 5))) + ((cB0_2_2.val + (cB0_2_3.val <<< (16384 * bandW0 2 * 5))) <<< (16384 * bandW0 2 * 10)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_3_0 : Cache (computeBand0R2L 491 4 (bandW0 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_3_1 : Cache (computeBand0R2L 495 4 (bandW0 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_3_2 : Cache (computeBand0R2L 499 4 (bandW0 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_3_3 : Cache (computeBand0R2L 503 4 (bandW0 3)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_3 : Cache (((cB0_3_0.val + (cB0_3_1.val <<< (16384 * bandW0 3 * 4))) + ((cB0_3_2.val + (cB0_3_3.val <<< (16384 * bandW0 3 * 4))) <<< (16384 * bandW0 3 * 8)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_4_0 : Cache (computeBand0R2L 507 3 (bandW0 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_4_1 : Cache (computeBand0R2L 510 3 (bandW0 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_4_2 : Cache (computeBand0R2L 513 3 (bandW0 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_4_3 : Cache (computeBand0R2L 516 3 (bandW0 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_4_4 : Cache (computeBand0R2L 519 2 (bandW0 4)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_4 : Cache (((cB0_4_0.val + (cB0_4_1.val <<< (16384 * bandW0 4 * 3))) + ((cB0_4_2.val + ((cB0_4_3.val + (cB0_4_4.val <<< (16384 * bandW0 4 * 3))) <<< (16384 * bandW0 4 * 3))) <<< (16384 * bandW0 4 * 6)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_5_0 : Cache (computeBand0R2L 521 3 (bandW0 5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_5_1 : Cache (computeBand0R2L 524 3 (bandW0 5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_5_2 : Cache (computeBand0R2L 527 3 (bandW0 5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_5_3 : Cache (computeBand0R2L 530 2 (bandW0 5)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_5 : Cache (((cB0_5_0.val + (cB0_5_1.val <<< (16384 * bandW0 5 * 3))) + ((cB0_5_2.val + (cB0_5_3.val <<< (16384 * bandW0 5 * 3))) <<< (16384 * bandW0 5 * 6)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_6_0 : Cache (computeBand0R2L 532 3 (bandW0 6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_6_1 : Cache (computeBand0R2L 535 3 (bandW0 6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_6_2 : Cache (computeBand0R2L 538 3 (bandW0 6)) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB0_6 : Cache ((cB0_6_0.val + ((cB0_6_1.val + (cB0_6_2.val <<< (16384 * bandW0 6 * 3))) <<< (16384 * bandW0 6 * 3)))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def bands524k : TierBands 0 where
  htk := by decide
  bR1 := cB0_R1.val; b0 := cB0_0.val; b1 := cB0_1.val; b2 := cB0_2.val; b3 := cB0_3.val; b4 := cB0_4.val; b5 := cB0_5.val; b6 := cB0_6.val
  hR1 := by rw [cB0_R1.eq]; simpa only [Nat.zero_add] using (cat2_packed (s1 := 0) (s2 := 160) (n1 := 160) (n2 := 160) (N := 320) (by decide) (by decide) (cat2_packed (s1 := 0) (s2 := 80) (n1 := 80) (n2 := 80) (N := 160) (by decide) (by decide) (cat2_packed (s1 := 0) (s2 := 40) (n1 := 40) (n2 := 40) (N := 80) (by decide) (by decide) (cB0_R1_0.eq.trans (computeBand0R1L_eq (by decide))) (cB0_R1_1.eq.trans (computeBand0R1L_eq (by decide)))) (cat2_packed (s1 := 80) (s2 := 120) (n1 := 40) (n2 := 40) (N := 80) (by decide) (by decide) (cB0_R1_2.eq.trans (computeBand0R1L_eq (by decide))) (cB0_R1_3.eq.trans (computeBand0R1L_eq (by decide))))) (cat2_packed (s1 := 160) (s2 := 240) (n1 := 80) (n2 := 80) (N := 160) (by decide) (by decide) (cat2_packed (s1 := 160) (s2 := 200) (n1 := 40) (n2 := 40) (N := 80) (by decide) (by decide) (cB0_R1_4.eq.trans (computeBand0R1L_eq (by decide))) (cB0_R1_5.eq.trans (computeBand0R1L_eq (by decide)))) (cat2_packed (s1 := 240) (s2 := 280) (n1 := 40) (n2 := 40) (N := 80) (by decide) (by decide) (cB0_R1_6.eq.trans (computeBand0R1L_eq (by decide))) (cB0_R1_7.eq.trans (computeBand0R1L_eq (by decide))))))
  h0 := by rw [cB0_0.eq]; exact (cat2_packed (s1 := 320) (s2 := 384) (n1 := 64) (n2 := 62) (N := 126) (by decide) (by decide) (cat2_packed (s1 := 320) (s2 := 352) (n1 := 32) (n2 := 32) (N := 64) (by decide) (by decide) (cat2_packed (s1 := 320) (s2 := 336) (n1 := 16) (n2 := 16) (N := 32) (by decide) (by decide) (cB0_0_0.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 0) (by decide) (by decide) (by decide)))) (cB0_0_1.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 0) (by decide) (by decide) (by decide))))) (cat2_packed (s1 := 352) (s2 := 368) (n1 := 16) (n2 := 16) (N := 32) (by decide) (by decide) (cB0_0_2.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 0) (by decide) (by decide) (by decide)))) (cB0_0_3.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 0) (by decide) (by decide) (by decide)))))) (cat2_packed (s1 := 384) (s2 := 416) (n1 := 32) (n2 := 30) (N := 62) (by decide) (by decide) (cat2_packed (s1 := 384) (s2 := 400) (n1 := 16) (n2 := 16) (N := 32) (by decide) (by decide) (cB0_0_4.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 0) (by decide) (by decide) (by decide)))) (cB0_0_5.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 0) (by decide) (by decide) (by decide))))) (cat2_packed (s1 := 416) (s2 := 432) (n1 := 16) (n2 := 14) (N := 30) (by decide) (by decide) (cB0_0_6.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 0) (by decide) (by decide) (by decide)))) (cB0_0_7.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 0) (by decide) (by decide) (by decide)))))))
  h1 := by rw [cB0_1.eq]; exact (cat2_packed (s1 := 446) (s2 := 460) (n1 := 14) (n2 := 12) (N := 26) (by decide) (by decide) (cat2_packed (s1 := 446) (s2 := 453) (n1 := 7) (n2 := 7) (N := 14) (by decide) (by decide) (cB0_1_0.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 1) (by decide) (by decide) (by decide)))) (cB0_1_1.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 1) (by decide) (by decide) (by decide))))) (cat2_packed (s1 := 460) (s2 := 466) (n1 := 6) (n2 := 6) (N := 12) (by decide) (by decide) (cB0_1_2.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 1) (by decide) (by decide) (by decide)))) (cB0_1_3.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 1) (by decide) (by decide) (by decide))))))
  h2 := by rw [cB0_2.eq]; exact (cat2_packed (s1 := 472) (s2 := 482) (n1 := 10) (n2 := 9) (N := 19) (by decide) (by decide) (cat2_packed (s1 := 472) (s2 := 477) (n1 := 5) (n2 := 5) (N := 10) (by decide) (by decide) (cB0_2_0.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 2) (by decide) (by decide) (by decide)))) (cB0_2_1.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 2) (by decide) (by decide) (by decide))))) (cat2_packed (s1 := 482) (s2 := 487) (n1 := 5) (n2 := 4) (N := 9) (by decide) (by decide) (cB0_2_2.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 2) (by decide) (by decide) (by decide)))) (cB0_2_3.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 2) (by decide) (by decide) (by decide))))))
  h3 := by rw [cB0_3.eq]; exact (cat2_packed (s1 := 491) (s2 := 499) (n1 := 8) (n2 := 8) (N := 16) (by decide) (by decide) (cat2_packed (s1 := 491) (s2 := 495) (n1 := 4) (n2 := 4) (N := 8) (by decide) (by decide) (cB0_3_0.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 3) (by decide) (by decide) (by decide)))) (cB0_3_1.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 3) (by decide) (by decide) (by decide))))) (cat2_packed (s1 := 499) (s2 := 503) (n1 := 4) (n2 := 4) (N := 8) (by decide) (by decide) (cB0_3_2.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 3) (by decide) (by decide) (by decide)))) (cB0_3_3.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 3) (by decide) (by decide) (by decide))))))
  h4 := by rw [cB0_4.eq]; exact (cat2_packed (s1 := 507) (s2 := 513) (n1 := 6) (n2 := 8) (N := 14) (by decide) (by decide) (cat2_packed (s1 := 507) (s2 := 510) (n1 := 3) (n2 := 3) (N := 6) (by decide) (by decide) (cB0_4_0.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 4) (by decide) (by decide) (by decide)))) (cB0_4_1.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 4) (by decide) (by decide) (by decide))))) (cat2_packed (s1 := 513) (s2 := 516) (n1 := 3) (n2 := 5) (N := 8) (by decide) (by decide) (cB0_4_2.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 4) (by decide) (by decide) (by decide)))) (cat2_packed (s1 := 516) (s2 := 519) (n1 := 3) (n2 := 2) (N := 5) (by decide) (by decide) (cB0_4_3.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 4) (by decide) (by decide) (by decide)))) (cB0_4_4.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 4) (by decide) (by decide) (by decide)))))))
  h5 := by rw [cB0_5.eq]; exact (cat2_packed (s1 := 521) (s2 := 527) (n1 := 6) (n2 := 5) (N := 11) (by decide) (by decide) (cat2_packed (s1 := 521) (s2 := 524) (n1 := 3) (n2 := 3) (N := 6) (by decide) (by decide) (cB0_5_0.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 5) (by decide) (by decide) (by decide)))) (cB0_5_1.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 5) (by decide) (by decide) (by decide))))) (cat2_packed (s1 := 527) (s2 := 530) (n1 := 3) (n2 := 2) (N := 5) (by decide) (by decide) (cB0_5_2.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 5) (by decide) (by decide) (by decide)))) (cB0_5_3.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 5) (by decide) (by decide) (by decide))))))
  h6 := by rw [cB0_6.eq]; exact (cat2_packed (s1 := 532) (s2 := 535) (n1 := 3) (n2 := 6) (N := 9) (by decide) (by decide) (cB0_6_0.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 6) (by decide) (by decide) (by decide)))) (cat2_packed (s1 := 535) (s2 := 538) (n1 := 3) (n2 := 3) (N := 6) (by decide) (by decide) (cB0_6_1.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 6) (by decide) (by decide) (by decide)))) (cB0_6_2.eq.trans (computeBand0R2L_eq (by decide) (by decide) (by decide) (b0R2_gap (bi := 6) (by decide) (by decide) (by decide))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cB1_R1_0 : Cache (computeCoarsenBandL 1 0 80 1 ((bands524k.bR1 >>> (16384 * 0)) &&& ((1 <<< (16384 * 80)) - 1))) := by refine ⟨?v, ?c⟩; case c => reduce; rfl
end Task4791Tiers
