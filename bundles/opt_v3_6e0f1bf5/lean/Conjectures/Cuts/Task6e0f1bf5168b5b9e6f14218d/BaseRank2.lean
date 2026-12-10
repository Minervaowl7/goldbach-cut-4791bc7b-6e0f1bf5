import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.BaseRank1

namespace Task4791Rank
open Low43 Low43.LogShort Low43.Density Low43.SharpLong Low43.Rank Low43.CRTBase
private def rankV_2451570 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 17 1 (stepFast 2 11 1 (stepFast 2 5 1 (stepFast 2 3 1 (rank0 2)))))))
private theorem correctV_2451570 : RankCorrect 2 2451570 rankV_2451570 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def psV_2624622 : List ℕ := [2, 3, 7, 11, 13, 19, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_2624622 : CRTBase.Bounds 2624622 570240 24144054 24714294 :=
  bounds_of_chunks (w := 48) (chunkLen := 262144) (ps := psV_2624622)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro p hp; simp only [psV_2624622, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide +kernel)
private def rankV_2624622 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 13 1 (stepFast 2 11 1 (stepFast 2 7 1 (stepFast 2 3 1 (rank0 2)))))))
private theorem correctV_2624622 : RankCorrect 2 2624622 rankV_2624622 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def psV_2897310 : List ℕ := [2, 3, 5, 13, 17, 19, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_2897310 : CRTBase.Bounds 2897310 608256 23337870 23946126 :=
  bounds_of_chunks (w := 48) (chunkLen := 262144) (ps := psV_2897310)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro p hp; simp only [psV_2897310, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide +kernel)
private def rankV_2897310 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 17 1 (stepFast 2 13 1 (stepFast 2 5 1 (stepFast 2 3 1 (rank0 2)))))))
private theorem correctV_2897310 : RankCorrect 2 2897310 rankV_2897310 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def psV_3233230 : List ℕ := [2, 5, 7, 11, 13, 17, 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_3233230 : CRTBase.Bounds 3233230 829440 23848670 24678110 :=
  bounds_of_chunks (w := 48) (chunkLen := 262144) (ps := psV_3233230)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro p hp; simp only [psV_3233230, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide +kernel)
private def rankV_3233230 : ℕ → ℕ → ℕ := (stepFast 2 19 1 (stepFast 2 17 1 (stepFast 2 13 1 (stepFast 2 11 1 (stepFast 2 7 1 (stepFast 2 5 1 (rank0 2)))))))
private theorem correctV_3233230 : RankCorrect 2 3233230 rankV_3233230 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def psV_3432198 : List ℕ := [2, 3, 7, 11, 17, 19, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_3432198 : CRTBase.Bounds 3432198 760320 31115304 31875624 :=
  bounds_of_chunks (w := 48) (chunkLen := 262144) (ps := psV_3432198)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro p hp; simp only [psV_3432198, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide +kernel)
private def rankV_3432198 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 17 1 (stepFast 2 11 1 (stepFast 2 7 1 (stepFast 2 3 1 (rank0 2)))))))
private theorem correctV_3432198 : RankCorrect 2 3432198 rankV_3432198 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def psV_3913910 : List ℕ := [2, 5, 7, 11, 13, 17, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_3913910 : CRTBase.Bounds 3913910 1013760 28743000 29756760 :=
  bounds_of_chunks (w := 48) (chunkLen := 262144) (ps := psV_3913910)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro p hp; simp only [psV_3913910, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide +kernel)
private def rankV_3913910 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 17 1 (stepFast 2 13 1 (stepFast 2 11 1 (stepFast 2 7 1 (stepFast 2 5 1 (rank0 2)))))))
private theorem correctV_3913910 : RankCorrect 2 3913910 rankV_3913910 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def psV_4056234 : List ℕ := [2, 3, 7, 13, 17, 19, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_4056234 : CRTBase.Bounds 4056234 912384 27740364 28652748 :=
  bounds_of_chunks (w := 48) (chunkLen := 262144) (ps := psV_4056234)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro p hp; simp only [psV_4056234, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide +kernel)
private def rankV_4056234 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 17 1 (stepFast 2 13 1 (stepFast 2 7 1 (stepFast 2 3 1 (rank0 2)))))))
private theorem correctV_4056234 : RankCorrect 2 4056234 rankV_4056234 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def psV_4374370 : List ℕ := [2, 5, 7, 11, 13, 19, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_4374370 : CRTBase.Bounds 4374370 1140480 31607070 32747550 :=
  bounds_of_chunks (w := 48) (chunkLen := 262144) (ps := psV_4374370)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro p hp; simp only [psV_4374370, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide +kernel)
private def rankV_4374370 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 13 1 (stepFast 2 11 1 (stepFast 2 7 1 (stepFast 2 5 1 (rank0 2)))))))
private theorem correctV_4374370 : RankCorrect 2 4374370 rankV_4374370 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def psV_5720330 : List ℕ := [2, 5, 7, 11, 17, 19, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_5720330 : CRTBase.Bounds 5720330 1520640 45609080 47129720 :=
  bounds_of_chunks (w := 48) (chunkLen := 262144) (ps := psV_5720330)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro p hp; simp only [psV_5720330, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide +kernel)
private def rankV_5720330 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 17 1 (stepFast 2 11 1 (stepFast 2 7 1 (stepFast 2 5 1 (rank0 2)))))))
private theorem correctV_5720330 : RankCorrect 2 5720330 rankV_5720330 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def psV_6374082 : List ℕ := [2, 3, 11, 13, 17, 19, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_6374082 : CRTBase.Bounds 6374082 1520640 46139874 47660514 :=
  bounds_of_chunks (w := 48) (chunkLen := 262144) (ps := psV_6374082)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro p hp; simp only [psV_6374082, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide +kernel)
private def rankV_6374082 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 17 1 (stepFast 2 13 1 (stepFast 2 11 1 (stepFast 2 3 1 (rank0 2)))))))
private theorem correctV_6374082 : RankCorrect 2 6374082 rankV_6374082 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def psV_6760390 : List ℕ := [2, 5, 7, 13, 17, 19, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_6760390 : CRTBase.Bounds 6760390 1824768 51117304 52942072 :=
  bounds_of_chunks (w := 48) (chunkLen := 262144) (ps := psV_6760390)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro p hp; simp only [psV_6760390, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide +kernel)
private def rankV_6760390 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 17 1 (stepFast 2 13 1 (stepFast 2 7 1 (stepFast 2 5 1 (rank0 2)))))))
private theorem correctV_6760390 : RankCorrect 2 6760390 rankV_6760390 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def psV_10623470 : List ℕ := [2, 5, 11, 13, 17, 19, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_10623470 : CRTBase.Bounds 10623470 3041280 93411670 96452950 :=
  bounds_of_chunks (w := 48) (chunkLen := 262144) (ps := psV_10623470)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro p hp; simp only [psV_10623470, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide +kernel)
private def rankV_10623470 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 17 1 (stepFast 2 13 1 (stepFast 2 11 1 (stepFast 2 5 1 (rank0 2)))))))
private theorem correctV_10623470 : RankCorrect 2 10623470 rankV_10623470 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def psV_14872858 : List ℕ := [2, 7, 11, 13, 17, 19, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_14872858 : CRTBase.Bounds 14872858 4561920 123000702 127562622 :=
  bounds_of_chunks (w := 48) (chunkLen := 262144) (ps := psV_14872858)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro p hp; simp only [psV_14872858, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide +kernel)
private def rankV_14872858 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 17 1 (stepFast 2 13 1 (stepFast 2 11 1 (stepFast 2 7 1 (rank0 2)))))))
private theorem correctV_14872858 : RankCorrect 2 14872858 rankV_14872858 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def psV_31870410 : List ℕ := [2, 3, 5, 11, 13, 17, 19, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_31870410 : CRTBase.Bounds 31870410 6082560 332619210 338701770 :=
  bounds_of_chunks (w := 48) (chunkLen := 262144) (ps := psV_31870410)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro p hp; simp only [psV_31870410, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide +kernel)
private def rankV_31870410 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 17 1 (stepFast 2 13 1 (stepFast 2 11 1 (stepFast 2 5 1 (stepFast 2 3 1 (rank0 2))))))))
private theorem correctV_31870410 : RankCorrect 2 31870410 rankV_31870410 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  have a7 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a6
  exact a7
private def psV_44618574 : List ℕ := [2, 3, 7, 11, 13, 17, 19, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_44618574 : CRTBase.Bounds 44618574 9123840 515517024 524640864 :=
  bounds_of_chunks (w := 48) (chunkLen := 262144) (ps := psV_44618574)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro p hp; simp only [psV_44618574, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide +kernel)
private def rankV_44618574 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 17 1 (stepFast 2 13 1 (stepFast 2 11 1 (stepFast 2 7 1 (stepFast 2 3 1 (rank0 2))))))))
private theorem correctV_44618574 : RankCorrect 2 44618574 rankV_44618574 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  have a7 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a6
  exact a7
private def psV_74364290 : List ℕ := [2, 5, 7, 11, 13, 17, 19, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_74364290 : CRTBase.Bounds 74364290 18247680 873539810 891787490 :=
  bounds_of_chunks (w := 48) (chunkLen := 262144) (ps := psV_74364290)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro p hp; simp only [psV_74364290, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide +kernel)
private def rankV_74364290 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 17 1 (stepFast 2 13 1 (stepFast 2 11 1 (stepFast 2 7 1 (stepFast 2 5 1 (rank0 2))))))))
private theorem correctV_74364290 : RankCorrect 2 74364290 rankV_74364290 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 5) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  have a7 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a6
  exact a7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_9 : ErrorBound 9 wheel43 (rho 9) (uniform 9) := by
  have t0 := base_of_bounds (q := 9) (by decide) (by decide) (by decide) bounds_74364290
    (origins_of_check (e := 8026087410) (z := 8262699) (by decide) correctV_74364290 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_15 : ErrorBound 15 wheel43 (rho 15) (uniform 15) := by
  have t0 := base_of_bounds (q := 15) (by decide) (by decide) (by decide) bounds_14872858
    (origins_of_check (e := 1913439330) (z := 7932191) (by decide) correctV_14872858 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_21 : ErrorBound 21 wheel43 (rho 21) (uniform 21) := by
  have t0 := base_of_bounds (q := 21) (by decide) (by decide) (by decide) bounds_10623470
    (origins_of_check (e := 2312345640) (z := 9611711) (by decide) correctV_10623470 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_25 : ErrorBound 25 wheel43 (rho 25) (uniform 25) := by
  have t0 := base_of_bounds (q := 25) (by decide) (by decide) (by decide) bounds_44618574
    (origins_of_check (e := 17354786130) (z := 1784743) (by decide) correctV_44618574 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_27 : ErrorBound 27 wheel43 (rho 27) (uniform 27) := by
  have t0 := base_of_bounds (q := 27) (by decide) (by decide) (by decide) bounds_74364290
    (origins_of_check (e := 28093933890) (z := 2754233) (by decide) correctV_74364290 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_33 : ErrorBound 33 wheel43 (rho 33) (uniform 33) := by
  have t0 := base_of_bounds (q := 33) (by decide) (by decide) (by decide) bounds_6760390
    (origins_of_check (e := 2639459856) (z := 4711787) (by decide) correctV_6760390 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_35 : ErrorBound 35 wheel43 (rho 35) (uniform 35) := by
  have t0 := base_of_bounds (q := 35) (by decide) (by decide) (by decide) bounds_6374082
    (origins_of_check (e := 1986822090) (z := 4917149) (by decide) correctV_6374082 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_39 : ErrorBound 39 wheel43 (rho 39) (uniform 39) := by
  have t0 := base_of_bounds (q := 39) (by decide) (by decide) (by decide) bounds_5720330
    (origins_of_check (e := 2146956900) (z := 4546929) (by decide) correctV_5720330 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_45 : ErrorBound 45 wheel43 (rho 45) (uniform 45) := by
  have t0 := base_of_bounds (q := 45) (by decide) (by decide) (by decide) bounds_14872858
    (origins_of_check (e := 9755989650) (z := 7601683) (by decide) correctV_14872858 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_49 : ErrorBound 49 wheel43 (rho 49) (uniform 49) := by
  have t0 := base_of_bounds (q := 49) (by decide) (by decide) (by decide) bounds_31870410
    (origins_of_check (e := 20803280850) (z := 20813329) (by decide) correctV_31870410 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_51 : ErrorBound 51 wheel43 (rho 51) (uniform 51) := by
  have t0 := base_of_bounds (q := 51) (by decide) (by decide) (by decide) bounds_4374370
    (origins_of_check (e := 2601865860) (z := 2230071) (by decide) correctV_4374370 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_55 : ErrorBound 55 wheel43 (rho 55) (uniform 55) := by
  have t0 := base_of_bounds (q := 55) (by decide) (by decide) (by decide) bounds_4056234
    (origins_of_check (e := 2646746916) (z := 2286241) (by decide) correctV_4056234 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_57 : ErrorBound 57 wheel43 (rho 57) (uniform 57) := by
  have t0 := base_of_bounds (q := 57) (by decide) (by decide) (by decide) bounds_3913910
    (origins_of_check (e := 2776374480) (z := 2334613) (by decide) correctV_3913910 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_63 : ErrorBound 63 wheel43 (rho 63) (uniform 63) := by
  have t0 := base_of_bounds (q := 63) (by decide) (by decide) (by decide) bounds_10623470
    (origins_of_check (e := 9518540130) (z := 10286217) (by decide) correctV_10623470 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_65 : ErrorBound 65 wheel43 (rho 65) (uniform 65) := by
  have t0 := base_of_bounds (q := 65) (by decide) (by decide) (by decide) bounds_3432198
    (origins_of_check (e := 3050091990) (z := 2270531) (by decide) correctV_3432198 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_69 : ErrorBound 69 wheel43 (rho 69) (uniform 69) := by
  have t0 := base_of_bounds (q := 69) (by decide) (by decide) (by decide) bounds_3233230
    (origins_of_check (e := 2333269440) (z := 1499469) (by decide) correctV_3233230 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_75 : ErrorBound 75 wheel43 (rho 75) (uniform 75) := by
  have t0 := base_of_bounds (q := 75) (by decide) (by decide) (by decide) bounds_14872858
    (origins_of_check (e := 14698332660) (z := 10510153) (by decide) correctV_14872858 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_77 : ErrorBound 77 wheel43 (rho 77) (uniform 77) := by
  have t0 := base_of_bounds (q := 77) (by decide) (by decide) (by decide) bounds_2897310
    (origins_of_check (e := 2258167032) (z := 2709173) (by decide) correctV_2897310 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_81 : ErrorBound 81 wheel43 (rho 81) (uniform 81) := by
  have t0 := base_of_bounds (q := 81) (by decide) (by decide) (by decide) bounds_74364290
    (origins_of_check (e := 90305309160) (z := 50494271) (by decide) correctV_74364290 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_85 : ErrorBound 85 wheel43 (rho 85) (uniform 85) := by
  have t0 := base_of_bounds (q := 85) (by decide) (by decide) (by decide) bounds_2624622
    (origins_of_check (e := 2966840250) (z := 988093) (by decide) correctV_2624622 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_87 : ErrorBound 87 wheel43 (rho 87) (uniform 87) := by
  have t0 := base_of_bounds (q := 87) (by decide) (by decide) (by decide) bounds_74364290
    (origins_of_check (e := 106364491860) (z := 18804763) (by decide) correctV_74364290 (by decide +kernel))
  have t1 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have final := wheel_transfer (k := 4) t4 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_91 : ErrorBound 91 wheel43 (rho 91) (uniform 91) := by
  have t0 := base_of_bounds (q := 91) (by decide) (by decide) (by decide) bounds_2451570
    (origins_of_check (e := 2063905800) (z := 80821) (by decide) correctV_2451570 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_93 : ErrorBound 93 wheel43 (rho 93) (uniform 93) := by
  have t0 := base_of_bounds (q := 93) (by decide) (by decide) (by decide) bounds_74364290
    (origins_of_check (e := 114169238370) (z := 36782337) (by decide) correctV_74364290 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have final := wheel_transfer (k := 4) t4 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_95 : ErrorBound 95 wheel43 (rho 95) (uniform 95) := by
  have t0 := base_of_bounds (q := 95) (by decide) (by decide) (by decide) bounds_2348346
    (origins_of_check (e := 2265366510) (z := 1087655) (by decide) correctV_2348346 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_99 : ErrorBound 99 wheel43 (rho 99) (uniform 99) := by
  have t0 := base_of_bounds (q := 99) (by decide) (by decide) (by decide) bounds_6760390
    (origins_of_check (e := 7918379568) (z := 3824059) (by decide) correctV_6760390 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound_105 : ErrorBound 105 wheel43 (rho 105) (uniform 105) := by
  have t0 := base_of_bounds (q := 105) (by decide) (by decide) (by decide) bounds_2124694
    (origins_of_check (e := 1951378110) (z := 222587) (by decide) correctV_2124694 (by decide +kernel))
  have t1 := Density.lift (p := 29) (by decide) (by decide) (by decide) (by decide +kernel) t0
  have t2 := Density.lift (p := 31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := Density.lift (p := 37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := Density.lift (p := 41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := Density.lift (p := 43) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer (k := 4) t5 (by decide) (by decide)
  intro a ha hc x hx
  have res := final a ha hc x hx
  norm_num [rho, denominator, phi26, numerator, primorial43, uniform, uniformNum, uniformDen] at res ⊢
  exact res
theorem errorBound_all {q : ℕ} (hq : q ∈ mods26) : ErrorBound q wheel43 (rho q) (uniform q) := by
  simp only [mods26, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound_9
  · exact bound_15
  · exact bound_21
  · exact bound_25
  · exact bound_27
  · exact bound_33
  · exact bound_35
  · exact bound_39
  · exact bound_45
  · exact bound_49
  · exact bound_51
  · exact bound_55
  · exact bound_57
  · exact bound_63
  · exact bound_65
  · exact bound_69
  · exact bound_75
  · exact bound_77
  · exact bound_81
  · exact bound_85
  · exact bound_87
  · exact bound_91
  · exact bound_93
  · exact bound_95
  · exact bound_99
  · exact bound_105
theorem longD_ok {q : ℕ} (hq : q ∈ mods26) : 4 * uniform q + 3 * endpointError q ≤ 3 * (longD q : ℝ) := by
  simp only [mods26, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [uniform, uniformNum, uniformDen, endpointError, errNum, denominator, phi26, primorial43, longD]
end Task4791Rank
