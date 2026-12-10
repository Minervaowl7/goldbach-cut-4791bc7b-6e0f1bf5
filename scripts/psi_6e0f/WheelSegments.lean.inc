-- 一个分段的输入、输出都是精确的前缀计数。所有分段都由内核独立核验。
private structure WheelPlan where
  w : ℕ
  len : ℕ
  v : ℕ
  ph : ℕ
  lo : ℕ
  hi : ℕ
  fixed : List ℕ
  varying : List ℕ

private def runSegment (s : WheelPlan) (n start c : ℕ) : Option ℕ :=
  wheelChunkLoop s.w s.len s.v s.ph s.lo s.hi (Low43.HistLanes.ones s.w s.len)
    (sieve s.w s.len s.fixed) (s.ph * Low43.HistLanes.prefixW s.w s.len (Low43.HistLanes.ones s.w s.len))
    (Low43.HistLanes.ones s.w s.len * (1 <<< (s.w - 1))) (mkMarks s.w s.len s.varying) n start c

-- 拼接时仅需比较边界索引，避免为判断两个类型相等再次展开整段计算。
private structure Segment (s : WheelPlan) (n start c last : ℕ) : Prop where
  checked : runSegment s n start c = some last

private theorem joinSegments {s : WheelPlan} {n m start c mid last : ℕ}
    (first : Segment s n start c mid)
    (second : Segment s m (start + n * s.len) mid last) :
    Segment s (n + m) start c last := by
  obtain ⟨left⟩ := first
  obtain ⟨right⟩ := second
  constructor
  unfold runSegment at *
  induction n generalizing start c with
  | zero =>
    simp only [wheelChunkLoop, Option.some.injEq] at left
    simpa only [Nat.zero_add, Nat.zero_mul, Nat.add_zero, left] using right
  | succ n ih =>
    rw [Nat.succ_add, wheelChunkLoop]
    rw [wheelChunkLoop] at left
    split at left
    · contradiction
    · apply ih left
      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_right_comm] at right
      exact right

private theorem finishWheel (s : WheelPlan) (hrem : Nat.mod s.v s.len = 0)
    (allSegments : Segment s (s.v / s.len) 0 0 s.ph) :
    wheelChunkTest s.w s.len s.v s.ph s.lo s.hi s.fixed s.varying = true := by
  obtain ⟨check⟩ := allSegments
  unfold wheelChunkTest
  unfold runSegment at check
  simp only [hrem, beq_self_eq_true, ↓reduceIte, check]
