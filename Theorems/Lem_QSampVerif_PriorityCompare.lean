import Theorems.Lem_QSampVerif_ThresholdInterleave
import Theorems.Lem_QSampVerif_HonestSourceEvalPacket
import Theorems.Lem_QSampVerif_FiniteStateReadout
import Theorems.Lem_QSampVerif_UnaryTupleArithmetic

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private def priorityCompareStep : Ordering × Option Bool → Bool → Ordering × Option Bool
  | (order,none), b => (order,some b)
  | (order,some a), b => (if a = b then order else if a then .gt else .lt,none)

private def thresholdComparison (l r : ℕ) (tie : Ordering) : Ordering :=
  if l < r then .lt else if r < l then .gt else tie

private theorem priorityCompareStep_correct (l r : Str) (h : l.length = r.length) (o : Ordering) :
    (ComparatorEmitter.intervalInput l r).foldl priorityCompareStep (o,none) =
      (thresholdComparison (thresholdNumber l) (thresholdNumber r) o,none) := by
  induction l generalizing r o with
  | nil => cases r <;> simp_all [ComparatorEmitter.intervalInput,thresholdNumber,thresholdComparison]
  | cons a l ih =>
    cases r with
    | nil => simp at h
    | cons b r =>
      have hWidth : l.length = r.length := Nat.succ.inj h
      simp only [ComparatorEmitter.intervalInput,List.foldl_cons,priorityCompareStep,ih r hWidth,thresholdNumber]
      congr 1
      cases a <;> cases b <;>
        simp only [Bool.toNat_false,Bool.toNat_true,Nat.zero_add,thresholdComparison,reduceCtorEq,if_false,if_true]
      all_goals split_ifs <;> first | rfl | omega

/-- Compare the two equal-width fair words and return the less-than and
equality bits. Each more significant bit takes precedence over earlier bits. -/
theorem comparePriorityWords_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ l r : Str, l.length = r.length →
      f (tup [l,r]) = [decide (thresholdNumber l < thresholdNumber r),decide (thresholdNumber l = thresholdNumber r)] := by
  obtain ⟨interleave,hInterleave,hEq⟩ := ThresholdInterleave.interleave_polytime
  let answer (s : Ordering × Option Bool) : Str := [s.1 == .lt,s.1 == .eq]
  let compare := fun w : Str => answer (w.foldl priorityCompareStep (.eq,none))
  have hCompare : PolyTimeComputable compare := FiniteStateReadout.polytime priorityCompareStep answer (.eq,none)
  refine ⟨compare ∘ interleave,hCompare.comp hInterleave,?_⟩
  intro l r h
  change answer ((interleave (tup [l,r])).foldl priorityCompareStep (.eq,none)) = _
  rw [hEq l r h,priorityCompareStep_correct l r h]
  rcases lt_trichotomy (thresholdNumber l) (thresholdNumber r) with hl | he | hg
  · simp [answer,thresholdComparison,hl,hl.ne]
  · simp [answer,thresholdComparison,he]
  · simp [answer,thresholdComparison,hg,not_lt_of_gt hg,hg.ne.symm]

/-- Output one tally mark exactly for a strict priority predecessor.
The index field resolves all ties, including tapes with repeated priorities. -/
theorem priorityPredecessor_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (l r : Str) (i j : ℕ), l.length = r.length →
      f (tup [l,r,unary i,unary j]) = unary (if
        thresholdNumber l < thresholdNumber r ∨ thresholdNumber l = thresholdNumber r ∧ i < j then 1 else 0) := by
  obtain ⟨compare,hCompare,hc⟩ := comparePriorityWords_polytime
  obtain ⟨indexLt,hIndexLt,hi⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (constant 1) (constant 0)
  obtain ⟨test,hTest,ht⟩ := FiniteStateReadout.bounded_polytime 3 (fun w =>
    if w.getD 0 false || (w.getD 1 false && w.getD 2 false) then [true] else [])
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  refine ⟨fun w => test (compare (tup [field 0 w,field 1 w]) ++ indexLt (tup [field 2 w,field 3 w])),
    hTest.comp ((hCompare.comp ((hField 0).tup2 (hField 1))).append (hIndexLt.comp ((hField 2).tup2 (hField 3)))),?_⟩
  intro l r i j h
  let a : Fin 4 → Str := ![l,r,unary i,unary j]
  let w := tup (List.ofFn a)
  have hA (k : Fin 4) : field k w = a k := hF k a
  have hC : compare (tup [field 0 w,field 1 w]) = [decide (thresholdNumber l < thresholdNumber r),decide (thresholdNumber l = thresholdNumber r)] := by
    rw [hA 0,hA 1]
    exact hc l r h
  have hI : indexLt (tup [field 2 w,field 3 w]) = unary (if i < j then 1 else 0) := by
    rw [hA 2,hA 3]
    exact hi ![i,j]
  change test (compare (tup [field 0 w,field 1 w]) ++ indexLt (tup [field 2 w,field 3 w])) = _
  rw [hC,hI]
  by_cases hij : i < j <;> by_cases he : thresholdNumber l = thresholdNumber r <;>
    by_cases hl : thresholdNumber l < thresholdNumber r <;>
    simp [hij,he,hl,unary] <;> rw [ht _ (by decide)] <;> rfl

end QSampVerif
