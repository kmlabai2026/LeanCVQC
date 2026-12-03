import Theorems.Lem_QSampVerif_ChronologicalSourceExpansion
import Theorems.Lem_QSampVerif_HNNativeDefectFamilies

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

/-- Which of the two physical experiments requires a bad projection for this
family. False selects the left side and true selects the right side. -/
def sourceFamilyBad (f : SourceDefectFamily) (right : Bool) : Bool :=
  let p := sourceDefectPair f.2
  !(if right then p.2 else p.1)

theorem sourceFamilyBad_both (f : SourceDefectFamily) :
    1 ≤ (sourceFamilyBad f false).toNat + (sourceFamilyBad f true).toNat := by
  rcases f with ⟨_, pair⟩
  simp only [sourceFamilyBad, Bool.false_eq_true, if_false, if_true]
  fin_cases pair <;> decide

/-- Every retained paired family contributes at least one bad projection
across both experiments. This is independent of all raw-report choices. -/
theorem sourceFamiliesBad_count {I : Type*} (S : Finset I) (family : I → SourceDefectFamily) :
    S.card ≤ (∑ i ∈ S, (sourceFamilyBad (family i) false).toNat) +
      (∑ i ∈ S, (sourceFamilyBad (family i) true).toNat) := by
  rw [← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun i _ => sourceFamilyBad_both (family i)

/-- On a marked retained call in a tape with at most the stop threshold many
marks, the actual counter reads the chosen family's G/B flag. An accepted
report has exactly the prescribed positive side. -/
theorem sourceFamilyMarkedReport_failure {round k d : ℕ}
    (x : SourceCounters round k d) (S : Finset (Fin k)) (hSize : S.card ≤ d)
    (family : Fin k → SourceDefectFamily) (i : Fin k) (hi : i ∈ S)
    (hKept : x.keeps.val = i.val) (hTape : x.marks.val =
      SourceCounters.tapeCount (fun j => decide (j ∈ S)) x.keeps.val)
    (bad right : Bool) :
    let o := SourceMarkedReport.keep true (some (family i)) bad (sourceFamilyBad (family i) right)
    o.newAbort x = (bad != sourceFamilyBad (family i) right) ∧ o.countedFailure x = bad := by
  have hCall : sourceSubstitution x.marks.val d true (some (family i)) = .paired (family i) := by
    rw [hTape, hKept]
    simpa only [if_pos hi, decide_eq_true hi] using sourceSubstitution_eq_stopped S hSize family i
  simp only [SourceMarkedReport.newAbort, SourceMarkedReport.countedFailure, hCall, and_self]

theorem sourceFamilyMarkedReport_accepted_increment {round k d : ℕ}
    (x : SourceCounters round k d) (S : Finset (Fin k)) (hSize : S.card ≤ d)
    (family : Fin k → SourceDefectFamily) (i : Fin k) (hi : i ∈ S)
    (hKept : x.keeps.val = i.val) (hTape : x.marks.val =
      SourceCounters.tapeCount (fun j => decide (j ∈ S)) x.keeps.val)
    (bad right : Bool) (hInv : x.failures.val ≤ x.marks.val) :
    let o := SourceMarkedReport.keep true (some (family i)) bad (sourceFamilyBad (family i) right)
    o.newAbort x = false → (o.advance x).failures.val = x.failures.val + (sourceFamilyBad (family i) right).toNat := by
  dsimp only
  intro hAccept
  obtain ⟨hAbort, hFail⟩ := sourceFamilyMarkedReport_failure x S hSize family i hi hKept hTape bad right
  rw [hAbort] at hAccept
  have hBad : bad = sourceFamilyBad (family i) right := by
    cases hb : bad <;> cases hWant : sourceFamilyBad (family i) right <;> simp_all
  rw [SourceMarkedReport.advance_failures _ _ hInv, hFail, hBad]

end QSampVerif.HNTest.NativeLabel
