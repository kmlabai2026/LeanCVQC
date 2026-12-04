import Theorems.Lem_QSampVerif_NativeSourceStoppedDiagnosticMass

set_option autoImplicit false
set_option maxRecDepth 9700
set_option maxHeartbeats 2300000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity
open scoped Classical BigOperators

/-- Below the cutoff the physical canonical tape uses the designated
paired families and keeps ideal substitution at every other retained
position. The original stage has never reached its stopping count. -/
theorem nativeSourceBelowCutoffTape_substitution {K d : ℕ} (A : Finset (Fin K)) (hA : A.card < d)
    (family : ↥A → SourceDefectFamily) (i : Fin K) :
    (sourceStoppedCanonicalTape A family).substitution d i.val =
      if h : i ∈ A then .paired (family ⟨i,h⟩) else .ideal := by
  let tape := sourceStoppedCanonicalTape A family
  let earlier := A.filter (fun j => j.val < i.val)
  have hCount : SourceCounters.tapeCount tape.marks i.val = earlier.card := by
    unfold SourceCounters.tapeCount
    calc
      _ = ∑ j : Fin K, if j ∈ earlier then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j < i <;> by_cases hj : j ∈ A <;>
          simp [tape,earlier,show j.val < i.val ↔ j < i from Iff.rfl,h,hj]
      _ = _ := by rw [← Finset.sum_filter]; simp
  have hBelow : SourceCounters.tapeCount tape.marks i.val < d := by
    rw [hCount]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_lt hA
  have hi : i.val < K := i.isLt
  change tape.substitution d i.val = _
  by_cases h : i ∈ A
  · rw [dif_pos h]
    have hFam : tape.families i = some (family ⟨i,h⟩) := sourceStoppedCanonicalTape_family A family ⟨i,h⟩
    have hMark : tape.marks i = true := by simp [tape,h]
    simp [RSPMarkedTape.substitution,hi,sourceSubstitution,hBelow,SourceCounters.nextTapeMark,RSPMarkedTape.familyAt,hMark,hFam]
  · rw [dif_neg h]
    have hMark : tape.marks i = false := by simp [tape,h]
    simp [RSPMarkedTape.substitution,hi,sourceSubstitution,hBelow,SourceCounters.nextTapeMark,hMark]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
