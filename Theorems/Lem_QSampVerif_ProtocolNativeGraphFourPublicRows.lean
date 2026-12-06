import Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterLiteralAverage
import Theorems.Lem_QSampVerif_ProtocolOriginalFourPublicGeometry
import Theorems.Lem_QSampVerif_NativeAdaptivePrefixShift

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 11200

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript NativeProgramEncoding
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] evalProgram FourRosterReplay.eval originalRosterReadPath

private theorem originalFourEvalProgram_same {n gates reports : ℕ} {A B : EvalCircuit}
    (h : A = B) (left : A.N ≤ n) (right : B.N ≤ n) :
    evalProgram n gates reports A left = evalProgram n gates reports B right := by
  subst B
  rfl

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys keys' : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (Q : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys')

theorem originalRosterPublicNext_eq_of_recordedKeys (start : ℕ) :
    R.originalRosterPublicNext start = Q.originalRosterPublicNext start := by
  funext tr
  unfold originalRosterPublicNext
  by_cases h : tr.length-start < rounds jobs d
  · rw [dif_pos h,dif_pos h]
    let i : Fin (rounds jobs d) := ⟨tr.length-start,h⟩
    have hCircuit : R.eval i = Q.eval i := R.eval_of_publicSelection Q i
      ((R.originalRosterPublicGeometry_eq Q rfl rfl).2.1 i)
    have hLeft : (R.eval i).N ≤ ambient := by unfold FourRosterReplay.eval; exact Nat.le_refl _
    have hRight : (Q.eval i).N ≤ ambient := by unfold FourRosterReplay.eval; exact Nat.le_refl _
    exact originalFourEvalProgram_same (n := ambient) (gates := gates) (reports := reports) hCircuit hLeft hRight
  · rw [dif_neg h,dif_neg h]

/-- The original Four disclosure operator and the exact physical raw
read path are common to all selected word pads of both resource
banks. The actual earlier histories may differ and keep their length. -/
theorem originalGraphFour_publicRows_eq
    (P : Prover) (cut cap : ℕ) (disclosure : Str) (left right : Transcript)
    (hLength : left.length = right.length) (a : Path P cut 1)
    (b : Path P (cut+1) ((fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length))
    (css : ∀ j : Fin (fourPreparationJobIndices jobs).length,
      AddSubgroup (Fin (originalRosterWidth jobs v j) → ZMod 2)) :
    let next := fun _ : Transcript => disclosure
    let left' := adaptiveResourceHistory P next cut 1 a left
    let right' := adaptiveResourceHistory P next cut 1 a right
    adaptivePathKraus P next cut 1 a left = adaptivePathKraus P next cut 1 a right ∧
    originalRosterReadPath P (R.originalRosterPublicNext (cut+1)) (cut+1) cap left' b css =
      originalRosterReadPath P (Q.originalRosterPublicNext (cut+1)) (cut+1) cap right' b css := by
  intro next left' right'
  have hLeft := (adaptiveResourceHistoryKraus_prefixShift P next next left 1 (fun _ _ => rfl) cut a).2
  have hRight := (adaptiveResourceHistoryKraus_prefixShift P next next right 1 (fun _ _ => rfl) cut a).2
  refine ⟨hLeft.trans hRight.symm,?_⟩
  apply originalRosterReadPath_eq_of_length
  · simp only [left',right',adaptiveResourceHistory_length,hLength]
  · intro u w h
    rw [R.originalRosterPublicNext_eq_of_recordedKeys Q]
    simp only [originalRosterPublicNext,h]

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
