import Theorems.Lem_QSampVerif_NativeSourceSignedMinorityBound
import Theorems.Lem_QSampVerif_NativeSourceOrientationFinish

set_option autoImplicit false
set_option maxRecDepth 10700
set_option maxHeartbeats 4200000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement NativeFixedTranscript
open scoped Classical Matrix Kronecker MatrixOrder ComplexOrder

variable {S : QFHEScheme} {κ L n r : ℕ} [NeZero r]
variable {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]

private abbrev EndDensity (n r : ℕ) := Matrix (Qubits (nativeSourceWidth n (r*r))) (Qubits (nativeSourceWidth n (r*r))) ℂ

/-- Fix one actual Bell reply and apply its pulled-back physical
effect after the original trailing source operators. -/
noncomputable def NativeSourceOrientationHistory.withBellEffect
    (x : NativeSourceOrientationHistory S κ L n r I) (report : Str) (trailing : EndDensity n r)
    (M : Matrix (Qubits n) (Qubits n) ℂ) (hM : M.PosSemidef) : NativeSourceOrientationHistory S κ L n r I :=
  { x with report := report
           finish := nativeSourceOrientationFinish n (r*r) (fun _ => M) [] trailing
           finish_monotone := nativeSourceOrientationFinish_monotone n (r*r) (fun _ => M) [] hM trailing }

/-- The original positive endpoint depends on the fixed Bell effect
only through its trace against the physical incoming core state. -/
noncomputable def NativeSourceOrientationHistory.coreDensity
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) (trailing : EndDensity n r) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  let V (i : ℕ) := Matrix (Qubits (nativeSourceWidth n i)) (Qubits (nativeSourceWidth n i)) ℂ
  let J (i : Fin (r*r)) := (x.calls i).withLabels (x.labels marks a ((rspTagVertexOrder r).symm i))
  let D := marks.map (rspTagVertexOrder r).toEmbedding
  let Y := dependentChronologicalApply V x.input (r*r) (nativeSourceFixedHistoryOriginalStep J D I x.defect)
  referenceMarginal (nativeSourceLiveCore n (r*r)) (trailing * Y * trailingᴴ)

theorem NativeSourceOrientationHistory.originalMass_withBellEffect
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) (trailing : EndDensity n r)
    (report : Str) (M : Matrix (Qubits n) (Qubits n) ℂ) (hM : M.PosSemidef) :
    (x.withBellEffect report trailing M hM).originalMass marks a = (M * x.coreDensity marks a trailing).trace.re := by
  unfold NativeSourceOrientationHistory.originalMass
  change nativeSourceOrientationFinish n (r*r) (fun _ => M) [] trailing (_ ⊗ₖ _) = _
  rw [nativeSourceOrientationFinish_eval,nativeSourceHistoryObservable,Finsupp.lsum_single]
  rfl

theorem NativeSourceOrientationHistory.coreDensity_effect_nonneg
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) (trailing : EndDensity n r)
    (M : Matrix (Qubits n) (Qubits n) ℂ) (hM : M.PosSemidef) :
    0 ≤ (M * x.coreDensity marks a trailing).trace.re := by
  let y := x.withBellEffect [] trailing M hM
  rw [← x.originalMass_withBellEffect marks a trailing [] M hM,y.originalMass_copiedOrientations]
  apply Finset.sum_nonneg
  intro s _
  apply mul_nonneg
  · unfold nativeSourceFixedOrientationWeight
    exact Finset.prod_nonneg fun j _ => by split <;> norm_num
  · let z : NativeSourceOrientationHistory S κ L n r I := {y with copied := s}
    have he (Y : EndDensity n r) : z.finish (Y ⊗ₖ nativeSourceUnreadBankInput (z.physicalBank marks a) (r*r)) =
        nativeSourceHistoryObservable n (r*r) (fun _ => M) (Finsupp.single [] (trailing * Y * trailingᴴ)) :=
      nativeSourceOrientationFinish_eval n (r*r) (fun _ => M) [] trailing Y _
    exact (z.signedTerm_le marks a z.defect (fun _ => M) [] hM trailing he).1

private theorem sourceBellCore_trace_sum {B : Type*} [Fintype B] (M : B → Matrix (Qubits n) (Qubits n) ℂ)
    (X : Matrix (Qubits n) (Qubits n) ℂ) :
    ∑ b, (M b * X).trace.re = ((∑ b, M b) * X).trace.re := by
  rw [Finset.sum_mul,Matrix.trace_sum,Complex.re_sum]

/-- Sum the graph's high-minority estimate over the complete original
Bell instrument. Both diagonal comparisons are bounded by the incoming
physical source mass, because the total unfiltered pullback is bounded
by the identity. -/
theorem NativeSourceOrientationHistory.signedHighMinority_bell_le
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r)) (t : ℝ)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ)
    (trailing : EndDensity n r) {B : Type*} [Fintype B] (report : B → Str)
    (phys : B → Matrix (Qubits n) (Qubits n) ℂ) (hPhys : ∀ b, (phys b).PosSemidef)
    (hTotal : IndependentEnsembleHybrid.IsEffect (∑ b, phys b)) :
    let A := Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel
    let xR : NativeSourceOrientationHistory S κ L n r I := {x with defect := right}
    let y (b : B) := x.withBellEffect (report b) trailing (phys b) (hPhys b)
    let W := nativeSourceFixedOrientationWeight (marks.map (rspTagVertexOrder r).toEmbedding)
    let U := Finset.univ.filter (fun s => t ≤ tagMinority marks
      (({x with copied := s} : NativeSourceOrientationHistory S κ L n r I).orientation marks))
    let loss := (24 / 25 : ℝ)^(((8-5*Real.sqrt 2)/2)*t - 8*marks.card)
    |∑ b : B, ∑ s ∈ U, W * ∑ a : A, if rspTagReplyAccepted r (x.log.withCheckedTags r marks a) (report b) then
      ({y b with copied := s} : NativeSourceOrientationHistory S κ L n r I).signedPhysicalMass marks a right else 0| ≤
      loss * Real.sqrt (∑ a : A, (x.coreDensity marks a trailing).trace.re) *
        Real.sqrt (∑ a : A, (xR.coreDensity marks a trailing).trace.re) := by
  intro A xR y W U loss
  let _ : DecidableEq (Qubits n) := Classical.decEq _
  let read (b : B) (z : NativeSourceOrientationHistory S κ L n r I) :=
    ∑ a : A, (phys b * z.coreDensity marks a trailing).trace.re
  let signed (b : B) := ∑ s ∈ U, W * ∑ a : A,
    if rspTagReplyAccepted r (x.log.withCheckedTags r marks a) (report b) then
      ({y b with copied := s} : NativeSourceOrientationHistory S κ L n r I).signedPhysicalMass marks a right else 0
  have hLoss : 0 ≤ loss := Real.rpow_nonneg (by norm_num) _
  have hRead (b : B) (z : NativeSourceOrientationHistory S κ L n r I) : 0 ≤ read b z :=
    Finset.sum_nonneg fun a _ => z.coreDensity_effect_nonneg marks a trailing (phys b) (hPhys b)
  have hSig (b : B) : |signed b| ≤ loss * Real.sqrt (read b x) * Real.sqrt (read b xR) := by
    have hEval (Y : EndDensity n r) (bank : Fin (r*r) → Matrix (Qubits 9) (Qubits 9) ℂ) :
        (y b).finish (Y ⊗ₖ nativeSourceUnreadBankInput bank (r*r)) =
          nativeSourceHistoryObservable n (r*r) (fun _ => phys b) (Finsupp.single [] (trailing * Y * trailingᴴ)) :=
      nativeSourceOrientationFinish_eval n (r*r) (fun _ => phys b) [] trailing Y bank
    have h := (y b).signedHighMinority_le marks t right (fun _ => phys b) [] (hPhys b) trailing hEval
    have hLeft (a : A) : (y b).originalMass marks a = (phys b * x.coreDensity marks a trailing).trace.re :=
      x.originalMass_withBellEffect marks a trailing (report b) (phys b) (hPhys b)
    have hRight (a : A) : ({ y b with defect := right } : NativeSourceOrientationHistory S κ L n r I).originalMass marks a =
        (phys b * xR.coreDensity marks a trailing).trace.re :=
      xR.originalMass_withBellEffect marks a trailing (report b) (phys b) (hPhys b)
    simp only [hLeft,hRight] at h
    exact h
  have hSum := nativeSourceWeightedSignedBound (Finset.univ : Finset B) (fun _ => 1)
    (fun b => read b x) (fun b => read b xR) signed loss hLoss (fun _ => zero_le_one)
    (fun b => hRead b x) (fun b => hRead b xR) (fun b _ => hSig b)
  simp only [one_mul] at hSum
  have hBound (z : NativeSourceOrientationHistory S κ L n r I) :
      ∑ b : B, read b z ≤ ∑ a : A, (z.coreDensity marks a trailing).trace.re := by
    unfold read
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro a _
    rw [sourceBellCore_trace_sum]
    let X := z.coreDensity marks a trailing
    have h := z.coreDensity_effect_nonneg marks a trailing (1-∑ b : B, phys b) hTotal.2
    change 0 ≤ ((1-∑ b : B, phys b) * X).trace.re at h
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,Complex.sub_re] at h
    exact sub_nonneg.mp h
  exact hSum.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hBound x)) hLoss)
    (Real.sqrt_le_sqrt (hBound xR)) (Real.sqrt_nonneg _) (mul_nonneg hLoss (Real.sqrt_nonneg _)))

end QSampVerif.HNTest.NativeLabel
