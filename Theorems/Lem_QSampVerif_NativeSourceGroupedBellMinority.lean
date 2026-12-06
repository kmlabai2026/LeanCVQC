import Theorems.Lem_QSampVerif_NativeSourceBellOrientationEffects

set_option autoImplicit false
set_option maxRecDepth 11300
set_option maxHeartbeats 4600000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement NativeFixedTranscript
open scoped Classical Matrix Kronecker MatrixOrder ComplexOrder

variable {S : QFHEScheme} {κ L n r : ℕ} [NeZero r]
variable {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]

private abbrev EndDensity (n r : ℕ) := Matrix (Qubits (nativeSourceWidth n (r*r))) (Qubits (nativeSourceWidth n (r*r))) ℂ
private abbrev RightSide (n r : ℕ) (I : Fin (r*r) → Type) :=
  ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ

/-- The physical signed source density at the original Bell cut, with
one shared orientation and private-label assignment on both sides. -/
noncomputable def NativeSourceOrientationHistory.signedCoreDensity
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) (right : RightSide n r I)
    (trailing : EndDensity n r) : Matrix (Qubits n) (Qubits n) ℂ :=
  let V (i : ℕ) := Matrix (Qubits (nativeSourceWidth n i)) (Qubits (nativeSourceWidth n i)) ℂ
  let J (i : Fin (r*r)) := (x.calls i).withLabels (x.labels marks a ((rspTagVertexOrder r).symm i))
  let D := marks.map (rspTagVertexOrder r).toEmbedding
  let step := nativeSourceSignedOrientationStep J D I x.defect right (some x.copied)
  let Y := dependentChronologicalApply V x.input (r*r) step
  referenceMarginal (nativeSourceLiveCore n (r*r)) (trailing * Y * trailingᴴ)

theorem NativeSourceOrientationHistory.signedPhysicalMass_withBellEffect
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) (right : RightSide n r I)
    (trailing : EndDensity n r) (report : Str) (M : Matrix (Qubits n) (Qubits n) ℂ) (hM : M.PosSemidef) :
    (x.withBellEffect report trailing M hM).signedPhysicalMass marks a right =
      (M * x.signedCoreDensity marks a right trailing).trace.re := by
  unfold NativeSourceOrientationHistory.signedPhysicalMass
  change nativeSourceOrientationFinish n (r*r) (fun _ => M) [] trailing (_ ⊗ₖ _) = _
  rw [nativeSourceOrientationFinish_eval,nativeSourceHistoryObservable,Finsupp.lsum_single]
  rfl

/-- The same positive source endpoint supplies the reference budget
for all copied orientation records of a single physical arm. The actual
source score or another positive effect may be applied before summing. -/
theorem NativeSourceOrientationHistory.coreDensity_copiedSelf
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (trailing : EndDensity n r) (M : Matrix (Qubits n) (Qubits n) ℂ) (hM : M.PosSemidef) :
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    (M * x.coreDensity marks a trailing).trace.re =
      ∑ s : Fin (r*r) → Bool, nativeSourceFixedOrientationWeight D *
        (M * ({x with copied := s} : NativeSourceOrientationHistory S κ L n r I).signedCoreDensity
          marks a x.defect trailing).trace.re := by
  intro D
  let y := x.withBellEffect [] trailing M hM
  have h := x.originalMass_withBellEffect marks a trailing [] M hM
  change y.originalMass marks a = _ at h
  rw [← h,y.originalMass_copiedOrientations]
  refine Finset.sum_congr rfl fun s _ => ?_
  let z : NativeSourceOrientationHistory S κ L n r I := {x with copied := s}
  let w : NativeSourceOrientationHistory S κ L n r I := {y with copied := s}
  have hPhysical := w.physicalMass_signedDiagonal marks a
  change w.physicalMass marks a = w.signedPhysicalMass marks a w.defect at hPhysical
  have hSigned := z.signedPhysicalMass_withBellEffect marks a x.defect trailing [] M hM
  change w.signedPhysicalMass marks a w.defect = _ at hSigned
  exact congrArg (nativeSourceFixedOrientationWeight D * ·) (hPhysical.trans hSigned)

/-- The signed many-minority contribution measured by the original
grouped verifier, summed over private checked labels at a fixed raw
background. The grouped effect already includes the original Bell guard. -/
noncomputable def NativeSourceOrientationHistory.groupedMinorityMass
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r)) (t : ℝ)
    (right : RightSide n r I) (trailing : EndDensity n r)
    (E : (Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) → Matrix (Qubits n) (Qubits n) ℂ) : ℝ :=
  let W := nativeSourceFixedOrientationWeight (marks.map (rspTagVertexOrder r).toEmbedding)
  let U := Finset.univ.filter (fun s => t ≤ tagMinority marks
      (({x with copied := s} : NativeSourceOrientationHistory S κ L n r I).orientation marks))
  ∑ s ∈ U, W * ∑ a, (E a *
    ({x with copied := s} : NativeSourceOrientationHistory S κ L n r I).signedCoreDensity marks a right trailing).trace.re

private theorem groupedBell_trace {B : Type*} [Fintype B] (pass : B → Bool)
    (M : B → Matrix (Qubits n) (Qubits n) ℂ) (X : Matrix (Qubits n) (Qubits n) ℂ) :
    ((∑ b, if pass b then M b else 0) * X).trace.re = ∑ b, if pass b then (M b * X).trace.re else 0 := by
  rw [Finset.sum_mul,Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro b _
  cases pass b <;> simp only [Bool.false_eq_true,if_false,if_true,Matrix.zero_mul,Matrix.trace_zero,Complex.zero_re]

/-- Compare the actual grouped cutoff directly to the two original
positive source endpoints, before any Bell or output postselection. -/
theorem NativeSourceOrientationHistory.groupedMinorityMass_le
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r)) (t : ℝ)
    (right : RightSide n r I) (trailing : EndDensity n r) {B : Type*} [Fintype B] (report : B → Str)
    (phys : B → Matrix (Qubits n) (Qubits n) ℂ) (hPhys : ∀ b, (phys b).PosSemidef)
    (hTotal : IndependentEnsembleHybrid.IsEffect (∑ b, phys b))
    (E : (Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) → Matrix (Qubits n) (Qubits n) ℂ)
    (hE : ∀ a, E a = ∑ b, if rspTagReplyAccepted r (x.log.withCheckedTags r marks a) (report b) then phys b else 0) :
    let A := Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel
    let xR : NativeSourceOrientationHistory S κ L n r I := {x with defect := right}
    let loss := (24 / 25 : ℝ)^(((8-5*Real.sqrt 2)/2)*t - 8*marks.card)
    |x.groupedMinorityMass marks t right trailing E| ≤
      loss * Real.sqrt (∑ a : A, (x.coreDensity marks a trailing).trace.re) *
        Real.sqrt (∑ a : A, (xR.coreDensity marks a trailing).trace.re) := by
  intro A xR loss
  let W := nativeSourceFixedOrientationWeight (marks.map (rspTagVertexOrder r).toEmbedding)
  let X (s : Fin (r*r) → Bool) : NativeSourceOrientationHistory S κ L n r I := {x with copied := s}
  let U := Finset.univ.filter (fun s => t ≤ tagMinority marks ((X s).orientation marks))
  let y (b : B) := x.withBellEffect (report b) trailing (phys b) (hPhys b)
  let P (a : A) (b : B) := rspTagReplyAccepted r (x.log.withCheckedTags r marks a) (report b)
  let mass (s : Fin (r*r) → Bool) (a : A) (b : B) :=
    if P a b then ({y b with copied := s} : NativeSourceOrientationHistory S κ L n r I).signedPhysicalMass marks a right else 0
  have hPoint (s : Fin (r*r) → Bool) (a : A) :
      (E a * (X s).signedCoreDensity marks a right trailing).trace.re = ∑ b : B, mass s a b := by
    rw [hE a,groupedBell_trace (P a)]
    apply Finset.sum_congr rfl
    intro b _
    have h := (X s).signedPhysicalMass_withBellEffect marks a right trailing (report b) (phys b) (hPhys b)
    change ({y b with copied := s} : NativeSourceOrientationHistory S κ L n r I).signedPhysicalMass marks a right = _ at h
    unfold mass
    rw [h]
  have hExact : x.groupedMinorityMass marks t right trailing E = ∑ b : B, ∑ s ∈ U, W * ∑ a : A, mass s a b := by
    change ∑ s ∈ U, W * ∑ a : A, (E a * (X s).signedCoreDensity marks a right trailing).trace.re = _
    simp only [hPoint]
    have hAB (s : Fin (r*r) → Bool) : (∑ a : A, ∑ b : B, mass s a b) = ∑ b : B, ∑ a : A, mass s a b := Finset.sum_comm
    simp only [hAB,Finset.mul_sum]
    exact Finset.sum_comm
  rw [hExact]
  exact x.signedHighMinority_bell_le marks t right trailing report phys hPhys hTotal

end QSampVerif.HNTest.NativeLabel
