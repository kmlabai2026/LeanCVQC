import Theorems.Lem_QSampVerif_NativeSourcePristineLowGroups
import Theorems.Lem_QSampVerif_NativeSourceCanonicalMinorityRemainder

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

private abbrev Labels (r : ℕ) [NeZero r] (marks : Finset (RSPTagVertex r)) :=
  Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel

/-- The positive, source-scored reference of one canonical cell, resolved
into the literal copied orientation records before the Bell response. -/
noncomputable def nativeSourceScoredCopiedReferenceMass
    {S : QFHEScheme} {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (X : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (C₀ d K : ℕ) (trailing : Matrix (Qubits (nativeSourceWidth n (r*r))) (Qubits (nativeSourceWidth n (r*r))) ℂ) : ℝ :=
  let D := marks.map (rspTagVertexOrder r).toEmbedding
  ∑ a : Labels r marks, if rspAttemptChecks C₀ d K (X.log.withCheckedTags r marks a) then
    ∑ s : Fin (r*r) → Bool, nativeSourceFixedOrientationWeight D *
      (({X with copied := s} : NativeSourceOrientationHistory S κ L n r I).signedCoreDensity marks a X.defect trailing).trace.re
  else 0

/-- Use the original retained operators and original trailing response of
one canonical cell for either positive endpoint. -/
noncomputable def NativeSourceLowFixedPath.scoredSourceReferenceMass
    {S : QFHEScheme} {κ L r : ℕ} [NeZero r] {P : Prover} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (p : NativeSourceLowFixedPath P S κ L windows family)
    (hLen : windows.before.length = r*r) (hKeep : r*r ≤ (p.log (r*r)).retained.length)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
    (marks : Finset (RSPTagVertex r)) (C₀ d K : ℕ) (right : Bool) : ℝ :=
  let X := p.orientationHistory hLen hKeep input hInput false
  let Y := {X with defect := fun i => (p.retained (Fin.cast hLen.symm i) right).marked}
  let T := cast (congrArg (fun n => Matrix (Qubits (nativeSourceWidth P.n n)) (Qubits (nativeSourceWidth P.n n)) ℂ)
    hLen) p.trailing.2
  nativeSourceScoredCopiedReferenceMass Y marks C₀ d K T

/-- Both score-weighted source endpoints use the literal orientation
history of the selected arm. The pristine call is the same in the two
original branches, and the marked response is selected by the arm. -/
theorem NativeSourceLowFixedPath.scoredSourceReferenceMass_orientationHistory
    {S : QFHEScheme} {κ L r : ℕ} [NeZero r] {P : Prover} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (p : NativeSourceLowFixedPath P S κ L windows family)
    (hLen : windows.before.length = r*r) (hKeep : r*r ≤ (p.log (r*r)).retained.length)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
    (marks : Finset (RSPTagVertex r)) (C₀ d K : ℕ) (right : Bool) :
    let T := cast (congrArg (fun n => Matrix (Qubits (nativeSourceWidth P.n n)) (Qubits (nativeSourceWidth P.n n)) ℂ)
      hLen) p.trailing.2
    p.scoredSourceReferenceMass hLen hKeep input hInput marks C₀ d K right =
      nativeSourceScoredCopiedReferenceMass (p.orientationHistory hLen hKeep input hInput right) marks C₀ d K T := by
  intro T
  cases right
  · rfl
  · have hCalls : (fun i : Fin (r*r) => (p.retained (Fin.cast hLen.symm i) false).ideal) =
        (fun i : Fin (r*r) => (p.retained (Fin.cast hLen.symm i) true).ideal) :=
      funext (fun i => (p.retained_ideal_side (Fin.cast hLen.symm i)).symm)
    simp only [scoredSourceReferenceMass,orientationHistory,hCalls,T]

/-- Summing the positive endpoint over actual source paths for the same
original cell gives its resolved reference mass. The same source score
is enforced on the original grouped log of each path. -/
theorem nativeSourcePristineSideMass_eq_scoredCopiedReference
    {S : QFHEScheme} {κ L r : ℕ} [NeZero r] {P : Prover} {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    {windows : RSPKeepWindows} {family : Fin windows.before.length → Option SourceDefectFamily}
    (X : NativeSourceOrientationHistory S κ L P.n r I) (marks : Finset (RSPTagVertex r))
    (C₀ d K : ℕ) (trailing : Matrix (Qubits (nativeSourceWidth P.n (r*r))) (Qubits (nativeSourceWidth P.n (r*r))) ℂ)
    (path : Labels r marks → NativeSourceLowFixedPath P S κ L windows family) (right : Bool)
    (hLog : ∀ a, (path a).log K = X.log.withCheckedTags r marks a)
    (hCore : ∀ a, (path a).positiveCore X.input right = X.coreDensity marks a trailing) :
    (∑ a : Labels r marks, (nativeSourcePassEffect P.n K C₀ d (path a).request (path a).trailing.1 *
      (path a).positiveCore X.input right).trace.re) =
      nativeSourceScoredCopiedReferenceMass X marks C₀ d K trailing := by
  unfold nativeSourceScoredCopiedReferenceMass
  refine Finset.sum_congr rfl fun a _ => ?_
  have hPass : nativeSourcePassEffect P.n K C₀ d (path a).request (path a).trailing.1 =
      if rspAttemptChecks C₀ d K (X.log.withCheckedTags r marks a) then 1 else 0 := by
    unfold nativeSourcePassEffect
    change (if rspAttemptChecks C₀ d K ((path a).log K) then 1 else 0) = _
    rw [hLog a]
  rw [hPass,hCore a]
  cases score : rspAttemptChecks C₀ d K (X.log.withCheckedTags r marks a)
  · simp only [Bool.false_eq_true,if_false,Matrix.zero_mul,Matrix.trace_zero,Complex.zero_re]
  · simpa only [if_true,Matrix.one_mul] using
      X.coreDensity_copiedSelf marks a trailing (1 : Matrix (Qubits P.n) (Qubits P.n) ℂ) Matrix.PosSemidef.one

end QSampVerif.HNTest.NativeLabel
