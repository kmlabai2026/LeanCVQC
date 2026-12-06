import Theorems.Lem_QSampVerif_NativeSourcePristineComputationCells
import Theorems.Lem_QSampVerif_NativeSourceOriginalComputationReference
import Theorems.Lem_QSampVerif_NativeSourcePristineSideReference

set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 13300

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement Distillation
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder

private abbrev Density (n j : ℕ) := Matrix (Qubits (nativeSourceWidth n j)) (Qubits (nativeSourceWidth n j)) ℂ

private noncomputable def copiedSourceCellOrientation
    {S : QFHEScheme} {κ L r : ℕ} [NeZero r] {P : Prover} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (path : NativeSourceLowFixedPath P S κ L windows family)
    (hLen : windows.before.length = r*r) (hKeep : r*r ≤ (path.log (r*r)).retained.length)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
    (copied : Fin (r*r) → Bool) (side : Bool) :
    NativeSourceOrientationHistory S κ L P.n r (fun i => NativeSourceMarkedSideKrausIndex S κ L
      (nativeOriginalRetainedStep P windows false i.val)) :=
  {path.orientationHistory hLen hKeep input hInput side with copied := copied}

private theorem copiedSourceCellOrientation_row
    {S : QFHEScheme} {κ L r : ℕ} [NeZero r] {P : Prover} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (path : NativeSourceLowFixedPath P S κ L windows family)
    (hLen : windows.before.length = r*r) (hKeep : r*r ≤ (path.log (r*r)).retained.length)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
    (copied : Fin (r*r) → Bool) (side : Bool) (v : RSPTagVertex r) :
    let X := copiedSourceCellOrientation path hLen hKeep input hInput copied side
    keptAtTagVertex r X.log X.kept v = keptAtTagVertex r (path.log (r*r)) hKeep v := rfl

private theorem copiedSourceCellOrientation_orientation
    {S : QFHEScheme} {κ L r : ℕ} [NeZero r] {P : Prover} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (path : NativeSourceLowFixedPath P S κ L windows family)
    (hLen : windows.before.length = r*r) (hKeep : r*r ≤ (path.log (r*r)).retained.length)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
    (copied : Fin (r*r) → Bool) (side : Bool) (marks : Finset (RSPTagVertex r)) :
    (copiedSourceCellOrientation path hLen hKeep input hInput copied side).orientation marks =
      (fun v => if v ∈ marks then false else copied (rspTagVertexOrder r v)) := rfl

private theorem copiedSourceCellOrientation_input
    {S : QFHEScheme} {κ L r : ℕ} [NeZero r] {P : Prover} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (path : NativeSourceLowFixedPath P S κ L windows family)
    (hLen : windows.before.length = r*r) (hKeep : r*r ≤ (path.log (r*r)).retained.length)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
    (copied : Fin (r*r) → Bool) (side : Bool) :
    (copiedSourceCellOrientation path hLen hKeep input hInput copied side).input = input := rfl

/-- A fixed original raw source cell has precisely the mixed reference
obtained by resampling its actual pristine first answers. The tag
reference, copied orientation and full original ciphertext responses
are those of the same cell for either physical operator arm. -/
theorem nativeSourcePristineLowCell_computationReference {S : QFHEScheme} {κ L N r : ℕ} [NeZero r]
    (P : Prover) (pick : ℕ → Bool) (reference : Question 9) (marks : Finset (RSPTagVertex r))
    (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let e := nativeSourcePristineAttemptEmbedding marks pick N hLen
    let order := nativeSourcePristineRetainedOrder pick hLen
    ∀ (family : Fin windows.before.length → Option SourceDefectFamily)
      (hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (raw : ∀ i : Fin windows.before.length, NativeSourceLowWindowBackgroundRaw P S κ L i.val (first i.val) (next i.val)
        reference (windows.before.get i).1 (family i))
      (tail : NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S κ L
        (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true)) windows.after)
      (outside : {i : Fin N // i ∉ Set.range e} → Fin 8 → Axis)
      (unchecked : NativeSourcePristineUncheckedPort r marks → Axis × Bool)
      (checked assignment : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel),
    let C := NativeSourcePristineSite r marks → Bool
    let path := nativeSourcePristineComputationCell P pick reference marks hLen decode anchor request
      family hMarked raw tail outside unchecked checked
    let base : C := fun _ => false
    sourceRequestPrepares (path base).request = pick →
    ∀ (hKeep : ∀ w : C, r*r ≤ ((path w).log (r*r)).retained.length)
      (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
      (copied : Fin (r*r) → Bool) (side : Bool),
    let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S κ L (first i.val)
    let X (w : C) : NativeSourceOrientationHistory S κ L P.n r I :=
      copiedSourceCellOrientation (path w) hLen (hKeep w) input hInput copied side
    let T (w : C) : Density P.n (r*r) := cast (congrArg (Density P.n) hLen) (path w).trailing.2
    nativeSourcePristineAnswerReferenceEq marks assignment X T ∧
      ∀ calibration defect, nativeSourcePristineScoredReferenceEq marks assignment X T calibration defect := by
  intro windows first next e order family hMarked raw tail outside unchecked checked assignment C path base hPrepares
    hKeep input hInput copied side I X T
  have hSame (w : C) := nativeSourcePristineLowCell_sameComputationOperators (S := S) (κ := κ) (L := L)
    P pick reference marks hLen decode anchor request family hMarked raw tail outside unchecked checked base w
  have hRows (w : C) := (hSame w).2.2 hPrepares (hKeep base) (hKeep w)
  have hTags (w : C) (p : RSPTagVertex r × Fin 8) :
      (X w).labels marks assignment p.1 p.2.succ = (X base).labels marks assignment p.1 p.2.succ := by
    by_cases hv : p.1 ∈ marks
    · simp only [NativeSourceOrientationHistory.labels,if_pos hv]
    · simp only [NativeSourceOrientationHistory.labels,if_neg hv,Fin.cons_succ,Prod.eta]
      change rspTagPrivateLabel r (((path w).log (r*r)).withCheckedTags r marks assignment) p =
        rspTagPrivateLabel r (((path base).log (r*r)).withCheckedTags r marks assignment) p
      exact ((hRows w).2.1 assignment p hv).symm
  have hOrient (w : C) : (X w).orientation marks = (X base).orientation marks :=
    (copiedSourceCellOrientation_orientation (path w) hLen (hKeep w) input hInput copied side marks).trans
      (copiedSourceCellOrientation_orientation (path base) hLen (hKeep base) input hInput copied side marks).symm
  have hReference : nativeSourcePristineAnswerReferenceEq marks assignment X T := by
    refine nativeSourceOrientationReference_averageRetainedAnswers marks assignment X T ?_ ?_ hOrient ?_
    · intro w
      have hOp := (hSame w).2.1 copied side
      apply funext
      intro p
      exact congrArg (fun f => (f p).submatrix id (nativeSourceMajorityOperatorBasis P.n r)) hOp.symm
    · intro w
      have hLeft : (X w).input = input :=
        copiedSourceCellOrientation_input (path w) hLen (hKeep w) input hInput copied side
      have hRight : (X base).input = input :=
        copiedSourceCellOrientation_input (path base) hLen (hKeep base) input hInput copied side
      exact (X w).computationReferenceAux_eq (X base) marks assignment (hLeft.trans hRight.symm) (hOrient w) (hTags w)
    · intro w v
      have hBase := copiedSourceCellOrientation_row (path base) hLen (hKeep base) input hInput copied side v.val
      have hWord := copiedSourceCellOrientation_row (path w) hLen (hKeep w) input hInput copied side v.val
      change (keptAtTagVertex r (X base).log (X base).kept v.val).axes =
        (keptAtTagVertex r (X w).log (X w).kept v.val).axes ∧
        (keptAtTagVertex r (X w).log (X w).kept v.val).label 0 = w v
      change keptAtTagVertex r (X base).log (X base).kept v.val = _ at hBase
      change keptAtTagVertex r (X w).log (X w).kept v.val = _ at hWord
      rw [hBase,hWord]
      have h := (hRows w).1 v
      exact ⟨h.1,h.2.2⟩
  refine ⟨hReference,fun calibration defect => ?_⟩
  refine nativeSourcePristineScoredReferenceEq_of_scoreIndependent marks assignment X T calibration defect hReference ?_
  intro w
  simp only [RSPAttemptLog.withCheckedTags_score]
  change rspAttemptChecks calibration defect (r*r) ((path w).log (r*r)) =
    rspAttemptChecks calibration defect (r*r) ((path base).log (r*r))
  simpa only [RSPAttemptLog.withCheckedTags_score] using ((hRows w).2.2.1 calibration defect).symm

/-- The reference score of one original source cell after its pristine
first answers have been averaged into the computation register. -/
noncomputable def nativeSourceScoredMixedComputationReferenceMass
    {S : QFHEScheme} {κ L r : ℕ} [NeZero r] {P : Prover} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (p : NativeSourceLowFixedPath P S κ L windows family)
    (hLen : windows.before.length = r*r) (hKeep : r*r ≤ (p.log (r*r)).retained.length)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
    (marks : Finset (RSPTagVertex r)) (calibration defect : ℕ) (side : Bool) : ℝ :=
  let X (s : Fin (r*r) → Bool) := copiedSourceCellOrientation p hLen hKeep input hInput s side
  let T : Density P.n (r*r) := cast (congrArg (Density P.n) hLen) p.trailing.2
  let D := marks.map (rspTagVertexOrder r).toEmbedding
  ∑ a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel,
    ∑ s : Fin (r*r) → Bool, nativeSourceFixedOrientationWeight D *
      if rspAttemptChecks calibration defect (r*r) ((p.log (r*r)).withCheckedTags r marks a) then
        ∑ j, refMass (liveReference (RSPTagVertex r → Bool) ((X s).computationReferenceAux marks a))
          ((X s).computationReferenceOperator marks T j)
      else 0

/-- Resolve the exact original source reference on one cell into its
mixed computation budget. This sum retains all original checked tags
and copied orientations and uses the score of the same raw path. -/
theorem nativeSourcePristineLowCell_averageScoredReference {S : QFHEScheme} {κ L N r : ℕ} [NeZero r]
    (P : Prover) (pick : ℕ → Bool) (reference : Question 9) (marks : Finset (RSPTagVertex r))
    (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let e := nativeSourcePristineAttemptEmbedding marks pick N hLen
    let order := nativeSourcePristineRetainedOrder pick hLen
    ∀ (family : Fin windows.before.length → Option SourceDefectFamily)
      (hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (raw : ∀ i : Fin windows.before.length, NativeSourceLowWindowBackgroundRaw P S κ L i.val (first i.val) (next i.val)
        reference (windows.before.get i).1 (family i))
      (tail : NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S κ L
        (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true)) windows.after)
      (outside : {i : Fin N // i ∉ Set.range e} → Fin 8 → Axis)
      (unchecked : NativeSourcePristineUncheckedPort r marks → Axis × Bool)
      (checked : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel),
    let C := NativeSourcePristineSite r marks → Bool
    let path := nativeSourcePristineComputationCell P pick reference marks hLen decode anchor request
      family hMarked raw tail outside unchecked checked
    let base : C := fun _ => false
    sourceRequestPrepares (path base).request = pick →
    ∀ (hKeep : ∀ w : C, r*r ≤ ((path w).log (r*r)).retained.length)
      (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
      (calibration defect : ℕ) (side : Bool),
    (Fintype.card C : ℝ)⁻¹ * ∑ w : C,
      (path w).scoredSourceReferenceMass hLen (hKeep w) input hInput marks calibration defect (r*r) side =
    nativeSourceScoredMixedComputationReferenceMass (path base) hLen (hKeep base) input hInput marks calibration defect side := by
  intro windows first next e order family hMarked raw tail outside unchecked checked C path base hPrepares
    hKeep input hInput calibration defect side
  let A := Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel
  let Orient := Fin (r*r) → Bool
  let D := marks.map (rspTagVertexOrder r).toEmbedding
  let W := nativeSourceFixedOrientationWeight D
  let mass (w : C) := (path w).scoredSourceReferenceMass hLen (hKeep w) input hInput marks calibration defect (r*r) side
  let X (s : Orient) (w : C) := copiedSourceCellOrientation (path w) hLen (hKeep w) input hInput s side
  let T (w : C) : Density P.n (r*r) := cast (congrArg (Density P.n) hLen) (path w).trailing.2
  let passed (a : A) (w : C) := rspAttemptChecks calibration defect (r*r) (((path w).log (r*r)).withCheckedTags r marks a)
  let rawMass (a : A) (s : Orient) (w : C) :=
    if passed a w then ((X s w).signedCoreDensity marks a (X s w).defect (T w)).trace.re else 0
  let c := (Fintype.card C : ℝ)⁻¹
  have hRaw (w : C) : mass w = ∑ a : A, ∑ s : Orient, W * rawMass a s w := by
    unfold mass
    rw [NativeSourceLowFixedPath.scoredSourceReferenceMass_orientationHistory]
    unfold nativeSourceScoredCopiedReferenceMass
    refine Finset.sum_congr rfl fun a _ => ?_
    have he : rspAttemptChecks calibration defect (r*r)
        (((path w).orientationHistory hLen (hKeep w) input hInput side).log.withCheckedTags r marks a) = passed a w := rfl
    rw [he]
    cases ha : passed a w <;> simp only [rawMass,ha,Bool.false_eq_true,if_false,if_true,mul_zero,Finset.sum_const_zero]
    all_goals rfl
  have hMix (a : A) (s : Orient) : nativeSourcePristineScoredReferenceEq marks a (X s) T calibration defect :=
    (nativeSourcePristineLowCell_computationReference (S := S) (κ := κ) (L := L) P pick reference marks hLen
      decode anchor request family hMarked raw tail outside unchecked checked a hPrepares hKeep input hInput s side).2
      calibration defect
  change c * (∑ w : C, mass w) = _
  simp only [hRaw,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun (w : C) (a : A) => ∑ s : Orient, c * (W * rawMass a s w))]
  unfold nativeSourceScoredMixedComputationReferenceMass
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm (f := fun (w : C) (s : Orient) => c * (W * rawMass a s w))]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [mul_left_comm c W,← Finset.mul_sum]
  exact congrArg (W * ·) (hMix a s)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
