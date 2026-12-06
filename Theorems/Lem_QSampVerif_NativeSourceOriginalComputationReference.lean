import Theorems.Lem_QSampVerif_NativeSourceCoherentMajorityTape
import Theorems.Lem_QSampVerif_NativeSourceCoherentGraphBank

set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 11800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement Distillation
open scoped Matrix Kronecker Classical

noncomputable section

private theorem orientedSourceTagState_trace (s : Bool) (l : Axis × Bool) : (orientedSourceTagState s l).trace = 1 := by
  obtain ⟨a,b⟩ := l
  cases s
  · exact sourceTagState_trace a b
  · change (∑ x : Bool, (starRingEnd ℂ) (sourceTagState (a,b) x x)) = 1
    rw [← map_sum,show ∑ x : Bool, sourceTagState (a,b) x x = (sourceTagState (a,b)).trace from rfl,
      sourceTagState_trace,map_one]

/-- A marked source call may be supplied any computation label in the
reference calculation. Its physical operator still discards that
input. The exact original tag states and pristine computation answers
remain on the original raw path. -/
theorem NativeSourceOrientationHistory.signedCoreDensity_computationAnswers
    {S : QFHEScheme} {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (X : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ)
    (trailing : Matrix (Qubits (nativeSourceWidth n (r*r))) (Qubits (nativeSourceWidth n (r*r))) ℂ)
    (axis : RSPTagVertex r → Axis) (answer : RSPTagVertex r → Bool)
    (hLabels : ∀ v ∉ marks, X.labels marks a v 0 = (axis v,answer v)) :
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    let E := nativeSourceMajorityOperatorBasis n r
    let left := fun p => (nativeSourceOrientationPathOperator X.calls D I X.defect X.copied trailing p).submatrix id E
    let adj := fun p => (nativeSourceOrientationPathOperator X.calls D I right X.copied trailing p).submatrix id E
    let s := X.orientation marks
    let tags := orientationProduct (fun p : RSPTagVertex r × Fin 8 => orientedSourceTagState (s p.1) (X.labels marks a p.1 p.2.succ))
    let comp := orientationProduct (fun v => orientedSourceTagState (s v) (axis v,answer v))
    X.signedCoreDensity marks a right trailing = nativeSourceCrossLinear left adj (comp ⊗ₖ (X.input ⊗ₖ tags)) := by
  intro D E left adj s tags comp
  let label (v : RSPTagVertex r) : Fin 9 → Axis × Bool :=
    Fin.cons (axis v,answer v) (fun j : Fin 8 => X.labels marks a v j.succ)
  let state (v : RSPTagVertex r) (j : Fin 9) := orientedSourceTagState (s v) (label v j)
  let bank (i : Fin (r*r)) : Matrix (Qubits 9) (Qubits 9) ℂ :=
    orientationProduct (state ((rspTagVertexOrder r).symm i))
  have hTrace (i : Fin (r*r)) : (bank i).trace = 1 := by
    let v := (rspTagVertexOrder r).symm i
    change (∑ x : Qubits 9, ∏ j : Fin 9, state v j (x j) (x j)) = 1
    rw [← Fintype.prod_sum (fun (j : Fin 9) (b : Bool) => state v j b b)]
    have hOne (j : Fin 9) : (∑ b : Bool, state v j b b) = 1 :=
      orientedSourceTagState_trace (s v) (label v j)
    simp only [hOne,Finset.prod_const_one]
  have hPristine (i : Fin (r*r)) (hi : i ∉ D) : bank i = X.physicalBank marks a i := by
    let v := (rspTagVertexOrder r).symm i
    have hv : v ∉ marks := fun h => hi (Finset.mem_map.mpr ⟨v,h,(rspTagVertexOrder r).apply_symm_apply i⟩)
    have he : rspTagVertexOrder r v = i := (rspTagVertexOrder r).apply_symm_apply i
    have hLab : label v = X.labels marks a v := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa only [label,Fin.cons_zero] using (hLabels v hv).symm
      · simp only [label,Fin.cons_succ]
    have hEntry (p q : Qubits 9) := X.physicalBank_apply a v p q
    rw [he] at hEntry
    ext p q
    change (∏ j, orientedSourceTagState (s v) (label v j) (p j) (q j)) = _
    rw [hLab]
    exact (hEntry p q).symm
  have hBank (v : RSPTagVertex r) (p q : Qubits 9) : bank (rspTagVertexOrder r v) p q = ∏ j, state v j (p j) (q j) := by
    simp only [bank,Equiv.symm_apply_apply,orientationProduct,Matrix.of_apply]
  have h := X.signedCoreDensity_filledComputation marks a right trailing bank (fun i _ => hTrace i) hPristine state hBank
  simpa only [state,label,Fin.cons_zero,Fin.cons_succ] using h

/-- The source workspace and tag density carried by the original
computation reference. -/
def NativeSourceOrientationHistory.computationReferenceAux
    {S : QFHEScheme} {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type}
    (X : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) :
    Matrix (Qubits n × (RSPTagVertex r × Fin 8 → Bool)) (Qubits n × (RSPTagVertex r × Fin 8 → Bool)) ℂ :=
  X.input ⊗ₖ orientationProduct (fun p : RSPTagVertex r × Fin 8 =>
    orientedSourceTagState (X.orientation marks p.1) (X.labels marks a p.1 p.2.succ))

theorem NativeSourceOrientationHistory.computationReferenceAux_eq
    {S : QFHEScheme} {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type}
    (X Y : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (hInput : X.input = Y.input) (hOrient : X.orientation marks = Y.orientation marks)
    (hTags : ∀ p : RSPTagVertex r × Fin 8, X.labels marks a p.1 p.2.succ = Y.labels marks a p.1 p.2.succ) :
    X.computationReferenceAux marks a = Y.computationReferenceAux marks a := by
  unfold computationReferenceAux
  simp only [hInput,hOrient,hTags]

/-- One rectangular coefficient on the original computation and tag
coordinates, indexed by the complete original source record. -/
def NativeSourceOrientationHistory.computationReferenceOperator
    {S : QFHEScheme} {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (X : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (trailing : Matrix (Qubits (nativeSourceWidth n (r*r))) (Qubits (nativeSourceWidth n (r*r))) ℂ) :=
  let D := marks.map (rspTagVertexOrder r).toEmbedding
  let E := nativeSourceMajorityOperatorBasis n r
  fun p => (nativeSourceOrientationPathOperator X.calls D I X.defect X.copied trailing p).submatrix id E

/-- The original source mass averaged over pristine first answers,
expressed on one common computation reference. -/
def nativeSourcePristineAnswerReferenceEq
    {S : QFHEScheme} {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (marks : Finset (RSPTagVertex r)) (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (X : ({v : RSPTagVertex r // v ∉ marks} → Bool) → NativeSourceOrientationHistory S κ L n r I)
    (trailing : ({v : RSPTagVertex r // v ∉ marks} → Bool) →
      Matrix (Qubits (nativeSourceWidth n (r*r))) (Qubits (nativeSourceWidth n (r*r))) ℂ) : Prop :=
  let C := {v : RSPTagVertex r // v ∉ marks} → Bool
  let base : C := fun _ => false
  let K := (X base).computationReferenceOperator marks (trailing base)
  let Ω := (X base).computationReferenceAux marks a
  (Fintype.card C : ℝ)⁻¹ * ∑ w : C, ((X w).signedCoreDensity marks a (X w).defect (trailing w)).trace.re =
    ∑ p, refMass (liveReference (RSPTagVertex r → Bool) Ω) (K p)

/-- The score-weighted source mass on the same common computation
reference, before the Bell response. -/
def nativeSourcePristineScoredReferenceEq
    {S : QFHEScheme} {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (marks : Finset (RSPTagVertex r)) (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (X : ({v : RSPTagVertex r // v ∉ marks} → Bool) → NativeSourceOrientationHistory S κ L n r I)
    (trailing : ({v : RSPTagVertex r // v ∉ marks} → Bool) →
      Matrix (Qubits (nativeSourceWidth n (r*r))) (Qubits (nativeSourceWidth n (r*r))) ℂ)
    (calibration defect : ℕ) : Prop :=
  let C := {v : RSPTagVertex r // v ∉ marks} → Bool
  let base : C := fun _ => false
  let passed (w : C) := rspAttemptChecks calibration defect (r*r) ((X w).log.withCheckedTags r marks a)
  let K := (X base).computationReferenceOperator marks (trailing base)
  let Ω := (X base).computationReferenceAux marks a
  (Fintype.card C : ℝ)⁻¹ * ∑ w : C, (if passed w then ((X w).signedCoreDensity marks a (X w).defect (trailing w)).trace.re else 0) =
    if passed base then ∑ p, refMass (liveReference (RSPTagVertex r → Bool) Ω) (K p) else 0

theorem nativeSourcePristineScoredReferenceEq_of_scoreIndependent
    {S : QFHEScheme} {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (marks : Finset (RSPTagVertex r)) (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (X : ({v : RSPTagVertex r // v ∉ marks} → Bool) → NativeSourceOrientationHistory S κ L n r I)
    (trailing : ({v : RSPTagVertex r // v ∉ marks} → Bool) →
      Matrix (Qubits (nativeSourceWidth n (r*r))) (Qubits (nativeSourceWidth n (r*r))) ℂ)
    (calibration defect : ℕ) (h : nativeSourcePristineAnswerReferenceEq marks a X trailing) :
    let base : {v : RSPTagVertex r // v ∉ marks} → Bool := fun _ => false
    (∀ w, rspAttemptChecks calibration defect (r*r) ((X w).log.withCheckedTags r marks a) =
      rspAttemptChecks calibration defect (r*r) ((X base).log.withCheckedTags r marks a)) →
    nativeSourcePristineScoredReferenceEq marks a X trailing calibration defect := by
  intro base hScore
  unfold nativeSourcePristineScoredReferenceEq
  dsimp only
  simp_rw [hScore]
  cases hPass : rspAttemptChecks calibration defect (r*r) ((X base).log.withCheckedTags r marks a)
  · simp only [Bool.false_eq_true,if_false,Finset.sum_const_zero,mul_zero]
  · simpa only [nativeSourcePristineAnswerReferenceEq,hPass,if_true] using h

/-- Average the independent actual first answers on the same original
source operators, carrying the common source tag reference. -/
theorem nativeSourceOrientationReference_averagePristineAnswers
    {S : QFHEScheme} {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (marks : Finset (RSPTagVertex r)) (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (X : ({v : RSPTagVertex r // v ∉ marks} → Bool) → NativeSourceOrientationHistory S κ L n r I)
    (trailing : ({v : RSPTagVertex r // v ∉ marks} → Bool) →
      Matrix (Qubits (nativeSourceWidth n (r*r))) (Qubits (nativeSourceWidth n (r*r))) ℂ)
    (axis : RSPTagVertex r → Axis) :
    let C := {v : RSPTagVertex r // v ∉ marks} → Bool
    let base : C := fun _ => false
    let op (w : C) := (X w).computationReferenceOperator marks (trailing w)
    let aux (w : C) := (X w).computationReferenceAux marks a
    (∀ w, op w = op base) → (∀ w, aux w = aux base) →
    (∀ w, (X w).orientation marks = (X base).orientation marks) →
    (∀ (w : C) (v : RSPTagVertex r) (hv : v ∉ marks), (X w).labels marks a v 0 = (axis v,w ⟨v,hv⟩)) →
    nativeSourcePristineAnswerReferenceEq marks a X trailing := by
  intro C base op aux hOp hAux hOrient hLabel
  unfold nativeSourcePristineAnswerReferenceEq
  let A := RSPTagVertex r
  let s := (X base).orientation marks
  let restrict (w : A → Bool) : C := fun v => w v.val
  let read (w : C) := ((X w).signedCoreDensity marks a (X w).defect (trailing w)).trace.re
  have hCore (w : A → Bool) : read (restrict w) = (nativeSourceCrossLinear (op base) (op base)
      (orientationProduct (fun v => orientedSourceTagState (s v) (axis v,w v)) ⊗ₖ aux base)).trace.re := by
    let z := restrict w
    have h := (X z).signedCoreDensity_computationAnswers marks a (X z).defect (trailing z) axis w (hLabel z)
    change (X z).signedCoreDensity marks a (X z).defect (trailing z) = nativeSourceCrossLinear (op z) (op z)
      (orientationProduct (fun v => orientedSourceTagState ((X z).orientation marks v) (axis v,w v)) ⊗ₖ aux z) at h
    rw [hOp z,hAux z,hOrient z] at h
    exact congrArg (fun M => M.trace.re) h
  have hAvg := nativeSourceReferenceMass_averageAnswers s axis (op base) (aux base)
  simp_rw [← hCore] at hAvg
  let Z := {v : A // ¬ v ∉ marks} → Bool
  let F : (A → Bool) ≃ C × Z := Equiv.piEquivPiSubtypeProd (fun v : A => v ∉ marks) (fun _ => Bool)
  have hSum : (∑ w : A → Bool, read (restrict w)) = ∑ b : C × Z, read b.1 :=
    F.sum_comp (fun b => read b.1)
  have hCard : (Fintype.card (A → Bool) : ℝ) = (Fintype.card C : ℝ) * Fintype.card Z := by
    rw [Fintype.card_congr F,Fintype.card_prod,Nat.cast_mul]
  have hZ : (Fintype.card Z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hSum,Fintype.sum_prod_type,hCard,mul_inv_rev] at hAvg
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum] at hAvg
  calc
    (Fintype.card C : ℝ)⁻¹ * ∑ w : C, read w =
        ((Fintype.card Z : ℝ)⁻¹ * (Fintype.card C : ℝ)⁻¹) * ((Fintype.card Z : ℝ) * ∑ w : C, read w) := by
      field_simp [hZ]
    _ = _ := hAvg

/-- Use the actual retained rows to certify first-answer resampling.
The reference uses the exact computation basis read by the original
verifier at the fixed raw branch. -/
theorem nativeSourceOrientationReference_averageRetainedAnswers
    {S : QFHEScheme} {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (marks : Finset (RSPTagVertex r)) (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (X : ({v : RSPTagVertex r // v ∉ marks} → Bool) → NativeSourceOrientationHistory S κ L n r I)
    (trailing : ({v : RSPTagVertex r // v ∉ marks} → Bool) →
      Matrix (Qubits (nativeSourceWidth n (r*r))) (Qubits (nativeSourceWidth n (r*r))) ℂ) :
    let C := {v : RSPTagVertex r // v ∉ marks} → Bool
    let base : C := fun _ => false
    let op (w : C) := (X w).computationReferenceOperator marks (trailing w)
    let aux (w : C) := (X w).computationReferenceAux marks a
    let row (w : C) (v : RSPTagVertex r) := keptAtTagVertex r (X w).log (X w).kept v
    (∀ w, op w = op base) → (∀ w, aux w = aux base) →
    (∀ w, (X w).orientation marks = (X base).orientation marks) →
    (∀ (w : C) (v : {v : RSPTagVertex r // v ∉ marks}),
      (row base v.val).axes = (row w v.val).axes ∧ (row w v.val).label 0 = w v) →
    nativeSourcePristineAnswerReferenceEq marks a X trailing := by
  intro C base op aux row hOp hAux hOrient hRow
  let axis (v : RSPTagVertex r) := (row base v).axes 0
  refine nativeSourceOrientationReference_averagePristineAnswers marks a X trailing axis hOp hAux hOrient ?_
  intro w v hv
  have h := hRow w ⟨v,hv⟩
  simp only [NativeSourceOrientationHistory.labels,if_neg hv,Fin.cons_zero]
  exact Prod.ext (congrFun h.1.symm 0) h.2

end

end QSampVerif.HNTest.NativeLabel
