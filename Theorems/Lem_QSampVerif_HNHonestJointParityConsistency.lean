import Theorems.Lem_QSampVerif_HNNativeParityProductProjection

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

private abbrev dataPrefix : Fin 11 ↪ Fin secondBodyWidth := Fin.castLEEmb basisBodyFit

private theorem eprOutput_selected {I A B : Type*} [Fintype I]
    (c : ℂ) (U : Matrix A I ℂ) (V : Matrix B I ℂ) (x : A) (y : B) (i j : I)
    (P Q : Matrix I I ℂ) (hX hY : Prop) [Decidable hX] [Decidable hY]
    (hU : ∀ k, U x k = if hX then P i k else 0)
    (hV : ∀ k, V y k = if hY then Q j k else 0) :
    eprOutput c U V y x = if hX ∧ hY then c * (Q * Pᴴ) j i else 0 := by
  rw [eprOutput_apply]
  simp_rw [hU, hV]
  by_cases hx : hX
  · by_cases hy : hY
    · rw [if_pos ⟨hx, hy⟩, Matrix.mul_apply]
      congr 1
      simp only [if_pos hx, if_pos hy, Matrix.conjTranspose_apply]
    · rw [if_neg (fun h => hy h.2)]
      simp only [if_neg hy, zero_mul, Finset.sum_const_zero, mul_zero]
  · rw [if_neg (fun h => hx h.1)]
    simp only [if_neg hx, star_zero, mul_zero, Finset.sum_const_zero]

private abbrev jointJobs (p q : ParityLabel 9) : List ParityJob := [(0, p), (1, q)]

private def jointQuestion (p q : ParityLabel 9) : Question 9 :=
  .joint [parityLabel p.1 p.2, parityLabel q.1 q.2]

private def parityAt (p : ParityLabel 9) (i : Fin 9) (x : Qubits secondBodyWidth) :=
  parityProjector p.1 p.2 (x (secondLayout.report i))

private theorem joint_projectors_orthogonal (p q : ParityLabel 9) (x y : Qubits secondBodyWidth)
    (hComm : parityWithAux p.1 p.2 * parityWithAux q.1 q.2 =
      parityWithAux q.1 q.2 * parityWithAux p.1 p.2)
    (h : x (secondLayout.report 0) ≠ y (secondLayout.report 0) ∨
      x (secondLayout.report 1) ≠ y (secondLayout.report 1)) :
    (parityAt q 1 y * parityAt p 0 y) * (parityAt p 0 x * parityAt q 1 x) = 0 := by
  have hSwap₀ : parityAt q 1 y * parityAt p 0 y = parityAt p 0 y * parityAt q 1 y :=
    (parityProjectors_commute p q _ _ hComm).symm
  have hSwap₁ : parityAt q 1 y * parityAt p 0 x = parityAt p 0 x * parityAt q 1 y :=
    (parityProjectors_commute p q _ _ hComm).symm
  have hProd : (parityAt q 1 y * parityAt p 0 y) * (parityAt p 0 x * parityAt q 1 x) =
      (parityAt p 0 y * parityAt p 0 x) * (parityAt q 1 y * parityAt q 1 x) := by
    calc
      _ = parityAt p 0 y * ((parityAt q 1 y * parityAt p 0 x) * parityAt q 1 x) := by
        rw [hSwap₀, Matrix.mul_assoc, Matrix.mul_assoc (parityAt q 1 y)]
      _ = _ := by
        rw [hSwap₁]
        simp only [Matrix.mul_assoc]
  rw [hProd]
  rcases h with hl | hr
  · have hZero : parityAt p 0 y * parityAt p 0 x = 0 := parityProjector_orthogonal p.1 p.2 _ _ hl.symm
    rw [hZero, Matrix.zero_mul]
  · have hZero : parityAt q 1 y * parityAt q 1 x = 0 := parityProjector_orthogonal q.1 q.2 _ _ hr.symm
    rw [hZero, Matrix.mul_zero]

private theorem joint_same_zero (p q : ParityLabel 9) (c : ℂ) (x y : Qubits secondBodyWidth)
    (hComm : parityWithAux p.1 p.2 * parityWithAux q.1 q.2 =
      parityWithAux q.1 q.2 * parityWithAux p.1 p.2)
    (h : x (secondLayout.report 0) ≠ y (secondLayout.report 0) ∨
        x (secondLayout.report 1) ≠ y (secondLayout.report 1)) :
    let U := nativeSeedMatrix basisBodyFit (parityReadouts (jointJobs p q))
    eprOutput c U U y x = 0 := by
  dsimp only
  rw [eprOutput_selected c _ _ x y (x ∘ dataPrefix) (y ∘ dataPrefix)
    (parityAt q 1 x * parityAt p 0 x) (parityAt q 1 y * parityAt p 0 y)
    (parityReadoutClean (jointJobs p q) x) (parityReadoutClean (jointJobs p q) y)
    (jointParity_matrix p q x) (jointParity_matrix p q y)]
  have hP : (parityAt p 0 x)ᴴ = parityAt p 0 x := parityProjector_hermitian p.1 p.2 _
  have hQ : (parityAt q 1 x)ᴴ = parityAt q 1 x := parityProjector_hermitian q.1 q.2 _
  rw [Matrix.conjTranspose_mul, hP, hQ, joint_projectors_orthogonal p q x y hComm h, Matrix.zero_apply,
    mul_zero, ite_self]

private def sameJointTrial (p q : ParityLabel 9) : Trial 9 :=
  ⟨jointQuestion p q, jointQuestion p q, fun a b => a == b⟩

private theorem jointReportedBits (x : Qubits secondBodyWidth) :
    (bodyReport x).take 2 = [x (secondLayout.report 0), x (secondLayout.report 1)] := by
  change (List.ofFn (x ∘ secondLayout.report)).take 2 = _
  rw [List.ofFn_succ, List.take_succ_cons, List.ofFn_succ, List.take_succ_cons, List.take_zero]
  rfl

private theorem joint_same_accept (p q : ParityLabel 9) (x y : Qubits secondBodyWidth)
    (ha : x (secondLayout.report 0) = y (secondLayout.report 0))
    (hb : x (secondLayout.report 1) = y (secondLayout.report 1)) :
    (sameJointTrial p q).acceptsReport (bodyReport x) (bodyReport y) = true := by
  change (sameJointTrial p q).accepts ((bodyReport x).take 2) ((bodyReport y).take 2) = true
  rw [jointReportedBits, jointReportedBits, ha, hb]
  simp [Trial.accepts, sameJointTrial, jointQuestion, Question.answerBits]

/-- The actual joint instruments for two commuting parity reflections
report the same two-bit outcome on either EPR half. -/
theorem idealSameJointParity_perfect (p q : ParityLabel 9) (h : (sameJointTrial p q).WithinFrame)
    (hComm : parityWithAux p.1 p.2 * parityWithAux q.1 q.2 =
      parityWithAux q.1 q.2 * parityWithAux p.1 p.2) :
    idealSourceTrialScore (sameJointTrial p q) h = 1 := by
  let C := parityReadouts (jointJobs p q)
  let U := nativeSeedMatrix basisBodyFit C
  let t := sameJointTrial p q
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  have hFirst : questionCircuit secondLayout t.first (secondQuestion_fits _ h.1).1 = C := jointParity_readouts p q _
  have hSecond : questionCircuit secondLayout t.second (secondQuestion_fits _ h.2).1 = C := jointParity_readouts p q _
  unfold idealSourceTrialScore
  rw [hFirst, hSecond, ← nativePair_mass C C]
  change (∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth,
    if t.acceptsReport (bodyReport x) (bodyReport y) then ‖eprOutput c U U y x‖ ^ 2 else 0) =
    ∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth, ‖eprOutput c U U y x‖ ^ 2
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hAccept : t.acceptsReport (bodyReport x) (bodyReport y) = true
  · rw [if_pos hAccept]
  · rw [if_neg hAccept]
    have hm : x (secondLayout.report 0) ≠ y (secondLayout.report 0) ∨
        x (secondLayout.report 1) ≠ y (secondLayout.report 1) := by
      by_contra! h
      exact hAccept (joint_same_accept p q x y h.1 h.2)
    have hz : eprOutput c U U y x = 0 := joint_same_zero p q c x y hComm hm
    simp [hz]

private theorem joint_selected_zero (p q : ParityLabel 9) (s : Bool) (c : ℂ) (x y : Qubits secondBodyWidth)
    (hComm : parityWithAux p.1 p.2 * parityWithAux q.1 q.2 =
      parityWithAux q.1 q.2 * parityWithAux p.1 p.2)
    (h : x (secondLayout.report (if s then 1 else 0)) ≠ y (secondLayout.report 0)) :
    let r := if s then q else p
    let U := nativeSeedMatrix basisBodyFit (parityReadouts (jointJobs p q))
    let V := nativeSeedMatrix basisBodyFit (wordMeasurement parityProbe (observableWord (parityLabel r.1 r.2)))
    eprOutput c U V y x = 0 := by
  dsimp only
  let r := if s then q else p
  rw [eprOutput_selected c _ _ x y (x ∘ dataPrefix) (y ∘ dataPrefix)
    (parityAt q 1 x * parityAt p 0 x) (parityAt r 0 y)
    (parityReadoutClean (jointJobs p q) x) (cleanParityReport y)
    (jointParity_matrix p q x) (parityProbe_seed_matrix r.1 r.2 y)]
  have hP : (parityAt p 0 x)ᴴ = parityAt p 0 x := parityProjector_hermitian p.1 p.2 _
  have hQ : (parityAt q 1 x)ᴴ = parityAt q 1 x := parityProjector_hermitian q.1 q.2 _
  rw [Matrix.conjTranspose_mul, hP, hQ]
  have hZero : parityAt r 0 y * (parityAt p 0 x * parityAt q 1 x) = 0 := by
    cases s
    · have he : parityAt p 0 y * parityAt p 0 x = 0 :=
        parityProjector_orthogonal p.1 p.2 _ _ h.symm
      change parityAt p 0 y * (parityAt p 0 x * parityAt q 1 x) = _
      rw [← Matrix.mul_assoc, he, Matrix.zero_mul]
    · have he : parityAt q 0 y * parityAt q 1 x = 0 :=
        parityProjector_orthogonal q.1 q.2 _ _ h.symm
      have hs : parityAt q 0 y * parityAt p 0 x = parityAt p 0 x * parityAt q 0 y :=
        (parityProjectors_commute p q _ _ hComm).symm
      change parityAt q 0 y * (parityAt p 0 x * parityAt q 1 x) = _
      rw [← Matrix.mul_assoc, hs, Matrix.mul_assoc, he, Matrix.mul_zero]
  rw [hZero, Matrix.zero_apply, mul_zero, ite_self]

private def commutationParityTrial (p q : ParityLabel 9) (s : Bool) : Trial 9 :=
  commutation (.parity p) (.parity q) s

private theorem commutationParity_accept (p q : ParityLabel 9) (s : Bool) (x y : Qubits secondBodyWidth)
    (h : x (secondLayout.report (if s then 1 else 0)) = y (secondLayout.report 0)) :
    (commutationParityTrial p q s).acceptsReport (bodyReport x) (bodyReport y) = true := by
  have hY : (bodyReport y).take 1 = [y (secondLayout.report 0)] := by
    change (List.ofFn (y ∘ secondLayout.report)).take 1 = _
    rw [List.ofFn_succ, List.take_succ_cons, List.take_zero]
    rfl
  change (commutationParityTrial p q s).accepts ((bodyReport x).take 2) ((bodyReport y).take 1) = true
  rw [jointReportedBits, hY]
  cases s
  · change (x (secondLayout.report 0) == y (secondLayout.report 0)) = true
    exact beq_iff_eq.mpr h
  · change (x (secondLayout.report 1) == y (secondLayout.report 0)) = true
    exact beq_iff_eq.mpr h

/-- The single selected parity agrees exactly with the corresponding
outcome of the other party's native commuting joint measurement. -/
theorem idealCommutationParity_perfect (p q : ParityLabel 9) (s : Bool)
    (h : (commutationParityTrial p q s).WithinFrame)
    (hComm : parityWithAux p.1 p.2 * parityWithAux q.1 q.2 =
      parityWithAux q.1 q.2 * parityWithAux p.1 p.2) :
    idealSourceTrialScore (commutationParityTrial p q s) h = 1 := by
  let r := if s then q else p
  let t := commutationParityTrial p q s
  let C := parityReadouts (jointJobs p q)
  let D := wordMeasurement parityProbe (observableWord (parityLabel r.1 r.2))
  let U := nativeSeedMatrix basisBodyFit C
  let V := nativeSeedMatrix basisBodyFit D
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  have hFirst : questionCircuit secondLayout t.first (secondQuestion_fits _ h.1).1 = C := jointParity_readouts p q _
  have hSecond : questionCircuit secondLayout t.second (secondQuestion_fits _ h.2).1 = D := by
    cases s
    · exact probe_for_parity p.1 p.2 _
    · exact probe_for_parity q.1 q.2 _
  unfold idealSourceTrialScore
  rw [hFirst, hSecond, ← nativePair_mass C D]
  change (∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth,
    if t.acceptsReport (bodyReport x) (bodyReport y) then ‖eprOutput c U V y x‖ ^ 2 else 0) =
    ∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth, ‖eprOutput c U V y x‖ ^ 2
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hAccept : t.acceptsReport (bodyReport x) (bodyReport y) = true
  · rw [if_pos hAccept]
  · rw [if_neg hAccept]
    have hz : eprOutput c U V y x = 0 :=
      joint_selected_zero p q s c x y hComm (fun he => hAccept (commutationParity_accept p q s x y he))
    simp [hz]

theorem idealCommutationParity_wrapper_perfect (p q : ParityLabel 9) (s consistent marginal : Bool)
    (h : (wrapConsistency (commutation (.parity p) (.parity q) s) consistent marginal).WithinFrame)
    (hComm : parityWithAux p.1 p.2 * parityWithAux q.1 q.2 =
      parityWithAux q.1 q.2 * parityWithAux p.1 p.2) :
    idealSourceTrialScore (wrapConsistency (commutation (.parity p) (.parity q) s) consistent marginal) h = 1 := by
  cases consistent
  · exact idealCommutationParity_perfect p q s h hComm
  · cases marginal
    · exact idealSameJointParity_perfect p q h hComm
    · cases s
      · exact idealSameParity_perfect p.1 p.2 h
      · exact idealSameParity_perfect q.1 q.2 h

end

end QSampVerif.HNTest.NativeMeasurement
