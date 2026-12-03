import Theorems.Lem_QSampVerif_HNNativeParityProductProjection

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

private abbrev bankPrefix : Fin 9 ↪ Fin 11 := Fin.castLEEmb (by decide)
private abbrev dataPrefix : Fin 11 ↪ Fin secondBodyWidth := Fin.castLEEmb basisBodyFit

private def jointParityQuestion (p q : ParityLabel 9) : Question 9 :=
  .joint [parityLabel p.1 p.2, parityLabel q.1 q.2]

private theorem jointParity_weight_zero (p q r : ParityLabel 9) (x : Qubits secondBodyWidth)
    (v : Qubits 11) (c : ℂ) (s : Bool)
    (hDiff : dotBits (v ∘ bankPrefix) r.2 ≠ s)
    (hE : let J := parityProjector p.1 p.2 (x (secondLayout.report 0)) *
        parityProjector q.1 q.2 (x (secondLayout.report 1))
      parityWithAux r.1 r.2 * J = answerSign s • J) :
    let A := nativeSeedMatrix basisBodyFit (parityReadouts [(0, p), (1, q)])
    let B := nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout r.1)
    eprOutput c A B (basisOutcome v) x = 0 := by
  dsimp only
  rw [eprOutput_apply]
  simp_rw [jointParity_matrix p q]
  by_cases hx : parityReadoutClean [(0, p), (1, q)] x
  · simp only [if_pos hx]
    let B := nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout r.1)
    let row := B (basisOutcome v)
    let P := parityProjector p.1 p.2 (x (secondLayout.report 0))
    let Q := parityProjector q.1 q.2 (x (secondLayout.report 1))
    have hStar (i : Qubits 11) : star ((Q * P) (x ∘ dataPrefix) i) = (P * Q) i (x ∘ dataPrefix) := by
      change ((Q * P)ᴴ) i (x ∘ dataPrefix) = _
      rw [Matrix.conjTranspose_mul]
      rw [show Pᴴ = P from parityProjector_hermitian p.1 p.2 _, show Qᴴ = Q from parityProjector_hermitian q.1 q.2 _]
    have hRow : row ᵥ* parityWithAux r.1 r.2 = answerSign (dotBits (v ∘ bankPrefix) r.2) • row := by
      funext i
      exact basisSeed_parity_measured r.1 r.2 v i
    have hZero := congrFun (left_right_eigenspaces_zero row (parityWithAux r.1 r.2) (P * Q)
      (dotBits (v ∘ bankPrefix) r.2) s hRow hE hDiff) (x ∘ dataPrefix)
    change c * (∑ i, row i * star ((Q * P) (x ∘ dataPrefix) i)) = _
    simp_rw [hStar]
    change c * (row ᵥ* (P * Q)) (x ∘ dataPrefix) = _
    rw [hZero, Pi.zero_apply, mul_zero]
  · simp only [if_neg hx, star_zero, mul_zero, Finset.sum_const_zero]

private def jointBasisTrial (p q r : ParityLabel 9) (check : Str → Str → Bool) : Trial 9 :=
  ⟨jointParityQuestion p q, .basis r.1, check⟩

/-- A literal ordered two-parity report passes any basis comparison licensed
by its exact joint eigenspace. -/
theorem idealJointParityBasis_perfect (p q r : ParityLabel 9) (check : Str → Str → Bool)
    (h : (jointBasisTrial p q r check).WithinFrame) (expected : Bool → Bool → Bool)
    (hE : ∀ a b : Bool, let J := parityProjector p.1 p.2 a * parityProjector q.1 q.2 b
      parityWithAux r.1 r.2 * J = answerSign (expected a b) • J)
    (hTest : ∀ (x : Qubits secondBodyWidth) (v : Qubits 11),
      (jointBasisTrial p q r check).acceptsReport (bodyReport x) (bodyReport (basisOutcome v)) = false →
      dotBits (v ∘ bankPrefix) r.2 ≠ expected (x (secondLayout.report 0)) (x (secondLayout.report 1))) :
    idealSourceTrialScore (jointBasisTrial p q r check) h = 1 := by
  let t := jointBasisTrial p q r check
  let C := parityReadouts [(0, p), (1, q)]
  let D := basisCircuit fixedBasisLayout r.1
  let A := nativeSeedMatrix basisBodyFit C
  let B := nativeSeedMatrix basisBodyFit D
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  have hFirst : questionCircuit secondLayout t.first (secondQuestion_fits _ h.1).1 = C :=
    jointParity_readouts p q _
  unfold idealSourceTrialScore
  rw [hFirst, ← nativePair_mass C D]
  change (∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth,
    if t.acceptsReport (bodyReport x) (bodyReport y) then ‖eprOutput c A B y x‖ ^ 2 else 0) =
    ∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth, ‖eprOutput c A B y x‖ ^ 2
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hAccept : t.acceptsReport (bodyReport x) (bodyReport y) = true
  · rw [if_pos hAccept]
  · rw [if_neg hAccept]
    have hz : eprOutput c A B y x = 0 := by
      by_cases hy : y ∈ Set.range basisOutcome
      · obtain ⟨v, rfl⟩ := hy
        exact jointParity_weight_zero p q r x v c _ (hTest x v (Bool.eq_false_of_not_eq_true hAccept)) (hE _ _)
      · rw [eprOutput_apply]
        have he (i : Qubits 11) : B y i = 0 := basisSeed_outside r.1 y i hy
        simp only [he, zero_mul, Finset.sum_const_zero, mul_zero]
    simp [hz]

private theorem productRelation_reports (z x y : Axis) (m : Qubits 9) (single second : Bool)
    (a : Qubits secondBodyWidth) (v : Qubits 11) :
    (productRelation z x y m single second).acceptsReport (bodyReport a) (bodyReport (basisOutcome v)) =
      if single then (if second then a (secondLayout.report 1) else a (secondLayout.report 0)) ==
          dotBits (v ∘ bankPrefix) m
      else xor (dotBits (v ∘ bankPrefix) m) ((hammingWeight m / 2) % 2 == 1) ==
        xor (a (secondLayout.report 0)) (a (secondLayout.report 1)) := by
  let u := (bodyReport a).take 2
  let b := bodyReport (basisOutcome v)
  have hLenA : u.length = 2 := by
    have hLen : (bodyReport a).length = 9 := List.length_ofFn
    rw [List.length_take, hLen]
    rfl
  have hLenB : b.length = 9 := List.length_ofFn
  have hTakeB : b.take 9 = b := (List.take_eq_self_iff _).mpr hLenB.le
  have hGet (i : Fin 2) : u.getD i.val false = a (secondLayout.report (Fin.castLEEmb (by decide : 2 ≤ 9) i)) := by
    rw [reportPrefix_getD _ _ _ i.isLt]
    change (List.ofFn (a ∘ secondLayout.report)).getD i.val false = _
    have hi : i.val < 9 := by have h := i.isLt; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hi]
    rfl
  have hBits : (fun i : Fin 9 => b.getD i.val false) = v ∘ bankPrefix := by
    funext i
    change (bodyReport (basisOutcome v)).getD i.val false = _
    rw [basisOutcome_report, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt]
    rfl
  cases single
  · change (decide (u.length = 2 ∧ (b.take 9).length = 9) &&
      (xor (dotBits (fun i => (b.take 9).getD i.val false) m) ((hammingWeight m / 2) % 2 == 1) ==
        xor (u.getD 0 false) (u.getD 1 false))) = _
    rw [hTakeB, hLenA, hLenB, hBits]
    have ha := hGet (0 : Fin 2)
    have hb := hGet (1 : Fin 2)
    change u.getD 0 false = a (secondLayout.report 0) at ha
    change u.getD 1 false = a (secondLayout.report 1) at hb
    rw [ha, hb]
    rfl
  · change (decide (u.length = 2 ∧ (b.take 9).length = 9) &&
      (u.getD second.toNat false == dotBits (fun i => (b.take 9).getD i.val false) m)) = _
    rw [hTakeB, hLenA, hLenB, hBits]
    cases second
    · have ha := hGet (0 : Fin 2)
      change u.getD 0 false = a (secondLayout.report 0) at ha
      change (u.getD 0 false == dotBits (v ∘ bankPrefix) m) =
        (a (secondLayout.report 0) == dotBits (v ∘ bankPrefix) m)
      rw [ha]
    · have hb := hGet (1 : Fin 2)
      change u.getD 1 false = a (secondLayout.report 1) at hb
      change (u.getD 1 false == dotBits (v ∘ bankPrefix) m) =
        (a (secondLayout.report 1) == dotBits (v ∘ bankPrefix) m)
      rw [hb]

/-- The actual pure-basis product test, including each branch comparing a
single answer, follows from the exact signed operator relation. -/
theorem idealProductRelation_perfect (z x y : Axis) (m : Qubits 9) (single second : Bool)
    (h : (productRelation z x y m single second).WithinFrame)
    (hProd : parityWithAux (.pure z) m * parityWithAux (.pure x) m =
      answerSign ((hammingWeight m / 2) % 2 == 1) • parityWithAux (.pure y) m) :
    idealSourceTrialScore (productRelation z x y m single second) h = 1 := by
  let p : ParityLabel 9 := (.pure z, m)
  let q : ParityLabel 9 := (.pure x, m)
  let s := ((hammingWeight m / 2) % 2 == 1)
  have hComm : parityWithAux p.1 p.2 * parityWithAux q.1 q.2 =
      parityWithAux q.1 q.2 * parityWithAux p.1 p.2 :=
    parityWithAux_commute_of_product p q (.pure y, m) s hProd
  cases single
  · let r : ParityLabel 9 := (.pure y, m)
    let t := productRelation z x y m false second
    change idealSourceTrialScore (jointBasisTrial p q r t.check) h = _
    apply idealJointParityBasis_perfect p q r t.check h (fun a b => xor s (xor a b))
    · intro a b
      exact jointParity_eigen_product p q r a b s hComm hProd
    · intro a v hFalse hEqual
      change t.acceptsReport (bodyReport a) (bodyReport (basisOutcome v)) = false at hFalse
      rw [productRelation_reports z x y m false second] at hFalse
      have he : xor (dotBits (v ∘ bankPrefix) m) s = xor (a (secondLayout.report 0)) (a (secondLayout.report 1)) := by
        rw [hEqual]
        cases s <;> cases (a (secondLayout.report 0) ^^ a (secondLayout.report 1)) <;> decide
      change (xor (dotBits (v ∘ bankPrefix) m) s == xor (a (secondLayout.report 0)) (a (secondLayout.report 1))) =
        false at hFalse
      rw [he] at hFalse
      simp at hFalse
  · cases second
    · let t := productRelation z x y m true false
      change idealSourceTrialScore (jointBasisTrial p q p t.check) h = _
      apply idealJointParityBasis_perfect p q p t.check h (fun a _ => a)
      · exact jointParity_eigen_first p q
      · intro a v hFalse hEqual
        change t.acceptsReport (bodyReport a) (bodyReport (basisOutcome v)) = false at hFalse
        rw [productRelation_reports z x y m true false] at hFalse
        change (a (secondLayout.report 0) == dotBits (v ∘ bankPrefix) m) = false at hFalse
        have he : dotBits (v ∘ bankPrefix) m = a (secondLayout.report 0) := hEqual
        rw [he] at hFalse
        simp at hFalse
    · let t := productRelation z x y m true true
      change idealSourceTrialScore (jointBasisTrial p q q t.check) h = _
      apply idealJointParityBasis_perfect p q q t.check h (fun _ b => b)
      · intro a b
        exact jointParity_eigen_second p q a b hComm
      · intro a v hFalse hEqual
        change t.acceptsReport (bodyReport a) (bodyReport (basisOutcome v)) = false at hFalse
        rw [productRelation_reports z x y m true true] at hFalse
        change (a (secondLayout.report 1) == dotBits (v ∘ bankPrefix) m) = false at hFalse
        have he : dotBits (v ∘ bankPrefix) m = a (secondLayout.report 1) := hEqual
        rw [he] at hFalse
        simp at hFalse

theorem idealXZProduct_perfect (m : Qubits 9) (hEven : Even (hammingWeight m)) (s t : Bool)
    (h : (productRelation X Z Y m s t).WithinFrame) :
    idealSourceTrialScore (productRelation X Z Y m s t) h = 1 :=
  idealProductRelation_perfect X Z Y m s t h
    (parityWithAux_product (.pure X, m) (.pure Z, m) (.pure Y, m) _ (parityMatrix_xz_even m hEven))

theorem idealGZProduct_perfect (m : Qubits 9) (hEven : Even (hammingWeight m)) (s t : Bool)
    (h : (productRelation G Z F m s t).WithinFrame) :
    idealSourceTrialScore (productRelation G Z F m s t) h = 1 :=
  idealProductRelation_perfect G Z F m s t h
    (parityWithAux_product (.pure G, m) (.pure Z, m) (.pure F, m) _ (parityMatrix_gz_even m hEven))

end

end QSampVerif.HNTest.NativeMeasurement
