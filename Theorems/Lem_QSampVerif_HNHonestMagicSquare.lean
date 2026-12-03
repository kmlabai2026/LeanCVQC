import Theorems.Lem_QSampVerif_HNNativeMagicLine
import Theorems.Lem_QSampVerif_HNHonestJointParityConsistency

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

private abbrev dataPrefix : Fin 11 ↪ Fin secondBodyWidth := Fin.castLEEmb basisBodyFit
private abbrev reportPrefix : Fin 3 ↪ Fin 9 := Fin.castLEEmb (by decide)

private def lineBits (x : Qubits secondBodyWidth) : Qubits 3 :=
  x ∘ secondLayout.report ∘ reportPrefix

private def singleBit (x : Qubits secondBodyWidth) : Bool := x (secondLayout.report 0)

private theorem line_report (x : Qubits secondBodyWidth) : (bodyReport x).take 3 = List.ofFn (lineBits x) := by
  change (List.ofFn (x ∘ secondLayout.report)).take 3 = _
  rw [List.ofFn_succ, List.take_succ_cons, List.ofFn_succ, List.take_succ_cons, List.ofFn_succ,
    List.take_succ_cons, List.take_zero]
  rfl

private theorem single_report (x : Qubits secondBodyWidth) : (bodyReport x).take 1 = [singleBit x] := by
  change (List.ofFn (x ∘ secondLayout.report)).take 1 = _
  rw [List.ofFn_succ, List.take_succ_cons, List.take_zero]
  rfl

private theorem magic_report_accept (a b : Small 9) (column : Bool) (line slot : Fin 3)
    (x y : Qubits secondBodyWidth)
    (hBit : lineBits x slot = singleBit y)
    (hSign : xor (xor (lineBits x 0) (lineBits x 1)) (lineBits x 2) = (column && (line == 2))) :
    (magicLineTrial a b column line slot).acceptsReport (bodyReport x) (bodyReport y) = true := by
  let u := List.ofFn (lineBits x)
  have hu : u.length = 3 := List.length_ofFn
  have hRead (j : Fin 3) : u.getD j.val false = lineBits x j := by
    unfold u
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos j.isLt]
    rfl
  have h₀ : u.getD 0 false = lineBits x 0 := hRead 0
  have h₁ : u.getD 1 false = lineBits x 1 := hRead 1
  have h₂ : u.getD 2 false = lineBits x 2 := hRead 2
  cases column
  · change (magicLineTrial a b false line slot).accepts ((bodyReport x).take 3) ((bodyReport y).take 1) = true
    rw [line_report, single_report]
    change (decide (u.length = 3 ∧ 1 = 1) &&
      (u.getD slot.val false == singleBit y) &&
      (xor (xor (u.getD 0 false) (u.getD 1 false)) (u.getD 2 false) == (false && (slot == 2)))) = true
    rw [hu, hRead, h₀, h₁, h₂, hBit, hSign]
    simp
  · change (magicLineTrial a b true line slot).accepts ((bodyReport x).take 3) ((bodyReport y).take 1) = true
    rw [line_report, single_report]
    change (decide (u.length = 3 ∧ 1 = 1) &&
      (u.getD slot.val false == singleBit y) &&
      (xor (xor (u.getD 0 false) (u.getD 1 false)) (u.getD 2 false) == (true && (line == 2)))) = true
    rw [hu, hRead, h₀, h₁, h₂, hBit, hSign]
    simp

private def lineJobs (a b : Small 9) (column : Bool) (line : Fin 3) : List ObservableJob :=
  [(0, magicLineCell a b column line 0), (1, magicLineCell a b column line 1),
    (2, magicLineCell a b column line 2)]

private theorem magicLine_matrix (a b : Small 9) (column : Bool) (line slot : Fin 3)
    (h : (magicLineTrial a b column line slot).first.answerBits ≤ 9) (x : Qubits secondBodyWidth) (i : Qubits 11) :
    nativeSeedMatrix basisBodyFit (questionCircuit secondLayout (magicLineTrial a b column line slot).first h) x i =
      if observableReadoutClean (lineJobs a b column line) x then
        magicLineProjector a b column line (lineBits x) (x ∘ dataPrefix) i
      else 0 := by
  cases column
  · exact threeObservable_matrix _ _ _ _ x i
  · exact threeObservable_matrix _ _ _ _ x i

private theorem magicPoint_matrix (a b : Small 9) (column : Bool) (line slot : Fin 3)
    (h : (magicLineTrial a b column line slot).second.answerBits ≤ 9) (x : Qubits secondBodyWidth) (i : Qubits 11) :
    let q := magicLineCell a b column line slot
    nativeSeedMatrix basisBodyFit (questionCircuit secondLayout (magicLineTrial a b column line slot).second h) x i =
      if observableReadoutClean [(0, q)] x then
        observableProjector q (singleBit x) (x ∘ dataPrefix) i
      else 0 := by
  cases column
  · exact smallObservable_matrix _ _ x i
  · exact smallObservable_matrix _ _ x i

private theorem distinct_sign_product (a b : Bool) (hne : a ≠ b) : answerSign a * answerSign b = -1 := by
  cases a <;> cases b <;> first | contradiction | norm_num [answerSign]

private theorem magic_report_zero (a b : Small 9) (hPair : MagicSquarePair a b) (column : Bool) (line slot : Fin 3)
    (h₁ : (magicLineTrial a b column line slot).first.answerBits ≤ 9)
    (h₂ : (magicLineTrial a b column line slot).second.answerBits ≤ 9)
    (x y : Qubits secondBodyWidth) (c : ℂ)
    (hFail : (magicLineTrial a b column line slot).acceptsReport (bodyReport x) (bodyReport y) = false) :
    let U := nativeSeedMatrix basisBodyFit (questionCircuit secondLayout (magicLineTrial a b column line slot).first h₁)
    let V := nativeSeedMatrix basisBodyFit (questionCircuit secondLayout (magicLineTrial a b column line slot).second h₂)
    eprOutput c U V y x = 0 := by
  dsimp only
  let J := magicLineProjector a b column line (lineBits x)
  let q := magicLineCell a b column line slot
  let K := observableProjector q (singleBit y)
  rw [eprOutput_selected c _ _ x y (x ∘ dataPrefix) (y ∘ dataPrefix) J K
    (observableReadoutClean (lineJobs a b column line) x) (observableReadoutClean [(0, q)] y)
    (magicLine_matrix a b column line slot h₁ x) (magicPoint_matrix a b column line slot h₂ y)]
  have hProj : K * Jᴴ = 0 := by
    by_cases hParity : xor (xor (lineBits x 0) (lineBits x 1)) (lineBits x 2) = (column && (line == 2))
    · have hDiff : lineBits x slot ≠ singleBit y := by
        intro he
        have ha := magic_report_accept a b column line slot x y he hParity
        rw [hFail] at ha
        exact Bool.noConfusion ha
      have hHerm : Jᴴ = J := magicLineProjector_hermitian a b hPair column line (lineBits x)
      have hSelect : observableMatrix q * J = answerSign (lineBits x slot) • J :=
        magicLineProjector_eigen a b hPair column line slot (lineBits x)
      have hProduct := distinct_sign_product (singleBit y) (lineBits x slot) hDiff.symm
      change observableProjector q (singleBit y) * Jᴴ = _
      rw [hHerm, observableProjector, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
        hSelect, smul_smul, hProduct, neg_one_smul, add_neg_cancel, smul_zero]
    · have hZero : J = 0 := magicLineProjector_wrong_parity a b hPair column line (lineBits x) hParity
      rw [hZero, Matrix.conjTranspose_zero, Matrix.mul_zero]
  rw [hProj, Matrix.zero_apply, mul_zero, ite_self]

/-- The physically compiled line and cell instruments attain perfect
completeness for every signed row and column of their Magic Square. -/
theorem idealMagicSquare_perfect (a b : Small 9) (hPair : MagicSquarePair a b) (column : Bool) (line slot : Fin 3)
    (h : (magicLineTrial a b column line slot).WithinFrame) :
    idealSourceTrialScore (magicLineTrial a b column line slot) h = 1 := by
  let t := magicLineTrial a b column line slot
  let h₁ := (secondQuestion_fits _ h.1).1
  let h₂ := (secondQuestion_fits _ h.2).1
  let C := questionCircuit secondLayout t.first h₁
  let D := questionCircuit secondLayout t.second h₂
  let A := nativeSeedMatrix basisBodyFit C
  let B := nativeSeedMatrix basisBodyFit D
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  unfold idealSourceTrialScore
  rw [← nativePair_mass C D]
  change (∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth,
    if t.acceptsReport (bodyReport x) (bodyReport y) then ‖eprOutput c A B y x‖ ^ 2 else 0) =
    ∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth, ‖eprOutput c A B y x‖ ^ 2
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hAccept : t.acceptsReport (bodyReport x) (bodyReport y) = true
  · rw [if_pos hAccept]
  · rw [if_neg hAccept]
    have hz : eprOutput c A B y x = 0 :=
      magic_report_zero a b hPair column line slot h₁ h₂ x y c (Bool.eq_false_of_not_eq_true hAccept)
    simp [hz]

def sameQuestionTrial (q : Question 9) : Trial 9 := ⟨q, q, fun a b => a == b⟩

theorem idealSameQuestion_of_zero (q : Question 9) (h : (sameQuestionTrial q).WithinFrame)
    (hZero : ∀ (x y : Qubits secondBodyWidth),
      (bodyReport x).take q.answerBits ≠ (bodyReport y).take q.answerBits →
      let U := nativeSeedMatrix basisBodyFit (questionCircuit secondLayout q (secondQuestion_fits _ h.1).1)
      eprOutput ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11) U U y x = 0) :
    idealSourceTrialScore (sameQuestionTrial q) h = 1 := by
  let t := sameQuestionTrial q
  let C := questionCircuit secondLayout q (secondQuestion_fits _ h.1).1
  let U := nativeSeedMatrix basisBodyFit C
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  have hAnswer : q.answerBits ≤ 9 := (secondQuestion_fits _ h.1).1
  unfold idealSourceTrialScore
  rw [← nativePair_mass C C]
  change (∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth,
    if t.acceptsReport (bodyReport x) (bodyReport y) then ‖eprOutput c U U y x‖ ^ 2 else 0) =
    ∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth, ‖eprOutput c U U y x‖ ^ 2
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hAccept : t.acceptsReport (bodyReport x) (bodyReport y) = true
  · rw [if_pos hAccept]
  · rw [if_neg hAccept]
    have hz : eprOutput c U U y x = 0 := by
      apply hZero x y
      intro hEq
      apply hAccept
      have hLen (z : Qubits secondBodyWidth) : ((bodyReport z).take q.answerBits).length = q.answerBits := by
        rw [List.length_take, show (bodyReport z).length = 9 from List.length_ofFn]
        exact Nat.min_eq_left hAnswer
      change (decide (((bodyReport x).take q.answerBits).length = q.answerBits ∧
          ((bodyReport y).take q.answerBits).length = q.answerBits) &&
        ((bodyReport x).take q.answerBits == (bodyReport y).take q.answerBits)) = true
      rw [hLen, hLen, hEq]
      simp
    simp [hz]

theorem idealSameObservable_perfect (q : Observable 9) (hSq : observableMatrix q * observableMatrix q = 1)
    (h : (sameQuestionTrial (.small q)).WithinFrame) :
    idealSourceTrialScore (sameQuestionTrial (.small q)) h = 1 := by
  apply idealSameQuestion_of_zero
  intro x y hDiff
  change (bodyReport x).take 1 ≠ (bodyReport y).take 1 at hDiff
  rw [single_report, single_report] at hDiff
  have hn : singleBit y ≠ singleBit x := fun he => hDiff (congrArg (fun z => [z]) he.symm)
  dsimp only
  let P := observableProjector q (singleBit x)
  let Q := observableProjector q (singleBit y)
  let hFit := (secondQuestion_fits (Question.small q) h.1).1
  let U := nativeSeedMatrix basisBodyFit (questionCircuit secondLayout (.small q) hFit)
  change eprOutput _ U U y x = 0
  rw [eprOutput_selected _ U U x y (x ∘ dataPrefix) (y ∘ dataPrefix) P Q
    (observableReadoutClean [(0, q)] x) (observableReadoutClean [(0, q)] y)
    (smallObservable_matrix q hFit x) (smallObservable_matrix q hFit y)]
  have hP : Pᴴ = P := observableProjector_hermitian q (singleBit x) hSq
  have hQ : Q * P = 0 := observableProjector_conflicting q _ _ hSq hn
  rw [hP, hQ, Matrix.zero_apply, mul_zero, ite_self]

theorem idealSameMagicLine_perfect (a b : Small 9) (hPair : MagicSquarePair a b)
    (column : Bool) (line slot : Fin 3) (h : (sameQuestionTrial (magicLineTrial a b column line slot).first).WithinFrame) :
    idealSourceTrialScore (sameQuestionTrial (magicLineTrial a b column line slot).first) h = 1 := by
  apply idealSameQuestion_of_zero
  intro x y hDiff
  have hWidth : (magicLineTrial a b column line slot).first.answerBits = 3 := by cases column <;> rfl
  rw [hWidth, line_report, line_report] at hDiff
  have hNe : lineBits y ≠ lineBits x := fun he => hDiff (congrArg List.ofFn he.symm)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hNe
  dsimp only
  let P := magicLineProjector a b column line (lineBits x)
  let Q := magicLineProjector a b column line (lineBits y)
  let hFit := (secondQuestion_fits (magicLineTrial a b column line slot).first h.1).1
  let U := nativeSeedMatrix basisBodyFit (questionCircuit secondLayout (magicLineTrial a b column line slot).first hFit)
  change eprOutput _ U U y x = 0
  rw [eprOutput_selected _ U U x y (x ∘ dataPrefix) (y ∘ dataPrefix) P Q
    (observableReadoutClean (lineJobs a b column line) x) (observableReadoutClean (lineJobs a b column line) y)
    (magicLine_matrix a b column line slot hFit x) (magicLine_matrix a b column line slot hFit y)]
  have hP : Pᴴ = P := magicLineProjector_hermitian a b hPair column line (lineBits x)
  have hQ : Q * P = 0 := magicLineProjector_conflicting a b hPair column line (lineBits y) (lineBits x) j hj
  rw [hP, hQ, Matrix.zero_apply, mul_zero, ite_self]

theorem idealMagicSquare_wrapper_perfect (a b : Small 9) (hPair : MagicSquarePair a b)
    (column : Bool) (line slot : Fin 3) (consistent marginal : Bool)
    (h : (wrapConsistency (magicLineTrial a b column line slot) consistent marginal).WithinFrame) :
    idealSourceTrialScore (wrapConsistency (magicLineTrial a b column line slot) consistent marginal) h = 1 := by
  cases consistent
  · exact idealMagicSquare_perfect a b hPair column line slot h
  · cases marginal
    · exact idealSameMagicLine_perfect a b hPair column line slot h
    · have hSquare := magicLine_square a b hPair column line slot
      cases column
      · exact idealSameObservable_perfect _ hSquare h
      · exact idealSameObservable_perfect _ hSquare h

theorem idealAnticommutation_wrapper_perfect (a b : Small 9) (hPair : MagicSquarePair a b)
    (row col : Fin 3) (useColumn consistent marginal : Bool)
    (h : (wrapConsistency (anticommutation a b row col useColumn) consistent marginal).WithinFrame) :
    idealSourceTrialScore (wrapConsistency (anticommutation a b row col useColumn) consistent marginal) h = 1 := by
  cases useColumn
  · exact idealMagicSquare_wrapper_perfect a b hPair false row col consistent marginal h
  · exact idealMagicSquare_wrapper_perfect a b hPair true col row consistent marginal h

theorem magicSquarePair_parity (p q : ParityLabel 9)
    (h : parityMatrix p.1 p.2 * parityMatrix q.1 q.2 = -(parityMatrix q.1 q.2 * parityMatrix p.1 p.2)) :
    MagicSquarePair (.parity p) (.parity q) := by
  constructor <;> simp only [observableMatrix_parity]
  · exact parityWithAux_square p.1 p.2
  · exact parityWithAux_square q.1 q.2
  · exact parityWithAux_commutes_X p squareFlag (by decide)
  · exact parityWithAux_commutes_Z p squareFlag (by decide)
  · exact parityWithAux_commutes_X q squareFlag (by decide)
  · exact parityWithAux_commutes_Z q squareFlag (by decide)
  · have he := parityWithAux_swap p q (-1) (by simpa only [neg_one_smul] using h)
    rw [neg_one_smul] at he
    rw [he, neg_neg]

end

end QSampVerif.HNTest.NativeMeasurement
