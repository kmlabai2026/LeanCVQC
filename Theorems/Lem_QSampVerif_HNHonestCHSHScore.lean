import Theorems.Lem_QSampVerif_HNBasisEPRProduct

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

private def pairLabels (n : ℕ) : (Qubits n × Qubits n) ≃ (Fin n → Bool × Bool) where
  toFun ab j := (ab.1 j, ab.2 j)
  invFun f := (fun j => (f j).1, fun j => (f j).2)
  left_inv _ := rfl
  right_inv f := funext fun j => Prod.eta _

theorem product_filter_one {n : ℕ}
    (W : Fin n → Bool → Bool → ℝ) (i : Fin n) (p : Bool → Bool → Bool)
    (h : ∀ j, j ≠ i → (∑ b : Bool × Bool, W j b.1 b.2) = 1) :
    (∑ a : Qubits n, ∑ b : Qubits n, if p (a i) (b i) then
      ∏ j : Fin n, W j (a j) (b j) else 0) =
      ∑ b : Bool × Bool, if p b.1 b.2 then W i b.1 b.2 else 0 := by
  let T (j : Fin n) (r : Bool × Bool) : ℝ :=
    if j = i then if p r.1 r.2 then W j r.1 r.2 else 0 else W j r.1 r.2
  have hT (q : Qubits n × Qubits n) :
      (if p (q.1 i) (q.2 i) then ∏ j, W j (q.1 j) (q.2 j) else 0) =
        ∏ j, T j (pairLabels n q j) := by
    by_cases hi : p (q.1 i) (q.2 i) = true
    · rw [if_pos hi]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst j
        simp [T, pairLabels, hi]
      · simp [T, pairLabels, hj]
    · rw [if_neg hi]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [T, pairLabels, hi]
  rw [← Fintype.sum_prod_type (fun q : Qubits n × Qubits n =>
    if p (q.1 i) (q.2 i) then ∏ j, W j (q.1 j) (q.2 j) else 0)]
  calc
    _ = ∑ f : Fin n → Bool × Bool, ∏ j, T j (f j) :=
      Fintype.sum_equiv (pairLabels n) _ _ hT
    _ = ∏ j, ∑ b : Bool × Bool, T j b := (Fintype.prod_sum T).symm
    _ = ∑ b : Bool × Bool, T i b := by
      apply Finset.prod_eq_single i
      · intro j _ hj
        simpa only [T, if_neg hj] using h j hj
      · simp
    _ = _ := by simp [T]

private theorem chshOutcome_score (x y : Bool) (a b : Qubits 11) :
    (chsh 9 x y).acceptsReport (bodyReport (basisOutcome a)) (bodyReport (basisOutcome b)) =
      (xor (a 0) (b 0) == (x && !y)) := by
  let q : Trial 9 := chsh 9 x y
  have ha : (bodyReport (basisOutcome a)).length = 9 := List.length_ofFn
  have hb : (bodyReport (basisOutcome b)).length = 9 := List.length_ofFn
  have hTakeA : (bodyReport (basisOutcome a)).take q.first.answerBits = bodyReport (basisOutcome a) :=
    (List.take_eq_self_iff _).mpr (by rw [ha]; exact le_rfl)
  have hTakeB : (bodyReport (basisOutcome b)).take q.second.answerBits = bodyReport (basisOutcome b) :=
    (List.take_eq_self_iff _).mpr (by rw [hb]; exact le_rfl)
  have hBit (u : Qubits 11) : (bodyReport (basisOutcome u)).getD 0 false = u 0 := by
    rw [basisOutcome_report, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    rfl
  change q.accepts ((bodyReport (basisOutcome a)).take q.first.answerBits)
    ((bodyReport (basisOutcome b)).take q.second.answerBits) = _
  rw [hTakeA, hTakeB]
  have hShape : (bodyReport (basisOutcome a)).length = q.first.answerBits ∧
      (bodyReport (basisOutcome b)).length = q.second.answerBits := ⟨ha, hb⟩
  unfold Trial.accepts
  simp only [hShape]
  change (xor ((bodyReport (basisOutcome a)).getD 0 false) ((bodyReport (basisOutcome b)).getD 0 false) ==
    (x && !y)) = _
  rw [hBit, hBit]

/-- The actual fixed nine-report native responses attain the exact CHSH
completeness probability, including all spectators and both report clippers. -/
theorem idealSourceTrial_chsh (x y : Bool) (h : (chsh 9 x y).WithinFrame) :
    idealSourceTrialScore (chsh 9 x y) h = 1 / 2 + Real.sqrt 2 / 4 := by
  let u : Basis 9 := .pure (if x then X else Y)
  let v : Basis 9 := .pure (if y then G else F)
  let q : Trial 9 := chsh 9 x y
  let U := nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout u)
  let V := nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout v)
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  change (∑ a : Qubits secondBodyWidth, ∑ b : Qubits secondBodyWidth,
    if q.acceptsReport (bodyReport a) (bodyReport b) then ‖eprOutput c U V b a‖ ^ 2 else 0) = _
  rw [basisPair_born u v q.acceptsReport]
  dsimp only [q]
  simp_rw [chshOutcome_score x y]
  have hPart (j : Fin 11) (_hj : j ≠ 0) :
      (∑ r : Bool × Bool, matrixEPRWeight (basisLocal u j) (basisLocal v j) r.1 r.2) = 1 :=
    matrixEPRWeight_normalized _ _ (basisLocal_unitary u j) (basisLocal_unitary v j)
  rw [product_filter_one (fun j => matrixEPRWeight (basisLocal u j) (basisLocal v j)) 0
    (fun a b => xor a b == (x && !y)) hPart]
  have hu : basisLocal u 0 = bobLocalMeasurement (if x then X else Y) := basisLocal_bank u 0
  have hv : basisLocal v 0 = bobLocalMeasurement (if y then G else F) := basisLocal_bank v 0
  rw [hu, hv]
  simp_rw [matrixEPRWeight_axes]
  rw [Fintype.sum_prod_type]
  simpa only [beq_iff_eq] using localChsh_win x y

theorem sourceTrial_chsh_ideal (c : SourceTestCoins) (h : c.item = 4) :
    idealSourceTrialScore (sourceTrial c) (cliffordTrial_withinFrame c) = 1 / 2 + Real.sqrt 2 / 4 := by
  have hTrial : sourceTrial c = chsh 9 c.pairing c.component := by
    simp [sourceTrial, cliffordTrial, h]
  exact Eq.ndrec (motive := fun q => ∀ h : q.WithinFrame,
    idealSourceTrialScore q h = 1 / 2 + Real.sqrt 2 / 4)
    (idealSourceTrial_chsh c.pairing c.component) hTrial.symm (cliffordTrial_withinFrame c)

end

end QSampVerif.HNTest.NativeMeasurement
