import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphHighAccepted

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 10600

namespace QSampVerif.HNTest.NativeMeasurement

open scoped Classical

private theorem graphAcceptedL1_ofPositive {R O : Type*} [Fintype R] [Fintype O]
    (row : R → O → ℂ) (mass : R → ℝ) (hMass : ∀ i, 0 ≤ mass i)
    (hRow : ∀ i o, row i o = ((row i o).re : ℂ) ∧ 0 ≤ (row i o).re)
    (gate : R → Bool) :
    acceptedL1 (∑ i, if gate i then (mass i : ℂ) • row i else 0) =
      ∑ i, if gate i then mass i * ∑ o, (row i o).re else 0 := by
  let a (i : R) (o : O) := if gate i then mass i * (row i o).re else 0
  have hA (i : R) (o : O) : 0 ≤ a i o := by
    unfold a
    split
    · exact mul_nonneg (hMass i) (hRow i o).2
    · exact le_rfl
  have he (i : R) (o : O) : (if gate i then (mass i : ℂ) • row i else 0) o = (a i o : ℂ) := by
    unfold a
    by_cases hi : gate i
    · rw [if_pos hi,if_pos hi]
      simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul]
      exact congrArg ((mass i : ℂ) * ·) (hRow i o).1
    · simp only [if_neg hi,Pi.zero_apply,Complex.ofReal_zero]
  simp only [acceptedL1,Finset.sum_apply,he,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun i _ => hA i _)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  unfold a
  by_cases hi : gate i
  · simp only [if_pos hi,Finset.mul_sum]
  · simp only [if_neg hi,Finset.sum_const_zero]

/-- The complete positive accepted graph exception is the union of all
original job tests. Each test is charged once using its own exact
conditional rank and color estimate. -/
theorem originalAcceptedGraphHigh_union_le {R O J : Type*} [Fintype R] [Fintype O] [Fintype J]
    (row : R → O → ℂ) (mass : R → ℝ) (hMass : ∀ i, 0 ≤ mass i)
    (hRow : ∀ i o, row i o = ((row i o).re : ℂ) ∧ 0 ≤ (row i o).re)
    (high : J → R → Bool) (bound : J → ℝ)
    (hBound : ∀ j, acceptedL1 (∑ i, if high j i then (mass i : ℂ) • row i else 0) ≤ bound j) :
    acceptedL1 (∑ i, if (∃ j, high j i = true) then (mass i : ℂ) • row i else 0) ≤ ∑ j, bound j := by
  let v (i : R) := mass i * ∑ o, (row i o).re
  have hv (i : R) : 0 ≤ v i := mul_nonneg (hMass i) (Finset.sum_nonneg fun o _ => (hRow i o).2)
  have hh (j : J) : (∑ i, if high j i then v i else 0) ≤ bound j :=
    (graphAcceptedL1_ofPositive row mass hMass hRow (high j)).symm.le.trans (hBound j)
  have hUnion : acceptedL1 (∑ i, if (∃ j, high j i = true) then (mass i : ℂ) • row i else 0) =
      ∑ i, if (∃ j, high j i = true) then v i else 0 := by
    simpa [v] using graphAcceptedL1_ofPositive row mass hMass hRow (fun i => decide (∃ j, high j i = true))
  rw [hUnion]
  calc
    _ ≤ ∑ i : R, ∑ j : J, if high j i then v i else 0 := by
      apply Finset.sum_le_sum
      intro i _
      have hTerm (j : J) : 0 ≤ (if high j i then v i else 0) := by split <;> simp [hv]
      by_cases h : ∃ j, high j i = true
      · obtain ⟨j,hj⟩ := h
        rw [if_pos ⟨j,hj⟩]
        exact ((if_pos hj).symm : v i = if high j i then v i else 0).le.trans
          (Finset.single_le_sum (fun j _ => hTerm j) (Finset.mem_univ j))
      · rw [if_neg h]
        exact Finset.sum_nonneg fun j _ => hTerm j
    _ ≤ _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j _ => hh j

/-- Centering the original output against its normalized target law
costs at most twice the total variation of the input row. -/
theorem originalAcceptedGraphHigh_center_le {O : Type*} [Fintype O]
    (ideal : O → ℝ) (hIdeal : ∀ o, 0 ≤ ideal o) (hTotal : ∑ o, ideal o = 1) (Y : O → ℂ) :
    acceptedL1 (centerAccepted (fun o => (ideal o : ℂ)) Y) ≤ 2 * acceptedL1 Y := by
  let q (o : O) := (ideal o : ℂ)
  let w := ∑ o, Y o
  have hNorm (o : O) : ‖q o‖ = ideal o := by unfold q; rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hIdeal o)]
  have hPoint (o : O) : ‖centerAccepted q Y o‖ ≤ ‖Y o‖ + ‖w‖ * ideal o := by
    change ‖Y o-w*q o‖ ≤ _
    rw [← hNorm o,← norm_mul]
    exact norm_sub_le _ _
  unfold acceptedL1
  calc
    _ ≤ ∑ o, (‖Y o‖+‖w‖*ideal o) := Finset.sum_le_sum fun o _ => hPoint o
    _ = (∑ o, ‖Y o‖)+‖w‖ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,hTotal,mul_one]
    _ ≤ _ := by linarith only [norm_sum_le Finset.univ Y]

end QSampVerif.HNTest.NativeMeasurement
