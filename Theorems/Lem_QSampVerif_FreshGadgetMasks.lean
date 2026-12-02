import Theorems.Lem_QSampVerif_InteractionProbabilities

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- For a fixed measurement trajectory, each controller uses only masks and selectors that
have already been consumed. The trajectory can be built into the controller. -/
def adaptiveSelectors (ctl : Str → Str → Bool) : Str → Str → Str → Str
  | _, _, [] => []
  | dPast, uPast, d :: ds =>
    let u := xor (ctl dPast uPast) d
    u :: adaptiveSelectors ctl (dPast ++ [d]) (uPast ++ [u]) ds

def recoverAdaptiveMasks (ctl : Str → Str → Bool) : Str → Str → Str → Str
  | _, _, [] => []
  | dPast, uPast, u :: us =>
    let d := xor (ctl dPast uPast) u
    d :: recoverAdaptiveMasks ctl (dPast ++ [d]) (uPast ++ [u]) us

private theorem xor_involutive (c d : Bool) : xor c (xor c d) = d := by
  cases c <;> cases d <;> rfl

private theorem recoverAdaptiveMasks_select (ctl : Str → Str → Bool) (dPast uPast d : Str) :
    recoverAdaptiveMasks ctl dPast uPast (adaptiveSelectors ctl dPast uPast d) = d := by
  induction d generalizing dPast uPast with
  | nil => rfl
  | cons a ds ih =>
    simp only [adaptiveSelectors, recoverAdaptiveMasks, xor_involutive, ih]

private theorem adaptiveSelectors_recover (ctl : Str → Str → Bool) (dPast uPast u : Str) :
    adaptiveSelectors ctl dPast uPast (recoverAdaptiveMasks ctl dPast uPast u) = u := by
  induction u generalizing dPast uPast with
  | nil => rfl
  | cons a us ih =>
    simp only [adaptiveSelectors, recoverAdaptiveMasks, xor_involutive, ih]

private theorem adaptiveSelectors_length (ctl : Str → Str → Bool) (dPast uPast d : Str) :
    (adaptiveSelectors ctl dPast uPast d).length = d.length := by
  induction d generalizing dPast uPast with
  | nil => rfl
  | cons a ds ih => simp only [adaptiveSelectors, List.length_cons, ih]

private theorem recoverAdaptiveMasks_length (ctl : Str → Str → Bool) (dPast uPast u : Str) :
    (recoverAdaptiveMasks ctl dPast uPast u).length = u.length := by
  induction u generalizing dPast uPast with
  | nil => rfl
  | cons a us ih => simp only [recoverAdaptiveMasks, List.length_cons, ih]

private def finiteWordsEquiv (m : ℕ) : Qubits m ≃ {w : Str // w.length = m} where
  toFun a := ⟨List.ofFn a, List.length_ofFn⟩
  invFun w i := w.val.get (i.cast w.property.symm)
  left_inv a := by
    funext i
    simp
  right_inv w := by
    apply Subtype.ext
    apply List.ext_get (by simpa only [List.length_ofFn] using w.property.symm)
    intro n hn hm
    simp

/-- For every fixed outcome trajectory, the fresh mask word and the public selector
word are bijective, including when the choice depends on all earlier used masks. -/
def freshOrderSelectorEquiv (m : ℕ) (ctl : Str → Str → Bool) : Qubits m ≃ Qubits m :=
  (finiteWordsEquiv m).trans <|
    (show {w : Str // w.length = m} ≃ {w : Str // w.length = m} from
      { toFun := fun w => ⟨adaptiveSelectors ctl [] [] w.val, (adaptiveSelectors_length ..).trans w.property⟩
        invFun := fun w => ⟨recoverAdaptiveMasks ctl [] [] w.val, (recoverAdaptiveMasks_length ..).trans w.property⟩
        left_inv := fun w => Subtype.ext (recoverAdaptiveMasks_select ..)
        right_inv := fun w => Subtype.ext (adaptiveSelectors_recover ..) }).trans (finiteWordsEquiv m).symm

theorem freshOrderSelector_bits (m : ℕ) (ctl : Str → Str → Bool) (d : Qubits m) :
    List.ofFn (freshOrderSelectorEquiv m ctl d) = adaptiveSelectors ctl [] [] (List.ofFn d) := by
  exact congrArg Subtype.val ((finiteWordsEquiv m).apply_symm_apply _)

/-- Summing adaptive selectors preserves the incoming scalar trace budget. The
refinement weights can depend on every mask and can arise from prior acceptance. -/
theorem freshGadgetMask_budget {J : Type*} [Fintype J] (m : ℕ)
    (ctl : J → Str → Str → Bool) (mass : Qubits m → J → ℝ) (weight : Qubits m → J → ℝ)
    (hMass : ∀ u j, 0 ≤ mass u j) (hWeight : ∀ d j, weight d j ≤ 1)
    (B : ℝ) (hBudget : ∀ u, (∑ j, mass u j) ≤ B) :
    ((2 : ℝ) ^ m)⁻¹ * (∑ d : Qubits m, ∑ j, weight d j * mass (freshOrderSelectorEquiv m (ctl j) d) j) ≤ B := by
  have hAvgConst : ((2 : ℝ) ^ m)⁻¹ * ∑ _ : Qubits m, B = B := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel_left₀ (by positivity : (2 : ℝ) ^ m ≠ 0)]
  have hReindex (j : J) :
      (∑ d : Qubits m, mass (freshOrderSelectorEquiv m (ctl j) d) j) = ∑ u, mass u j :=
    Equiv.sum_comp (freshOrderSelectorEquiv m (ctl j)) (fun u => mass u j)
  have hSum :
      (∑ d : Qubits m, ∑ j, mass (freshOrderSelectorEquiv m (ctl j) d) j) =
        ∑ u : Qubits m, ∑ j, mass u j := by
    rw [Finset.sum_comm]
    simp_rw [hReindex]
    exact Finset.sum_comm
  calc
    _ ≤ ((2 : ℝ) ^ m)⁻¹ *
        ∑ d : Qubits m, ∑ j, mass (freshOrderSelectorEquiv m (ctl j) d) j := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro d _
      exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (hMass _ _) (hWeight d j)
    _ ≤ B := by
      rw [hSum, ← hAvgConst]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hBudget u) (by positivity)

end QSampVerif
