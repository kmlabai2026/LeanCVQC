import Theorems.Lem_QSampVerif_HNBasisOutcomeTensor
import Theorems.Lem_QSampVerif_HNIdealCHSH

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Matrix Classical

noncomputable section

private theorem tag_effects_sum (w : Axis) :
    sourceTagState (w, false) + sourceTagState (w, true) = 1 := by
  rw [sourceTagState_formula, sourceTagState_formula]
  ext i j
  simp only [Bool.false_eq_true, if_false, if_true, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem bobLocalMeasurement_unitary (w : Axis) :
    (bobLocalMeasurement w)ᴴ * bobLocalMeasurement w = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool]
  have h := congrFun (congrFun (tag_effects_sum w) i) j
  rw [← bobLocalMeasurement_dyad w false, ← bobLocalMeasurement_dyad w true] at h
  simpa only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply, add_comm] using h

theorem basisLocal_unitary (b : Basis 9) (j : Fin 11) :
    (basisLocal b j)ᴴ * basisLocal b j = 1 := by
  by_cases hj : j.val < 9
  · rw [basisLocal, dif_pos hj]
    exact bobLocalMeasurement_unitary _
  · simp [basisLocal, hj]

/-- The local Born factor on one of the original shared EPR pairs. -/
def matrixEPRWeight (U V : Matrix Bool Bool ℂ) (a b : Bool) : ℝ :=
  (1 / 2 : ℝ) * ‖(V * Uᴴ) b a‖ ^ 2

theorem matrixEPRWeight_normalized (U V : Matrix Bool Bool ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    ∑ p : Bool × Bool, matrixEPRWeight U V p.1 p.2 = 1 := by
  have h := eprOutput_born (1 : ℂ) U V
  rw [hV, hU, Matrix.one_mul] at h
  have hTrace : ((1 : Matrix Bool Bool ℂ).trace).re = 2 := by simp [Matrix.trace_one, Fintype.card_bool]
  simp only [eprOutput, one_smul, norm_one, one_pow, one_mul, hTrace] at h
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [matrixEPRWeight, ← Finset.mul_sum, h]
  norm_num

private theorem rows_gram_single (U : Matrix Bool Bool ℂ) (a : Bool) :
    (reportRows U (fun b => b == a))ᴴ * reportRows U (fun b => b == a) =
      Matrix.vecMulVec (star (U a)) (U a) := by
  ext i j
  cases a <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply, reportRows, Matrix.vecMulVec_apply]

theorem matrixEPRWeight_axes (w z : Axis) (a b : Bool) :
    matrixEPRWeight (bobLocalMeasurement w) (bobLocalMeasurement z) a b = localEPRWeight w z a b := by
  let U := bobLocalMeasurement w
  let V := bobLocalMeasurement z
  have h := eprReport_born (1 : ℂ) U V (fun t => t == a) (fun t => t == b)
  have hSum : (∑ y : Bool, ∑ x : Bool, if (x == a) && (y == b) then
      ‖eprOutput (1 : ℂ) U V y x‖ ^ 2 else 0) = ‖(V * Uᴴ) b a‖ ^ 2 := by
    cases a <;> cases b <;> simp [eprOutput]
  rw [hSum, rows_gram_single, rows_gram_single] at h
  change ‖(V * Uᴴ) b a‖ ^ 2 = ‖(1 : ℂ)‖ ^ 2 *
    ((Matrix.vecMulVec (star (bobLocalMeasurement z b)) (bobLocalMeasurement z b) *
      Matrix.vecMulVec (star (bobLocalMeasurement w a)) (bobLocalMeasurement w a)).trace).re at h
  rw [bobLocalMeasurement_dyad, bobLocalMeasurement_dyad, Matrix.trace_mul_comm] at h
  simp only [norm_one, one_pow, one_mul] at h
  exact congrArg ((1 / 2 : ℝ) * ·) h

private theorem eprScale11_norm :
    ‖((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11)‖ ^ 2 = (1 / 2 : ℝ) ^ 11 := by
  have h : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg h, ← pow_mul, Nat.mul_comm, pow_mul]
  have hInv : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  rw [hInv]

/-- The complete two-sided native basis circuit has eleven independent local
Born factors. The two unmeasured auxiliary pairs are included explicitly. -/
theorem basisPair_weight (u v : Basis 9) (a b : Qubits 11) :
    let h : 11 ≤ secondBodyWidth := basisBodyFit
    let U := nativeSeedMatrix h (basisCircuit fixedBasisLayout u)
    let V := nativeSeedMatrix h (basisCircuit fixedBasisLayout v)
    ‖eprOutput ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11) U V (basisOutcome b) (basisOutcome a)‖ ^ 2 =
      ∏ j : Fin 11, matrixEPRWeight (basisLocal u j) (basisLocal v j) (a j) (b j) := by
  dsimp only
  rw [eprOutput_apply]
  have hSum :
      (∑ i : Qubits 11,
        nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout v) (basisOutcome b) i *
          star (nativeSeedMatrix basisBodyFit (basisCircuit fixedBasisLayout u) (basisOutcome a) i)) =
      ∏ j : Fin 11, (basisLocal v j * (basisLocal u j)ᴴ) (b j) (a j) := by
    simp_rw [basisSeed_tensor]
    simp only [star_prod, Matrix.mul_apply, Matrix.conjTranspose_apply,
      ← Finset.prod_mul_distrib, Fintype.prod_sum]
  rw [hSum, norm_mul, mul_pow, eprScale11_norm, norm_prod, ← Finset.prod_pow]
  simp only [matrixEPRWeight, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem basisPair_vanish_left (u v : Basis 9) (a b : Qubits secondBodyWidth)
    (ha : a ∉ Set.range basisOutcome) :
    let h : 11 ≤ secondBodyWidth := basisBodyFit
    eprOutput ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11)
      (nativeSeedMatrix h (basisCircuit fixedBasisLayout u))
      (nativeSeedMatrix h (basisCircuit fixedBasisLayout v)) b a = 0 := by
  dsimp only
  rw [eprOutput_apply]
  simp_rw [basisSeed_outside u a _ ha]
  simp

private theorem basisPair_vanish_right (u v : Basis 9) (a b : Qubits secondBodyWidth)
    (hb : b ∉ Set.range basisOutcome) :
    let h : 11 ≤ secondBodyWidth := basisBodyFit
    eprOutput ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11)
      (nativeSeedMatrix h (basisCircuit fixedBasisLayout u))
      (nativeSeedMatrix h (basisCircuit fixedBasisLayout v)) b a = 0 := by
  dsimp only
  rw [eprOutput_apply]
  simp_rw [basisSeed_outside v b _ hb]
  simp

/-- Reduce any full-report predicate on two basis questions to the eleven
local product factors and the surviving ordered report strings. -/
theorem basisPair_born (u v : Basis 9) (check : Str → Str → Bool) :
    let h : 11 ≤ secondBodyWidth := basisBodyFit
    let U := nativeSeedMatrix h (basisCircuit fixedBasisLayout u)
    let V := nativeSeedMatrix h (basisCircuit fixedBasisLayout v)
    let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
    (∑ x : Qubits secondBodyWidth, ∑ y : Qubits secondBodyWidth,
      if check (bodyReport x) (bodyReport y) then ‖eprOutput c U V y x‖ ^ 2 else 0) =
    ∑ a : Qubits 11, ∑ b : Qubits 11,
      if check (bodyReport (basisOutcome a)) (bodyReport (basisOutcome b)) then
        ∏ j : Fin 11, matrixEPRWeight (basisLocal u j) (basisLocal v j) (a j) (b j)
      else 0 := by
  dsimp only
  let h : 11 ≤ secondBodyWidth := basisBodyFit
  let U := nativeSeedMatrix h (basisCircuit fixedBasisLayout u)
  let V := nativeSeedMatrix h (basisCircuit fixedBasisLayout v)
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 11
  let f (x y : Qubits secondBodyWidth) : ℝ :=
    if check (bodyReport x) (bodyReport y) then ‖eprOutput c U V y x‖ ^ 2 else 0
  let image := Finset.univ.map basisOutcome
  have hOutside (a : Qubits secondBodyWidth) (ha : a ∉ image) : a ∉ Set.range basisOutcome := by
    rintro ⟨b, rfl⟩
    exact ha (Finset.mem_map.mpr ⟨b, Finset.mem_univ _, rfl⟩)
  have hX : (∑ x ∈ image, ∑ y, f x y) = ∑ x, ∑ y, f x y := by
    apply Finset.sum_subset (Finset.subset_univ image)
    intro x _ hx
    apply Finset.sum_eq_zero
    intro y _
    unfold f
    rw [basisPair_vanish_left u v x y (hOutside x hx)]
    split <;> simp
  have hY (x : Qubits secondBodyWidth) : (∑ y ∈ image, f x y) = ∑ y, f x y := by
    apply Finset.sum_subset (Finset.subset_univ image)
    intro y _ hy
    unfold f
    rw [basisPair_vanish_right u v x y (hOutside y hy)]
    split <;> simp
  change (∑ x, ∑ y, f x y) = _
  rw [← hX, Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← hY, Finset.sum_map]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold f
  rw [basisPair_weight u v a b]

end

end QSampVerif.HNTest.NativeMeasurement
