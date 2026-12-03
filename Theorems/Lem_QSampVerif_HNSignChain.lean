import Theorems.Lem_QSampVerif_HNWeightedRigiditySwitch

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- A positive first sign and the signs of adjacent products control the
deviation of every coordinate sign on the same source ensemble. -/
theorem sourceSignChain_error_le {n k : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (prep : Layered n) (q : Question 9)
    (V : Matrix A (Qubits n) ℂ) (U : Fin (k + 1) → Matrix A A ℂ)
    (hAdj : ∀ j, (U j)ᴴ = U j) (hSq : ∀ j, U j *ₘ U j = 1) (a b : ℝ)
    (hAnchor : refMass (sourceQuestionDensity S κ L first prep q) ((U 0 - 1) *ₘ V) ≤ a)
    (hEdge : ∀ j : Fin k, refMass (sourceQuestionDensity S κ L first prep q) ((U j.castSucc *ₘ U j.succ - 1) *ₘ V) ≤ b)
    (i : Fin (k + 1)) :
    refMass (sourceQuestionDensity S κ L first prep q) ((U i - 1) *ₘ V) ≤
      (2 : ℝ)^i.val * a + 2 * ((2 : ℝ)^i.val - 1) * b := by
  let μ (R : Matrix A (Qubits n) ℂ) := refMass (sourceQuestionDensity S κ L first prep q) R
  have hStep (j : Fin k) : μ ((U j.succ - 1) *ₘ V) ≤ 2 * (μ ((U j.castSucc - 1) *ₘ V) + b) := by
    let X := U j.castSucc
    let Y := U j.succ
    let D := X - 1
    let H := X *ₘ Y - 1
    have hX : Xᴴ *ₘ X = 1 := by
      rw [show Xᴴ = X from hAdj j.castSucc]
      exact hSq j.castSucc
    have hAlgebra : Y - 1 = D + X *ₘ H := by
      have h' : X *ₘ H = Y - X := by
        change X * (X * Y - 1) = _
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc]
        exact congrArg (fun M => M * Y - X) (hSq j.castSucc) |>.trans (by rw [Matrix.one_mul])
      rw [h']
      unfold D
      abel
    have hEq : (Y - 1) *ₘ V = D *ₘ V - (-(X *ₘ (H *ₘ V))) := by
      rw [hAlgebra, sub_neg_eq_add]
      change (D + X *ₘ H) *ₘ V = D *ₘ V + X *ₘ (H *ₘ V)
      have hAdd : (D + X *ₘ H) *ₘ V = D *ₘ V + (X *ₘ H) *ₘ V := Matrix.add_mul D (X *ₘ H) V
      have hAssoc : (X *ₘ H) *ₘ V = X *ₘ (H *ₘ V) := Matrix.mul_assoc X H V
      rw [hAdd, hAssoc]
    have hNext := sourceDensity_operator_sub_le S κ L first prep q (D *ₘ V) (-(X *ₘ (H *ₘ V)))
    dsimp only at hNext
    change μ (D *ₘ V - (-(X *ₘ (H *ₘ V)))) ≤ 2 * (μ (D *ₘ V) + μ (-(X *ₘ (H *ₘ V)))) at hNext
    have hn : μ (-(X *ₘ (H *ₘ V))) = μ (H *ₘ V) :=
      (sourceDensity_operator_neg S κ L first prep q _).trans
        (sourceDensity_operator_left_isometry S κ L first prep q X (H *ₘ V) hX)
    rw [← hEq, hn] at hNext
    have hBound : μ (H *ₘ V) ≤ b := hEdge j
    change μ ((Y - 1) *ₘ V) ≤ 2 * (μ (D *ₘ V) + b)
    linarith only [hNext, hBound]
  induction i using Fin.induction with
  | zero => simpa using hAnchor
  | succ j ih =>
    change μ ((U j.castSucc - 1) *ₘ V) ≤ (2 : ℝ)^j.val * a + 2 * ((2 : ℝ)^j.val - 1) * b at ih
    change μ ((U j.succ - 1) *ₘ V) ≤ (2 : ℝ)^(j.val + 1) * a + 2 * ((2 : ℝ)^(j.val + 1) - 1) * b
    rw [pow_succ]
    linarith only [hStep j, ih]

/-- A product of isometric signs can be replaced by the identity using
their individual deviations on the original source ensemble. -/
theorem sourceSignProduct_error_le {n : ℕ} {A J : Type*} [Fintype A] [DecidableEq A]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (prep : Layered n) (q : Question 9)
    (V : Matrix A (Qubits n) ℂ) (U : J → Matrix A A ℂ) (hIso : ∀ j, (U j)ᴴ *ₘ U j = 1)
    (a : ℝ) (h : ∀ j, refMass (sourceQuestionDensity S κ L first prep q) ((U j - 1) *ₘ V) ≤ a)
    (l : List J) :
    refMass (sourceQuestionDensity S κ L first prep q) (((l.map U).prod - 1) *ₘ V) ≤
      2 * ((2 : ℝ)^l.length - 1) * a := by
  let μ (R : Matrix A (Qubits n) ℂ) := refMass (sourceQuestionDensity S κ L first prep q) R
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, sub_self, Matrix.zero_mul, List.length_nil, pow_zero, mul_zero, zero_mul]
    rw [sourceQuestionDensity_mass]
    simp [bornWeight]
  | cons j l ih =>
    let R := (l.map U).prod
    let D := (U j - 1) *ₘ V
    let T := (R - 1) *ₘ V
    have hEq : (U j *ₘ R - 1) *ₘ V = D - (-(U j *ₘ T)) := by
      have hAlgebra : U j * R - 1 = (U j - 1) + U j * (R - 1) := by
        simp only [Matrix.mul_sub, Matrix.mul_one]
        abel
      change (U j * R - 1) *ₘ V = _
      rw [hAlgebra, sub_neg_eq_add]
      have hAdd : ((U j - 1) + U j * (R - 1)) *ₘ V = D + (U j * (R - 1)) *ₘ V :=
        Matrix.add_mul _ _ _
      have hAssoc : (U j * (R - 1)) *ₘ V = U j *ₘ T := Matrix.mul_assoc _ _ _
      rw [hAdd, hAssoc]
    have hAdd := sourceDensity_operator_sub_le S κ L first prep q D (-(U j *ₘ T))
    dsimp only at hAdd
    change μ (D - (-(U j *ₘ T))) ≤ 2 * (μ D + μ (-(U j *ₘ T))) at hAdd
    have hNorm : μ (-(U j *ₘ T)) = μ T :=
      (sourceDensity_operator_neg S κ L first prep q _).trans
        (sourceDensity_operator_left_isometry S κ L first prep q (U j) T (hIso j))
    rw [hNorm, ← hEq] at hAdd
    have hOne : μ D ≤ a := h j
    change μ T ≤ 2 * ((2 : ℝ)^l.length - 1) * a at ih
    change μ ((U j *ₘ R - 1) *ₘ V) ≤ 2 * ((2 : ℝ)^(l.length + 1) - 1) * a
    rw [pow_succ]
    linarith only [hAdd, hOne, ih]

end QSampVerif.HNTest
