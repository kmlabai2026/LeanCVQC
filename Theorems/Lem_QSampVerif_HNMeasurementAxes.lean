import Theorems.Lem_QSampVerif_TagEdge
import Theorems.Lem_QSampVerif_PadDowngrade

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms
open scoped Matrix

/-- Equatorial phase exponents in the order X, Y, Z, F, G. The Z branch
uses computational readout directly. -/
def sourceAxisExponent (w : Fin 5) : ℕ := ![0, 2, 0, 3, 1] w

/-- Alice measures the transposed basis on her EPR half. The F/G/Y branches
need only their phase gate powers and a Hadamard. -/
noncomputable def sourceLocalMeasurement (w : Fin 5) : Matrix Bool Bool ℂ :=
  if w = 2 then 1 else hadamard * gateT ^ sourceAxisExponent w

private theorem root_exp_form :
    eighthRoot = (Real.sqrt 2 : ℂ)⁻¹ * (1 + Complex.I) := by
  have hR : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    have h := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
    have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    field_simp
    nlinarith only [h]
  apply Complex.ext <;> simp [eighthRoot, Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.div_im, Complex.inv_re, Complex.inv_im, Real.cos_pi_div_four,
    Real.sin_pi_div_four, ← Complex.ofReal_inv, hR]

private theorem root_exp_three :
    eighthRoot ^ 3 = (Real.sqrt 2 : ℂ)⁻¹ * (-1 + Complex.I) := by
  rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one, eighthRoot_sq, root_exp_form]
  linear_combination ((Real.sqrt 2 : ℂ)⁻¹) * Complex.I_sq

private theorem sourceScale_sq :
    ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
  rw [inv_pow, one_div]
  congr 1
  exact_mod_cast Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))

/-- The actual computational readout row on Alice's half produces the
published X/Y/Z/F/G state on Bob's half, with the correct complex orientation. -/
theorem sourceLocalMeasurement_dyad (w : Fin 5) (v : Bool) :
    Matrix.vecMulVec (sourceLocalMeasurement w v) (star (sourceLocalMeasurement w v)) =
      sourceTagState (w, v) := by
  rw [sourceTagState_formula]
  ext a b
  have hScale : ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
    simpa only [pow_two] using sourceScale_sq
  have hSq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  have hCube : ((Real.sqrt 2 : ℂ)⁻¹) ^ 3 = (Real.sqrt 2 : ℂ)⁻¹ / 2 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one, sourceScale_sq]
    ring
  have hFour : ((Real.sqrt 2 : ℂ)⁻¹) ^ 4 = 1 / 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sourceScale_sq]
    norm_num
  have hGate : Complex.exp (Complex.I * Real.pi / 4) = eighthRoot := rfl
  fin_cases w <;> cases v <;> cases a <;> cases b <;>
    simp [sourceLocalMeasurement, sourceAxisExponent, Matrix.vecMulVec_apply, hadamard, gateT, hGate,
      pauliX, pauliY, pauliZ, sourceAxisF, sourceAxisG, Matrix.mul_apply, Matrix.diagonal_pow,
      root_exp_three, eighthRoot_sq, Complex.real_smul, Complex.ofReal_inv,
      Complex.conj_ofReal, Complex.conj_I] <;>
    try simp [root_exp_form, Complex.conj_ofReal, Complex.conj_I]
  all_goals
    ring_nf <;> (try simp [sourceScale_sq, hScale, hSq, hCube, hFour, Complex.I_sq]) <;> ring_nf

end QSampVerif.HNTest
