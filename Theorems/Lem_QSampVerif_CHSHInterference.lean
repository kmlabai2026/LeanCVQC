import Definitions.Def_QAlgorithms_Defs_Gates
import Theorems.Lem_QSampVerif_CompiledCHSH

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker

/-- Conjugating a controlled gate uses the change of basis on every target branch.
This identity permits a controlled report reflection to use the ordinary response
unitary and its inverse, with only the diagonal parity gate controlled. -/
theorem controlled_conjugate {A : Type*} [Fintype A] [DecidableEq A]
    (U Z : Matrix A A ℂ) (hU : Uᴴ * U = 1) :
    (1 : Matrix Bool Bool ℂ) ⊗ₖ Uᴴ * controlled Z * ((1 : Matrix Bool Bool ℂ) ⊗ₖ U) =
      controlled (Uᴴ * Z * U) := by
  let p (bit : Bool) : Matrix Bool Bool ℂ := Matrix.diagonal fun b => if b = bit then 1 else 0
  have hCtrl (T : Matrix A A ℂ) : controlled T =
      p false ⊗ₖ (1 : Matrix A A ℂ) + p true ⊗ₖ T := by
    ext ⟨a, x⟩ ⟨b, y⟩
    cases a <;> cases b <;> simp [controlled, p, Matrix.kronecker_apply]
  rw [hCtrl Z, hCtrl (Uᴴ * Z * U)]
  simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, hU]

/-- The accepting amplitude of the one-qubit interference circuit for `W` is
`(I + W) / 2`, with both Hadamards and the selected outcome represented literally. -/
theorem controlled_hadamard_readout {A : Type*} [Fintype A] [DecidableEq A]
    (W : Matrix A A ℂ) (ψ : A → ℂ) (x : A) :
    ((hadamard ⊗ₖ (1 : Matrix A A ℂ)) *ᵥ (controlled W *ᵥ
      ((hadamard ⊗ₖ (1 : Matrix A A ℂ)) *ᵥ (fun p : Bool × A => if p.1 then 0 else ψ p.2)))) (false, x) =
      (((1 / 2 : ℝ) • ((1 : Matrix A A ℂ) + W)) *ᵥ ψ) x := by
  let f : Bool × A → ℂ := fun p => if p.1 then 0 else ψ p.2
  let H := hadamard ⊗ₖ (1 : Matrix A A ℂ)
  have hH (v : Bool × A → ℂ) (b : Bool) (y : A) :
      (H *ᵥ v) (b, y) = ∑ c : Bool, hadamard b c * v (c, y) := by
    simp only [H, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  have hFirst (b : Bool) (y : A) : (H *ᵥ f) (b, y) = (Real.sqrt 2 : ℂ)⁻¹ * ψ y := by
    cases b <;> simp [hH, f, hadamard]
  have hInput : H *ᵥ f = fun p : Bool × A => (Real.sqrt 2 : ℂ)⁻¹ * ψ p.2 := by
    funext p
    exact hFirst p.1 p.2
  have hCtrl (b : Bool) (y : A) :
      (controlled W *ᵥ (H *ᵥ f)) (b, y) =
        (Real.sqrt 2 : ℂ)⁻¹ * (if b then (W *ᵥ ψ) y else ψ y) := by
    rw [hInput]
    cases b <;> simp [Matrix.mulVec, dotProduct, controlled, Fintype.sum_prod_type,
      Matrix.one_apply, Finset.mul_sum, mul_left_comm]
  have hHalf : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    have h := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
    have hc : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast h
    rw [inv_pow, hc, one_div]
  change (H *ᵥ (controlled W *ᵥ (H *ᵥ f))) (false, x) = _
  simp only [hH, Fintype.sum_bool, hadamard, Matrix.of_apply, Bool.false_and, hCtrl, Bool.false_eq_true, if_false, if_true,
    Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.add_apply,
    Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, ← hHalf]
  ring

/-- The one-qubit zero-outcome effect of the controlled `G F` Hadamard test is the
anticommutator effect used to bound the hidden-question difference. -/
theorem compiledCHSH_interference_effect {A : Type*} [Fintype A] [DecidableEq A]
    (F G : Matrix A A ℂ) (hF' : Fᴴ = F) (hG' : Gᴴ = G)
    (hF : F * F = 1) (hG : G * G = 1) :
    let K := (1 / 2 : ℝ) • ((1 : Matrix A A ℂ) + G * F)
    Kᴴ * K = (1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix A A ℂ) + (G * F + F * G)) := by
  have hUnit : (F * G) * (G * F) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc F, hG, Matrix.mul_one, hF]
  simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul, hF', hG', Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add,
    Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, hUnit]
  module

end QSampVerif
