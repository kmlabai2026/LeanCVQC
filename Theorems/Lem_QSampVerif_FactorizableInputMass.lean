import Theorems.Lem_QSampVerif_UnusedTerminalOutputs
import Theorems.Lem_QSampVerif_FactorizableAttack

set_option autoImplicit false

namespace QSampVerif

open scoped Matrix Kronecker ComplexConjugate

private theorem ketTrace {A : Type*} [Fintype A] (u : A → ℂ) :
    (Matrix.vecMulVec u (star u)).trace = ((∑ a, ‖u a‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum]

private theorem traceExtracted_ket_tensor {A R : Type*} [Fintype A]
    (u : A → ℂ) (ρ : Matrix R R ℂ) :
    traceExtracted (Matrix.vecMulVec u (star u) ⊗ₖ ρ) =
      ((∑ a, ‖u a‖ ^ 2 : ℝ) : ℂ) • ρ := by
  ext x y
  simp only [traceExtracted, Matrix.of_apply, Matrix.kronecker_apply, Matrix.smul_apply,
    smul_eq_mul, ← Finset.sum_mul]
  rw [← ketTrace u]
  rfl

/-- Reference mass is the squared norm of the resource after applying the outer
operator when its input is a pure state. -/
theorem refMass_ket {A B : Type*} [Fintype A] [Fintype B] (u : A → ℂ) (K : Matrix B A ℂ) :
    refMass (Matrix.vecMulVec u (star u)) K = ∑ b, ‖(K *ᵥ u) b‖ ^ 2 := by
  have hStar : (star u) ᵥ* Kᴴ = star (K *ᵥ u) := by
    funext b
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
      Matrix.conjTranspose_apply, star_sum, star_mul]
  rw [refMass, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hStar, ketTrace, Complex.ofReal_re]

private theorem refMass_sum {A B K : Type*} [Fintype A] [Fintype B] [Fintype K]
    (ρ : K → Matrix A A ℂ) (L : Matrix B A ℂ) :
    refMass (∑ i, ρ i) L = ∑ i, refMass (ρ i) L := by
  simp only [refMass, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]

private theorem refMass_realScale {A B : Type*} [Fintype A] [Fintype B]
    (a : ℝ) (ρ : Matrix A A ℂ) (L : Matrix B A ℂ) :
    refMass ((a : ℂ) • ρ) L = a * refMass ρ L := by
  simp only [refMass, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

private theorem ket_tensor_eq {A R : Type*} (u : A → ℂ) (aux : R → ℂ) :
    Matrix.vecMulVec (fun p : A × R => u p.1 * aux p.2) (star (fun p : A × R => u p.1 * aux p.2)) =
      Matrix.vecMulVec u (star u) ⊗ₖ Matrix.vecMulVec aux (star aux) := by
  ext ⟨a, r⟩ ⟨b, s⟩
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.kronecker_apply, star_mul]
  ring

/-- Averaging the pads of the plaintext registers gives the exact live-mass identity
from Section 13. The auxiliary ket and the outer operator can be arbitrary and the
plaintext ket need only be subnormalized. -/
theorem factorizableInputMass_pad_average {n : ℕ} {R B : Type*} [Fintype R] [Fintype B] [DecidableEq R]
    (u : (Fin n → ZMod 2) → ℂ) (aux : R → ℂ)
    (K : Matrix B ((Fin n → ZMod 2) × R) ℂ) :
    let W := Fin n → ZMod 2
    (1 / (Fintype.card W : ℝ) ^ 2) *
      (∑ x : W, ∑ z : W, ∑ b,
        ‖((K * (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ))) *ᵥ
          (fun p : W × R => u p.1 * aux p.2)) b‖ ^ 2) =
      refMass (((1 / (Fintype.card W : ℂ)) • (1 : Matrix W W ℂ)) ⊗ₖ
        Matrix.vecMulVec aux (star aux)) K * ∑ a, ‖u a‖ ^ 2 := by
  classical
  let W := Fin n → ZMod 2
  let v : W × R → ℂ := fun p => u p.1 * aux p.2
  let auxρ := Matrix.vecMulVec aux (star aux)
  let P (x z : W) := (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ))
  have hDensity (x z : W) :
      refMass (P x z * (Matrix.vecMulVec u (star u) ⊗ₖ auxρ) * (P x z)ᴴ) K =
        ∑ b, ‖((K * P x z) *ᵥ v) b‖ ^ 2 := by
    rw [← refMass_ket, ket_tensor_eq]
    simp only [refMass, Matrix.conjTranspose_mul, Matrix.mul_assoc, auxρ]
  have hAverage := congrArg (fun X : Matrix (W × R) (W × R) ℂ => refMass X K)
    (unusedTerminal_pad_erasure (Matrix.vecMulVec u (star u) ⊗ₖ auxρ))
  change refMass ((1 / (Fintype.card W : ℂ) ^ 2) •
    ∑ x : W, ∑ z : W, P x z * (Matrix.vecMulVec u (star u) ⊗ₖ auxρ) * (P x z)ᴴ) K =
    refMass (((1 / (Fintype.card W : ℂ)) • (1 : Matrix W W ℂ)) ⊗ₖ
      traceExtracted (Matrix.vecMulVec u (star u) ⊗ₖ auxρ)) K at hAverage
  have hScale : (1 / (Fintype.card W : ℂ) ^ 2) = ((1 / (Fintype.card W : ℝ) ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  change (1 / (Fintype.card W : ℝ) ^ 2) * (∑ x : W, ∑ z : W, ∑ b, ‖((K * P x z) *ᵥ v) b‖ ^ 2) = _
  rw [hScale, traceExtracted_ket_tensor, Matrix.kronecker_smul] at hAverage
  simp only [refMass_realScale, refMass_sum, hDensity] at hAverage
  exact hAverage.trans (mul_comm _ _)

/-- The squared norm of a joint tensor of local preparation vectors is the product
of their squared norms, also for the empty family. -/
theorem tensorPreparation_normSq {I : Type*} [Fintype I] [DecidableEq I]
    {W : I → Type*} [∀ i, Fintype (W i)] (u : ∀ i, EuclideanSpace ℂ (W i)) :
    (∑ x : ∀ i, W i, ‖∏ i, (u i).ofLp (x i)‖ ^ 2) = ∏ i, ‖u i‖ ^ 2 := by
  calc
    _ = ∑ x : ∀ i, W i, ∏ i, ‖(u i).ofLp (x i)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [norm_prod, Finset.prod_pow]
    _ = ∏ i, ∑ x, ‖(u i).ofLp x‖ ^ 2 := (Fintype.prod_sum (fun i x => ‖(u i).ofLp x‖ ^ 2)).symm
    _ = _ := Finset.prod_congr rfl fun i _ => (EuclideanSpace.norm_sq_eq (u i)).symm

theorem tensorPreparation_normSq_le_one {I : Type*} [Fintype I] [DecidableEq I]
    {W : I → Type*} [∀ i, Fintype (W i)] (u : ∀ i, EuclideanSpace ℂ (W i))
    (hu : ∀ i, ‖u i‖ ≤ 1) :
    (∑ x : ∀ i, W i, ‖∏ i, (u i).ofLp (x i)‖ ^ 2) ≤ 1 := by
  rw [tensorPreparation_normSq]
  exact Finset.prod_le_one (fun i _ => sq_nonneg ‖u i‖)
    (fun i _ => by nlinarith [norm_nonneg (u i), hu i])

end QSampVerif
