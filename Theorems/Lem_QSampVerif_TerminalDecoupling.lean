import Theorems.Lem_QSampVerif_FactorizableInputMass
import Theorems.Lem_QSampVerif_PreparationComposition

set_option autoImplicit false

namespace QSampVerif

open scoped Matrix Kronecker ComplexOrder

private theorem traceExtracted_tensor {A R : Type*} [Fintype A]
    (X : Matrix A A ℂ) (aux : Matrix R R ℂ) :
    traceExtracted (X ⊗ₖ aux) = X.trace • aux := by
  ext i j
  simp only [traceExtracted, Matrix.of_apply, Matrix.kronecker_apply,
    Matrix.smul_apply, smul_eq_mul, ← Finset.sum_mul]
  rfl

/-- Once the terminal logical value is fixed, the remaining quantum registers may
still be correlated with it. Averaging their pads removes the correlation from the
outer operator's acceptance weight, retaining exactly the value's Born mass. -/
theorem terminal_pad_accepted_mass {n : ℕ} {R B : Type*} [Fintype R] [Fintype B] [DecidableEq R]
    (X : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) (hX : X.PosSemidef)
    (aux : Matrix R R ℂ) (K : Matrix B ((Fin n → ZMod 2) × R) ℂ) :
    let W := Fin n → ZMod 2
    (1 / (Fintype.card W : ℝ) ^ 2) * (∑ x : W, ∑ z : W,
      refMass ((binaryPad x z ⊗ₖ (1 : Matrix R R ℂ)) * (X ⊗ₖ aux) *
        (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ))ᴴ) K) =
      X.trace.re * refMass (((1 / (Fintype.card W : ℂ)) • (1 : Matrix W W ℂ)) ⊗ₖ aux) K := by
  let W := Fin n → ZMod 2
  let P (x z : W) := (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ))
  have hAverage := congrArg (fun Y : Matrix (W × R) (W × R) ℂ => refMass Y K)
    (unusedTerminal_pad_erasure (X ⊗ₖ aux))
  change refMass ((1 / (Fintype.card W : ℂ) ^ 2) •
    ∑ x : W, ∑ z : W, P x z * (X ⊗ₖ aux) * (P x z)ᴴ) K =
    refMass (((1 / (Fintype.card W : ℂ)) • (1 : Matrix W W ℂ)) ⊗ₖ traceExtracted (X ⊗ₖ aux)) K at hAverage
  have hScale : (1 / (Fintype.card W : ℂ) ^ 2) = ((1 / (Fintype.card W : ℝ) ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  have hTrace : X.trace = (X.trace.re : ℂ) := by
    exact Complex.ext (by simp) (by simpa using (Complex.nonneg_iff.mp hX.trace_nonneg).2.symm)
  rw [hScale, traceExtracted_tensor, Matrix.kronecker_smul, hTrace] at hAverage
  simpa only [refMass_realScale, refMass_sum] using hAverage

/-- Homogeneous soundness centering preserves a scalar multiple of the ideal output
and costs at most twice the mass of exceptional accepting histories. -/
theorem centeredAccepted_le_bad_mass {O : Type*} [Fintype O]
    (target exceptional : O → ℝ) (q : ℝ)
    (hNonneg : ∀ y, 0 ≤ target y) (hSum : ∑ y, target y = 1)
    (hExceptional : ∀ y, 0 ≤ exceptional y) :
    acceptedL1 (centerAccepted (fun y => (target y : ℂ))
      (fun y => ((q * target y + exceptional y : ℝ) : ℂ))) ≤ 2 * ∑ y, exceptional y := by
  let b := ∑ y, exceptional y
  have hb : 0 ≤ b := Finset.sum_nonneg fun y _ => hExceptional y
  have hTotal : (∑ y, (q * target y + exceptional y)) = q + b := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hSum, mul_one]
  have hPoint (y : O) :
      centerAccepted (fun x => (target x : ℂ)) (fun x => ((q * target x + exceptional x : ℝ) : ℂ)) y =
        ((exceptional y - b * target y : ℝ) : ℂ) := by
    change ((q * target y + exceptional y : ℝ) : ℂ) -
      (∑ x, ((q * target x + exceptional x : ℝ) : ℂ)) * (target y : ℂ) = _
    rw [← Complex.ofReal_sum, hTotal]
    push_cast
    ring
  unfold acceptedL1
  simp only [hPoint, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ∑ y, (exceptional y + b * target y) := by
      apply Finset.sum_le_sum
      intro y _
      simpa only [abs_of_nonneg (hExceptional y), abs_of_nonneg (mul_nonneg hb (hNonneg y))]
        using abs_sub (exceptional y) (b * target y)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hSum, mul_one]; unfold b; ring

end QSampVerif
