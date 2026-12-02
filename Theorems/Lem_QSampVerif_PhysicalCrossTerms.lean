import Definitions.Def_QAlgorithms_Defs_Channel

set_option autoImplicit false

namespace QSampVerif

open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate

private noncomputable def asFrobeniusVector {R C : Type*} [Fintype R] [Fintype C]
    (A : Matrix R C ℂ) : EuclideanSpace ℂ (R × C) :=
  WithLp.toLp 2 fun p => A p.1 p.2

private theorem trace_mul_adjoint_eq_inner {R C : Type*} [Fintype R] [Fintype C]
    (A B : Matrix R C ℂ) : (A * Bᴴ).trace =
      inner ℂ (asFrobeniusVector B) (asFrobeniusVector A) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct,
    Fintype.sum_prod_type, asFrobeniusVector]

private theorem trace_self_adjoint_re {R C : Type*} [Fintype R] [Fintype C]
    (A : Matrix R C ℂ) : (A * Aᴴ).trace.re = ‖asFrobeniusVector A‖ ^ 2 := by
  rw [trace_mul_adjoint_eq_inner, inner_self_eq_norm_sq_to_K]
  change (((‖asFrobeniusVector A‖ : ℝ) : ℂ) ^ 2).re = _
  simp [pow_two, Complex.mul_re]

private theorem compress_trace {R C : Type*} [Fintype R] [Fintype C]
    (E : Matrix R R ℂ) (F : Matrix C C ℂ) (A B : Matrix R C ℂ) :
    ((Eᴴ * E) * (A * (Fᴴ * F) * Bᴴ)).trace =
      ((E * A * Fᴴ) * (E * B * Fᴴ)ᴴ).trace := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Eᴴ]
  simp only [Matrix.mul_assoc]

/-- A positive output test of a paired operator term is controlled by the geometric
mean of its two positive counterparts. Both the pre-test state and the effect may
act on an arbitrary joint workspace including retained reference systems. -/
theorem physicalCrossTerm_norm_le {R C : Type*} [Fintype R] [DecidableEq R]
    [Fintype C] [DecidableEq C] (M : Matrix R R ℂ) (X : Matrix C C ℂ)
    (hM : M.PosSemidef) (hX : X.PosSemidef) (A B : Matrix R C ℂ) :
    ‖(M * (A * X * Bᴴ)).trace‖ ≤
      Real.sqrt ((M * (A * X * Aᴴ)).trace.re) * Real.sqrt ((M * (B * X * Bᴴ)).trace.re) := by
  obtain ⟨E, hE⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  obtain ⟨F, hF⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  rw [hE, hF]
  simp only [Matrix.star_eq_conjTranspose, compress_trace, trace_self_adjoint_re,
    Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [trace_mul_adjoint_eq_inner]
  exact (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)

/-- An effect and a positive input give a nonnegative weight on every Kraus branch. -/
theorem physicalCrossTerm_self_nonneg {R C : Type*} [Fintype R] [DecidableEq R]
    [Fintype C] [DecidableEq C] (M : Matrix R R ℂ) (X : Matrix C C ℂ)
    (hM : M.PosSemidef) (hX : X.PosSemidef) (K : Matrix R C ℂ) :
    0 ≤ (M * (K * X * Kᴴ)).trace.re := by
  obtain ⟨E, hE⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  obtain ⟨F, hF⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  rw [hE, hF]
  simp only [Matrix.star_eq_conjTranspose, compress_trace, trace_self_adjoint_re]
  positivity

/-- The same physical comparison for an entire paired family with a common Kraus record. -/
theorem physicalCrossFamily_norm_le {I R C : Type*} [Fintype R] [DecidableEq R]
    [Fintype C] [DecidableEq C] (records : Finset I) (M : Matrix R R ℂ) (X : Matrix C C ℂ)
    (hM : M.PosSemidef) (hX : X.PosSemidef) (A B : I → Matrix R C ℂ) :
    ‖∑ i ∈ records, (M * (A i * X * (B i)ᴴ)).trace‖ ≤
      Real.sqrt (∑ i ∈ records, (M * (A i * X * (A i)ᴴ)).trace.re) *
        Real.sqrt (∑ i ∈ records, (M * (B i * X * (B i)ᴴ)).trace.re) := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => physicalCrossTerm_norm_le
    M X hM hX (A i) (B i)).trans ?_)
  exact Real.sum_sqrt_mul_sqrt_le records
    (fun i => physicalCrossTerm_self_nonneg M X hM hX (A i))
    (fun i => physicalCrossTerm_self_nonneg M X hM hX (B i))

end QSampVerif
