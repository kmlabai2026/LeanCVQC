import Mathlib.Analysis.CStarAlgebra.Matrix
import Theorems.Lem_QSampVerif_Realification
import Theorems.Lem_QSampVerif_TicketIntervals

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- Signed permutations used in the half-scale block encoding of the realified T gate.
The first bit is the data bit and the second is the shared phase bit. -/
def realTSelectMatrix : Fin 4 → Matrix (Bool × Bool) (Bool × Bool) ℝ :=
  ![1,
    Matrix.diagonal (fun x => if x.1 then -1 else 1),
    Matrix.of (fun x y => if x.1 = y.1 ∧ x.2 ≠ y.2 then if y.2 then -1 else 1 else 0),
    Matrix.of (fun x y => if x.1 = y.1 ∧ x.2 ≠ y.2 then if x.1 = y.2 then -1 else 1 else 0)]

private theorem inverseSqrtTwo_eq_sqrt_div :
    DyadicTickets.inverseSqrtTwo = Real.sqrt 2 / 2 := by
  unfold DyadicTickets.inverseSqrtTwo
  field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Realifying T at half amplitude gives the four positive multiples of signed permutations. -/
theorem half_realify_tMat :
    (1 / 2 : ℝ) • realifyMatrix tMat = ∑ i, DyadicTickets.coefficients i • realTSelectMatrix i := by
  have hExp : Complex.exp (Complex.I * Real.pi / 4) =
      (Real.sqrt 2 / 2 : ℝ) + Complex.I * (Real.sqrt 2 / 2 : ℝ) := by
    rw [show Complex.I * Real.pi / 4 = (Real.pi / 4 : ℝ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring
  ext ⟨a,b⟩ ⟨a',b'⟩
  cases a <;> cases b <;> cases a' <;> cases b' <;>
    simp [Fin.sum_univ_four, DyadicTickets.coefficients, inverseSqrtTwo_eq_sqrt_div, realTSelectMatrix, realifyMatrix,
      tMat, hExp, Complex.mul_re, Complex.mul_im] <;> ring

theorem realTSelectMatrix_orthogonal (i : Fin 4) :
    (realTSelectMatrix i)ᴴ * realTSelectMatrix i = 1 := by
  fin_cases i <;> ext ⟨a,b⟩ ⟨a',b'⟩ <;>
    cases a <;> cases b <;> cases a' <;> cases b' <;>
    simp [realTSelectMatrix, Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      Fintype.sum_prod_type]


open scoped Matrix.Norms.L2Operator

private theorem norm_realTSelectMatrix_le_one (i : Fin 4) : ‖realTSelectMatrix i‖ ≤ 1 := by
  have hOne : ‖(1 : Matrix (Bool × Bool) (Bool × Bool) ℝ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
    exact ContinuousLinearMap.norm_id_le
  have hSq := Matrix.l2_opNorm_conjTranspose_mul_self (realTSelectMatrix i)
  rw [realTSelectMatrix_orthogonal] at hSq
  nlinarith [norm_nonneg (realTSelectMatrix i)]

/-- The selector branches with cancelling identity and negative-identity fillers. -/
def realTTicketMatrix : Fin 6 → Matrix (Bool × Bool) (Bool × Bool) ℝ :=
  ![realTSelectMatrix 0, realTSelectMatrix 1, realTSelectMatrix 2, realTSelectMatrix 3, 1, -1]

theorem realTTicketMatrix_orthogonal (i : Fin 6) :
    (realTTicketMatrix i)ᴴ * realTTicketMatrix i = 1 := by
  have h (j : Fin 4) : (realTSelectMatrix j)ᵀ * realTSelectMatrix j = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using realTSelectMatrix_orthogonal j
  fin_cases i <;> simp [realTTicketMatrix, h]

/-- The uniform ticket average is within the rounding error of the half-scale T block. -/
theorem norm_realTTicket_average_error (bits : ℕ) (hbits : 1 ≤ bits) :
    ‖(∑ t : Qubits bits, (1 / (2 : ℝ) ^ bits) •
        realTTicketMatrix (DyadicTickets.interval bits hbits (ticketEquiv bits t))) -
      (1 / 2 : ℝ) • realifyMatrix tMat‖ ≤ 8 / (2 : ℝ) ^ bits := by
  let scale : ℝ := 1 / (2 : ℝ) ^ bits
  have hActive (i : Fin 4) : realTTicketMatrix (i.castAdd 2) = realTSelectMatrix i := by
    fin_cases i <;> rfl
  have hAvg :
      (∑ t : Qubits bits, scale •
        realTTicketMatrix (DyadicTickets.interval bits hbits (ticketEquiv bits t))) =
        ∑ i : Fin 4, ((DyadicTickets.sizes bits (i.castAdd 2) : ℝ) / (2 : ℝ) ^ bits) •
          realTSelectMatrix i := by
    change (∑ t : Qubits bits, scale • realTTicketMatrix (DyadicTickets.interval bits hbits (ticketOfBits bits t))) = _
    rw [DyadicTickets.sum_interval_bits bits hbits (fun i => scale • realTTicketMatrix i), Fin.sum_univ_add (a := 4) (b := 2), Fin.sum_univ_two]
    simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hActive, DyadicTickets.sizes_filler]
    have h₀ : realTTicketMatrix ((0 : Fin 2).natAdd 4) = 1 := rfl
    have h₁ : realTTicketMatrix ((1 : Fin 2).natAdd 4) = -1 := rfl
    simp only [h₀, h₁, smul_neg, add_neg_cancel, add_zero, scale, div_eq_mul_inv, one_mul]
  rw [show (1 / (2 : ℝ) ^ bits) = scale from rfl, hAvg, half_realify_tMat, ← Finset.sum_sub_distrib]
  simp only [← sub_smul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin 4, |(DyadicTickets.sizes bits (i.castAdd 2) : ℝ) / (2 : ℝ) ^ bits -
        DyadicTickets.coefficients i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (norm_realTSelectMatrix_le_one i)
    _ ≤ _ := (DyadicTickets.activeWeight_totalError bits hbits).le

theorem realify_tMat_orthogonal : (realifyMatrix tMat)ᴴ * realifyMatrix tMat = 1 := by
  let z := Complex.exp (Complex.I * Real.pi / 4)
  have hzNorm : ‖z‖ = 1 := by
    change ‖Complex.exp (Complex.I * Real.pi / 4)‖ = _
    rw [show Complex.I * Real.pi / 4 = (Real.pi / 4 : ℝ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hz : star z * z = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hzNorm]
    norm_num
  have hT : tMatᴴ * tMat = 1 := by
    ext a b
    cases a <;> cases b <;> simp [tMat, Matrix.mul_apply]
    exact hz
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  exact realifyMatrix_orthogonal tMat hT

end QSampVerif
