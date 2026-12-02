import Theorems.Lem_QSampVerif_IdealSource

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Stabilizer
open scoped Matrix Kronecker ComplexConjugate

def pauliBasis (j : Fin 4) : Matrix Bool Bool ℂ :=
  (![Pauli.I, Pauli.X, Pauli.Y, Pauli.Z] j).mat

private theorem pauliBasis_trace_inner (i j : Fin 4) :
    ((pauliBasis i)ᴴ * pauliBasis j).trace = if i = j then 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliBasis, Pauli.mat, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool, Complex.I_mul_I]

private theorem traceExtracted_kronecker {Q R : Type*} [Fintype Q]
    (A : Matrix Q Q ℂ) (B : Matrix R R ℂ) :
    traceExtracted (A ⊗ₖ B) = A.trace • B := by
  ext i j
  simp [traceExtracted, Matrix.trace, Matrix.diag_apply, Finset.sum_mul]

private theorem traceExtracted_sum {Q R J : Type*} [Fintype Q] [Fintype J]
    (U : J → Matrix (Q × R) (Q × R) ℂ) :
    traceExtracted (∑ j, U j) = ∑ j, traceExtracted (U j) := by
  ext i j
  simp only [traceExtracted, Matrix.of_apply, Matrix.sum_apply]
  exact Finset.sum_comm

/-- Pauli orthogonality gives the exact reduced reference norm for the four operator
coefficients of an arbitrary rectangular one-qubit expansion. -/
theorem pauli_partial_reference {R S : Type*} [Fintype R] [Fintype S]
    (B : Fin 4 → Matrix S R ℂ) :
    let M := ∑ j, pauliBasis j ⊗ₖ B j
    (∑ j, (B j)ᴴ * B j) = (1 / 2 : ℂ) • traceExtracted (Mᴴ * M) := by
  dsimp only
  simp only [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, traceExtracted_sum, traceExtracted_kronecker, pauliBasis_trace_inner]
  have hCoef (i j : Fin 4) :
      (if i = j then (2 : ℂ) else 0) • ((B i)ᴴ * B j) =
        if i = j then (2 : ℂ) • ((B i)ᴴ * B i) else 0 := by
    split_ifs with h
    · rw [h]
    · simp
  simp only [hCoef, Fintype.sum_ite_eq']
  rw [← Finset.smul_sum, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]

private theorem traceExtracted_mul_identity_right {Q R : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype R] (M : Matrix (Q × R) (Q × R) ℂ) (ρ : Matrix R R ℂ) :
    traceExtracted (M * ((1 : Matrix Q Q ℂ) ⊗ₖ ρ)) = traceExtracted M * ρ := by
  ext i j
  simp only [traceExtracted, Matrix.of_apply, Matrix.mul_apply]
  calc
    _ = ∑ q : Q, ∑ r : R, M (q, i) (q, r) * ρ r j := by
      apply Finset.sum_congr rfl
      intro q _
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_eq_single q]
      · simp
      · intro p _ hp
        simp [hp]
      · simp
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_mul]

/-- Summing the four Pauli-coefficient weights equals the weight for the original
map after inserting a maximally mixed measured qubit. -/
theorem pauli_reference_trace {R S : Type*} [Fintype R] [Fintype S]
    (B : Fin 4 → Matrix S R ℂ) (ρ : Matrix R R ℂ) :
    let M := ∑ j, pauliBasis j ⊗ₖ B j
    ∑ j, (B j * ρ * (B j)ᴴ).trace =
      (M * (((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) ⊗ₖ ρ) * Mᴴ).trace := by
  let M := ∑ j, pauliBasis j ⊗ₖ B j
  change ∑ j, (B j * ρ * (B j)ᴴ).trace =
    (M * (((1 / 2 : ℂ) • (1 : Matrix Bool Bool ℂ)) ⊗ₖ ρ) * Mᴴ).trace
  have hRotate (j : Fin 4) : (B j * ρ * (B j)ᴴ).trace = ((B j)ᴴ * B j * ρ).trace :=
    Matrix.trace_mul_cycle ..
  simp only [hRotate, ← Matrix.trace_sum, ← Matrix.sum_mul]
  rw [pauli_partial_reference B, Matrix.smul_kronecker, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul]
  congr 1
  rw [← traceExtracted_mul_identity_right, traceExtracted_trace]
  exact (Matrix.trace_mul_cycle M ((1 : Matrix Bool Bool ℂ) ⊗ₖ ρ) Mᴴ).symm

/-- The transpose on a qubit is the four-term signed Pauli identity used in the
minority orientation correction. The identity holds for all complex matrices. -/
theorem transpose_eq_pauli_conjugations (A : Matrix Bool Bool ℂ) :
    Aᵀ = (1 / 2 : ℂ) • (A + pauliX * A * pauliX - pauliY * A * pauliY + pauliZ * A * pauliZ) := by
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply, pauliX, pauliY, pauliZ, Matrix.diagonal] <;>
    ring_nf <;> simp [pow_two, Complex.I_mul_I] <;> ring

end QSampVerif
