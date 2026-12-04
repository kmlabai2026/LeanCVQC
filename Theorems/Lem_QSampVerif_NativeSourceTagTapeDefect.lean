import Theorems.Lem_QSampVerif_NativeSourceTagTapeSchedule
import Theorems.Lem_QSampVerif_IdealSource

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms
open scoped Matrix Kronecker

/-- A designated defect uses its original operation on the live state.
The unused supply coordinate may be traced out without exposing it to
the physical response at this call. -/
noncomputable def nativeTagTapeIgnoreBankKraus {A B T I : Type*}
    [Fintype A] [Fintype T] [DecidableEq A] [DecidableEq T]
    (K : I → Matrix B A ℂ) (w : I × T) : Matrix B (A × T) ℂ :=
  (K w.1 * (selectData w.2 : Matrix A (T × A) ℂ)).submatrix id (Equiv.prodComm A T)

private theorem ignoreBank_changeOrder {A B T : Type*} [Fintype A] [Fintype T]
    (K : Matrix B (T × A) ℂ) (ρ : Matrix A A ℂ) (τ : Matrix T T ℂ) :
    let e := Equiv.prodComm A T
    K.submatrix id e * (ρ ⊗ₖ τ) * (K.submatrix id e)ᴴ = K * (τ ⊗ₖ ρ) * Kᴴ := by
  intro e
  have hSwap : ρ ⊗ₖ τ = (τ ⊗ₖ ρ).submatrix e e := by
    ext ⟨a,b⟩ ⟨c,d⟩
    exact mul_comm _ _
  rw [hSwap, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

/-- On a normalised independent supply this cut is precisely the
unchanged defect operation. It acts on the same arbitrary data and
reference input, including all earlier recorded orientations. -/
theorem nativeTagTapeIgnoreBankKraus_apply {A B T I : Type*}
    [Fintype A] [Fintype T] [Fintype I] [DecidableEq A] [DecidableEq T]
    (K : I → Matrix B A ℂ) (ρ : Matrix A A ℂ) (τ : Matrix T T ℂ) :
    krausApply (nativeTagTapeIgnoreBankKraus K) (ρ ⊗ₖ τ) = τ.trace • krausApply K ρ := by
  have hTrace : traceExtracted (τ ⊗ₖ ρ) = τ.trace • ρ := by
    ext x y
    simp only [traceExtracted, Matrix.of_apply, Matrix.kronecker_apply, Matrix.trace,
      Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  unfold krausApply
  rw [Fintype.sum_prod_type]
  simp only [nativeTagTapeIgnoreBankKraus, ignoreBank_changeOrder]
  have h (i : I) : (∑ j : T, K i * (selectData j : Matrix A (T × A) ℂ) * (τ ⊗ₖ ρ) *
      (K i * (selectData j : Matrix A (T × A) ℂ))ᴴ) =
      K i * traceExtracted (τ ⊗ₖ ρ) * (K i)ᴴ := by
    rw [traceExtracted_kraus, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp only [h, hTrace, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

end QSampVerif.HNTest.NativeLabel
