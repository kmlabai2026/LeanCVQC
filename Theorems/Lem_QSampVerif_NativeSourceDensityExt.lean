import Theorems.Lem_QSampVerif_NativeSourceLocalCallDensity
import Mathlib.Data.Matrix.Basis

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

theorem nativeRecordedDensity_ext_dyads {Log Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (n : ℕ) (A B : (Log →₀ Matrix (Qubits n) (Qubits n) ℂ) →ₗ[ℝ] Y)
    (h : ∀ history (ψ φ : QState n), A (Finsupp.single history (Matrix.vecMulVec ψ (star φ))) =
      B (Finsupp.single history (Matrix.vecMulVec ψ (star φ)))) : A = B := by
  apply Finsupp.lhom_ext
  intro history ρ
  change A (Finsupp.lsingle (R := ℝ) history ρ) = B (Finsupp.lsingle (R := ℝ) history ρ)
  rw [Matrix.matrix_eq_sum_single ρ]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  let ψ : QState n := Pi.single a (ρ a b)
  let φ : QState n := Pi.single b 1
  have hM : Matrix.vecMulVec ψ (star φ) = Matrix.single a b (ρ a b) := by
    ext i j
    by_cases hi : a = i <;> by_cases hj : b = j <;>
      simp [ψ,φ,Matrix.vecMulVec_apply,hi,hj,eq_comm]
  rw [← hM]
  exact h history ψ φ

theorem NativeSourceLocalCall.publicDensityStep_cross {before after tape : ℕ} {Log R : Type*} [Fintype R]
    (T : NativeSourceLocalCall before after tape) (e : R ≃ T.Report)
    (write : Log → T.Report → Log) (history : Log) (ψ φ : QState before) :
    T.publicDensityStep write (Finsupp.single history (Matrix.vecMulVec ψ (star φ))) =
      ∑ r : R, Finsupp.single (write history (e r))
        (Matrix.vecMulVec (T.ket (e r) ψ) (star (T.ket (e r) φ))) := by
  let _ := T.finiteReport
  rw [NativeSourceLocalCall.publicDensityStep,Finsupp.lsum_single]
  simp only [LinearMap.sum_apply,LinearMap.comp_apply,Finsupp.lsingle_apply]
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro r _
  let M := (T.ketLinear (e r)).toMatrix'
  have hM (x : QState before) : M *ᵥ x = T.ket (e r) x := by
    rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
    rfl
  change Finsupp.single _ (M * Matrix.vecMulVec ψ (star φ) * Mᴴ) = _
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,hM ψ,hM φ]

end QSampVerif.HNTest.NativeLabel
