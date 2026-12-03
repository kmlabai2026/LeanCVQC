import Theorems.Lem_QSampVerif_NativeSourceSwitchBudget
import Theorems.Lem_QSampVerif_SourceInstrumentComposition

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 900000

namespace QSampVerif

open QAlgorithms
open scoped Matrix ComplexOrder MatrixOrder

/-- Complex linearity of a finite Kraus family, used before taking the
real trace of a polarized ciphertext comparison. -/
noncomputable def sourceKrausComplex {A B R : Type*} [Fintype A] [Fintype R]
    (K : R → Matrix B A ℂ) : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun := krausApply K
  map_add' X Y := by
    simp only [krausApply,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [krausApply,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum,RingHom.id_apply]

theorem sourceKrausComplex_apply {A B R : Type*} [Fintype A] [Fintype R]
    (K : R → Matrix B A ℂ) (X : Matrix A A ℂ) : sourceKrausComplex K X = krausApply K X := rfl

private theorem polarization_trace_real {A : Type*} [Fintype A] (M ρ : Matrix A A ℂ)
    (hM : M.IsHermitian) (hρ : ρ.IsHermitian) : (M*ρ).trace = ((M*ρ).trace.re : ℂ) := by
  have hTrace : star ((M*ρ).trace) = (M*ρ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hM.eq, hρ.eq, Matrix.trace_mul_comm]
  have hIm := congrArg Complex.im hTrace
  simp only [Complex.star_def,Complex.conj_im] at hIm
  apply Complex.ext
  · simp only [Complex.ofReal_re]
  · rw [Complex.ofReal_im]
    linarith

private theorem polarized_channel_trace_real {A B C D R : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype R]
    (ξ : Matrix A A ℂ) (hξ : ξ.PosSemidef) (M : Matrix D D ℂ) (hM : M.IsHermitian)
    (K L : Matrix B A ℂ) (U V : Matrix D C ℂ) (first second : R → Matrix C B ℂ) (z w : Fin 4) :
    let test := (M * (sourcePolarizedBranch U V w *
      (sourceKrausComplex first - sourceKrausComplex second)
        (sourcePolarizedBranch K L z * ξ * (sourcePolarizedBranch K L z)ᴴ) * (sourcePolarizedBranch U V w)ᴴ)).trace
    test = (test.re : ℂ) := by
  intro test
  let middle := sourcePolarizedBranch K L z * ξ * (sourcePolarizedBranch K L z)ᴴ
  let T := sourcePolarizedBranch U V w
  have hMiddle : middle.PosSemidef := hξ.mul_mul_conjTranspose_same _
  have hOne (op : R → Matrix C B ℂ) : (T * sourceKrausComplex op middle * Tᴴ).PosSemidef := by
    have h : (sourceKrausComplex op middle).PosSemidef := by
      rw [sourceKrausComplex_apply]
      exact Matrix.posSemidef_sum _ fun r _ => hMiddle.mul_mul_conjTranspose_same (op r)
    exact h.mul_mul_conjTranspose_same T
  have hDiff : (T * (sourceKrausComplex first - sourceKrausComplex second) middle * Tᴴ).IsHermitian := by
    simp only [LinearMap.sub_apply,Matrix.mul_sub,Matrix.sub_mul]
    exact (hOne first).1.sub (hOne second).1
  exact polarization_trace_real _ _ hM hDiff

/-- The 16-test switch consumes bounds on real acceptance probabilities.
For two physical Kraus families each diagonal phase test has real trace,
so these give the same `320η` bound on the signed context. -/
theorem sourcePhysicalKrausSwitch_re_abs_le {A B C D R : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype R]
    (ξ : Matrix A A ℂ) (hξ : ξ.PosSemidef) (M : Matrix D D ℂ) (hM : M.IsHermitian)
    (K L : Matrix B A ℂ) (U V : Matrix D C ℂ) (first second : R → Matrix C B ℂ) (η : ℝ)
    (hTest : ∀ z w : Fin 4, |(M * (sourcePolarizedBranch U V w *
      (sourceKrausComplex first - sourceKrausComplex second)
        (sourcePolarizedBranch K L z * ξ * (sourcePolarizedBranch K L z)ᴴ) * (sourcePolarizedBranch U V w)ᴴ)).trace.re| ≤ 20*η) :
    |(M * (U * (sourceKrausComplex first - sourceKrausComplex second) (K * ξ * Lᴴ) * Vᴴ)).trace.re| ≤ 320*η := by
  refine (Complex.abs_re_le_norm _).trans (sourcePhysicalSwitch_norm_le ξ M K L U V _ η ?_)
  intro z w
  let t := (M * (sourcePolarizedBranch U V w *
      (sourceKrausComplex first - sourceKrausComplex second)
        (sourcePolarizedBranch K L z * ξ * (sourcePolarizedBranch K L z)ᴴ) * (sourcePolarizedBranch U V w)ᴴ)).trace
  have ht : t = (t.re : ℂ) := polarized_channel_trace_real ξ hξ M hM K L U V first second z w
  change ‖t‖ ≤ _
  calc
    _ = ‖(t.re : ℂ)‖ := congrArg norm ht
    _ = |t.re| := Complex.norm_real _
    _ ≤ _ := hTest z w

end QSampVerif
