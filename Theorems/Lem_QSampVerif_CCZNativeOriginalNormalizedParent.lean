import Theorems.Lem_QSampVerif_CCZNativeOriginalFrontierBellRow

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 5900

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical Matrix

private theorem plainMass_nonneg {A : Type*} [Fintype A] (ψ : A → ℂ) : 0 ≤ nativePlainMass ψ :=
  Finset.sum_nonneg fun x _ => sq_nonneg ‖ψ x‖

private theorem plainMass_smul {A : Type*} [Fintype A] (c : ℂ) (ψ : A → ℂ) :
    nativePlainMass (c • ψ) = ‖c‖ ^ 2 * nativePlainMass ψ := by
  simp only [nativePlainMass, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem plainMass_eq_zero {A : Type*} [Fintype A] (ψ : A → ℂ) (h : nativePlainMass ψ = 0) : ψ = 0 := by
  funext x
  have hx : ‖ψ x‖ ^ 2 ≤ nativePlainMass ψ :=
    Finset.single_le_sum (f := fun y => ‖ψ y‖ ^ 2) (fun y _ => sq_nonneg ‖ψ y‖) (Finset.mem_univ x)
  rw [h] at hx
  have hn : ‖ψ x‖ = 0 := by nlinarith
  exact norm_eq_zero.mp hn

/-- The normalized local retained parent. A zero local branch carries
a zero column and receives zero incoming weight. -/
noncomputable def originalNormalizedParent {A : Type*} [Fintype A] (ψ : A → ℂ) : A → ℂ :=
  ((Real.sqrt (nativePlainMass ψ) : ℂ)⁻¹) • ψ

/-- Pull the exact squared norm of an arbitrary retained parent out
of its positive dyad before advancing the original physical frontier. -/
theorem originalNormalizedParent_factor {A : Type*} [Fintype A] (ψ : A → ℂ) :
    let w := nativePlainMass ψ
    let c : ℂ := Real.sqrt w
    ψ = c • originalNormalizedParent ψ ∧
      ‖c‖ ^ 2 = w ∧ nativePlainMass (originalNormalizedParent ψ) ≤ 1 := by
  intro w c
  have hn := plainMass_nonneg ψ
  have hw : ‖c‖ ^ 2 = w := by
    change ‖((Real.sqrt w : ℝ) : ℂ)‖ ^ 2 = w
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hn]
  refine ⟨?_,hw,?_⟩
  · by_cases h : w = 0
    · rw [plainMass_eq_zero ψ h]
      simp [originalNormalizedParent]
    · have hc : c ≠ 0 := by
        intro e
        apply h
        simpa only [e,norm_zero,zero_pow (by decide : 2 ≠ 0)] using hw.symm
      change ψ = c • (c⁻¹ • ψ)
      rw [smul_smul,mul_inv_cancel₀ hc,one_smul]
  · unfold originalNormalizedParent
    rw [plainMass_smul,norm_inv,inv_pow,hw]
    change w⁻¹ * w ≤ 1
    by_cases h : w = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h]

end QSampVerif.TriorthogonalCCZ
