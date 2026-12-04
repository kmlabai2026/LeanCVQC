import Theorems.Lem_QSampVerif_NativeSourceLowMomentRounding
import Theorems.Lem_QSampVerif_NativeSourceSignedMinorityBound

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms
open scoped Classical BigOperators

/-- Linear expectation over the original nontag setup followed by the
exact independent private tag axes. -/
noncomputable def nativeSourceExactTagSetupLinear (bits rounds : ℕ) :
    ((Fin rounds → NativeSourceSetupWithoutTags bits) → (Fin rounds → Fin 8 → Axis) → ℝ) →ₗ[ℝ] ℝ :=
  let B := Fin rounds → NativeSourceSetupWithoutTags bits
  let A := Fin rounds → Fin 8 → Axis
  (Fintype.card B : ℝ)⁻¹ • ∑ b : B,
    (∑ a : A, (∏ i, sourceDiagnosticExactLaw (a i)) • (LinearMap.proj a : (A → ℝ) →ₗ[ℝ] ℝ)).comp (LinearMap.proj b)

theorem nativeSourceExactTagSetupLinear_apply (bits rounds : ℕ)
    (F : (Fin rounds → NativeSourceSetupWithoutTags bits) → (Fin rounds → Fin 8 → Axis) → ℝ) :
    nativeSourceExactTagSetupLinear bits rounds F =
      (Fintype.card (Fin rounds → NativeSourceSetupWithoutTags bits) : ℝ)⁻¹ *
        ∑ b : Fin rounds → NativeSourceSetupWithoutTags bits, ∑ a : Fin rounds → Fin 8 → Axis,
          (∏ i, sourceDiagnosticExactLaw (a i)) * F b a := by
  simp only [nativeSourceExactTagSetupLinear,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply,
    LinearMap.proj_apply,smul_eq_mul]

/-- Averaging over the remaining original setup preserves the physical
minority split and its relative comparison to both positive endpoints. -/
theorem nativeSourceLowSetupPartition (bits rounds : ℕ)
    (signed left right : (Fin rounds → NativeSourceSetupWithoutTags bits) → (Fin rounds → Fin 8 → Axis) → ℝ)
    (minority consistent : (Fin rounds → NativeSourceSetupWithoutTags bits) → ℝ)
    (loss : ℝ) (hLoss : 0 ≤ loss) :
    let B := Fin rounds → NativeSourceSetupWithoutTags bits
    let A := Fin rounds → Fin 8 → Axis
    let avg (F : B → A → ℝ) (b : B) := ∑ a : A, (∏ i, sourceDiagnosticExactLaw (a i)) * F b a
    (∀ b, avg signed b = minority b+consistent b) →
    (∀ b, 0 ≤ avg left b) → (∀ b, 0 ≤ avg right b) →
    (∀ b, |minority b| ≤ loss * Real.sqrt (avg left b) * Real.sqrt (avg right b)) →
    let w := (Fintype.card B : ℝ)⁻¹
    nativeSourceExactTagSetupLinear bits rounds signed = (w*∑ b : B, minority b)+(w*∑ b : B, consistent b) ∧
      0 ≤ nativeSourceExactTagSetupLinear bits rounds left ∧
      0 ≤ nativeSourceExactTagSetupLinear bits rounds right ∧
      |w*∑ b : B, minority b| ≤ loss * Real.sqrt (nativeSourceExactTagSetupLinear bits rounds left) *
        Real.sqrt (nativeSourceExactTagSetupLinear bits rounds right) := by
  intro B A avg hSplit hLeft hRight hMinority w
  have hw : 0 ≤ w := by unfold w; positivity
  have hAverage (F : B → A → ℝ) : nativeSourceExactTagSetupLinear bits rounds F = w*∑ b : B, avg F b :=
    nativeSourceExactTagSetupLinear_apply bits rounds F
  refine ⟨?_,?_,?_,?_⟩
  · rw [hAverage]
    simp only [hSplit,Finset.sum_add_distrib,mul_add]
  · rw [hAverage]
    exact mul_nonneg hw (Finset.sum_nonneg fun b _ => hLeft b)
  · rw [hAverage]
    exact mul_nonneg hw (Finset.sum_nonneg fun b _ => hRight b)
  · simp only [hAverage,Finset.mul_sum]
    exact nativeSourceWeightedSignedBound Finset.univ (fun _ => w) (avg left) (avg right) minority loss hLoss
      (fun _ => hw) hLeft hRight (fun b _ => hMinority b)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
