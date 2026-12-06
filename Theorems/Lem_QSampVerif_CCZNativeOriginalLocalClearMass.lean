import Theorems.Lem_QSampVerif_CCZNativeClearHistoryWeights
import Theorems.Lem_QSampVerif_CCZNativeLayerRefinementWeight
import Theorems.Lem_QSampVerif_CCZNativeClearState

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 4800
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Classical

private theorem originalBranchScale_sq : ‖(branchScale : ℂ)‖ ^ 2 = (1/8 : ℝ) := by
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,branchScale,inv_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8),one_div]

private theorem originalUseClearLower_norm (v : ℕ) (tr : Fin 4 ≃ Bool × Fin 2) :
    (∑ l : RegisterBasis v 6, ‖nativeUseClearLower v tr 3 l‖ ^ 2) = 1 := by
  have h := congrArg Complex.re (nativeUseClearLower_weight v 3 tr)
  simp only [Complex.re_sum,Complex.one_re] at h
  have hEntry (a : ℂ) : (star a * a).re = ‖a‖ ^ 2 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simpa only [hEntry] using h

/-- A low local original invocation, including its actual six lower
packets, spends at most its uniform share of the complete decoder
records for an arbitrary fixed local Fourier history. -/
theorem nativeUseLocalClearMass_le (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (q : NativeUseClearHistory v)
    (hLow : ∀ s : Fin 10, nativeUseGroupLowWeight v (nativeUseLayerGroup s) (q s)) :
    (∑ y : NativeUseCompatibleHistory v π b, ∑ l : RegisterBasis v 6,
      ‖nativeUseClearHistoryFactor v split tr π b q (fun s => (y s).1) 10 *
        (branchScale : ℂ) * nativeUseClearLower v tr 3 l‖ ^ 2) ≤
      (Fintype.card UseDecodedRecord : ℝ)⁻¹ := by
  simp only [norm_mul,mul_pow,← Finset.mul_sum,originalUseClearLower_norm,mul_one,
    ← Finset.sum_mul,originalBranchScale_sq]
  rw [nativeUseClearHistoryFactor_weight v split tr π b q hLow,← nativeUseLocalIdealWeight_eq]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  apply Finset.prod_le_prod
  · intro s _
    split
    · cases nativeUseLayerGroup s <;> simp only [nativeUseGroupIdealWeight] <;> positivity
    · exact le_rfl
  · intro s _
    split
    · exact le_rfl
    · cases nativeUseLayerGroup s <;> simp only [nativeUseGroupIdealWeight] <;> positivity

end QSampVerif.CCZInjection
