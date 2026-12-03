import Theorems.Lem_QSampVerif_CCZNativeLayerInteractiveHigh
import Theorems.Lem_QSampVerif_CCZNativeLayerAcceptedEffect

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 750000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical ComplexOrder

private abbrev N := 14*10
private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- Any trace-nonincreasing accepted continuation of the real adaptive
fourteen-use physical layer inherits its original first-high trap bound.
Terminal output effects may depend on the original transcript and the
verifier's private permutation. -/
theorem nativeUseLayerInteractive_firstHigh_effect_le {J : ℕ} {Ref O : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype O]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (η : NativeUseLayerData → ℂ) (hη : ∑ a, ‖η a‖ ^ 2 ≤ 1) (aux : Ref → ℂ)
    (M : ∀ k, (∀ i : Fin k, W v i) → Matrix
      (W v k × NativeUseLayerRegister v split tr (k+1) Ref) (W v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (hM : ∀ k, k < N → ∀ r, IsKrausContraction (M k r))
    (initial : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ)
    (prep : NativeUseLayerCompleteOuter v → Option (Fin J))
    (effect : NativeUseLayerCompleteOuter v → Equiv.Perm (Positions v) → O →
      Matrix (NativeUseLayerRegister v split tr N Ref) (NativeUseLayerRegister v split tr N Ref) ℂ →ₗ[ℂ] ℂ)
    (hEffect : ∀ h π ρ, ρ.PosSemidef → (∑ o, (effect h π o ρ).re) ≤ ρ.trace.re) :
    let m := nativeUseLayerGroupWidth v
    let V := fun k => NativeUseLayerRegister v split tr k Ref
    let P := nativeUseLayerPrepareAt (Ref := Ref) v split tr
    let G h := physicalRawOuterOperator m V P M initial N h
    let q := nativeUseLayerCompleteOuterMasks v
    let raw := nativeUseLayerCompleteOuterRaw v
    let bucket h := nativeUseContinuationBucket v split (nativeUseLayerTapeTable v (q h)) (prep h)
    (∑ j : Fin (14*59), ∑ h : NativeUseLayerCompleteOuter v,
      (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ * ∑ π : Equiv.Perm (Positions v),
        if bucket h = some (.inr j) then ∑ o, (effect h π o
          (nativeUseLayerCompleteAcceptedDensity v split tr π (raw h) (q h) η aux (G h))).re else 0) ≤
    (14 * 59) * (2 / 3 : ℝ) ^ (3 ^ v) * refMass (nativeUseLayerLiveReference v split tr 0 aux) initial := by
  dsimp only
  refine le_trans ?_ (nativeUseLayerInteractive_firstHigh_le v split tr η hη aux M hM initial prep)
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro h _
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply Finset.sum_le_sum
  intro π _
  split
  · rw [← nativeUseLayerCompleteAcceptedDensity_trace]
    exact hEffect _ _ _ (nativeUseLayerCompleteAcceptedDensity_pos v split tr π _ _ η aux _)
  · exact le_rfl

end QSampVerif.CCZInjection
