import Theorems.Lem_QSampVerif_CCZNativeLayerFutureReplay
import Theorems.Lem_QSampVerif_CCZNativeLayerBareSuffix
import Theorems.Lem_QSampVerif_CCZNativeLayerTapeMass

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 950000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- The complete actual physical under-pad suffix matches on-demand
preparation on all fourteen invocations, at any weight of the given
Fourier history and arbitrary entangled input. -/
theorem nativeUseLayerPlain_futureTensor {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (mask : ∀ j, W v j) (k h : ℕ) (hK : k+h ≤ 14*10)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h)
    (hq : nativeUseLayerTapeFlipMatches v mask k h q)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h)
    (ψ : NativeUseLayerBareRegister v k Ref → ℂ) :
    loadedSuffixPlain (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
      (nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h q y (nativeUseLayerFutureTensor v split tr b k ψ) =
      nativeUseLayerFutureTensor v split tr b (physicalReadPathEnd k h)
        (nativeUseLayerBareSuffix v split tr π raw b mask k h hK y ψ) := by
  let m := nativeUseLayerGroupWidth v
  let V := fun k => NativeUseLayerRegister v split tr k Ref
  let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
  let R := nativeUseLayerOriginalRawAt v split tr π raw b
  let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let j : Fin (14*10) := ⟨k,by omega⟩
    let w : W v k := (y.1 : W v k) + mask k
    let τ := nativeUseLayerBareCorrection v split tr b j *ᵥ
      (measuredWordSlice w *ᵥ (nativeUseLayerBarePrepare v split tr π b j *ᵥ ψ))
    have hU : U k = nativeUseLayerDecodedPrepare (Ref := Ref) v split tr π j b := by
      unfold U nativeUseLayerDecodedPrepareAt
      exact dif_pos j.isLt
    obtain ⟨hr,ht⟩ := hq
    change loadedSuffixPlain m V U R A (k+1) h q.2 y.2
      (measuredWordSlice ((y.1 : W v k)+q.1.1) *ᵥ (U k *ᵥ nativeUseLayerFutureTensor v split tr b k ψ)) =
      nativeUseLayerFutureTensor v split tr b (physicalReadPathEnd (k+1) h)
        (nativeUseLayerBareSuffix v split tr π raw b mask (k+1) h (by omega) y.2 τ)
    rw [hr,hU]
    exact (congrArg (loadedSuffixPlain m V U R A (k+1) h q.2 y.2)
      (nativeUseLayerDecodedStep_futureTensor v split tr π b j ψ w)).trans
      (ih (k+1) (by omega) q.2 ht y.2 τ)

end QSampVerif.CCZInjection
