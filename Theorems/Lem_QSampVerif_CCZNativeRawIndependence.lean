import Theorems.Lem_QSampVerif_CCZNativePlacedTransport

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev WAt (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

private theorem loadedNativeUseRound_raw_independent {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (g : NativeUseGroup)
    (π₁ π₂ : Equiv.Perm (Positions v)) (raw : UseRawRecord v) (b₁ b₂ : UseDecodedRecord) :
    (loadedNativeUseRound (Ref := Ref) (Out := Unit) v split tr π₁ g raw b₁ 0).raw =
      (loadedNativeUseRound (Ref := Ref) (Out := Unit) v split tr π₂ g raw b₂ 0).raw := by
  cases g <;> rfl

private noncomputable instance {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10)) :
    Fintype (NativeUseLayerSpectators v split tr k Ref) := by
  unfold NativeUseLayerSpectators
  infer_instance

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A fixed saved raw report has exactly the same physical word in every
interpretation by the secret permutation or selected strict decoded labels. -/
theorem nativeUseLayerOriginalRawAt_independent (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π₁ π₂ : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (b₁ b₂ : Fin 14 → UseDecodedRecord) :
    nativeUseLayerOriginalRawAt v split tr π₁ raw b₁ = nativeUseLayerOriginalRawAt v split tr π₂ raw b₂ := by
  funext k
  by_cases hk : k < 14*10
  · let j : Fin (14*10) := ⟨k,hk⟩
    have h₁ : nativeUseLayerOriginalRawAt v split tr π₁ raw b₁ k =
        (nativeUseLayerRound (Ref := Unit) v split tr j π₁ raw b₁ 0).raw := by
      unfold nativeUseLayerOriginalRawAt
      exact dif_pos hk
    have h₂ : nativeUseLayerOriginalRawAt v split tr π₂ raw b₂ k =
        (nativeUseLayerRound (Ref := Unit) v split tr j π₂ raw b₂ 0).raw := by
      unfold nativeUseLayerOriginalRawAt
      exact dif_pos hk
    rw [h₁,h₂]
    let s := (nativeUseLayerAddress j).2
    let i := (nativeUseLayerAddress j).1
    let Ref := NativeUseCutSpectators v split tr s (NativeUseLayerSpectators v split tr j Unit)
    let g := nativeUseLayerGroup s
    change (nativeUseLayerWordEquiv v j).symm
        (loadedNativeUseRound (Ref := Ref) (Out := Unit) v split tr π₁ g (raw i) (b₁ i) 0).raw =
      (nativeUseLayerWordEquiv v j).symm
        (loadedNativeUseRound (Ref := Ref) (Out := Unit) v split tr π₂ g (raw i) (b₂ i) 0).raw
    exact congrArg (nativeUseLayerWordEquiv v j).symm
      (loadedNativeUseRound_raw_independent v split tr g π₁ π₂ (raw i) (b₁ i) (b₂ i))
  · unfold nativeUseLayerOriginalRawAt
    rw [dif_neg hk,dif_neg hk]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- The complete outer operator for a fixed physical raw report is shared
across all its decoded refinements and all secret trap permutations. -/
theorem nativeUseLayerOuter_independent {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π₁ π₂ : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (b₁ b₂ : Fin 14 → UseDecodedRecord)
    (M : ∀ k, Matrix (WAt v k × NativeUseLayerRegister v split tr (k+1) Ref)
      (WAt v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (G : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)) :
    let m := nativeUseLayerGroupWidth v
    let V := fun k => NativeUseLayerRegister v split tr k Ref
    let W := nativeUseLayerPrepareAt (Ref := Ref) v split tr
    loadedSuffixOuter m V W M (nativeUseLayerOriginalRawAt v split tr π₁ raw b₁) 0 (14*10) q G =
      loadedSuffixOuter m V W M (nativeUseLayerOriginalRawAt v split tr π₂ raw b₂) 0 (14*10) q G := by
  rw [nativeUseLayerOriginalRawAt_independent v split tr π₁ π₂ raw b₁ b₂]

end QSampVerif.CCZInjection
