import Theorems.Lem_QSampVerif_CCZNativeLayerSuffixFuture
import Theorems.Lem_QSampVerif_CCZNativeLayerTerminalMass
import Theorems.Lem_QSampVerif_CCZNativeLayerCCZ

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Classical

private abbrev T := physicalReadPathEnd 0 (14*10)

private theorem futureTensor_end_mass {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    {k : ℕ} (h : k = 14*10) (φ : NativeUseLayerBareRegister v k Ref → ℂ) :
    nativePlainMass (nativeUseLayerFutureTensor v split tr b k φ) = nativePlainMass φ := by
  subst k
  exact nativeUseLayerFutureTensor_finished_mass v split tr b φ

/-- For any Fourier tape, the original loaded fourteen-use physical
controller summed over every compatible accepted record and strict
decoded refinement has mass at most the incoming live state. -/
theorem nativeUseLayerPhysical_loadedMass_le {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10))
    (φ : NativeUseLayerBareRegister v 0 Ref → ℂ) :
    let m := nativeUseLayerGroupWidth v
    let V := fun k => NativeUseLayerRegister v split tr k Ref
    (∑ b : Fin 14 → UseDecodedRecord,
      let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
      let R := nativeUseLayerOriginalRawAt v split tr π raw b
      let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
      ∑ y : FutureUseOutcomes m R A 0 (14*10), nativePlainMass
        (loadedSuffixPlain m V U R A 0 (14*10) q y (nativeUseLayerFutureTensor v split tr b 0 φ))) ≤
      nativePlainMass φ := by
  dsimp only
  let mask := nativeUseLayerTapeMask v q
  have hMask : nativeUseLayerTapeFlipMatches v mask 0 (14*10) q := nativeUseLayerTapeMask_matches v q
  let E : T = 14*10 := (physicalReadPathEnd_eq_add 0 (14*10)).trans (Nat.zero_add _)
  simp only [nativeUseLayerPlain_futureTensor v split tr π raw _ mask 0 (14*10) (by decide) q hMask,
    futureTensor_end_mass v split tr _ E]
  exact nativeUseLayerBareSuffix_total_le v split tr π raw mask (fun _ => nativePlainMass) (fun _ _ => le_rfl) φ

/-- The physical all-refinement bound applies directly to the canonical
encoded input and its literal fourteen preloaded magic-state resources. -/
theorem nativeUseLayerPhysical_canonicalMass_le {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10))
    (φ : NativeUseLayerData → Ref → ℂ) :
    let m := nativeUseLayerGroupWidth v
    let V := fun k => NativeUseLayerRegister v split tr k Ref
    (∑ b : Fin 14 → UseDecodedRecord,
      let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
      let R := nativeUseLayerOriginalRawAt v split tr π raw b
      let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
      ∑ y : FutureUseOutcomes m R A 0 (14*10), nativePlainMass
        (loadedSuffixPlain m V U R A 0 (14*10) q y (nativeUseClearLayerEncode v split tr b 0 (nativeUseLayerLoadMagic φ)))) ≤
      nativePlainMass (nativeUseLayerBareEncode v tr 0 (nativeUseLayerLoadMagic φ)) := by
  simp only [nativeUseClearLayerEncode_futureTensor]
  exact nativeUseLayerPhysical_loadedMass_le v split tr π raw q _

end QSampVerif.CCZInjection
