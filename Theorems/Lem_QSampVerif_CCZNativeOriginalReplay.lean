import Theorems.Lem_QSampVerif_CCZNativePlacedTransport

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev WordAt (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev RetainedPads (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev RetiredPads (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Exact averaging of the original encrypted pads for the complete
fourteen-injection physical use layer, at a fixed original raw report and
its decoded refinement. Each ciphertext action acts on the entire live system. -/
theorem nativeUseLayer_originalPads_twirled {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (M : ∀ k, Matrix (WordAt v k × NativeUseLayerRegister v split tr (k+1) Ref)
      (WordAt v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (G : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ)
    (ψ : NativeUseLayerRegister v split tr 0 Ref → ℂ) :
    let m := nativeUseLayerGroupWidth v
    let V := fun k => NativeUseLayerRegister v split tr k Ref
    let W := nativeUseLayerPrepareAt (Ref := Ref) v split tr
    let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
    let R := nativeUseLayerOriginalRawAt v split tr π raw b
    let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
    let P := fun p => nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b 0
    let terminal := nativeUseLayerTerminalPadAt (Ref := Ref) v split tr π
    (Fintype.card (Fin 14 → OriginalUsePads v) : ℂ)⁻¹ •
      (∑ p : Fin 14 → OriginalUsePads v, let q := originalUseSuffixPadEquiv split tr π b p
        physicalLoadedSuffix m V W M R A 0 (14*10) q.2.1
          (amplitudeDensity (G *ᵥ (P p *ᵥ ψ)))) =
      ((Fintype.card (RetainedPads v) : ℂ)⁻¹ * (Fintype.card (RetiredPads v) : ℂ)⁻¹) •
        (∑ l : RetainedPads v, ∑ d : RetiredPads v,
          twirledLoadedSuffix m V W U M R A (terminal l d) 0 (14*10) G ψ) := by
  let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
  let terminal := nativeUseLayerTerminalPadAt (Ref := Ref) v split tr π
  let seed (p : Fin 14 → OriginalUsePads v) :=
    nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b 0 *ᵥ ψ
  let phase (p : Fin 14 → OriginalUsePads v) :=
    Classical.choose (nativeUseLayer_initialPad_exact v split tr π b p ψ)
  exact nativeUseLayer_originalPads_backward split tr π raw b U M terminal G ψ seed phase
    (fun p => Classical.choose_spec (nativeUseLayer_initialPad_exact v split tr π b p ψ))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Exact sum of full physical Pauli histories. Within a fixed original
raw report and outer label, one ciphertext residual acts on every compatible
under-pad branch of the native fourteen-injection layer. -/
theorem nativeUseLayer_originalPads_complete_histories {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (M : ∀ k, Matrix (WordAt v k × NativeUseLayerRegister v split tr (k+1) Ref)
      (WordAt v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (G : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ)
    (ψ : NativeUseLayerRegister v split tr 0 Ref → ℂ) :
    let m := nativeUseLayerGroupWidth v
    let V := fun k => NativeUseLayerRegister v split tr k Ref
    let W := nativeUseLayerPrepareAt (Ref := Ref) v split tr
    let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
    let R := nativeUseLayerOriginalRawAt v split tr π raw b
    let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
    let P := fun p => nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b 0
    let terminal := nativeUseLayerTerminalPadAt (Ref := Ref) v split tr π
    (Fintype.card (Fin 14 → OriginalUsePads v) : ℂ)⁻¹ •
      (∑ p : Fin 14 → OriginalUsePads v, let q := originalUseSuffixPadEquiv split tr π b p
        physicalLoadedSuffix m V W M R A 0 (14*10) q.2.1
          (amplitudeDensity (G *ᵥ (P p *ᵥ ψ)))) =
      ((Fintype.card (RetainedPads v) : ℂ)⁻¹ * (Fintype.card (RetiredPads v) : ℂ)⁻¹) •
        (∑ l : RetainedPads v, ∑ d : RetiredPads v,
          ∑ q : FutureUseMasks m 0 (14*10), ∑ y : FutureUseOutcomes m R A 0 (14*10),
            amplitudeDensity (loadedSuffixOuter m V W M R 0 (14*10) q G *ᵥ
              (terminal l d (physicalReadPathEnd 0 (14*10)) *ᵥ
                loadedSuffixPlain m V U R A 0 (14*10) q y ψ))) := by
  dsimp only
  rw [nativeUseLayer_originalPads_twirled v split tr π raw b M G ψ]
  simp_rw [twirledLoadedSuffix_complete_histories]

end QSampVerif.CCZInjection
