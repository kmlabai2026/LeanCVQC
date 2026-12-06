import Theorems.Lem_QSampVerif_CCZNativeOriginalNodePhysicalTail

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 2200
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Cuts := 14*10
private abbrev Masks (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 Cuts
private abbrev TerminalPad (v : ℕ) :=
  (Fin 14 → Fin 3 → Report v × Report v) × (Fin 14 → UseDiscardedPads (Report v × Report v))

/-- Averaging the original 140-use keys inside the actual physical
node replaces exactly those rounds by their complete outer Pauli and
compatible clear row histories. The last thirteen original replies
and their strict guards remain attached to each component. -/
theorem originalNodePhysicalAfterUse_useAverage {v n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (cap : ℕ) (F : NativePacketPathFields n)
    (hWidth : ∀ k : Fin Cuts,
      nativeUseLayerGroupWidth v k ≤ ((List.ofFn ((originalNodeFieldSuffix F 1).raw k)).take cap).length)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr 0 R) ℂ)
    (ψ : NativeUseLayerRegister v split tr 0 R → ℂ) (s : TerminalPad v)
    (keys : RegisterKeys v 78) (bell : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v) :
    let m := nativeUseLayerGroupWidth v
    let C k := NativeUseLayerRegister v split tr k R
    let A := originalNodeFieldSuffix F 1
    let path := nativeCCZOriginalLayerReadPath cap A π split tr b
    let raw := nativeCCZOriginalLayerRaw v cap A
    let E := nativeCCZOriginalLayerTapeEquiv π split tr b
    let W := nativeUseLayerPrepareAt (Ref := R) v split tr
    let rawAt := nativeUseLayerOriginalRawAt v split tr π raw b
    let acceptAt := nativeUseLayerOriginalAcceptAt v split tr π raw b
    let terminal := nativeUseLayerTerminalPadAt (Ref := R) v split tr π s.1 s.2
    let pad (p : Fin 14 → OriginalUsePads v) := nativeUseLayerOriginalPadMatrix (Ref := R) v split tr π p b
    let Tail := originalNodePhysicalAfterUse π cap F keys bell d
    (Fintype.card (Masks v) : ℂ)⁻¹ • ∑ q : Masks v,
      Tail (nativePacketPhysicalSuffix m path.step path.msg path.raw path.select path.accept 0 Cuts q
        (amplitudeDensity (G *ᵥ (pad (E.symm (q,s)) 0 *ᵥ ψ)))) =
      ∑ q : Masks v,
        let G' := path.fixedDirectPauliOperator (C := C) W 0 Cuts q G * terminal (physicalReadPathEnd 0 Cuts)
        ∑ y : FutureUseOutcomes m rawAt acceptAt 0 Cuts,
          Tail (amplitudeDensity (G' *ᵥ nativeCCZOriginalLiteralClearRow π split tr raw b q y ψ)) := by
  intro m C A path raw E W rawAt acceptAt terminal pad Tail
  have h := nativeCCZOriginalLiteralLayer_density_map π split tr b cap A hWidth G ψ s Tail
  dsimp only at h
  dsimp only [path,raw,E,W,rawAt,acceptAt,terminal,pad,C,m]
  exact h

end QSampVerif.TriorthogonalCCZ
