import Theorems.Lem_QSampVerif_CCZNativeOriginalLiteralDensity
import Theorems.Lem_QSampVerif_CCZNativeLayerIdealDensity

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 9100
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation NativeFixedTranscript
open scoped Classical Matrix

attribute [local irreducible] nativeCCZOriginalLayerReadPath nativeCCZOriginalLayerRaw loadedSuffixPlain
  nativeUseClearLayerEncode nativeUseLayerIdealCCZ NativePacketReadPath.fixedDirectPauliOperator

private abbrev Cuts := 14*10
private abbrev Masks (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 Cuts
private abbrev TerminalPad (v : ℕ) :=
  (Fin 14 → Fin 3 → Report v × Report v) × (Fin 14 → UseDiscardedPads (Report v × Report v))

/-- The low-weight component of the actual native fourteen-use layer
acts on the ideal transversal CCZ data with its exact trap-check
coefficient. A single physical ciphertext operator is retained for
each complete literal reply and Pauli history. -/
theorem nativeCCZOriginalLiteralLayer_lowWeight_density {v ambient : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b b₀ : Fin 14 → UseDecodedRecord) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (cap : ℕ) (F : NativePacketPathFields ambient)
    (hWidth : ∀ k : Fin Cuts, nativeUseLayerGroupWidth v k ≤ ((List.ofFn (F.raw k)).take cap).length)
    (G : Matrix (Qubits ambient) (NativeUseLayerRegister v split tracks 0 Ref) ℂ)
    (φ : NativeUseLayerData → Ref → ℂ) (s : TerminalPad v) :
    let m := nativeUseLayerGroupWidth v
    let C := fun k => NativeUseLayerRegister v split tracks k Ref
    let path := nativeCCZOriginalLayerReadPath cap F π split tracks b
    let raw := nativeCCZOriginalLayerRaw v cap F
    let E := nativeCCZOriginalLayerTapeEquiv π split tracks b
    let W := nativeUseLayerPrepareAt (Ref := Ref) v split tracks
    let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tracks π b
    let R := nativeUseLayerOriginalRawAt v split tracks π raw b
    let A := nativeUseLayerOriginalAcceptAt v split tracks π raw b
    let terminal := nativeUseLayerTerminalPadAt (Ref := Ref) v split tracks π s.1 s.2
    let pad (p : Fin 14 → OriginalUsePads v) := nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tracks π p b
    let ψ := nativeUseClearLayerEncode v split tracks b 0 (nativeUseLayerLoadMagic φ)
    let ideal := nativeUseClearLayerEncode v split tracks b₀ Cuts
      (fun x r => nativeUseLayerIdealCCZ φ (nativeUseLayerFinalBits x) r)
    (Fintype.card (Masks v) : ℂ)⁻¹ • (∑ q : Masks v,
      nativePacketPhysicalSuffix m path.step path.msg path.raw path.select path.accept 0 Cuts q
        (amplitudeDensity (G *ᵥ (pad (E.symm (q,s)) 0 *ᵥ ψ)))) =
      ∑ q : Masks v,
        let G' := path.fixedDirectPauliOperator (C := C) W 0 Cuts q G * terminal (physicalReadPathEnd 0 Cuts)
        if nativeUseFirstHighPacket v split (nativeUseLayerTapeTable v q) = none then
          ((nativeUseLayerIdealTapeWeight v π 0 Cuts q * (1/8 : ℝ)^14 : ℝ) : ℂ) • amplitudeDensity (G' *ᵥ ideal)
        else
          ∑ y : FutureUseOutcomes m R A 0 Cuts,
            amplitudeDensity (G' *ᵥ loadedSuffixPlain m C U R A 0 Cuts q y ψ) := by
  intro m C path raw E W U R A terminal pad ψ ideal
  rw [nativeCCZOriginalLiteralLayer_density π split tracks b cap F hWidth G ψ s]
  unfold nativeCCZOriginalLiteralClearRow
  apply Finset.sum_congr rfl
  intro q _
  by_cases hGood : nativeUseFirstHighPacket v split (nativeUseLayerTapeTable v q) = none
  · rw [if_pos hGood]
    let K := path.fixedDirectPauliOperator (C := C) W 0 Cuts q G * terminal (physicalReadPathEnd 0 Cuts)
    change (∑ y : FutureUseOutcomes m R A 0 Cuts,
      amplitudeDensity (K *ᵥ loadedSuffixPlain m C U R A 0 Cuts q y ψ)) =
        ((nativeUseLayerIdealTapeWeight v π 0 Cuts q * (1/8 : ℝ)^14 : ℝ) : ℂ) • amplitudeDensity (K *ᵥ ideal)
    let D (decide : ∀ k, DecidableEq (C k)) := ∑ y : FutureUseOutcomes m R A 0 Cuts,
      amplitudeDensity (K *ᵥ @loadedSuffixPlain m C _ decide U R A 0 Cuts q y ψ)
    let d₀ (k : ℕ) : DecidableEq (C k) := Classical.decEq _
    let d₁ (k : ℕ) : DecidableEq (C k) := by
      change DecidableEq ((∀ i : Fin 14, NativeUseRegister v split tracks (nativeUseLayerStage k i) Unit) × Ref)
      exact instDecidableEqProd
    have he : d₀ = d₁ := Subsingleton.elim _ _
    change D d₁ = _
    rw [← he]
    exact nativeUseLayerLowWeight_idealCCZ_density (Ref := Ref) (Out := Qubits ambient)
      v split tracks π raw b b₀ aux φ q hGood K
  · rw [if_neg hGood]

end QSampVerif.CCZInjection
