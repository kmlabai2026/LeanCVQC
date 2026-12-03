import Theorems.Lem_QSampVerif_CCZNativeLayerIdealDensity
import Theorems.Lem_QSampVerif_CCZNativeFirstHighReplay
import Theorems.Lem_QSampVerif_CCZNativeOriginalReplay

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Classical

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev Paths (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev T := physicalReadPathEnd 0 (14*10)
private abbrev LivePad (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev RetiredPad (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

/-- The actual terminal density summing the compatible hidden raw records
at one complete Fourier history of the physical loaded layer. -/
noncomputable def nativeUseLayerCanonicalHistoryDensity {Ref Out : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (φ : NativeUseLayerData → Ref → ℂ) (q : Paths v)
    (G : Matrix Out (NativeUseLayerRegister v split tr T Ref) ℂ) : Matrix Out Out ℂ :=
  let m := nativeUseLayerGroupWidth v
  let V := fun k => NativeUseLayerRegister v split tr k Ref
  let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
  let R := nativeUseLayerOriginalRawAt v split tr π raw b
  let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
  let ψ := nativeUseClearLayerEncode v split tr b 0 (nativeUseLayerLoadMagic φ)
  ∑ y : FutureUseOutcomes m R A 0 (14*10),
    amplitudeDensity (G *ᵥ loadedSuffixPlain m V U R A 0 (14*10) q y ψ)

set_option maxHeartbeats 850000 in
/-- Group the exact physical density by its first high-weight original
packet. The low-weight class has common normalized ideal parallel-CCZ
evolution with its exact record probability. A high-weight class can
contribute only if the first packet avoids the checked trap. -/
theorem nativeUseLayerCanonicalHistoryDensity_cases {Ref Out : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (b b₀ : Fin 14 → UseDecodedRecord) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (φ : NativeUseLayerData → Ref → ℂ) (q : Paths v)
    (G : Matrix Out (NativeUseLayerRegister v split tr T Ref) ℂ) :
    let H := nativeUseLayerCanonicalHistoryDensity v split tr π raw b φ q G
    let ideal := nativeUseClearLayerEncode v split tr b₀ (14*10)
      (fun x r => nativeUseLayerIdealCCZ φ (nativeUseLayerFinalBits x) r)
    let table := nativeUseLayerTapeTable v q
    H =
      match nativeUseFirstHighPacket v split table with
      | none => ((nativeUseLayerIdealTapeWeight v π 0 (14*10) q * (1/8 : ℝ)^14 : ℝ) : ℂ) •
          amplitudeDensity (G *ᵥ ideal)
      | some j =>
        if (nativeUsePacketSupport v split table j).map π.symm.toEmbedding ⊆ nativeUsePacketUnchecked v split j
        then H else 0 := by
  dsimp only
  cases hClass : nativeUseFirstHighPacket v split (nativeUseLayerTapeTable v q) with
  | none =>
    exact nativeUseLayerLowWeight_idealCCZ_density v split tr π raw b b₀ aux φ q hClass G
  | some j =>
    let survives := (nativeUsePacketSupport v split (nativeUseLayerTapeTable v q) j).map π.symm.toEmbedding ⊆
      nativeUsePacketUnchecked v split j
    let H := nativeUseLayerCanonicalHistoryDensity v split tr π raw b φ q G
    change H = if survives then H else 0
    by_cases hTrap : survives
    · rw [if_pos hTrap]
    · rw [if_neg hTrap]
      dsimp only [H, nativeUseLayerCanonicalHistoryDensity]
      apply Finset.sum_eq_zero
      intro y _
      have hZero := nativeUseLayerPlain_firstHigh_trap_zero v split tr π raw b (nativeUseLayerLoadMagic φ) q j hClass hTrap y
      rw [hZero, Matrix.mulVec_zero]
      ext a b
      simp [amplitudeDensity, Matrix.vecMulVec_apply]

set_option maxHeartbeats 1400000 in
/-- Averaging the actual original private pads of the loaded fourteen-use
circuit yields the ideal low-weight term and only trap-avoiding high-weight
terms. The common outer ciphertext residual uses the same raw reports
for every secret permutation and decoded refinement. -/
theorem nativeUseLayer_originalPads_canonical_cases {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (b b₀ : Fin 14 → UseDecodedRecord) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (M : ∀ k, Matrix (W v k × NativeUseLayerRegister v split tr (k+1) Ref)
      (W v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (G : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ)
    (φ : NativeUseLayerData → Ref → ℂ) :
    let m := nativeUseLayerGroupWidth v
    let V := fun k => NativeUseLayerRegister v split tr k Ref
    let W₀ := nativeUseLayerPrepareAt (Ref := Ref) v split tr
    let R := nativeUseLayerOriginalRawAt v split tr π raw b
    let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
    let ψ := nativeUseClearLayerEncode v split tr b 0 (nativeUseLayerLoadMagic φ)
    let P := fun p => nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b 0
    let ideal := nativeUseClearLayerEncode v split tr b₀ (14*10)
      (fun x r => nativeUseLayerIdealCCZ φ (nativeUseLayerFinalBits x) r)
    let terminal := nativeUseLayerTerminalPadAt (Ref := Ref) v split tr π
    let R₀ := nativeUseLayerOriginalRawAt v split tr (Equiv.refl _) raw b₀
    (Fintype.card (Fin 14 → OriginalUsePads v) : ℂ)⁻¹ •
      (∑ p : Fin 14 → OriginalUsePads v, let key := originalUseSuffixPadEquiv split tr π b p
        physicalLoadedSuffix m V W₀ M R A 0 (14*10) key.2.1 (amplitudeDensity (G *ᵥ (P p *ᵥ ψ)))) =
      ((Fintype.card (LivePad v) : ℂ)⁻¹ * (Fintype.card (RetiredPad v) : ℂ)⁻¹) •
        ∑ l : LivePad v, ∑ d : RetiredPad v, ∑ q : Paths v,
          let G' := loadedSuffixOuter m V W₀ M R₀ 0 (14*10) q G * terminal l d T
          let table := nativeUseLayerTapeTable v q
          match nativeUseFirstHighPacket v split table with
          | none => ((nativeUseLayerIdealTapeWeight v π 0 (14*10) q * (1/8 : ℝ)^14 : ℝ) : ℂ) •
              amplitudeDensity (G' *ᵥ ideal)
          | some j =>
            if (nativeUsePacketSupport v split table j).map π.symm.toEmbedding ⊆ nativeUsePacketUnchecked v split j
            then nativeUseLayerCanonicalHistoryDensity v split tr π raw b φ q G' else 0 := by
  dsimp only
  rw [nativeUseLayer_originalPads_complete_histories]
  apply congrArg (_ • ·)
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro q _
  let m := nativeUseLayerGroupWidth v
  let V := fun k => NativeUseLayerRegister v split tr k Ref
  let W₀ := nativeUseLayerPrepareAt (Ref := Ref) v split tr
  let R₀ := nativeUseLayerOriginalRawAt v split tr (Equiv.refl _) raw b₀
  let T₀ := nativeUseLayerTerminalPadAt (Ref := Ref) v split tr π l d T
  let G' := loadedSuffixOuter m V W₀ M R₀ 0 (14*10) q G * T₀
  have hOuter := nativeUseLayerOuter_independent v split tr π (Equiv.refl _) raw b b₀ M G q
  dsimp only at hOuter
  rw [hOuter]
  simp only [Matrix.mulVec_mulVec]
  exact nativeUseLayerCanonicalHistoryDensity_cases v split tr π raw b b₀ aux φ q G'

end QSampVerif.CCZInjection
