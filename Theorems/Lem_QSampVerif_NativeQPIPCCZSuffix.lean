import Theorems.Lem_QSampVerif_NativeQPIPAcceptedOutput
import Theorems.Lem_QSampVerif_CCZNativePhysicalContinuationBound

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5400
set_option maxHeartbeats 1500000

namespace QSampVerif.CCZInjection

open TrapCode Distillation QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix MatrixOrder ComplexOrder Classical

private abbrev LayerTape (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev LayerEnd := physicalReadPathEnd 0 (14*10)

/-- A low-weight physical CCZ layer followed by the literal adaptive QPIP
suffix has exactly the ideal parallel-CCZ output, weighted by its original
private record probability. -/
theorem nativeUseLayerAcceptedSuffix_lowWeight {O Ref : Type*} [DecidableEq O] [Fintype Ref] [DecidableEq Ref]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O) (start rounds : ℕ) (history : Transcript)
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (b b₀ : Fin 14 → UseDecodedRecord) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (φ : NativeUseLayerData → Ref → ℂ) (q : LayerTape v)
    (G : Matrix (Qubits P.n) (NativeUseLayerRegister v split tr LayerEnd Ref) ℂ)
    (hGood : nativeUseFirstHighPacket v split (nativeUseLayerTapeTable v q) = none) :
    let T := nativeAcceptedOutput P next output start rounds history
    let ideal := nativeUseClearLayerEncode v split tr b₀ (14*10)
      (fun x r => nativeUseLayerIdealCCZ φ (nativeUseLayerFinalBits x) r)
    T (nativeUseLayerCanonicalHistoryDensity v split tr π raw b φ q G) =
      ((nativeUseLayerIdealTapeWeight v π 0 (14*10) q * (1/8 : ℝ)^14 : ℝ) : ℂ) • T (amplitudeDensity (G *ᵥ ideal)) := by
  have hLayer := nativeUseLayerCanonicalHistoryDensity_cases v split tr π raw b b₀ aux φ q G
  dsimp only at hLayer ⊢
  rw [hGood] at hLayer
  rw [hLayer, map_smul]

/-- The checked-trap exclusion still bounds the literal adaptive QPIP
output when its next-message policy and final decoding depend on the
preceding full raw record and the private permutation. -/
theorem nativeUseLayerAcceptedSuffix_firstHigh_le {J : ℕ} {O R Ref : Type*}
    [Fintype O] [DecidableEq O] [Fintype R] [Fintype Ref] [DecidableEq Ref]
    (P : Prover) (start rounds : ℕ) (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (aux : UseAuxiliaryPads (Pad (Positions v)))
    (next : R → Equiv.Perm (Positions v) → Transcript → Str)
    (output : R → Equiv.Perm (Positions v) → Transcript → Option O)
    (history : R → Equiv.Perm (Positions v) → Transcript)
    (q : R → LayerTape v) (prep : R → Option (Fin J))
    (raw : R → Fin 14 → UseRawRecord v) (b : R → Fin 14 → UseDecodedRecord)
    (φ : R → NativeUseLayerData → Ref → ℂ)
    (G : R → Equiv.Perm (Positions v) → Matrix (Qubits P.n) (NativeUseLayerRegister v split tr LayerEnd Ref) ℂ)
    (μ : ℝ) (budget : Fin (14*59) → R → ℝ) (hNonneg : ∀ j r, 0 ≤ budget j r) (hBudget : ∀ j, ∑ r, budget j r ≤ μ)
    (hLive : ∀ j r π, nativeUseContinuationBucket v split (nativeUseLayerTapeTable v (q r)) (prep r) = some (.inr j) →
      (nativeUseLayerCanonicalHistoryDensity v split tr π (raw r) (b r) (φ r) (q r) (G r π)).trace.re ≤ budget j r) :
    let table r := nativeUseLayerTapeTable v (q r)
    let bucket r := nativeUseContinuationBucket v split (table r) (prep r)
    let mass r π o :=
      let X := nativeUseLayerCanonicalHistoryDensity v split tr π (raw r) (b r) (φ r) (q r) (G r π)
      let T := nativeAcceptedOutput P (next r π) (output r π) start rounds (history r π)
      (T X o).re
    (∑ j : Fin (14*59), ∑ r, (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Positions v), ∑ o, if bucket r = some (.inr j) then mass r π o else 0) ≤
      (14 * 59) * (2 / 3 : ℝ) ^ (3 ^ v) * μ := by
  dsimp only
  let table r := nativeUseLayerTapeTable v (q r)
  let mass r π o :=
    let X := nativeUseLayerCanonicalHistoryDensity v split tr π (raw r) (b r) (φ r) (q r) (G r π)
    let T := nativeAcceptedOutput P (next r π) (output r π) start rounds (history r π)
    (T X o).re
  apply nativeUseContinuation_firstHigh_mass_le v split table prep μ budget hNonneg hBudget mass
  intro j r π hb
  split
  next =>
    let X := nativeUseLayerCanonicalHistoryDensity v split tr π (raw r) (b r) (φ r) (q r) (G r π)
    have hPos : X.PosSemidef := by
      unfold X nativeUseLayerCanonicalHistoryDensity
      exact Matrix.posSemidef_sum _ (fun _ _ => Matrix.posSemidef_vecMulVec_self_star _)
    exact (nativeAcceptedOutput_total_le P (next r π) (output r π) start rounds (history r π) X hPos).trans
      (hLive j r π hb)
  next hTrap =>
    have hFirst : nativeUseFirstHighPacket v split (table r) = some j := by
      cases hPrep : prep r with
      | some p => simp [nativeUseContinuationBucket,hPrep] at hb
      | none => simpa [nativeUseContinuationBucket,hPrep] using hb
    have hCases := nativeUseLayerCanonicalHistoryDensity_cases v split tr π (raw r) (b r) (b r)
      aux (φ r) (q r) (G r π)
    change ¬ (nativeUsePacketSupport v split (table r) j).map π.symm.toEmbedding ⊆ _ at hTrap
    dsimp only at hCases
    change nativeUseLayerCanonicalHistoryDensity v split tr π (raw r) (b r) (φ r) (q r) (G r π) =
      match nativeUseFirstHighPacket v split (table r) with
      | none => _
      | some i => if (nativeUsePacketSupport v split (table r) i).map π.symm.toEmbedding ⊆
          nativeUsePacketUnchecked v split i
        then nativeUseLayerCanonicalHistoryDensity v split tr π (raw r) (b r) (φ r) (q r) (G r π) else 0 at hCases
    rw [hFirst] at hCases
    have hZero : nativeUseLayerCanonicalHistoryDensity v split tr π (raw r) (b r) (φ r) (q r) (G r π) = 0 :=
      hCases.trans (if_neg hTrap)
    simp [mass, hZero]

end QSampVerif.CCZInjection
