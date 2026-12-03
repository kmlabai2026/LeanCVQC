import Theorems.Lem_QSampVerif_CCZNativeLayerAcceptedDensity

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev CodeTape (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev End := physicalReadPathEnd 0 (14*10)

/-- The prescribed first-high-packet bound on the actual physical loaded
branch, composed with any retained postprocessing effects. The supplied
reference budget dominates the complete accepted mass at the prefix.
The checked-trap zero is supplied by the native operator identity. -/
theorem nativeUseLayerPhysical_firstHigh_mass_le {J : ℕ} {R O Ref A : Type*}
    [Fintype R] [Fintype O] [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (aux : UseAuxiliaryPads (Pad (Positions v)))
    (q : R → CodeTape v) (prep : R → Option (Fin J))
    (raw : R → Fin 14 → UseRawRecord v) (b : R → Fin 14 → UseDecodedRecord)
    (φ : R → NativeUseLayerData → Ref → ℂ)
    (G : R → Equiv.Perm (Positions v) → Matrix A (NativeUseLayerRegister v split tr End Ref) ℂ)
    (effect : O → Matrix A A ℂ →ₗ[ℂ] ℂ)
    (μ : ℝ) (budget : Fin (14*59) → R → ℝ)
    (hNonneg : ∀ j r, 0 ≤ budget j r) (hBudget : ∀ j, ∑ r, budget j r ≤ μ)
    (hLive : ∀ j r π, nativeUseContinuationBucket v split (nativeUseLayerTapeTable v (q r)) (prep r) = some (.inr j) →
      (∑ o, (effect o (nativeUseLayerCanonicalHistoryDensity v split tr π (raw r) (b r) (φ r) (q r) (G r π))).re) ≤
        budget j r) :
    let table r := nativeUseLayerTapeTable v (q r)
    let bucket r := nativeUseContinuationBucket v split (table r) (prep r)
    let mass r π o := (effect o (nativeUseLayerCanonicalHistoryDensity v split tr π (raw r) (b r) (φ r) (q r) (G r π))).re
    (∑ j : Fin (14*59), ∑ r, (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Positions v), ∑ o, if bucket r = some (.inr j) then mass r π o else 0) ≤
        (14 * 59) * (2 / 3 : ℝ) ^ (3 ^ v) * μ := by
  dsimp only
  let table r := nativeUseLayerTapeTable v (q r)
  let mass r π o := (effect o (nativeUseLayerCanonicalHistoryDensity v split tr π (raw r) (b r) (φ r) (q r) (G r π))).re
  apply nativeUseContinuation_firstHigh_mass_le v split table prep μ budget hNonneg hBudget mass
  intro j r π hb
  split
  next => exact hLive j r π hb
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
    have hZero : nativeUseLayerCanonicalHistoryDensity v split tr π (raw r) (b r) (φ r) (q r) (G r π) = 0 := by
      exact hCases.trans (if_neg hTrap)
    simp [mass,hZero]

end QSampVerif.CCZInjection
