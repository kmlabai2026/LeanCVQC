import Theorems.Lem_QSampVerif_CCZNativeLayerInteractiveEffects

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 850000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical ComplexOrder

private abbrev N := 14*10
private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev LP (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev DP (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev Masks (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N

/-- Terminal effects may read the verifier's actual decoded label and
surviving/retired pad keys. This is the accepted mass before those
private records are discarded. -/
noncomputable def nativeUseLayerAcceptedPrivateEffect {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (q : Masks v) (η : NativeUseLayerData → ℂ) (aux : Ref → ℂ)
    (G : Matrix Out (NativeUseLayerRegister v split tr N Ref) ℂ)
    (observe : (Fin 14 → UseDecodedRecord) → LP v → DP v → Matrix Out Out ℂ → ℝ) : ℝ :=
  ∑ b : Fin 14 → UseDecodedRecord,
    ((Fintype.card (LP v) : ℝ)⁻¹ * (Fintype.card (DP v) : ℝ)⁻¹) *
      ∑ l : LP v, ∑ d : DP v, observe b l d
        (nativeUseLayerCanonicalHistoryDensity v split tr π raw b (fun a r => aux r * η a) q
          (G * nativeUseLayerTerminalPadMatrix v split tr π l d))

private theorem canonical_density_positive {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype Out]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (φ : NativeUseLayerData → Ref → ℂ) (q : Masks v)
    (G : Matrix Out (NativeUseLayerRegister v split tr N Ref) ℂ) :
    (nativeUseLayerCanonicalHistoryDensity v split tr π raw b φ q G).PosSemidef := by
  unfold nativeUseLayerCanonicalHistoryDensity
  dsimp only
  exact Matrix.posSemidef_sum _ (fun _ _ => Matrix.posSemidef_vecMulVec_self_star _)

/-- A permitted terminal continuation can choose effects using every
private record and still costs at most the same reference mass. -/
theorem nativeUseLayerAcceptedPrivateEffect_le_trace {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype Out]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (q : Masks v) (η : NativeUseLayerData → ℂ) (aux : Ref → ℂ)
    (G : Matrix Out (NativeUseLayerRegister v split tr N Ref) ℂ)
    (observe : (Fin 14 → UseDecodedRecord) → LP v → DP v → Matrix Out Out ℂ → ℝ)
    (hObserve : ∀ b l d ρ, ρ.PosSemidef → observe b l d ρ ≤ ρ.trace.re) :
    nativeUseLayerAcceptedPrivateEffect v split tr π raw q η aux G observe ≤
      nativeUseLayerAcceptedTrace v split tr π raw q η aux G := by
  rw [← nativeUseLayerCompleteAcceptedDensity_trace]
  unfold nativeUseLayerAcceptedPrivateEffect nativeUseLayerCompleteAcceptedDensity
  simp only [Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_le_sum
  intro b _
  let c := (Fintype.card (LP v) : ℝ)⁻¹ * (Fintype.card (DP v) : ℝ)⁻¹
  have hC : 0 ≤ c := by unfold c; positivity
  have hCast : (c : ℂ) = (Fintype.card (LP v) : ℂ)⁻¹ * (Fintype.card (DP v) : ℂ)⁻¹ := by
    simp only [c,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [← hCast,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
  simp only [Matrix.trace_sum,Complex.re_sum]
  apply mul_le_mul_of_nonneg_left _ hC
  apply Finset.sum_le_sum
  intro l _
  apply Finset.sum_le_sum
  intro d _
  exact hObserve b l d _ (canonical_density_positive v split tr π raw b (fun a r => aux r * η a) q _)

/-- The high-weight bound holds after any actual terminal verifier
continuation keyed by the public transcript, decoded labels, physical
retained-pad keys, and private trap permutation. -/
theorem nativeUseLayerInteractive_firstHigh_privateEffect_le {J : ℕ} {Ref : Type*}
    [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (η : NativeUseLayerData → ℂ) (hη : ∑ a, ‖η a‖ ^ 2 ≤ 1) (aux : Ref → ℂ)
    (M : ∀ k, (∀ i : Fin k, W v i) → Matrix
      (W v k × NativeUseLayerRegister v split tr (k+1) Ref) (W v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (hM : ∀ k, k < N → ∀ r, IsKrausContraction (M k r))
    (initial : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ)
    (prep : NativeUseLayerCompleteOuter v → Option (Fin J))
    (observe : NativeUseLayerCompleteOuter v → Equiv.Perm (Positions v) → (Fin 14 → UseDecodedRecord) →
      LP v → DP v → Matrix (NativeUseLayerRegister v split tr N Ref) (NativeUseLayerRegister v split tr N Ref) ℂ → ℝ)
    (hObserve : ∀ h π b l d ρ, ρ.PosSemidef → observe h π b l d ρ ≤ ρ.trace.re) :
    let m := nativeUseLayerGroupWidth v
    let V := fun k => NativeUseLayerRegister v split tr k Ref
    let P := nativeUseLayerPrepareAt (Ref := Ref) v split tr
    let G h := physicalRawOuterOperator m V P M initial N h
    let q := nativeUseLayerCompleteOuterMasks v
    let raw := nativeUseLayerCompleteOuterRaw v
    let bucket h := nativeUseContinuationBucket v split (nativeUseLayerTapeTable v (q h)) (prep h)
    (∑ j : Fin (14*59), ∑ h : NativeUseLayerCompleteOuter v,
      (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ * ∑ π : Equiv.Perm (Positions v),
        if bucket h = some (.inr j) then nativeUseLayerAcceptedPrivateEffect v split tr π (raw h) (q h)
          η aux (G h) (observe h π) else 0) ≤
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
  · exact nativeUseLayerAcceptedPrivateEffect_le_trace v split tr π _ _ η aux _ _ (hObserve h π)
  · exact le_rfl

end QSampVerif.CCZInjection
