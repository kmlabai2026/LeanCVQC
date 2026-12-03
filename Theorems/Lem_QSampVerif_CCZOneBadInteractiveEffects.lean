import Theorems.Lem_QSampVerif_CCZOneBadInteractiveInjection
import Theorems.Lem_QSampVerif_CCZNativeLayerPrivateReplay

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1600000

namespace QSampVerif.CCZInjection

open TrapCode Distillation TriorthogonalCCZ
open scoped Matrix Classical ComplexOrder

private abbrev N := 14*10
private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev LP (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev DP (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev Masks (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev Permutations (v : ℕ) := Equiv.Perm (Positions v)
private abbrev Unflagged (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) :=
  {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad}
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Permutations v) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N

private noncomputable def padWeight (v : ℕ) : ℝ := (Fintype.card (LP v) : ℝ)⁻¹ * (Fintype.card (DP v) : ℝ)⁻¹

/-- Each complete original ciphertext history retains the verifier's
actual private surviving and retired pads when the flagged magic input
is physical and arbitrary. -/
noncomputable def nativeUseOneBadInjectionPrivateEffect {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype Out]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Permutations v) (raw : Fin 14 → UseRawRecord v) (bad : Fin 14)
    (q : Masks v) (magic : CoordinateTriple v → ℂ)
    (φ : CoordinateTriple v → NativeUseOtherData bad → Ref → ℂ)
    (G : Matrix Out (NativeUseLayerRegister v split tr N Ref) ℂ)
    (observe : (Fin 14 → UseDecodedRecord) → LP v → DP v → Matrix Out Out ℂ → ℝ) : ℝ :=
  ∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tr π raw b,
    let ψ := nativeUseLayerArbitraryLoadedBranch v split tr π raw b q y (nativeUseOneBadBareInput v bad magic φ)
    padWeight v * ∑ l : LP v, ∑ d : DP v,
      observe b l d (amplitudeDensity (G *ᵥ (nativeUseLayerTerminalPadMatrix v split tr π l d *ᵥ ψ)))

private theorem trace_amplitudeDensity {Out : Type*} [Fintype Out] (ψ : Out → ℂ) :
    (amplitudeDensity ψ).trace.re = nativePlainMass ψ := by
  simp only [amplitudeDensity,Matrix.trace_vecMulVec,dotProduct,Complex.re_sum,Pi.star_apply,
    Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re,nativePlainMass]

theorem nativeUseOneBadInjectionPrivateEffect_le_trace {Ref Out : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype Out]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Permutations v) (raw : Fin 14 → UseRawRecord v) (bad : Fin 14)
    (q : Masks v) (magic : CoordinateTriple v → ℂ)
    (φ : CoordinateTriple v → NativeUseOtherData bad → Unit → ℂ) (aux : Ref → ℂ)
    (G : Matrix Out (NativeUseLayerRegister v split tr N Ref) ℂ)
    (observe : (Fin 14 → UseDecodedRecord) → LP v → DP v → Matrix Out Out ℂ → ℝ)
    (hObserve : ∀ b l d ρ, ρ.PosSemidef → observe b l d ρ ≤ ρ.trace.re) :
    nativeUseOneBadInjectionPrivateEffect v split tr π raw bad q magic (fun a d r => aux r * φ a d ()) G observe ≤
      nativeUseOneBadInjectionAcceptedTrace v split tr π raw bad q magic φ aux G := by
  unfold nativeUseOneBadInjectionPrivateEffect nativeUseOneBadInjectionAcceptedTrace
  dsimp only
  apply Finset.sum_le_sum
  intro b _
  apply Finset.sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ padWeight v by unfold padWeight; positivity)
  apply Finset.sum_le_sum
  intro l _
  apply Finset.sum_le_sum
  intro d _
  rw [← trace_amplitudeDensity]
  exact hObserve b l d _ (Matrix.posSemidef_vecMulVec_self_star _)

/-- Summing the literal physical replay over its original raw reports
gives exactly the adaptive ciphertext histories and their private-key
effects, with arbitrary coherent input to the flagged invocation. -/
theorem nativeUseOneBadInjection_literalPrivate_sum_eq {Ref : Type*}
    [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Permutations v) (bad : Fin 14) (magic : CoordinateTriple v → ℂ)
    (φ : CoordinateTriple v → NativeUseOtherData bad → Ref → ℂ)
    (M : ∀ k, (∀ i : Fin k, W v i) → Matrix
      (W v k × NativeUseLayerRegister v split tr (k+1) Ref) (W v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (initial : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ)
    (observe : (Fin 14 → UseRawRecord v) → (Fin 14 → UseDecodedRecord) → LP v → DP v →
      Matrix (NativeUseLayerRegister v split tr N Ref) (NativeUseLayerRegister v split tr N Ref) ℂ →ₗ[ℂ] ℂ) :
    let P := nativeUseLayerPrepareAt (Ref := Ref) v split tr
    let η := nativeUseOneBadBareInput v bad magic φ
    (∑ raw : Fin 14 → UseRawRecord v, ∑ b : Fin 14 → UseDecodedRecord,
      (nativeUseLayerLiteralAcceptedPrivatePhysicalAt v split tr π raw b
        (nativeUseLayerFutureTensor v split tr b 0 η) M initial (observe raw b)).re) =
      ∑ h : NativeUseLayerCompleteOuter v,
        let raw := nativeUseLayerCompleteOuterRaw v h
        let q := nativeUseLayerCompleteOuterMasks v h
        let G := physicalRawOuterOperator (nativeUseLayerGroupWidth v)
          (fun k => NativeUseLayerRegister v split tr k Ref) P M initial N h
        nativeUseOneBadInjectionPrivateEffect v split tr π raw bad q magic φ G
          (fun b l d ρ => (observe raw b l d ρ).re) := by
  dsimp only
  let η := nativeUseOneBadBareInput v bad magic φ
  let E := nativeUseLayerOuterHistoryEquiv v
  let G := fun raw q => nativeUseLayerOuterByRecord v split tr M initial raw q
  let D (raw : Fin 14 → UseRawRecord v) (q : Masks v) :=
    nativeUseOneBadInjectionPrivateEffect v split tr π raw bad q magic φ (G raw q)
      (fun b l d ρ => (observe raw b l d ρ).re)
  let f (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) (l : LP v) (d : DP v)
      (q : Masks v) (y : Outcomes v split tr π raw b) :=
    (observe raw b l d (amplitudeDensity (G raw q *ᵥ (nativeUseLayerTerminalPadMatrix v split tr π l d *ᵥ
      nativeUseLayerArbitraryLoadedBranch v split tr π raw b q y η)))).re
  have hCast : (padWeight v : ℂ) = (Fintype.card (LP v) : ℂ)⁻¹ * (Fintype.card (DP v) : ℂ)⁻¹ := by
    simp only [padWeight,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
  calc
    _ = ∑ raw : Fin 14 → UseRawRecord v, ∑ b : Fin 14 → UseDecodedRecord,
        padWeight v * ∑ l : LP v, ∑ d : DP v, ∑ q : Masks v, ∑ y : Outcomes v split tr π raw b, f raw b l d q y := by
      apply Finset.sum_congr rfl
      intro raw _
      apply Finset.sum_congr rfl
      intro b _
      have h := congrArg Complex.re (nativeUseLayerLiteralAcceptedPrivatePhysicalAt_eq_histories v split tr π
        raw b (nativeUseLayerFutureTensor v split tr b 0 η) M initial (observe raw b))
      dsimp only at h
      rw [← hCast,Complex.re_ofReal_mul] at h
      simp only [Complex.re_sum,← Matrix.mulVec_mulVec] at h
      exact h
    _ = ∑ raw : Fin 14 → UseRawRecord v, ∑ q : Masks v, D raw q := by
      apply Finset.sum_congr rfl
      intro raw _
      unfold D nativeUseOneBadInjectionPrivateEffect
      dsimp only
      simp only [Finset.mul_sum]
      calc
        _ = ∑ b : Fin 14 → UseDecodedRecord, ∑ q : Masks v, ∑ l : LP v, ∑ d : DP v,
          ∑ y : Outcomes v split tr π raw b, padWeight v * f raw b l d q y := by
          apply Finset.sum_congr rfl
          intro b _
          rw [show (∑ l : LP v, ∑ d : DP v, ∑ q : Masks v,
              ∑ y : Outcomes v split tr π raw b, padWeight v * f raw b l d q y) =
              ∑ l : LP v, ∑ q : Masks v, ∑ d : DP v,
                ∑ y : Outcomes v split tr π raw b, padWeight v * f raw b l d q y from
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm),Finset.sum_comm]
        _ = ∑ q : Masks v, ∑ b : Fin 14 → UseDecodedRecord, ∑ l : LP v, ∑ d : DP v,
          ∑ y : Outcomes v split tr π raw b, padWeight v * f raw b l d q y := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro q _
          apply Finset.sum_congr rfl
          intro b _
          change _ = ∑ y : Outcomes v split tr π raw b, ∑ l : LP v, ∑ d : DP v, padWeight v * f raw b l d q y
          rw [show (∑ l : LP v, ∑ d : DP v, ∑ y : Outcomes v split tr π raw b, padWeight v * f raw b l d q y) =
              ∑ l : LP v, ∑ y : Outcomes v split tr π raw b, ∑ d : DP v, padWeight v * f raw b l d q y from
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm),Finset.sum_comm]
    _ = ∑ p : (Fin 14 → UseRawRecord v) × Masks v, D p.1 p.2 :=
      (Fintype.sum_prod_type (fun p : (Fin 14 → UseRawRecord v) × Masks v => D p.1 p.2)).symm
    _ = _ := by
      rw [← E.sum_comp (fun p => D p.1 p.2)]
      apply Finset.sum_congr rfl
      intro h _
      unfold D G nativeUseLayerOuterByRecord
      change nativeUseOneBadInjectionPrivateEffect v split tr π _ bad _ magic φ
        (physicalRawOuterOperator (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
          (nativeUseLayerPrepareAt v split tr) M initial N (E.symm (E h))) _ = _
      rw [E.symm_apply_apply]
      rfl

/-- At a first high unflagged injection cut the complete original
private-key-dependent verifier continuation obeys the 767-cut estimate. -/
theorem nativeUseLayerInteractive_oneBad_firstHighPrivateEffect_le {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (bad : Fin 14)
    (magic : Permutations v → CoordinateTriple v → ℂ)
    (φ : Permutations v → CoordinateTriple v → NativeUseOtherData bad → Unit → ℂ) (aux : Ref → ℂ)
    (hInput : ∀ π, nativePlainMass (nativeUseOneBadBareInput v bad (magic π) (φ π)) ≤ 1)
    (M : ∀ k, (∀ i : Fin k, W v i) → Matrix
      (W v k × NativeUseLayerRegister v split tr (k+1) Ref) (W v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (hM : ∀ k, k < N → ∀ r, IsKrausContraction (M k r))
    (initial : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ)
    (syn : NativeUseLayerCompleteOuter v → SyndromeRegisters (Pad (Positions v)))
    (decoder : NativeUseLayerCompleteOuter v → Fin 11 → Pad (Positions v) × Pad (Positions v))
    (observe : NativeUseLayerCompleteOuter v → Permutations v → (Fin 14 → UseDecodedRecord) → LP v → DP v →
      Matrix (NativeUseLayerRegister v split tr N Ref) (NativeUseLayerRegister v split tr N Ref) ℂ → ℝ)
    (hObserve : ∀ h π b l d ρ, ρ.PosSemidef → observe h π b l d ρ ≤ ρ.trace.re) :
    let G := physicalRawOuterOperator (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
      (nativeUseLayerPrepareAt (Ref := Ref) v split tr) M initial N
    let q := nativeUseLayerCompleteOuterMasks v
    let raw := nativeUseLayerCompleteOuterRaw v
    let bucket h := firstOneBadHighRead v split bad (nativeUseLayerTapeTable v (q h)) (syn h) (decoder h)
    (∑ j : Unflagged split bad, ∑ h : NativeUseLayerCompleteOuter v, (Fintype.card (Permutations v) : ℝ)⁻¹ *
      ∑ π : Permutations v, if bucket h = some (.inl j) then
        nativeUseOneBadInjectionPrivateEffect v split tr π (raw h) bad (q h) (magic π)
          (fun a d r => aux r * φ π a d ()) (G h) (observe h π) else 0) ≤
      767 * (2 / 3 : ℝ) ^ (3 ^ v) * refMass (nativeUseLayerLiveReference v split tr 0 aux) initial := by
  dsimp only
  refine le_trans ?_ (nativeUseLayerInteractive_oneBad_firstHighInjection_le v split tr bad magic φ aux hInput
    M hM initial syn decoder)
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro h _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro π _
  split
  · exact nativeUseOneBadInjectionPrivateEffect_le_trace v split tr π _ bad _ (magic π) (φ π) aux
      _ _ (hObserve h π)
  · exact le_rfl

end QSampVerif.CCZInjection
