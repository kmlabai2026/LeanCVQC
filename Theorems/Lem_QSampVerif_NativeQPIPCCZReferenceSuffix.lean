import Theorems.Lem_QSampVerif_NativeQPIPAcceptedOutput
import Theorems.Lem_QSampVerif_CCZNativeLayerInteractiveEffects

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5400
set_option maxHeartbeats 1500000

namespace QSampVerif.CCZInjection

open TrapCode Distillation QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix MatrixOrder ComplexOrder Classical

private abbrev T := 14*10
private abbrev Live (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev Dead (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev Masks (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 T
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 T

private theorem trace_amplitudeDensity_nativePlainMass {A : Type*} [Fintype A] (u : A → ℂ) :
    (amplitudeDensity u).trace.re = nativePlainMass u := by
  simp only [amplitudeDensity, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.re_sum,Complex.ofReal_re,nativePlainMass]

/-- The actual high-weight output through any adaptive verifier continuation
uses the collective ciphertext reference budget of the physical CCZ layer.
The continuation may depend on every original terminal pad and strict
read refinement. -/
theorem nativeUseLayerAcceptedSuffix_reference_firstHigh_le {J : ℕ} {H Ref O : Type*}
    [Fintype H] [Fintype Ref] [DecidableEq Ref] [Fintype O] [DecidableEq O]
    (P : Prover) (start rounds : ℕ)
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (raw : H → Fin 14 → UseRawRecord v) (q : H → Masks v) (prep : H → Option (Fin J))
    (η : H → NativeUseLayerData → ℂ) (aux : H → Ref → ℂ)
    (G : H → Matrix (Qubits P.n) (NativeUseLayerRegister v split tr T Ref) ℂ)
    (next : (r : H) → (π : Equiv.Perm (Positions v)) → (b : Fin 14 → UseDecodedRecord) →
      Outcomes v split tr π (raw r) b → Live v → Dead v → Transcript → Str)
    (output : (r : H) → (π : Equiv.Perm (Positions v)) → (b : Fin 14 → UseDecodedRecord) →
      Outcomes v split tr π (raw r) b → Live v → Dead v → Transcript → Option O)
    (history : (r : H) → (π : Equiv.Perm (Positions v)) → (b : Fin 14 → UseDecodedRecord) →
      Outcomes v split tr π (raw r) b → Live v → Dead v → Transcript)
    (hInput : ∀ r, ∑ a, ‖η r a‖ ^ 2 ≤ 1)
    (μ : ℝ) (hBudget : (∑ r, refMass (nativeUseLayerTerminalReference v split tr (aux r)) (G r)) ≤ μ) :
    let table r := nativeUseLayerTapeTable v (q r)
    let bucket r := nativeUseContinuationBucket v split (table r) (prep r)
    let nMass (r : H) (π : Equiv.Perm (Positions v)) :=
      ∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tr π (raw r) b,
        let ψ := nativeUseLayerCanonicalBranch v split tr π (raw r) b (q r) y (fun a s => aux r s * η r a)
        ((Fintype.card (Live v) : ℝ)⁻¹ * (Fintype.card (Dead v) : ℝ)⁻¹) *
          ∑ l : Live v, ∑ d : Dead v, ∑ o,
            let ρ := amplitudeDensity (G r *ᵥ (nativeUseLayerTerminalPadMatrix v split tr π l d *ᵥ ψ))
            (nativeAcceptedOutput P (next r π b y l d) (output r π b y l d) start rounds (history r π b y l d) ρ o).re
    (∑ j : Fin (14*59), ∑ r, (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Positions v), if bucket r = some (.inr j) then nMass r π else 0) ≤
      (14 * 59) * (2 / 3 : ℝ) ^ (3 ^ v) * μ := by
  intro table bucket nMass
  have hMass (r : H) (π : Equiv.Perm (Positions v)) :
      nMass r π ≤ nativeUseLayerAcceptedTrace v split tr π (raw r) (q r) (η r) (aux r) (G r) := by
    unfold nMass nativeUseLayerAcceptedTrace
    apply Finset.sum_le_sum
    intro b _
    apply Finset.sum_le_sum
    intro y _
    dsimp only
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro l _
    apply Finset.sum_le_sum
    intro d _
    let ψ := nativeUseLayerCanonicalBranch v split tr π (raw r) b (q r) y (fun a s => aux r s * η r a)
    let z := G r *ᵥ (nativeUseLayerTerminalPadMatrix v split tr π l d *ᵥ ψ)
    have hPos : (amplitudeDensity z).PosSemidef := Matrix.posSemidef_vecMulVec_self_star z
    exact (nativeAcceptedOutput_total_le P _ _ start rounds (history r π b y l d) _ hPos).trans_eq
      (trace_amplitudeDensity_nativePlainMass z)
  apply le_trans _ (nativeUseLayerAcceptedTrace_firstHigh_le v split tr raw q prep η aux G hInput μ hBudget)
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro r _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro π _
  split_ifs
  · exact hMass r π
  · exact le_rfl

private abbrev LayerWord (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

private noncomputable def placedNativeAcceptedOutput {A O : Type*} [Fintype A] [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O) (start rounds : ℕ)
    (history : Transcript) (place : Matrix (Qubits P.n) A ℂ) (o : O) : Matrix A A ℂ →ₗ[ℂ] ℂ where
  toFun ρ := nativeAcceptedOutput P next output start rounds history (place * ρ * placeᴴ) o
  map_add' u v := by simp only [Matrix.mul_add, Matrix.add_mul, map_add, Pi.add_apply]
  map_smul' c u := by simp only [Matrix.mul_smul, Matrix.smul_mul, map_smul, Pi.smul_apply, RingHom.id_apply]

/-- The original raw-prefix-dependent physical CCZ layer and the actual
adaptive accepted histogram satisfy the high-weight bound with the live
reference mass of the original incoming ciphertext operator. -/
theorem nativeUseLayerInteractive_firstHigh_adaptive_le {J : ℕ} {Ref O : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype O] [DecidableEq O]
    (P : Prover) (start rounds : ℕ)
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (η : NativeUseLayerData → ℂ) (hη : ∑ a, ‖η a‖ ^ 2 ≤ 1) (aux : Ref → ℂ)
    (M : ∀ k, (∀ i : Fin k, LayerWord v i) → Matrix
      (LayerWord v k × NativeUseLayerRegister v split tr (k+1) Ref)
      (LayerWord v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (hM : ∀ k, k < T → ∀ r, IsKrausContraction (M k r))
    (initial : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ)
    (prep : NativeUseLayerCompleteOuter v → Option (Fin J))
    (next : NativeUseLayerCompleteOuter v → Equiv.Perm (Positions v) → Transcript → Str)
    (output : NativeUseLayerCompleteOuter v → Equiv.Perm (Positions v) → Transcript → Option O)
    (history : NativeUseLayerCompleteOuter v → Equiv.Perm (Positions v) → Transcript)
    (place : NativeUseLayerCompleteOuter v → Equiv.Perm (Positions v) →
      Matrix (Qubits P.n) (NativeUseLayerRegister v split tr T Ref) ℂ)
    (hPlace : ∀ h π, (place h π)ᴴ * place h π = 1) :
    let V := fun k => NativeUseLayerRegister v split tr k Ref
    let G h := physicalRawOuterOperator (nativeUseLayerGroupWidth v) V
      (nativeUseLayerPrepareAt (Ref := Ref) v split tr) M initial T h
    let q := nativeUseLayerCompleteOuterMasks v
    let raw := nativeUseLayerCompleteOuterRaw v
    let bucket h := nativeUseContinuationBucket v split (nativeUseLayerTapeTable v (q h)) (prep h)
    let density h π := place h π * nativeUseLayerCompleteAcceptedDensity v split tr π (raw h) (q h) η aux (G h) * (place h π)ᴴ
    (∑ j : Fin (14*59), ∑ h : NativeUseLayerCompleteOuter v,
      (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ * ∑ π : Equiv.Perm (Positions v),
        if bucket h = some (.inr j) then ∑ o, (nativeAcceptedOutput P (next h π) (output h π)
          start rounds (history h π) (density h π) o).re else 0) ≤
    (14 * 59) * (2 / 3 : ℝ) ^ (3 ^ v) * refMass (nativeUseLayerLiveReference v split tr 0 aux) initial := by
  let effect h π := placedNativeAcceptedOutput P (next h π) (output h π) start rounds (history h π) (place h π)
  apply nativeUseLayerInteractive_firstHigh_effect_le v split tr η hη aux M hM initial prep effect
  intro h π ρ hρ
  let X := place h π * ρ * (place h π)ᴴ
  change (∑ o, (nativeAcceptedOutput P (next h π) (output h π) start rounds (history h π) X o).re) ≤ ρ.trace.re
  have hX : X.PosSemidef := hρ.mul_mul_conjTranspose_same (place h π)
  refine (nativeAcceptedOutput_total_le P (next h π) (output h π) start rounds (history h π) X hX).trans_eq ?_
  dsimp only [X]
  rw [Matrix.trace_mul_cycle, hPlace, Matrix.one_mul]

end QSampVerif.CCZInjection
