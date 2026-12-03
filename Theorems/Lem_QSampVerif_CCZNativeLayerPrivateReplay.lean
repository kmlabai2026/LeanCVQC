import Theorems.Lem_QSampVerif_CCZNativeLayerLiteralAcceptance
import Theorems.Lem_QSampVerif_CCZNativeLayerPrivateEffects

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1750000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev N := 14*10
private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev LP (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev DP (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev Masks (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N

/-- The literal conditional accepted density while holding both sets of
original terminal keys fixed. Only the independent measured pad keys are
averaged at this stage, before private-key-dependent effects are applied. -/
noncomputable def nativeUseLayerLiteralAcceptedFixedPhysicalPads {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (l : LP v) (d : DP v) (ψ : NativeUseLayerRegister v split tr 0 Ref → ℂ)
    (M : ∀ k, (∀ i : Fin k, W v i) → Matrix
      (W v k × NativeUseLayerRegister v split tr (k+1) Ref) (W v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (initial : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ) :
    Matrix (NativeUseLayerRegister v split tr N Ref) (NativeUseLayerRegister v split tr N Ref) ℂ :=
  let m := nativeUseLayerGroupWidth v
  let V := fun k => NativeUseLayerRegister v split tr k Ref
  let P := nativeUseLayerPrepareAt (Ref := Ref) v split tr
  let R := nativeUseLayerOriginalRawAt v split tr π raw b
  let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
  let E := originalUseSuffixPadEquiv split tr π b
  (Fintype.card (Masks v) : ℂ)⁻¹ •
    ∑ q : Masks v, let p := E.symm (l,q,d)
      physicalLoadedSuffix m V P (fun k => M k (fun i => R i)) R A 0 N q
        (amplitudeDensity (initial *ᵥ (nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ ψ)))

/-- The literal conditional accepted density for a logical plaintext
input retains both of its actual terminal key banks. -/
noncomputable def nativeUseLayerLiteralAcceptedFixedPads {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (l : LP v) (d : DP v) (φ : NativeUseLayerLogical 0 → Ref → ℂ)
    (M : ∀ k, (∀ i : Fin k, W v i) → Matrix
      (W v k × NativeUseLayerRegister v split tr (k+1) Ref) (W v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (initial : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ) :
    Matrix (NativeUseLayerRegister v split tr N Ref) (NativeUseLayerRegister v split tr N Ref) ℂ :=
  nativeUseLayerLiteralAcceptedFixedPhysicalPads v split tr π raw b l d
    (nativeUseClearLayerEncode v split tr b 0 φ) M initial

/-- Each literal fixed-terminal-pad block is exactly the twirled
chronological physical replay. Neither the final physical pads nor the
under-pad physical input are restricted to ideal branches. -/
theorem nativeUseLayerLiteralAcceptedFixedPhysicalPads_eq_twirled {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (l : LP v) (d : DP v) (ψ : NativeUseLayerRegister v split tr 0 Ref → ℂ)
    (M : ∀ k, (∀ i : Fin k, W v i) → Matrix
      (W v k × NativeUseLayerRegister v split tr (k+1) Ref) (W v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (initial : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ) :
    let m := nativeUseLayerGroupWidth v
    let V := fun k => NativeUseLayerRegister v split tr k Ref
    let W := nativeUseLayerPrepareAt (Ref := Ref) v split tr
    let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
    let R := nativeUseLayerOriginalRawAt v split tr π raw b
    let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
    let terminal := nativeUseLayerTerminalPadAt (Ref := Ref) v split tr π l d
    nativeUseLayerLiteralAcceptedFixedPhysicalPads v split tr π raw b l d ψ M initial =
      twirledLoadedSuffix m V W U (fun k => M k (fun i => R i)) R A terminal 0 N initial ψ := by
  dsimp only
  let m := nativeUseLayerGroupWidth v
  let V := fun k => NativeUseLayerRegister v split tr k Ref
  let P := nativeUseLayerPrepareAt (Ref := Ref) v split tr
  let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
  let R := nativeUseLayerOriginalRawAt v split tr π raw b
  let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
  let M₀ k := M k (fun i => R i)
  let terminal := nativeUseLayerTerminalPadAt (Ref := Ref) v split tr π l d
  let B := backwardLoadedPads m V P U terminal
  let E := originalUseSuffixPadEquiv split tr π b
  have hEnd : physicalReadPathEnd 0 N = N := (physicalReadPathEnd_eq_add 0 N).trans (Nat.zero_add _)
  have hU (k : ℕ) (hk : k < N) : (P k)ᴴ * P k = 1 ∧ P k * (P k)ᴴ = 1 :=
    nativeUseLayerPrepareAt_unitary v split tr k hk
  have ht := physicalLoadedSuffix_eq_twirled m N P U (fun k hk => (hU k hk).1) M₀ R A B
    (fun _ _ _ _ => 0) (by
      intro k h hk p tail θ
      have hK : k < N := by
        rw [← hk,physicalReadPathEnd_eq_add]
        omega
      simp only [PauliBinary.sign_zero,one_smul]
      exact backwardLoadedPads_transport m P U terminal k h (hU k hK).2 p tail θ)
    0 N hEnd initial ψ
  refine Eq.trans ?_ ht
  unfold nativeUseLayerLiteralAcceptedFixedPhysicalPads
  apply congrArg ((Fintype.card (Masks v) : ℂ)⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro q _
  let p := E.symm (l,q,d)
  have hEnc := nativeUseLayer_initialPad_exact v split tr π b p ψ
  dsimp only at hEnc
  have hE : originalUseSuffixPadEquiv split tr π b p = (l,q,d) := E.apply_symm_apply (l,q,d)
  rw [hE] at hEnc
  obtain ⟨phase,hPhase⟩ := hEnc
  change physicalLoadedSuffix m V P M₀ R A 0 N q
      (amplitudeDensity (initial *ᵥ (nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ ψ))) =
    physicalLoadedSuffix m V P M₀ R A 0 N q (amplitudeDensity (initial *ᵥ (B 0 N q *ᵥ ψ)))
  rw [hPhase,Matrix.mulVec_smul,amplitudeDensity_sign]

/-- Specialize the exact physical pad average to canonical logical
inputs with arbitrary entanglement and original private key retention. -/
theorem nativeUseLayerLiteralAcceptedFixedPads_eq_twirled {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (l : LP v) (d : DP v) (φ : NativeUseLayerLogical 0 → Ref → ℂ)
    (M : ∀ k, (∀ i : Fin k, W v i) → Matrix
      (W v k × NativeUseLayerRegister v split tr (k+1) Ref) (W v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (initial : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ) :
    let m := nativeUseLayerGroupWidth v
    let V := fun k => NativeUseLayerRegister v split tr k Ref
    let W := nativeUseLayerPrepareAt (Ref := Ref) v split tr
    let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
    let R := nativeUseLayerOriginalRawAt v split tr π raw b
    let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
    let terminal := nativeUseLayerTerminalPadAt (Ref := Ref) v split tr π l d
    let ψ := nativeUseClearLayerEncode v split tr b 0 φ
    nativeUseLayerLiteralAcceptedFixedPads v split tr π raw b l d φ M initial =
      twirledLoadedSuffix m V W U (fun k => M k (fun i => R i)) R A terminal 0 N initial ψ :=
  nativeUseLayerLiteralAcceptedFixedPhysicalPads_eq_twirled v split tr π raw b l d
    (nativeUseClearLayerEncode v split tr b 0 φ) M initial

/-- The literal original private keys are sampled before the verifier
chooses its downstream effect. This definition retains the actual
terminal pad pair from each original jointly sampled key table. -/
noncomputable def nativeUseLayerLiteralAcceptedPrivatePhysicalAt {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (ψ : NativeUseLayerRegister v split tr 0 Ref → ℂ)
    (M : ∀ k, (∀ i : Fin k, W v i) → Matrix
      (W v k × NativeUseLayerRegister v split tr (k+1) Ref) (W v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (initial : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ)
    (observe : LP v → DP v →
      Matrix (NativeUseLayerRegister v split tr N Ref) (NativeUseLayerRegister v split tr N Ref) ℂ →ₗ[ℂ] ℂ) : ℂ :=
  let m := nativeUseLayerGroupWidth v
  let V := fun k => NativeUseLayerRegister v split tr k Ref
  let P := nativeUseLayerPrepareAt (Ref := Ref) v split tr
  let R := nativeUseLayerOriginalRawAt v split tr π raw b
  let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
  let E := originalUseSuffixPadEquiv split tr π b
  (Fintype.card (Fin 14 → OriginalUsePads v) : ℂ)⁻¹ *
    ∑ p : Fin 14 → OriginalUsePads v, let x := E p
      observe x.1 x.2.2 (physicalLoadedSuffix m V P (fun k => M k (fun i => R i)) R A 0 N x.2.1
        (amplitudeDensity (initial *ᵥ (nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ ψ))))

/-- Keep both original terminal key banks available to a downstream
physical effect for canonical logical plaintext inputs. -/
noncomputable def nativeUseLayerLiteralAcceptedPrivateAt {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (φ : NativeUseLayerLogical 0 → Ref → ℂ)
    (M : ∀ k, (∀ i : Fin k, W v i) → Matrix
      (W v k × NativeUseLayerRegister v split tr (k+1) Ref) (W v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (initial : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ)
    (observe : LP v → DP v →
      Matrix (NativeUseLayerRegister v split tr N Ref) (NativeUseLayerRegister v split tr N Ref) ℂ →ₗ[ℂ] ℂ) : ℂ :=
  nativeUseLayerLiteralAcceptedPrivatePhysicalAt v split tr π raw b
    (nativeUseClearLayerEncode v split tr b 0 φ) M initial observe

/-- Private-key-dependent terminal effects commute with the averaging of
the independent measured pads. This equality uses the original terminal
pad pair supplied to the verifier, with both pads still in scope. -/
theorem nativeUseLayerLiteralAcceptedPrivatePhysicalAt_eq {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (ψ : NativeUseLayerRegister v split tr 0 Ref → ℂ)
    (M : ∀ k, (∀ i : Fin k, W v i) → Matrix
      (W v k × NativeUseLayerRegister v split tr (k+1) Ref) (W v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (initial : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ)
    (observe : LP v → DP v →
      Matrix (NativeUseLayerRegister v split tr N Ref) (NativeUseLayerRegister v split tr N Ref) ℂ →ₗ[ℂ] ℂ) :
    let m := nativeUseLayerGroupWidth v
    let V := fun k => NativeUseLayerRegister v split tr k Ref
    let W := nativeUseLayerPrepareAt (Ref := Ref) v split tr
    let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
    let R := nativeUseLayerOriginalRawAt v split tr π raw b
    let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
    nativeUseLayerLiteralAcceptedPrivatePhysicalAt v split tr π raw b ψ M initial observe =
      ((Fintype.card (LP v) : ℂ)⁻¹ * (Fintype.card (DP v) : ℂ)⁻¹) *
        ∑ l : LP v, ∑ d : DP v, observe l d (twirledLoadedSuffix m V W U (fun k => M k (fun i => R i))
          R A (nativeUseLayerTerminalPadAt v split tr π l d) 0 N initial ψ) := by
  dsimp only
  let K := fun k => NativeUseLayerRegister v split tr k Ref
  let m := nativeUseLayerGroupWidth v
  let P := nativeUseLayerPrepareAt (Ref := Ref) v split tr
  let R := nativeUseLayerOriginalRawAt v split tr π raw b
  let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
  let E := originalUseSuffixPadEquiv split tr π b
  let c := (Fintype.card (LP v) : ℂ)⁻¹ * (Fintype.card (DP v) : ℂ)⁻¹
  let μ := (Fintype.card (Masks v) : ℂ)⁻¹
  let H (l : LP v) (d : DP v) (q : Masks v) : Matrix (K N) (K N) ℂ :=
    physicalLoadedSuffix m K P (fun k => M k (fun i => R i)) R A 0 N q
      (amplitudeDensity (initial *ᵥ (nativeUseLayerOriginalPadMatrix v split tr π (E.symm (l,q,d)) b 0 *ᵥ ψ)))
  let F (p : LP v × Masks v × DP v) := observe p.1 p.2.2 (H p.1 p.2.2 p.2.1)
  have hCard : (Fintype.card (Fin 14 → OriginalUsePads v) : ℂ)⁻¹ = c * μ := by
    rw [Fintype.card_congr E]
    simp only [c,μ,Fintype.card_prod,Nat.cast_mul,mul_inv_rev]
    ring
  have hExpansion : nativeUseLayerLiteralAcceptedPrivatePhysicalAt v split tr π raw b ψ M initial observe =
      (Fintype.card (Fin 14 → OriginalUsePads v) : ℂ)⁻¹ * ∑ o : Fin 14 → OriginalUsePads v, F (E o) := by
    unfold nativeUseLayerLiteralAcceptedPrivatePhysicalAt
    apply congrArg (fun z : ℂ => (Fintype.card (Fin 14 → OriginalUsePads v) : ℂ)⁻¹ * z)
    apply Finset.sum_congr rfl
    intro o _
    unfold F H
    rw [E.symm_apply_apply]
  rw [hExpansion,hCard,E.sum_comp F,Fintype.sum_prod_type]
  have hReorder (l : LP v) : (∑ p : Masks v × DP v, F (l,p.1,p.2)) =
      ∑ d : DP v, ∑ q : Masks v, observe l d (H l d q) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  simp only [hReorder]
  rw [mul_assoc]
  apply congrArg (c * ·)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  change μ * (∑ q : Masks v, observe l d (H l d q)) = _
  rw [← smul_eq_mul,← map_sum,← map_smul]
  exact congrArg (observe l d) (nativeUseLayerLiteralAcceptedFixedPhysicalPads_eq_twirled v split tr π raw b l d ψ M initial)

/-- The canonical logical-input case of the actual original
private-key-dependent native effect equality. -/
theorem nativeUseLayerLiteralAcceptedPrivateAt_eq {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (φ : NativeUseLayerLogical 0 → Ref → ℂ)
    (M : ∀ k, (∀ i : Fin k, W v i) → Matrix
      (W v k × NativeUseLayerRegister v split tr (k+1) Ref) (W v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (initial : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ)
    (observe : LP v → DP v →
      Matrix (NativeUseLayerRegister v split tr N Ref) (NativeUseLayerRegister v split tr N Ref) ℂ →ₗ[ℂ] ℂ) :
    let m := nativeUseLayerGroupWidth v
    let V := fun k => NativeUseLayerRegister v split tr k Ref
    let W := nativeUseLayerPrepareAt (Ref := Ref) v split tr
    let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
    let R := nativeUseLayerOriginalRawAt v split tr π raw b
    let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
    let ψ := nativeUseClearLayerEncode v split tr b 0 φ
    nativeUseLayerLiteralAcceptedPrivateAt v split tr π raw b φ M initial observe =
      ((Fintype.card (LP v) : ℂ)⁻¹ * (Fintype.card (DP v) : ℂ)⁻¹) *
        ∑ l : LP v, ∑ d : DP v, observe l d (twirledLoadedSuffix m V W U (fun k => M k (fun i => R i))
          R A (nativeUseLayerTerminalPadAt v split tr π l d) 0 N initial ψ) :=
  nativeUseLayerLiteralAcceptedPrivatePhysicalAt_eq v split tr π raw b
    (nativeUseClearLayerEncode v split tr b 0 φ) M initial observe

/-- The full arbitrary-input literal physical effect is the exact sum
over the original shifted native histories. The verifier may use both
of the actual terminal pad banks when computing the effect. -/
theorem nativeUseLayerLiteralAcceptedPrivatePhysicalAt_eq_histories {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (ψ : NativeUseLayerRegister v split tr 0 Ref → ℂ)
    (M : ∀ k, (∀ i : Fin k, W v i) → Matrix
      (W v k × NativeUseLayerRegister v split tr (k+1) Ref) (W v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (initial : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ)
    (observe : LP v → DP v →
      Matrix (NativeUseLayerRegister v split tr N Ref) (NativeUseLayerRegister v split tr N Ref) ℂ →ₗ[ℂ] ℂ) :
    let m := nativeUseLayerGroupWidth v
    let V := fun k => NativeUseLayerRegister v split tr k Ref
    let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
    let R := nativeUseLayerOriginalRawAt v split tr π raw b
    let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
    nativeUseLayerLiteralAcceptedPrivatePhysicalAt v split tr π raw b ψ M initial observe =
      ((Fintype.card (LP v) : ℂ)⁻¹ * (Fintype.card (DP v) : ℂ)⁻¹) *
        ∑ l : LP v, ∑ d : DP v, ∑ q : Masks v, ∑ y : FutureUseOutcomes m R A 0 N,
          observe l d (amplitudeDensity ((nativeUseLayerOuterByRecord v split tr M initial raw q *
            nativeUseLayerTerminalPadMatrix v split tr π l d) *ᵥ loadedSuffixPlain m V U R A 0 N q y ψ)) := by
  dsimp only
  have h := nativeUseLayerLiteralAcceptedPrivatePhysicalAt_eq v split tr π raw b ψ M initial observe
  dsimp only at h
  rw [h]
  apply congrArg (fun z : ℂ => ((Fintype.card (LP v) : ℂ)⁻¹ * (Fintype.card (DP v) : ℂ)⁻¹) * z)
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro d _
  rw [twirledLoadedSuffix_complete_histories,map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro y _
  let m := nativeUseLayerGroupWidth v
  let V := fun k => NativeUseLayerRegister v split tr k Ref
  let R := nativeUseLayerOriginalRawAt v split tr π raw b
  let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
  let P := nativeUseLayerPrepareAt (Ref := Ref) v split tr
  let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
  let τ : V N → ℂ := loadedSuffixPlain m V U R A 0 N q y ψ
  let H : Matrix (V N) (V N) ℂ := loadedSuffixOuter m V P (fun k => M k (fun i => R i)) R 0 N q initial
  let T : Matrix (V N) (V N) ℂ := nativeUseLayerTerminalPadAt (Ref := Ref) v split tr π l d N
  have hH : H = nativeUseLayerOuterByRecord v split tr M initial raw q :=
    nativeUseLayerOuterByRecord_eq v split tr π M initial raw b q
  have hT : T = nativeUseLayerTerminalPadMatrix v split tr π l d := by
    unfold T nativeUseLayerTerminalPadAt
    exact dif_pos rfl
  apply congrArg (observe l d)
  rw [Matrix.mulVec_mulVec]
  change amplitudeDensity ((H * T) *ᵥ τ) = _
  exact congrArg (fun P => amplitudeDensity (P *ᵥ τ)) (congrArg₂ (· * ·) hH hT)

/-- The physical original private-key-dependent effect at a fixed raw
report and decoded refinement is the exact ciphertext/Fourier history sum.
The verifier's effect keeps both real terminal pad key banks unchanged. -/
theorem nativeUseLayerLiteralAcceptedPrivateAt_eq_histories {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (η : NativeUseLayerData → ℂ) (aux : Ref → ℂ)
    (M : ∀ k, (∀ i : Fin k, W v i) → Matrix
      (W v k × NativeUseLayerRegister v split tr (k+1) Ref) (W v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (initial : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ)
    (observe : LP v → DP v →
      Matrix (NativeUseLayerRegister v split tr N Ref) (NativeUseLayerRegister v split tr N Ref) ℂ →ₗ[ℂ] ℂ) :
    let φ := fun a r => aux r * η a
    nativeUseLayerLiteralAcceptedPrivateAt v split tr π raw b (nativeUseLayerLoadMagic φ) M initial observe =
      ((Fintype.card (LP v) : ℂ)⁻¹ * (Fintype.card (DP v) : ℂ)⁻¹) *
        ∑ l : LP v, ∑ d : DP v, ∑ q : Masks v,
          observe l d (nativeUseLayerCanonicalHistoryDensity v split tr π raw b φ q
            (nativeUseLayerOuterByRecord v split tr M initial raw q *
              nativeUseLayerTerminalPadMatrix v split tr π l d)) := by
  dsimp only
  let φ := fun a r => aux r * η a
  have h := nativeUseLayerLiteralAcceptedPrivateAt_eq v split tr π raw b (nativeUseLayerLoadMagic φ) M initial observe
  dsimp only at h
  rw [h]
  apply congrArg (fun z : ℂ => ((Fintype.card (LP v) : ℂ)⁻¹ * (Fintype.card (DP v) : ℂ)⁻¹) * z)
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro d _
  rw [twirledLoadedSuffix_complete_histories,map_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply congrArg (observe l d)
  unfold nativeUseLayerCanonicalHistoryDensity
  dsimp only
  simp only [Matrix.mulVec_mulVec]
  apply Finset.sum_congr rfl
  intro y _
  let m := nativeUseLayerGroupWidth v
  let V := fun k => NativeUseLayerRegister v split tr k Ref
  let R := nativeUseLayerOriginalRawAt v split tr π raw b
  let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
  let P := nativeUseLayerPrepareAt (Ref := Ref) v split tr
  let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
  let ψ := nativeUseClearLayerEncode v split tr b 0 (nativeUseLayerLoadMagic φ)
  let τ : V N → ℂ := loadedSuffixPlain m V U R A 0 N q y ψ
  let H : Matrix (V N) (V N) ℂ := loadedSuffixOuter m V P (fun k => M k (fun i => R i)) R 0 N q initial
  let T : Matrix (V N) (V N) ℂ := nativeUseLayerTerminalPadAt (Ref := Ref) v split tr π l d N
  have hH : H = nativeUseLayerOuterByRecord v split tr M initial raw q :=
    nativeUseLayerOuterByRecord_eq v split tr π M initial raw b q
  have hT : T = nativeUseLayerTerminalPadMatrix v split tr π l d := by
    unfold T nativeUseLayerTerminalPadAt
    exact dif_pos rfl
  change amplitudeDensity ((H * T) *ᵥ τ) = _
  exact congrArg (fun P => amplitudeDensity (P *ᵥ τ)) (congrArg₂ (· * ·) hH hT)

private theorem exchange_last_sum {B L D Q : Type*} [Fintype B] [Fintype L] [Fintype D] [Fintype Q]
    (c : ℝ) (f : B → L → D → Q → ℝ) :
    (∑ b, c * ∑ l, ∑ d, ∑ q, f b l d q) = ∑ q, ∑ b, c * ∑ l, ∑ d, f b l d q := by
  simp only [Finset.mul_sum]
  calc
    _ = ∑ b, ∑ l, ∑ q, ∑ d, c * f b l d q :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
    _ = ∑ b, ∑ q, ∑ l, ∑ d, c * f b l d q := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

/-- The complete literal interactive accepted output, with the real
private records available to the downstream verifier, agrees with the
sum of native effects on the original physical outer histories. -/
theorem nativeUseLayerLiteralAcceptedPrivate_sum_eq {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (η : NativeUseLayerData → ℂ) (aux : Ref → ℂ)
    (M : ∀ k, (∀ i : Fin k, W v i) → Matrix
      (W v k × NativeUseLayerRegister v split tr (k+1) Ref) (W v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (initial : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ)
    (observe : (Fin 14 → UseRawRecord v) → (Fin 14 → UseDecodedRecord) → LP v → DP v →
      Matrix (NativeUseLayerRegister v split tr N Ref) (NativeUseLayerRegister v split tr N Ref) ℂ →ₗ[ℂ] ℂ) :
    let φ := fun a r => aux r * η a
    let P := nativeUseLayerPrepareAt (Ref := Ref) v split tr
    (∑ raw : Fin 14 → UseRawRecord v, ∑ b : Fin 14 → UseDecodedRecord,
      (nativeUseLayerLiteralAcceptedPrivateAt v split tr π raw b (nativeUseLayerLoadMagic φ) M initial (observe raw b)).re) =
      ∑ h : NativeUseLayerCompleteOuter v,
        let raw := nativeUseLayerCompleteOuterRaw v h
        let q := nativeUseLayerCompleteOuterMasks v h
        let G := physicalRawOuterOperator (nativeUseLayerGroupWidth v)
          (fun k => NativeUseLayerRegister v split tr k Ref) P M initial N h
        nativeUseLayerAcceptedPrivateEffect v split tr π raw q η aux G (fun b l d ρ => (observe raw b l d ρ).re) := by
  dsimp only
  let c := (Fintype.card (LP v) : ℝ)⁻¹ * (Fintype.card (DP v) : ℝ)⁻¹
  let φ := fun a r => aux r * η a
  let F (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) (l : LP v) (d : DP v) (q : Masks v) :=
    (observe raw b l d (nativeUseLayerCanonicalHistoryDensity v split tr π raw b φ q
      (nativeUseLayerOuterByRecord v split tr M initial raw q * nativeUseLayerTerminalPadMatrix v split tr π l d))).re
  let D (raw : Fin 14 → UseRawRecord v) (q : Masks v) :=
    nativeUseLayerAcceptedPrivateEffect v split tr π raw q η aux (nativeUseLayerOuterByRecord v split tr M initial raw q)
      (fun b l d ρ => (observe raw b l d ρ).re)
  have hCast : (c : ℂ) = (Fintype.card (LP v) : ℂ)⁻¹ * (Fintype.card (DP v) : ℂ)⁻¹ := by
    simp only [c,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
  calc
    _ = ∑ raw : Fin 14 → UseRawRecord v, ∑ b : Fin 14 → UseDecodedRecord,
        c * ∑ l : LP v, ∑ d : DP v, ∑ q : Masks v, F raw b l d q := by
      apply Finset.sum_congr rfl
      intro raw _
      apply Finset.sum_congr rfl
      intro b _
      have h := congrArg Complex.re
        (nativeUseLayerLiteralAcceptedPrivateAt_eq_histories v split tr π raw b η aux M initial (observe raw b))
      rw [← hCast,Complex.re_ofReal_mul] at h
      simp only [Complex.re_sum] at h
      exact h
    _ = ∑ raw : Fin 14 → UseRawRecord v, ∑ q : Masks v, D raw q := by
      apply Finset.sum_congr rfl
      intro raw _
      exact exchange_last_sum c (F raw)
    _ = ∑ p : (Fin 14 → UseRawRecord v) × Masks v, D p.1 p.2 :=
      (Fintype.sum_prod_type (fun p : (Fin 14 → UseRawRecord v) × Masks v => D p.1 p.2)).symm
    _ = _ := by
      let E := nativeUseLayerOuterHistoryEquiv v
      rw [← E.sum_comp (fun p => D p.1 p.2)]
      apply Finset.sum_congr rfl
      intro h _
      unfold D nativeUseLayerOuterByRecord
      change nativeUseLayerAcceptedPrivateEffect v split tr π _ _ η aux
        (physicalRawOuterOperator (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
          (nativeUseLayerPrepareAt v split tr) M initial N (E.symm (E h))) _ = _
      rw [E.symm_apply_apply]
      rfl

end QSampVerif.CCZInjection
