import Theorems.Lem_QSampVerif_CCZNativeUseIsometry
import Theorems.Lem_QSampVerif_CCZLoadedPadRecursion

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev WordAt (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev LiveUsePads (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev DiscardUsePads (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

/-- The complete physical preparation indexed by the global read boundary.
Only the 140 actual indices appear in a use-layer replay. -/
noncomputable def nativeUseLayerPrepareAt {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : ℕ) :
    Matrix (WordAt v k × NativeUseLayerRegister v split tr (k+1) Ref)
      (NativeUseLayerRegister v split tr k Ref) ℂ :=
  if h : k < 14*10 then nativeUseLayerPrepare v split tr ⟨k,h⟩ else 0

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem nativeUseLayerPrepareAt_unitary {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : ℕ) (h : k < 14*10) :
    let W := nativeUseLayerPrepareAt (Ref := Ref) v split tr k
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  dsimp only
  have he : nativeUseLayerPrepareAt (Ref := Ref) v split tr k = nativeUseLayerPrepare v split tr ⟨k,h⟩ := by
    unfold nativeUseLayerPrepareAt
    exact dif_pos h
  rw [he]
  exact nativeUseLayerPrepare_unitary v split tr ⟨k,h⟩

/-- The physical raw word at an actual chronological cut. -/
noncomputable def nativeUseLayerOriginalRawAt
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (b : Fin 14 → UseDecodedRecord) (k : ℕ) : WordAt v k :=
  if h : k < 14*10 then (nativeUseLayerRound (Ref := Unit) v split tr ⟨k,h⟩ π raw b 0).raw else 0

/-- The physical verifier filter on compatible words at a fixed raw cut. -/
noncomputable def nativeUseLayerOriginalAcceptAt
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (b : Fin 14 → UseDecodedRecord) (k : ℕ) (r : WordAt v k) : Finset (WordAt v k) :=
  if h : k < 14*10 then (nativeUseLayerRound (Ref := Unit) v split tr ⟨k,h⟩ π raw b 0).accept r else ∅

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Exact replay of the placed physical fourteen-injection layer. To
instantiate it, identify the initially loaded ciphertext with the backwards
pad operator of the chosen clear circuit, up to a global sign. -/
theorem nativeUseLayer_originalPads_backward {v : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (U : ∀ k, Matrix (WordAt v k × NativeUseLayerRegister v split tr (k+1) Ref)
      (NativeUseLayerRegister v split tr k Ref) ℂ)
    (M : ∀ k, Matrix (WordAt v k × NativeUseLayerRegister v split tr (k+1) Ref)
      (WordAt v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (terminal : LiveUsePads v → DiscardUsePads v → ∀ k,
      Matrix (NativeUseLayerRegister v split tr k Ref) (NativeUseLayerRegister v split tr k Ref) ℂ)
    (G : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ)
    (ψ : NativeUseLayerRegister v split tr 0 Ref → ℂ)
    (seed : (Fin 14 → OriginalUsePads v) → NativeUseLayerRegister v split tr 0 Ref → ℂ)
    (phase : (Fin 14 → OriginalUsePads v) → ZMod 2)
    (hInit : ∀ o, let q := originalUseSuffixPadEquiv split tr π b o
      seed o = PauliBinary.sign (phase o) •
        (backwardLoadedPads (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
          (nativeUseLayerPrepareAt v split tr) U (terminal q.1 q.2.2) 0 (14*10) q.2.1 *ᵥ ψ)) :
    let V := fun k => NativeUseLayerRegister v split tr k Ref
    let W := nativeUseLayerPrepareAt (Ref := Ref) v split tr
    let R := nativeUseLayerOriginalRawAt v split tr π raw b
    let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
    (Fintype.card (Fin 14 → OriginalUsePads v) : ℂ)⁻¹ •
      (∑ o : Fin 14 → OriginalUsePads v, let q := originalUseSuffixPadEquiv split tr π b o
        physicalLoadedSuffix (nativeUseLayerGroupWidth v) V W M R A 0 (14*10) q.2.1
          (amplitudeDensity (G *ᵥ seed o))) =
      ((Fintype.card (LiveUsePads v) : ℂ)⁻¹ * (Fintype.card (DiscardUsePads v) : ℂ)⁻¹) •
        (∑ l : LiveUsePads v, ∑ d : DiscardUsePads v,
          twirledLoadedSuffix (nativeUseLayerGroupWidth v) V W U M R A (terminal l d) 0 (14*10) G ψ) := by
  dsimp only
  let V := fun k => NativeUseLayerRegister v split tr k Ref
  let W := nativeUseLayerPrepareAt (Ref := Ref) v split tr
  let R := nativeUseLayerOriginalRawAt v split tr π raw b
  let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
  let P := fun l d => backwardLoadedPads (nativeUseLayerGroupWidth v) V W U (terminal l d)
  have hW (k : ℕ) (hk : k < 14*10) : (W k)ᴴ * W k = 1 ∧ W k * (W k)ᴴ = 1 :=
    nativeUseLayerPrepareAt_unitary v split tr k hk
  have h := originalUseSuffixPads_eq_twirled split tr π b W U (fun i hi => (hW i hi).1)
    M R A P (fun _ _ _ _ _ _ => 0) (by
      intro l d k h hk p tail φ
      have hlt : k < 14*10 := by
        rw [← hk, physicalReadPathEnd_eq_add]
        omega
      simp only [PauliBinary.sign_zero, one_smul]
      exact backwardLoadedPads_transport (nativeUseLayerGroupWidth v) W U (terminal l d)
        k h (hW k hlt).2 p tail φ) G ψ
  refine Eq.trans ?_ h
  apply congrArg ((Fintype.card (Fin 14 → OriginalUsePads v) : ℂ)⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro o _
  let q := originalUseSuffixPadEquiv split tr π b o
  change physicalLoadedSuffix (nativeUseLayerGroupWidth v) V W M R A 0 (14*10) q.2.1
      (amplitudeDensity (G *ᵥ seed o)) =
    physicalLoadedSuffix (nativeUseLayerGroupWidth v) V W M R A 0 (14*10) q.2.1
      (amplitudeDensity (G *ᵥ (P q.1 q.2.2 0 (14*10) q.2.1 *ᵥ ψ)))
  have he : seed o = PauliBinary.sign (phase o) • (P q.1 q.2.2 0 (14*10) q.2.1 *ᵥ ψ) := hInit o
  rw [he, Matrix.mulVec_smul, amplitudeDensity_sign]

end QSampVerif.CCZInjection
