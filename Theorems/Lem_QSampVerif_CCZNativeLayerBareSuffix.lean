import Theorems.Lem_QSampVerif_CCZNativeLayerAllRefinementMass

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 950000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- The actual reduced path at one saved compatible record. Only the
shifted physical row affects the state, so the other Fourier coordinate
can remain outside the plaintext computation. -/
noncomputable def nativeUseLayerBareSuffix {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (mask : ∀ j, W v j) :
    (k h : ℕ) → k+h ≤ 14*10 →
      FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
        (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h →
    (NativeUseLayerBareRegister v k Ref → ℂ) → (NativeUseLayerBareRegister v (physicalReadPathEnd k h) Ref → ℂ)
  | _, 0, _, _, ψ => ψ
  | k, h+1, hk, y, ψ =>
    let j : Fin (14*10) := ⟨k,by omega⟩
    let P := nativeUseLayerBarePrepare v split tr π b j
    let F := nativeUseLayerBareCorrection v split tr b j
    let z := measuredWordSlice ((y.1 : W v k)+mask k) *ᵥ (P *ᵥ ψ)
    nativeUseLayerBareSuffix v split tr π raw b mask (k+1) h (by omega) y.2 (F *ᵥ z)

/-- The accepted-word tape sum of a fixed actual reduced suffix is its
exact adaptive-branch mass in the finite decoder's label fiber. -/
theorem nativeUseLayerBareSuffix_sum_effect {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (mask : ∀ j, W v j) (effect : ∀ j, (NativeUseLayerBareRegister v j Ref → ℂ) → ℝ)
    (k h : ℕ) (hK : k+h ≤ 14*10) (ψ : NativeUseLayerBareRegister v k Ref → ℂ) :
    let Y := FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h
    (∑ y : Y, effect (physicalReadPathEnd k h) (nativeUseLayerBareSuffix v split tr π raw b mask k h hK y ψ)) =
      nativeUseLayerBareFixedMass v split tr π b mask effect k h hK ψ := by
  dsimp only
  let m := nativeUseLayerGroupWidth v
  let R := nativeUseLayerOriginalRawAt v split tr π raw b
  let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
  induction h generalizing k with
  | zero =>
    change (∑ _ : Unit, effect k ψ) = effect k ψ
    simp
  | succ h ih =>
    let j : Fin (14*10) := ⟨k,by omega⟩
    let Y := ↥(A k (R k))
    let Z := FutureUseOutcomes m R A (k+1) h
    let φ (w : W v k) := nativeUseLayerBareCorrection v split tr b j *ᵥ
      (measuredWordSlice (w+mask k) *ᵥ (nativeUseLayerBarePrepare v split tr π b j *ᵥ ψ))
    let Wt (w : W v k) := nativeUseLayerBareFixedMass v split tr π b mask effect (k+1) h (by omega) (φ w)
    let T (p : Y × Z) := effect (physicalReadPathEnd (k+1) h)
      (nativeUseLayerBareSuffix v split tr π raw b mask (k+1) h (by omega) p.2 (φ p.1))
    change (∑ p : Y × Z, T p) = _
    rw [Fintype.sum_prod_type]
    have hTail (z : Y) : (∑ y : Z, T (z,y)) = Wt z := ih (k+1) (by omega) (φ z)
    simp only [hTail]
    rw [Finset.sum_coe_sort]
    have hSet : A k (R k) = Finset.univ.filter (fun w : W v k =>
        nativeUseLayerBareDecode v π j w = some (nativeUseLayerLabel b j)) := by
      ext w
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact nativeUseLayerBareDecode_compatible v split tr π raw b j (R k) w
    rw [hSet,Finset.sum_filter,nativeUseLayerBareFixedMass]

/-- Summing the entire jointly entangled reduced branch over all original
decoded and compatible hidden words is bounded by its incoming mass. -/
theorem nativeUseLayerBareSuffix_total_le {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (mask : ∀ j, W v j) (effect : ∀ j, (NativeUseLayerBareRegister v j Ref → ℂ) → ℝ)
    (hEffect : ∀ j ψ, effect j ψ ≤ nativePlainMass ψ)
    (ψ : NativeUseLayerBareRegister v 0 Ref → ℂ) :
    (∑ b : Fin 14 → UseDecodedRecord,
      ∑ y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
        (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10),
      effect (physicalReadPathEnd 0 (14*10)) (nativeUseLayerBareSuffix v split tr π raw b mask 0 (14*10) (by decide) y ψ)) ≤
      nativePlainMass ψ := by
  simp only [nativeUseLayerBareSuffix_sum_effect v split tr π raw]
  exact nativeUseLayerBareFixedMass_total_le v split tr π mask effect hEffect ψ

end QSampVerif.CCZInjection
