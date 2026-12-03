import Theorems.Lem_QSampVerif_CCZNativeLayerLocalCanonical

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1000000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- A specified good invocation hits a checked trap before it has any
high-weight predecessor in its own chronology. Earlier invocations,
including the exceptional one, do not enter this predicate. -/
def nativeUseLayerCaughtOnInvocation (v : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin 14) :
    (k h : ℕ) → FutureUseMasks (nativeUseLayerGroupWidth v) k h → Prop
  | _, 0, _ => False
  | k, h+1, q =>
    if hk : k < 14*10 then
      if (nativeUseLayerAddress ⟨k,hk⟩).1 = i then
        ¬ nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup k) q.1 ∨
          (nativeUseGroupLowWeight v (nativeUseLayerGroup k) q.1 ∧
            nativeUseLayerCaughtOnInvocation v π i (k+1) h q.2)
      else nativeUseLayerCaughtOnInvocation v π i (k+1) h q.2
    else False

private theorem advance_zero (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10))
    (z : NativeUseLayerLocalAmplitudes v split tr k) (w : W v k) (i : Fin 14) (hi : z i = 0) :
    nativeUseLayerProductAdvance v split tr π b k z w i = 0 := by
  funext x
  unfold nativeUseLayerProductAdvance
  by_cases h : i = (nativeUseLayerAddress k).1
  · subst i
    rw [dif_pos rfl]
    have hz : (z (nativeUseLayerAddress k).1) ∘
        cast (congrArg (fun s => NativeUseRegister v split tr s Unit) (nativeUseLayerStage_before k).symm) = 0 := by
      rw [hi]
      rfl
    change ((measuredWordSlice (nativeUseLayerWordEquiv v k w)) *ᵥ
      (nativeUsePlacedDecodedPrepare v split tr π (nativeUseLayerAddress k).2 (b (nativeUseLayerAddress k).1) *ᵥ
        ((z (nativeUseLayerAddress k).1) ∘
          cast (congrArg (fun s => NativeUseRegister v split tr s Unit) (nativeUseLayerStage_before k).symm)))) _ = _
    rw [hz,Matrix.mulVec_zero,Matrix.mulVec_zero]
    rfl
  · rw [dif_neg h,hi]
    rfl

private theorem productSuffix_zero (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (k h : ℕ) (hK : k+h ≤ 14*10) (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h)
    (z : NativeUseLayerLocalAmplitudes v split tr k) (i : Fin 14) (hi : z i = 0) :
    nativeUseLayerProductSuffix v split tr π raw b k h hK q y z i = 0 := by
  induction h generalizing k with
  | zero => exact hi
  | succ h ih =>
    let j : Fin (14*10) := ⟨k,by omega⟩
    let w : W v k := (y.1 : W v k) + q.1.1
    let next := nativeUseLayerProductAdvance v split tr π b j z w
    change nativeUseLayerProductSuffix v split tr π raw b (k+1) h (by omega) q.2 y.2 next i = 0
    exact ih (k+1) (by omega) q.2 y.2 next (advance_zero v split tr π b j z w i hi)

/-- A checked trap annihilates this invocation's local tensor trajectory,
regardless of the entire exceptional invocation's earlier behavior. -/
theorem nativeUseLayerProduct_caughtOnInvocation (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (i : Fin 14) (k h : ℕ) (hK : k+h ≤ 14*10) (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h)
    (z : NativeUseLayerLocalAmplitudes v split tr k)
    (hState : NativeUseLocalCanonical v split tr (b i) (nativeUseLayerStage k i) (z i))
    (hCaught : nativeUseLayerCaughtOnInvocation v π i k h q) :
    nativeUseLayerProductSuffix v split tr π raw b k h hK q y z i = 0 := by
  induction h generalizing k with
  | zero => exact hCaught.elim
  | succ h ih =>
    let j : Fin (14*10) := ⟨k,by omega⟩
    let reported : W v k := y.1
    let w : W v k := reported + q.1.1
    let next := nativeUseLayerProductAdvance v split tr π b j z w
    change nativeUseLayerProductSuffix v split tr π raw b (k+1) h (by omega) q.2 y.2 next i = 0
    unfold nativeUseLayerCaughtOnInvocation at hCaught
    rw [dif_pos j.isLt] at hCaught
    by_cases hSelected : (nativeUseLayerAddress j).1 = i
    · rw [if_pos hSelected] at hCaught
      subst i
      have hWord : reported ∈ nativeUseLayerOriginalAcceptAt v split tr π raw b k
          (nativeUseLayerOriginalRawAt v split tr π raw b k) := y.1.property
      rcases hCaught with hTrap | ⟨hLow,hTail⟩
      · have hz : next (nativeUseLayerAddress j).1 = 0 :=
          nativeUseLayerProduct_activeTrapZero v split tr π raw b j z q.1 reported hWord hTrap hState
        exact productSuffix_zero v split tr π raw b (k+1) h (by omega) q.2 y.2 next _ hz
      · have hNext : NativeUseLocalCanonical v split tr (b (nativeUseLayerAddress j).1)
            (nativeUseLayerStage (k+1) (nativeUseLayerAddress j).1) (next (nativeUseLayerAddress j).1) :=
          nativeUseLayerProduct_activeCanonical v split tr π raw b j z q.1 reported hWord hLow hState
        exact ih (k+1) (by omega) q.2 y.2 next hNext hTail
    · rw [if_neg hSelected] at hCaught
      exact ih (k+1) (by omega) q.2 y.2 next
        (nativeUseLayerProduct_idleCanonical v split tr π b j z w i (Ne.symm hSelected) hState) hCaught

/-- A caught good invocation annihilates the complete physical branch
even when started in a coherent sum with arbitrary exceptional columns
and entanglement with independent retained reference data. -/
theorem nativeUseLayerPlain_caughtOnInvocation {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    {I : Type*} [Fintype I]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (i : Fin 14) (k h : ℕ) (hK : k+h ≤ 14*10) (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h)
    (z : I → NativeUseLayerLocalAmplitudes v split tr k) (aux : I → Ref → ℂ)
    (hState : ∀ a, NativeUseLocalCanonical v split tr (b i) (nativeUseLayerStage k i) (z a i))
    (hCaught : nativeUseLayerCaughtOnInvocation v π i k h q) :
    loadedSuffixPlain (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
      (nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h q y
      (∑ a, nativeUseLayerProductState v split tr k (z a) (aux a)) = 0 := by
  rw [nativeUseLayerPlain_product_sum v split tr π raw b k h hK q y]
  apply Finset.sum_eq_zero
  intro a _
  have hZero := nativeUseLayerProduct_caughtOnInvocation v split tr π raw b i k h hK q y (z a) (hState a) hCaught
  funext x
  unfold nativeUseLayerProductState
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by
    change nativeUseLayerProductSuffix v split tr π raw b k h hK q y (z a) i (x.1 i) = 0
    rw [hZero]
    rfl),zero_mul]
  rfl

end QSampVerif.CCZInjection
