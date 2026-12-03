import Theorems.Lem_QSampVerif_CCZNativeLayerProductStep
import Theorems.Lem_QSampVerif_CCZNativeTerminalPad

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 950000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- Propagate the local physical amplitudes through the exact native
sequence of original shifted words. On a flagged coordinate the local
trajectory may remain arbitrary throughout. -/
noncomputable def nativeUseLayerProductSuffix (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :
    (k h : ℕ) → k+h ≤ 14*10 → FutureUseMasks (nativeUseLayerGroupWidth v) k h →
      FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
        (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h →
      NativeUseLayerLocalAmplitudes v split tr k → NativeUseLayerLocalAmplitudes v split tr (physicalReadPathEnd k h)
  | _, 0, _, _, _, z => z
  | k, h+1, hk, q, y, z =>
    let j : Fin (14*10) := ⟨k,by omega⟩
    let w : W v k := (y.1 : W v k) + q.1.1
    nativeUseLayerProductSuffix v split tr π raw b (k+1) h (by omega) q.2 y.2
      (nativeUseLayerProductAdvance v split tr π b j z w)

/-- The complete actual preloaded physical branch preserves the exact
tensor of local trajectories for every history, including trajectories
with an arbitrary exceptional invocation. -/
theorem nativeUseLayerPlain_product {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (k h : ℕ) (hK : k+h ≤ 14*10) (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h)
    (z : NativeUseLayerLocalAmplitudes v split tr k) (aux : Ref → ℂ) :
    loadedSuffixPlain (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
      (nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h q y (nativeUseLayerProductState v split tr k z aux) =
      nativeUseLayerProductState v split tr (physicalReadPathEnd k h)
        (nativeUseLayerProductSuffix v split tr π raw b k h hK q y z) aux := by
  let m := nativeUseLayerGroupWidth v
  let V := fun k => NativeUseLayerRegister v split tr k Ref
  let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
  let R := nativeUseLayerOriginalRawAt v split tr π raw b
  let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let j : Fin (14*10) := ⟨k,by omega⟩
    let w : W v k := (y.1 : W v k) + q.1.1
    let next := nativeUseLayerProductAdvance v split tr π b j z w
    have hU : U k = nativeUseLayerDecodedPrepare (Ref := Ref) v split tr π j b := by
      unfold U nativeUseLayerDecodedPrepareAt
      exact dif_pos j.isLt
    change loadedSuffixPlain m V U R A (k+1) h q.2 y.2
      (measuredWordSlice w *ᵥ (U k *ᵥ nativeUseLayerProductState v split tr k z aux)) =
      nativeUseLayerProductState v split tr (physicalReadPathEnd (k+1) h)
        (nativeUseLayerProductSuffix v split tr π raw b (k+1) h (by omega) q.2 y.2 next) aux
    rw [hU]
    exact (congrArg (loadedSuffixPlain m V U R A (k+1) h q.2 y.2)
      (nativeUseLayerDecodedRead_product v split tr π b j z aux w)).trans
      (ih (k+1) (by omega) q.2 y.2 next)

/-- The compatible physical suffix is complex-linear on its actual
loaded input amplitude, retaining arbitrary finite entanglement. -/
noncomputable def nativeUseLayerPlainLinear {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (k h : ℕ) (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h) :
    (NativeUseLayerRegister v split tr k Ref → ℂ) →ₗ[ℂ] (NativeUseLayerRegister v split tr (physicalReadPathEnd k h) Ref → ℂ) := by
  let m := nativeUseLayerGroupWidth v
  let V := fun k => NativeUseLayerRegister v split tr k Ref
  let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
  let R := nativeUseLayerOriginalRawAt v split tr π raw b
  let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
  refine { toFun := loadedSuffixPlain m V U R A k h q y, map_add' := ?_, map_smul' := ?_ }
  · intro x y'
    induction h generalizing k with
    | zero => rfl
    | succ h ih =>
      simp only [loadedSuffixPlain,Matrix.mulVec_add]
      exact ih (k+1) q.2 y.2 _ _
  · intro c x
    induction h generalizing k with
    | zero => rfl
    | succ h ih =>
      simp only [loadedSuffixPlain,Matrix.mulVec_smul]
      exact ih (k+1) q.2 y.2 _

/-- An arbitrary coherent logical input is the sum of native product
trajectories of its exact physical basis columns. -/
theorem nativeUseLayerPlain_product_sum {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    {I : Type*} [Fintype I]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (k h : ℕ) (hK : k+h ≤ 14*10) (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h)
    (z : I → NativeUseLayerLocalAmplitudes v split tr k) (aux : I → Ref → ℂ) :
    loadedSuffixPlain (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
      (nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h q y
      (∑ i, nativeUseLayerProductState v split tr k (z i) (aux i)) =
      ∑ i, nativeUseLayerProductState v split tr (physicalReadPathEnd k h)
        (nativeUseLayerProductSuffix v split tr π raw b k h hK q y (z i)) (aux i) := by
  let L := nativeUseLayerPlainLinear (Ref := Ref) v split tr π raw b k h q y
  change L (∑ i, nativeUseLayerProductState v split tr k (z i) (aux i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact nativeUseLayerPlain_product v split tr π raw b k h hK q y (z i) (aux i)

end QSampVerif.CCZInjection
