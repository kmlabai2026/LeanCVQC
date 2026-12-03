import Theorems.Lem_QSampVerif_CCZNativeLayerEntangledStep
import Theorems.Lem_QSampVerif_CCZNativeIdealRecord

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Classical

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- Typed logical trajectory of the 140-cut grouped layer, before
multiplication by the completely separate accepted history coefficient. -/
noncomputable def nativeUseLayerLogicalTrajectory {Ref : Type*}
    (b : Fin 14 → UseDecodedRecord) (φ : NativeUseLayerLogical 0 → Ref → ℂ) :
    (k : ℕ) → NativeUseLayerLogical k → Ref → ℂ
  | 0 => φ
  | k+1 => if hk : k < 14*10 then nativeUseLayerGroupedLogicalStep b ⟨k,hk⟩ (nativeUseLayerLogicalTrajectory b φ k)
    else 0

/-- The complete inner coefficient at the actual layer index. -/
noncomputable def nativeUseLayerGainAt (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord)
    (k : ℕ) (q : W v k × W v k) (w : W v k) : ℂ :=
  if hk : k < 14*10 then
    let i := (nativeUseLayerAddress ⟨k,hk⟩).1
    let s := (nativeUseLayerAddress ⟨k,hk⟩).2
    let K := nativeUseLayerWordEquiv v ⟨k,hk⟩
    nativeUseGroupGain v split tr π (b i) (nativeUseLayerGroup s) ((K.prodCongr K) q) (K w)
  else 0

/-- Use the original packet-by-packet cutoff on a tape written in the
natural-indexed representation of the replay induction. -/
def nativeUseLayerGoodCut (v k : ℕ) (q : W v k × W v k) : Prop :=
  k < 14*10 ∧ nativeUseGroupLowWeight v (nativeUseLayerGroup k) q

/-- The tail of a fixed low-weight outer history remains packetwise good
at its actual future indices. -/
def nativeUseLayerGoodTape (v : ℕ) : (k h : ℕ) → FutureUseMasks (nativeUseLayerGroupWidth v) k h → Prop
  | _, 0, _ => True
  | k, h+1, q => nativeUseLayerGoodCut v k q.1 ∧ nativeUseLayerGoodTape v (k+1) h q.2

set_option maxHeartbeats 650000 in
/-- The actual low-weight under-pad branch of all 140 chronological reads
is precisely the ideal entangled logical trajectory, times a coefficient
depending only on the original hidden-word refinement and outer history. -/
theorem nativeUseLayerPlain_lowWeight {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (φ : NativeUseLayerLogical 0 → Ref → ℂ)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10))
    (hGood : nativeUseLayerGoodTape v 0 (14*10) q)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v)
      (nativeUseLayerOriginalRawAt v split tr π raw b) (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10)) :
    let m := nativeUseLayerGroupWidth v
    let V := fun k => NativeUseLayerRegister v split tr k Ref
    let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
    let R := nativeUseLayerOriginalRawAt v split tr π raw b
    let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
    let gain := nativeUseLayerGainAt v split tr π b
    let finish := physicalReadPathEnd 0 (14*10)
    loadedSuffixPlain m V U R A 0 (14*10) q y (nativeUseClearLayerEncode v split tr b 0 φ) =
      loadedRecordFactor m R A gain 0 (14*10) q y •
        nativeUseClearLayerEncode v split tr b finish (nativeUseLayerLogicalTrajectory b φ finish) := by
  dsimp only
  let m := nativeUseLayerGroupWidth v
  let V := fun k => NativeUseLayerRegister v split tr k Ref
  let U := nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b
  let R := nativeUseLayerOriginalRawAt v split tr π raw b
  let A := nativeUseLayerOriginalAcceptAt v split tr π raw b
  let gain := nativeUseLayerGainAt v split tr π b
  let ideal (k : ℕ) := nativeUseClearLayerEncode v split tr b k (nativeUseLayerLogicalTrajectory b φ k)
  have hRow : ∀ k f (z : ↥(A k (R k))), nativeUseLayerGoodCut v k f →
      measuredWordSlice ((z : W v k) + f.1) *ᵥ (U k *ᵥ ideal k) = gain k f z • ideal (k+1) := by
    intro k f z h
    obtain ⟨hk,hLow⟩ := h
    let i : Fin (14*10) := ⟨k,hk⟩
    have hStep := nativeUseLayerEntangledStep v split tr π raw b i f z
      (nativeUseLayerLogicalTrajectory b φ k) z.2 hLow
    have hU : U k = nativeUseLayerDecodedPrepare (Ref := Ref) v split tr π i b := by
      unfold U nativeUseLayerDecodedPrepareAt
      rw [dif_pos hk]
    have hGain : gain k f z =
        nativeUseGroupGain v split tr π (b (nativeUseLayerAddress i).1) (nativeUseLayerGroup (nativeUseLayerAddress i).2)
          (((nativeUseLayerWordEquiv v i).prodCongr (nativeUseLayerWordEquiv v i)) f)
          (nativeUseLayerWordEquiv v i (z : W v k)) := by
      unfold gain nativeUseLayerGainAt
      rw [dif_pos hk]
    have hNext : nativeUseLayerLogicalTrajectory b φ (k+1) =
        nativeUseLayerGroupedLogicalStep b i (nativeUseLayerLogicalTrajectory b φ k) := by
      rw [nativeUseLayerLogicalTrajectory, dif_pos hk]
    rw [hU, hGain]
    exact hStep.trans (congrArg (fun X => _ • nativeUseClearLayerEncode v split tr b (k+1) X) hNext.symm)
  exact loadedSuffixPlain_idealRecord m V U R A ideal gain (nativeUseLayerGoodCut v) 0 (14*10)
    q y (nativeUseLayerGoodTape v) (fun _ _ _ h => h) hGood hRow

end QSampVerif.CCZInjection
