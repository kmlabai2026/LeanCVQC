import Theorems.Lem_QSampVerif_CCZNativeGroupGain
import Theorems.Lem_QSampVerif_CCZNativeOriginalReplay
import Theorems.Lem_QSampVerif_CCZNativePlacedFirstDirect

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev LayerWord (v : ℕ) (k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev GroupWord (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2

private theorem groupWordCast_add (v : ℕ) {g h : NativeUseGroup} (e : g = h) (w q : GroupWord v g) :
    (Equiv.cast (congrArg (GroupWord v) e)) (w+q) =
      (Equiv.cast (congrArg (GroupWord v) e)) w + (Equiv.cast (congrArg (GroupWord v) e)) q := by
  cases e
  rfl

private theorem groupWordCast_lowWeight (v : ℕ) {g h : NativeUseGroup} (e : g = h)
    (q : GroupWord v g × GroupWord v g) :
    nativeUseGroupLowWeight v h (((Equiv.cast (congrArg (GroupWord v) e)).prodCongr
      (Equiv.cast (congrArg (GroupWord v) e))) q) ↔ nativeUseGroupLowWeight v g q := by
  cases e
  rfl

/-- The global-to-local raw-word coordinates preserve addition of the
Fourier bit-flip mask. -/
theorem nativeUseLayerWordEquiv_shift (v : ℕ) (k : Fin (14*10)) (w q : LayerWord v k) :
    nativeUseLayerWordEquiv v k (w+q) = nativeUseLayerWordEquiv v k w + nativeUseLayerWordEquiv v k q :=
  groupWordCast_add v (nativeUseLayerGroup_eq_local k) w q

/-- Grouping the physical packets does not change the low-weight test at
their actual local instruction. -/
theorem nativeUseLayerWordEquiv_lowWeight (v : ℕ) (k : Fin (14*10)) (q : LayerWord v k × LayerWord v k) :
    nativeUseGroupLowWeight v (nativeUseLayerGroup (nativeUseLayerAddress k).2)
      ((nativeUseLayerWordEquiv v k).prodCongr (nativeUseLayerWordEquiv v k) q) ↔
      nativeUseGroupLowWeight v (nativeUseLayerGroup k) q :=
  groupWordCast_lowWeight v (nativeUseLayerGroup_eq_local k) q

/-- The actual original verifier fiber of a layer row is the exact
compatible-word set of its addressed invocation under the placement map. -/
theorem nativeUseLayerOriginalAcceptAt_mem_group (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10)) (r w : LayerWord v k) :
    let s := (nativeUseLayerAddress k).2
    let i := (nativeUseLayerAddress k).1
    w ∈ nativeUseLayerOriginalAcceptAt v split tr π raw b k r ↔
      nativeUseLayerWordEquiv v k w ∈ nativeUseGroupAcceptSet v π (b i) (nativeUseLayerGroup s) := by
  dsimp only
  rw [nativeUseLayerOriginalAcceptAt, dif_pos k.isLt]
  let s := (nativeUseLayerAddress k).2
  let i := (nativeUseLayerAddress k).1
  let E := nativeUseLayerWordEquiv v k
  let R := NativeUseLayerSpectators v split tr k Unit
  let S := NativeUseCutSpectators v split tr s R
  let a := loadedNativeUseRound (Ref := S) (Out := Unit) v split tr π
    (nativeUseLayerGroup s) (raw i) (b i) 0
  change w ∈ (a.accept (E r)).map E.symm.toEmbedding ↔ _
  rw [Finset.mem_map_equiv]
  rw [loadedNativeUseRound_acceptSet]
  rfl

/-- The decoded row restriction of a placed native layer uses the shifted
word of the actual addressed cut, leaving all other invocations in its
jointly retained reference space. -/
theorem nativeUseLayerDecodedPrepare_slice_apply {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k : Fin (14*10)) (b : Fin 14 → UseDecodedRecord)
    (ψ : NativeUseLayerRegister v split tr k Ref → ℂ)
    (w : LayerWord v k) (x : NativeUseLayerRegister v split tr (k.val+1) Ref) :
    let D := nativeUseLayerInputEquiv v split tr Ref k
    let E := nativeUseLayerOutputEquiv v split tr Ref k
    let w' := nativeUseLayerWordEquiv v k w
    let U := nativeUsePlacedDecodedPrepare (Ref := NativeUseLayerSpectators v split tr k Ref)
      v split tr π (nativeUseLayerAddress k).2 (b (nativeUseLayerAddress k).1)
    (measuredWordSlice w *ᵥ (nativeUseLayerDecodedPrepare v split tr π k b *ᵥ ψ)) x =
      (measuredWordSlice w' *ᵥ (U *ᵥ (ψ ∘ D.symm))) (E x) := by
  dsimp only
  rw [nativeMeasuredWordSlice_mulVec, nativeMeasuredWordSlice_mulVec]
  unfold nativeUseLayerDecodedPrepare
  exact congrFun (Matrix.submatrix_mulVec_equiv _ ψ _ _) (w,x)

end QSampVerif.CCZInjection
