import Theorems.Lem_QSampVerif_CCZNativeLayerAcceptFiber
import Theorems.Lem_QSampVerif_CCZNativeClearSteps

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Classical

private abbrev Word (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

private noncomputable instance {Ref : Type*} [Fintype Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10)) :
    Fintype (NativeUseLayerSpectators v split tr k Ref) := by
  unfold NativeUseLayerSpectators
  infer_instance

/-- Exact low-weight transition of the complete fourteen-use physical
schedule, with the addressed clear local state focused from the actual
joint working register. The coefficient knows only the original compatible
refinement and the complete outer Fourier record at this cut. -/
theorem nativeUseLayerClearStep {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (k : Fin (14*10)) (q : Word v k × Word v k) (w : Word v k)
    (φ : Qubits (nativeUseWorkingCount (nativeUseLayerAddress k).2.castSucc) →
      NativeUseLayerSpectators v split tr k Ref → ℂ)
    (hW : w ∈ nativeUseLayerOriginalAcceptAt v split tr π raw b k (nativeUseLayerOriginalRawAt v split tr π raw b k))
    (hLow : nativeUseGroupLowWeight v (nativeUseLayerGroup k) q) :
    let i := (nativeUseLayerAddress k).1
    let s := (nativeUseLayerAddress k).2
    let D := nativeUseLayerInputEquiv v split tr Ref k
    let E := nativeUseLayerOutputEquiv v split tr Ref k
    let K := nativeUseLayerWordEquiv v k
    let q' := (K.prodCongr K) q
    let gain := nativeUseGroupGain v split tr π (b i) (nativeUseLayerGroup s) q' (K w)
    let ψ := (nativeUseClearBoundary v split tr (b i) s.castSucc φ) ∘ D
    measuredWordSlice (w+q.1) *ᵥ (nativeUseLayerDecodedPrepare v split tr π k b *ᵥ ψ) =
      gain • ((nativeUseClearBoundary v split tr (b i) s.succ (nativeUseGroupedLogicalStep (b i) s φ)) ∘ E) := by
  dsimp only
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let D := nativeUseLayerInputEquiv v split tr Ref k
  let E := nativeUseLayerOutputEquiv v split tr Ref k
  let K := nativeUseLayerWordEquiv v k
  let q' := (K.prodCongr K) q
  let R := NativeUseLayerSpectators v split tr k Ref
  let ψ := nativeUseClearBoundary v split tr (b i) s.castSucc φ
  funext x
  rw [nativeUseLayerDecodedPrepare_slice_apply, nativeUseLayerWordEquiv_shift]
  have hCompose : (ψ ∘ D) ∘ D.symm = ψ := by funext x; simp
  change (measuredWordSlice (K w + q'.1) *ᵥ
    (nativeUsePlacedDecodedPrepare (Ref := R) v split tr π s (b i) *ᵥ ((ψ ∘ D) ∘ D.symm))) (E x) = _
  rw [hCompose]
  have hw' := (nativeUseLayerOriginalAcceptAt_mem_group v split tr π raw b k
    (nativeUseLayerOriginalRawAt v split tr π raw b k) w).1 hW
  have hlow' := (nativeUseLayerWordEquiv_lowWeight v k q).2 hLow
  exact congrFun (nativeUseClearStep v split tr π (b i) s φ q' (K w) hw' hlow') (E x)

end QSampVerif.CCZInjection
