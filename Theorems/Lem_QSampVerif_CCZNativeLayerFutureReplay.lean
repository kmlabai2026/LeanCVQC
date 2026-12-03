import Theorems.Lem_QSampVerif_CCZNativeLayerFutureLayout
import Theorems.Lem_QSampVerif_CCZNativeFutureStep

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1100000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

private noncomputable instance {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10)) :
    Fintype (NativeUseLayerSpectators v split tr k Ref) := by
  unfold NativeUseLayerSpectators
  infer_instance

private noncomputable instance {Ref : Type*} [Fintype Ref] (v : ℕ) (k : Fin (14*10)) :
    Fintype (NativeUseLayerBareSpectators v k Ref) := by
  unfold NativeUseLayerBareSpectators
  infer_instance

private noncomputable instance {Ref : Type*} (v : ℕ) (k : Fin (14*10)) :
    DecidableEq (NativeUseLayerBareSpectators v k Ref) := Classical.decEq _

/-- At any of the original 140 cuts, the preloaded physical computation
equals the actual on-demand computation while preserving the other
thirteen unopened resource banks and all entanglement of the live state. -/
theorem nativeUseLayerDecodedStep_futureTensor {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10))
    (ψ : NativeUseLayerBareRegister v k Ref → ℂ) (w : W v k) :
    measuredWordSlice w *ᵥ (nativeUseLayerDecodedPrepare v split tr π k b *ᵥ
      nativeUseLayerFutureTensor v split tr b k ψ) =
      nativeUseLayerFutureTensor v split tr b (k.val+1) (nativeUseLayerBareCorrection v split tr b k *ᵥ
        (measuredWordSlice w *ᵥ (nativeUseLayerBarePrepare v split tr π b k *ᵥ ψ))) := by
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let R := NativeUseLayerSpectators v split tr k Ref
  let S := NativeUseLayerBareSpectators v k Ref
  let D := nativeUseLayerInputEquiv v split tr Ref k
  let E := nativeUseLayerOutputEquiv v split tr Ref k
  let B := nativeUseLayerBareInputEquiv v k Ref
  let C := nativeUseLayerBareOutputEquiv v k Ref
  let L := nativeUseLayerWordEquiv v k
  let f := nativeUseLayerOtherFuture (Ref := Ref) v split tr b k
  let p := nativeUseLayerOtherForget (Ref := Ref) v split tr k
  let φ := ψ ∘ B.symm
  let χ (z : NativeUseBareRegister v s.castSucc R) := f z.2.2 * φ (nativeUseBareMapRef v s.castSucc p z)
  let q (z : NativeUseBareRegister v s.succ R) := f z.2.2 *
    ((nativeUseBareFrame v split tr (b i) s)ᴴ *ᵥ (measuredWordSlice (L w) *ᵥ
      (nativeUseBarePrepare v split tr π (b i) s *ᵥ φ))) (nativeUseBareMapRef v s.succ p z)
  let bare := nativeUseLayerBareCorrection v split tr b k *ᵥ
    (measuredWordSlice w *ᵥ (nativeUseLayerBarePrepare v split tr π b k *ᵥ ψ))
  have hBare : bare ∘ C.symm =
      (nativeUseBareFrame v split tr (b i) s)ᴴ *ᵥ
        (measuredWordSlice (L w) *ᵥ (nativeUseBarePrepare v split tr π (b i) s *ᵥ φ)) := by
    funext y
    have h := nativeUseLayerBareStep_apply v split tr π b k ψ w (C.symm y)
    dsimp only at h
    change bare (C.symm y) = ((nativeUseBareFrame v split tr (b i) s)ᴴ *ᵥ
      (measuredWordSlice (L w) *ᵥ (nativeUseBarePrepare v split tr π (b i) s *ᵥ φ))) (C (C.symm y)) at h
    exact h.trans (congrArg _ (C.apply_symm_apply y))
  have hIn : nativeUseLayerFutureTensor v split tr b k ψ ∘ D.symm =
      nativeUseFutureTensor v split tr (b i) s.castSucc χ :=
    nativeUseLayerFutureTensor_inputFocus v split tr b k ψ
  have hOut : nativeUseLayerFutureTensor v split tr b (k.val+1) bare =
      (nativeUseFutureTensor v split tr (b i) s.succ q) ∘ E := by
    have h := nativeUseLayerFutureTensor_outputFocus v split tr b k bare
    dsimp only at h
    change _ = (nativeUseFutureTensor v split tr (b i) s.succ
      (fun z : NativeUseBareRegister v s.succ R => f z.2.2 * (bare ∘ C.symm) (nativeUseBareMapRef v s.succ p z))) ∘ E at h
    rw [hBare] at h
    exact h
  let τ := measuredWordSlice (L w) *ᵥ (nativeUseBarePrepare v split tr π (b i) s *ᵥ χ)
  let N := (nativeUseBareFrame (Ref := R) v split tr (b i) s)ᴴ
  have hCore : N *ᵥ τ = q := by
    funext y
    exact nativeUseBareDecoded_mulRef v split tr π (b i) s p f φ (L w) y
  have hLocal : measuredWordSlice (L w) *ᵥ (nativeUsePlacedDecodedPrepare v split tr π s (b i) *ᵥ
      nativeUseFutureTensor v split tr (b i) s.castSucc χ) =
      nativeUseFutureTensor v split tr (b i) s.succ (N *ᵥ τ) :=
    nativeUsePlacedDecodedStep_futureTensor (Ref := R) v split tr π (b i) s χ (L w)
  have hFocused := hLocal.trans (congrArg (nativeUseFutureTensor v split tr (b i) s.succ) hCore)
  funext x
  rw [nativeUseLayerDecodedPrepare_slice_apply, hIn, hOut]
  exact congrFun hFocused (E x)

end QSampVerif.CCZInjection
