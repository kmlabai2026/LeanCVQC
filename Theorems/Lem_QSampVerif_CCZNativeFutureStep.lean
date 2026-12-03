import Theorems.Lem_QSampVerif_CCZNativeFutureReplay

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxRecDepth 3500
set_option maxHeartbeats 600000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev W (v : ℕ) (s : Fin 10) := Fin ((nativeUseLayerGroup s).width v) → ZMod 2

private abbrev Tail (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 11) :=
  NativeUseResourceTail v split tr s (10-s)

private theorem composition_cancel {α β γ : Type*} (E : α ≃ β) (f : α → γ) (g : β → γ)
    (h : f ∘ E.symm = g) : f = g ∘ E := by
  funext a
  have hf := congrFun h (E a)
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hf

private theorem nativeUseFutureFrame_action_composed {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 10) (f : Tail v split tr s.succ → ℂ)
    (φ : NativeUseBareRegister v s.succ Ref → ℂ) :
    let E := nativeUseFutureEquiv v split tr s.succ Ref
    let M := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b s
    let N := nativeUseBareFrame (Ref := Ref) v split tr b s
    let tensor (p : Tail v split tr s.succ × NativeUseBareRegister v s.succ Ref) := f p.1 * φ p.2
    Mᴴ *ᵥ (tensor ∘ E.symm.symm) =
      (fun p : Tail v split tr s.succ × NativeUseBareRegister v s.succ Ref => f p.1 * (Nᴴ *ᵥ φ) p.2) ∘ E := by
  exact composition_cancel _ _ _ (nativeUseFutureFrame_actual_reindexed_action v split tr b s f φ)


theorem nativeUseFutureTensor_canonical {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 11) (τ : NativeUseBareRegister v s Ref → ℂ) :
    let f := nativeUseClearResourceTail v split tr b s (10-(s : ℕ))
    let E := nativeUseFutureEquiv v split tr s Ref
    nativeUseFutureTensor v split tr b s τ = (fun p => f p.1 * τ p.2) ∘ E := by
  dsimp only
  funext x
  rcases x with ⟨work,unopened,retired,ref⟩
  rfl

/-- The inverse frame of an actual decoded cut only acts on the live tensor. -/
theorem nativeUseFutureFrame_action {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 10) (τ : NativeUseBareRegister v s.succ Ref → ℂ) :
    let F := (nativeUseOutputFrameMatrix (Ref := Ref) v split tr b s)ᴴ
    let N := (nativeUseBareFrame (Ref := Ref) v split tr b s)ᴴ
    F *ᵥ nativeUseFutureTensor v split tr b s.succ τ =
      nativeUseFutureTensor v split tr b s.succ (N *ᵥ τ) := by
  dsimp only
  let f := nativeUseClearResourceTail v split tr b s.succ (10-(s.succ : ℕ))
  rw [nativeUseFutureTensor_canonical, nativeUseFutureTensor_canonical]
  exact nativeUseFutureFrame_action_composed v split tr b s f τ

/-- The whole original decoded cut equals its on-demand version, with
the unopened bank in its original tensor coordinates. -/
theorem nativeUsePlacedDecodedStep_futureTensor {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10)
    (ψ : NativeUseBareRegister v s.castSucc Ref → ℂ) (w : W v s) :
    let τ := measuredWordSlice w *ᵥ (nativeUseBarePrepare v split tr π b s *ᵥ ψ)
    measuredWordSlice w *ᵥ (nativeUsePlacedDecodedPrepare v split tr π s b *ᵥ
      nativeUseFutureTensor v split tr b s.castSucc ψ) =
      nativeUseFutureTensor v split tr b s.succ ((nativeUseBareFrame v split tr b s)ᴴ *ᵥ τ) := by
  dsimp only
  exact (nativeUsePlacedDecoded_preFrame_futureTensor v split tr π b s ψ w).trans
    (nativeUseFutureFrame_action v split tr b s _)

end QSampVerif.CCZInjection
