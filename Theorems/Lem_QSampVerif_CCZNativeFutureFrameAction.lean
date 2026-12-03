import Theorems.Lem_QSampVerif_CCZNativeFutureFrame

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical Kronecker

private abbrev Tail (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 11) :=
  NativeUseResourceTail v split tr s (10-s)

private theorem tensor_identity_rows {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (N : Matrix B B ℂ) (f : A → ℂ) (φ : B → ℂ) :
    ((1 : Matrix A A ℂ) ⊗ₖ N) *ᵥ (fun p => f p.1 * φ p.2) =
      fun p => f p.1 * (N *ᵥ φ) p.2 := by
  have h : ((1 : Matrix A A ℂ) ⊗ₖ N).submatrix (Equiv.refl (A × B)) (Equiv.refl (A × B)) =
      (1 : Matrix A A ℂ) ⊗ₖ N := rfl
  exact nativePureTensor_transform (Equiv.refl _) _ N h f φ

/-- In the original output ordering that puts the unopened bank first,
the inverse decoder frame acts on the live ciphertext alone. -/
theorem nativeUseFutureFrame_reindexed_action {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 10)
    (f : Tail v split tr s.succ → ℂ) (φ : NativeUseBareRegister v s.succ Ref → ℂ) :
    let E := nativeUseFutureEquiv v split tr s.succ Ref
    let M := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b s
    let N := nativeUseBareFrame (Ref := Ref) v split tr b s
    (Mᴴ.submatrix E.symm E.symm) *ᵥ (fun p => f p.1 * φ p.2) =
      fun p => f p.1 * (Nᴴ *ᵥ φ) p.2 := by
  dsimp only
  rw [nativeUseFutureFrame_adjoint_matrix]
  exact tensor_identity_rows _ f φ

/-- Reindexing after the actual physical frame gives the same reduced
action as applying the frame in the reordered output basis. -/
theorem nativeUseFutureFrame_actual_reindexed_action {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 10)
    (f : Tail v split tr s.succ → ℂ) (φ : NativeUseBareRegister v s.succ Ref → ℂ) :
    let E := nativeUseFutureEquiv v split tr s.succ Ref
    let M := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b s
    let N := nativeUseBareFrame (Ref := Ref) v split tr b s
    let tensor (p : Tail v split tr s.succ × NativeUseBareRegister v s.succ Ref) := f p.1 * φ p.2
    (Mᴴ *ᵥ (tensor ∘ E.symm.symm)) ∘ E.symm =
      fun p => f p.1 * (Nᴴ *ᵥ φ) p.2 := by
  dsimp only
  have hAct := nativeUseFutureFrame_reindexed_action v split tr b s f φ
  dsimp only at hAct
  exact (Matrix.submatrix_mulVec_equiv _ _ _ _).symm.trans hAct

end QSampVerif.CCZInjection
