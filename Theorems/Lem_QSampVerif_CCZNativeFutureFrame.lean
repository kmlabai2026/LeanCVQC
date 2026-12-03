import Theorems.Lem_QSampVerif_CCZNativeFutureTensor
import Theorems.Lem_QSampVerif_CCZNativeReadMass

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical Kronecker

private abbrev W (v : ℕ) (s : Fin 10) := Fin ((nativeUseLayerGroup s).width v) → ZMod 2

/-- The unopened tensor and all working and retired ciphertext coordinates
form the two exact register factors at this boundary. -/
def nativeUseFutureEquiv (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 11) (Ref : Type*) :
    NativeUseRegister v split tr s Ref ≃
      NativeUseResourceTail v split tr s (10-s) × NativeUseBareRegister v s Ref where
  toFun x := (x.2.1,x.1,x.2.2)
  invFun x := (x.2.1,x.1,x.2.2)
  left_inv := by rintro ⟨w,t,l,r⟩; rfl
  right_inv := by rintro ⟨t,w,l,r⟩; rfl

theorem nativeUseFutureFrame_matrix {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 10) :
    let E := nativeUseFutureEquiv v split tr s.succ Ref
    let M := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b s
    let N := nativeUseBareFrame (Ref := Ref) v split tr b s
    M.submatrix E.symm E.symm = (1 : Matrix _ _ ℂ) ⊗ₖ N := by
  dsimp only
  ext ⟨t,w,l,r⟩ ⟨u,w',l',r'⟩
  let work := packetBankPadMatrix (Equiv.refl (Positions v))
    (fun j => ⟨dataMask (nativeUseWorkingFrame split tr b s j).1,dataMask (nativeUseWorkingFrame split tr b s j).2⟩)
  let lower := packetBankPadMatrix (Equiv.refl (Positions v))
    (fun j => ⟨dataMask (nativeUseLowerFrame split tr b s j).1,dataMask (nativeUseLowerFrame split tr b s j).2⟩)
  let pad : Matrix (NativeUseResourceTail v split tr s.succ (10-(s.succ:ℕ)))
    (NativeUseResourceTail v split tr s.succ (10-(s.succ:ℕ))) ℂ := 1
  let z := lower l l' * (1 : Matrix Ref Ref ℂ) r r'
  change work w w' * (pad t u * z) = pad t u * (work w w' * z)
  exact mul_left_comm _ _ _

private theorem identity_tensor_mulVec {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (F : Matrix B B ℂ) (f : A → ℂ) (φ : B → ℂ) (a : A) (b : B) :
    (((1 : Matrix A A ℂ) ⊗ₖ F) *ᵥ (fun x => f x.1 * φ x.2)) (a,b) =
      f a * (F *ᵥ φ) b := by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp only [Matrix.kronecker_apply, Matrix.one_apply, if_true, one_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

theorem nativePureTensor_transform {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A]
    (E : C ≃ A × B) (M : Matrix C C ℂ) (N : Matrix B B ℂ)
    (h : M.submatrix E.symm E.symm = (1 : Matrix A A ℂ) ⊗ₖ N)
    (f : A → ℂ) (φ : B → ℂ) :
    M *ᵥ (fun x => f (E x).1 * φ (E x).2) =
      fun x => f (E x).1 * (N *ᵥ φ) (E x).2 := by
  let tensor (x : A × B) := f x.1 * φ x.2
  have he := Matrix.submatrix_mulVec_equiv M tensor E.symm E.symm
  rw [h] at he
  funext x
  have hx := congrFun he (E x)
  change (((1 : Matrix A A ℂ) ⊗ₖ N) *ᵥ tensor) (E x) = (M *ᵥ (tensor ∘ E)) (E.symm (E x)) at hx
  rw [Equiv.symm_apply_apply] at hx
  exact hx.symm.trans (identity_tensor_mulVec N f φ (E x).1 (E x).2)

private theorem adjoint_tensor_reindex {A B C : Type*} [DecidableEq A]
    (E : C ≃ A × B) (M : Matrix C C ℂ) (N : Matrix B B ℂ)
    (h : M.submatrix E.symm E.symm = (1 : Matrix A A ℂ) ⊗ₖ N) :
    Mᴴ.submatrix E.symm E.symm = (1 : Matrix A A ℂ) ⊗ₖ Nᴴ := by
  rw [← Matrix.conjTranspose_submatrix, h, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-- In the original reordered basis, the inverse decoder frame has
identity action on every unopened resource packet. -/
theorem nativeUseFutureFrame_adjoint_matrix {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 10) :
    let E := nativeUseFutureEquiv v split tr s.succ Ref
    let M := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b s
    let N := nativeUseBareFrame (Ref := Ref) v split tr b s
    Mᴴ.submatrix E.symm E.symm = (1 : Matrix _ _ ℂ) ⊗ₖ Nᴴ := by
  dsimp only
  exact adjoint_tensor_reindex _ _ _ (nativeUseFutureFrame_matrix (Ref := Ref) v split tr b s)

end QSampVerif.CCZInjection
