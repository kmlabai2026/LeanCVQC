import Theorems.Lem_QSampVerif_CCZNativeBareSpectators

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical Kronecker

private abbrev W (v : ℕ) (s : Fin 10) := Fin ((nativeUseLayerGroup s).width v) → ZMod 2

private theorem tensor_frame_row {A B R : Type*} [Fintype A] [Fintype B] [Fintype R] [DecidableEq R]
    (M : Matrix A A ℂ) (N : Matrix B B ℂ) (φ : A × (B × R) → ℂ) (a : A) (b : B) (r : R) :
    ((M ⊗ₖ (N ⊗ₖ (1 : Matrix R R ℂ))) *ᵥ φ) (a,b,r) = ∑ x, ∑ y, M a x * N b y * φ (x,y,r) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, mul_ite, mul_zero, mul_one, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem tensor_frame_mulRef {A B R S : Type*} [Fintype A] [Fintype B] [Fintype R] [Fintype S]
    [DecidableEq R] [DecidableEq S] (M : Matrix A A ℂ) (N : Matrix B B ℂ)
    (project : R → S) (f : R → ℂ) (φ : A × (B × S) → ℂ) (x : A × (B × R)) :
    ((M ⊗ₖ (N ⊗ₖ (1 : Matrix R R ℂ))) *ᵥ (fun z : A × (B × R) => f z.2.2 * φ (z.1,z.2.1,project z.2.2))) x =
      f x.2.2 * ((M ⊗ₖ (N ⊗ₖ (1 : Matrix S S ℂ))) *ᵥ φ) (x.1,x.2.1,project x.2.2) := by
  rcases x with ⟨a,b,r⟩
  rw [tensor_frame_row,tensor_frame_row,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- The inverse decoded frame leaves factors stored in its retained
reference coordinates outside the live working operation. -/
theorem nativeUseBareFrameAdj_mulRef {R S : Type*} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 10)
    (project : R → S) (f : R → ℂ) (φ : NativeUseBareRegister v s.succ S → ℂ)
    (x : NativeUseBareRegister v s.succ R) :
    ((nativeUseBareFrame v split tr b s)ᴴ *ᵥ
      (fun z : NativeUseBareRegister v s.succ R => f z.2.2 * φ (nativeUseBareMapRef v s.succ project z))) x =
      f x.2.2 * ((nativeUseBareFrame v split tr b s)ᴴ *ᵥ φ) (nativeUseBareMapRef v s.succ project x) := by
  simp only [nativeUseBareFrame,nativeUseBareMapRef,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
  exact tensor_frame_mulRef _ _ project f φ x

/-- A whole reduced decoded step, including preparation, reading the
shifted word and applying the exact frame, keeps spectators coherent. -/
theorem nativeUseBareDecoded_mulRef {R S : Type*} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10)
    (project : R → S) (f : R → ℂ) (φ : NativeUseBareRegister v s.castSucc S → ℂ)
    (w : W v s) (x : NativeUseBareRegister v s.succ R) :
    ((nativeUseBareFrame v split tr b s)ᴴ *ᵥ (measuredWordSlice w *ᵥ
      (nativeUseBarePrepare v split tr π b s *ᵥ
        (fun z : NativeUseBareRegister v s.castSucc R => f z.2.2 * φ (nativeUseBareMapRef v s.castSucc project z))))) x =
      f x.2.2 * ((nativeUseBareFrame v split tr b s)ᴴ *ᵥ (measuredWordSlice w *ᵥ
        (nativeUseBarePrepare v split tr π b s *ᵥ φ))) (nativeUseBareMapRef v s.succ project x) := by
  let Ξ := measuredWordSlice w *ᵥ (nativeUseBarePrepare v split tr π b s *ᵥ φ)
  let χ (z : NativeUseBareRegister v s.castSucc R) := f z.2.2 * φ (nativeUseBareMapRef v s.castSucc project z)
  have hRow : measuredWordSlice w *ᵥ (nativeUseBarePrepare v split tr π b s *ᵥ χ) =
      fun z : NativeUseBareRegister v s.succ R => f z.2.2 * Ξ (nativeUseBareMapRef v s.succ project z) := by
    funext z
    unfold Ξ
    rw [nativeMeasuredWordSlice_mulVec,nativeMeasuredWordSlice_mulVec]
    exact nativeUseBarePrepare_mulRef v split tr π b s project f φ w z
  change ((nativeUseBareFrame v split tr b s)ᴴ *ᵥ (measuredWordSlice w *ᵥ
    (nativeUseBarePrepare v split tr π b s *ᵥ χ))) x =
    f x.2.2 * ((nativeUseBareFrame v split tr b s)ᴴ *ᵥ Ξ) (nativeUseBareMapRef v s.succ project x)
  rw [hRow]
  exact nativeUseBareFrameAdj_mulRef v split tr b s project f Ξ x

end QSampVerif.CCZInjection
