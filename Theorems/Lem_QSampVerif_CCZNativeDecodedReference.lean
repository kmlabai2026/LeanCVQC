import Theorems.Lem_QSampVerif_CCZNativePlacedReference
import Theorems.Lem_QSampVerif_CCZNativeClearFrames
import Theorems.Lem_QSampVerif_CCZNativeReadMass

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 950000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev W (v : ℕ) (s : Fin 10) := Fin ((nativeUseLayerGroup s).width v) → ZMod 2

private theorem frame_row {A B C R : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype R] [DecidableEq R]
    (M : Matrix A A ℂ) (N : Matrix B B ℂ) (D : Matrix C C ℂ) (φ : A × (B × (C × R)) → ℂ)
    (a : A) (b : B) (c : C) (r : R) :
    ((M ⊗ₖ (N ⊗ₖ (D ⊗ₖ (1 : Matrix R R ℂ)))) *ᵥ φ) (a,b,c,r) =
      ∑ x, ∑ y, ∑ z, M a x * (N b y * D c z) * φ (x,y,z,r) := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.one_apply,
    mul_ite,mul_zero,mul_one,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

private theorem frame_mulRef {A B C R S : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (M : Matrix A A ℂ) (N : Matrix B B ℂ) (D : Matrix C C ℂ) (p : R → S) (f : R → ℂ)
    (φ : A × (B × (C × S)) → ℂ) (a : A) (b : B) (c : C) (r : R) :
    ((M ⊗ₖ (N ⊗ₖ (D ⊗ₖ (1 : Matrix R R ℂ)))) *ᵥ
      (fun z : A × (B × (C × R)) => f z.2.2.2 * φ (z.1,z.2.1,z.2.2.1,p z.2.2.2))) (a,b,c,r) =
      f r * ((M ⊗ₖ (N ⊗ₖ (D ⊗ₖ (1 : Matrix S S ℂ)))) *ᵥ φ) (a,b,c,p r) := by
  rw [frame_row,frame_row,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [mul_left_comm]

/-- The actual cleared decoded frame leaves any independent reference
untouched, even with arbitrary encoded or malformed live ciphertext. -/
theorem nativeUseOutputFrameAdj_mulRef {R S : Type*} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 10) (p : R → S) (f : R → ℂ)
    (φ : NativeUseRegister v split tr s.succ S → ℂ) (x : NativeUseRegister v split tr s.succ R) :
    ((nativeUseOutputFrameMatrix v split tr b s)ᴴ *ᵥ
      (fun z : NativeUseRegister v split tr s.succ R => f z.2.2.2 * φ (nativeUseMapRef v split tr s.succ p z))) x =
    f x.2.2.2 * ((nativeUseOutputFrameMatrix v split tr b s)ᴴ *ᵥ φ) (nativeUseMapRef v split tr s.succ p x) := by
  rcases x with ⟨a,t,c,r⟩
  simp only [nativeUseOutputFrameMatrix,nativeUseMapRef,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
  exact frame_mulRef _ _ _ p f φ a t c r

private theorem placedDecoded_apply_frame {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10)
    (w : W v s) (ψ : NativeUseRegister v split tr s.castSucc Ref → ℂ) :
    measuredWordSlice w *ᵥ (nativeUsePlacedDecodedPrepare v split tr π s b *ᵥ ψ) =
      (nativeUseOutputFrameMatrix v split tr b s)ᴴ *ᵥ
        (measuredWordSlice w *ᵥ (nativeUsePlacedClearPrepare v split tr π s *ᵥ ψ)) := by
  rw [Matrix.mulVec_mulVec,nativeUsePlacedDecodedPrepare_slice,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]

/-- Any decoded native read and its inverse frame act only on their own
physical invocation. Arbitrary spectator amplitudes can carry other
invocations or an exceptional earlier bad coordinate. -/
theorem nativeUsePlacedDecodedRead_mulRef {R S : Type*} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10)
    (p : R → S) (f : R → ℂ) (φ : NativeUseRegister v split tr s.castSucc S → ℂ)
    (w : W v s) (x : NativeUseRegister v split tr s.succ R) :
    let χ (z : NativeUseRegister v split tr s.castSucc R) := f z.2.2.2 * φ (nativeUseMapRef v split tr s.castSucc p z)
    (measuredWordSlice w *ᵥ (nativeUsePlacedDecodedPrepare v split tr π s b *ᵥ χ)) x =
      f x.2.2.2 * (measuredWordSlice w *ᵥ (nativeUsePlacedDecodedPrepare v split tr π s b *ᵥ φ))
        (nativeUseMapRef v split tr s.succ p x) := by
  dsimp only
  let χ (z : NativeUseRegister v split tr s.castSucc R) := f z.2.2.2 * φ (nativeUseMapRef v split tr s.castSucc p z)
  let L := measuredWordSlice w *ᵥ (nativeUsePlacedClearPrepare v split tr π s *ᵥ φ)
  have hRow : measuredWordSlice w *ᵥ (nativeUsePlacedClearPrepare v split tr π s *ᵥ χ) =
      fun z : NativeUseRegister v split tr s.succ R => f z.2.2.2 * L (nativeUseMapRef v split tr s.succ p z) := by
    funext z
    unfold L
    rw [nativeMeasuredWordSlice_mulVec,nativeMeasuredWordSlice_mulVec,
      nativeUsePlacedClearPrepare_apply,nativeUsePlacedClearPrepare_apply]
    exact nativeUsePlacedPrepare_mulRef v split tr s p f φ
      (nativeUseGroupClearWordEquiv v π (nativeUseLayerGroup s) w) z
  rw [placedDecoded_apply_frame,placedDecoded_apply_frame,hRow]
  exact nativeUseOutputFrameAdj_mulRef v split tr b s p f L x

end QSampVerif.CCZInjection
