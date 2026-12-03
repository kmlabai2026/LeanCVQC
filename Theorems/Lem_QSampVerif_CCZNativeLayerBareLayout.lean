import Theorems.Lem_QSampVerif_CCZNativeBareCausality
import Theorems.Lem_QSampVerif_CCZNativeLayerAcceptFiber

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- Joint working and already retired rows of every invocation, sharing
an arbitrary retained reference. Future resources have their own factors. -/
abbrev NativeUseLayerBareRegister (v k : ℕ) (Ref : Type*) :=
  (∀ i : Fin 14, NativeUseBareRegister v (nativeUseLayerStage k i) Unit) × Ref

private abbrev Off (k : Fin (14*10)) := {j : Fin 14 // j ≠ (nativeUseLayerAddress k).1}

abbrev NativeUseLayerBareSpectators (v : ℕ) (k : Fin (14*10)) (Ref : Type*) :=
  (∀ j : Off k, NativeUseBareRegister v (nativeUseLayerStage k j.1) Unit) × Ref

private noncomputable instance {Ref : Type*} [Fintype Ref] (v : ℕ) (k : Fin (14*10)) :
    Fintype (NativeUseLayerBareSpectators v k Ref) := by
  unfold NativeUseLayerBareSpectators
  infer_instance

private noncomputable instance {Ref : Type*} (v : ℕ) (k : Fin (14*10)) :
    DecidableEq (NativeUseLayerBareSpectators v k Ref) := Classical.decEq _

private def attachBareRef (v : ℕ) (s : Fin 11) (Ref : Type*) :
    NativeUseBareRegister v s Unit × Ref ≃ NativeUseBareRegister v s Ref where
  toFun x := (x.1.1,x.1.2.1,x.2)
  invFun x := ((x.1,x.2.1,()),x.2.2)
  left_inv x := by rcases x with ⟨⟨_,_,⟨⟩⟩,_⟩; rfl
  right_inv _ := rfl

/-- Focus the same working invocation as the original physical cut, with
the other thirteen reduced registers retained in its reference. -/
def nativeUseLayerBareInputEquiv (v : ℕ) (k : Fin (14*10)) (Ref : Type*) :
    NativeUseLayerBareRegister v k Ref ≃
      NativeUseBareRegister v (nativeUseLayerAddress k).2.castSucc (NativeUseLayerBareSpectators v k Ref) :=
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let D := Equiv.piSplitAt i (fun j => NativeUseBareRegister v (nativeUseLayerStage k j) Unit)
  let E := Equiv.cast (congrArg (fun s => NativeUseBareRegister v s Unit) (nativeUseLayerStage_before k))
  (D.prodCongr (Equiv.refl Ref)).trans
    ((Equiv.prodAssoc _ _ _).trans
      ((E.prodCongr (Equiv.refl _)).trans (attachBareRef v s.castSucc (NativeUseLayerBareSpectators v k Ref))))

/-- Restore the selected invocation at its actual next stage. Each
untouched invocation is transported through the original stage agreement. -/
def nativeUseLayerBareOutputEquiv (v : ℕ) (k : Fin (14*10)) (Ref : Type*) :
    NativeUseLayerBareRegister v (k.val+1) Ref ≃
      NativeUseBareRegister v (nativeUseLayerAddress k).2.succ (NativeUseLayerBareSpectators v k Ref) :=
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let D := Equiv.piSplitAt i (fun j => NativeUseBareRegister v (nativeUseLayerStage (k.val+1) j) Unit)
  let E := Equiv.cast (congrArg (fun s => NativeUseBareRegister v s Unit) (nativeUseLayerStage_after k))
  let S := Equiv.piCongrRight fun j : Off k => Equiv.cast
    (congrArg (fun s => NativeUseBareRegister v s Unit) (nativeUseLayerStage_other k j.1 j.2))
  (D.prodCongr (Equiv.refl Ref)).trans
    ((Equiv.prodAssoc _ _ _).trans
      ((E.prodCongr (S.prodCongr (Equiv.refl Ref))).trans (attachBareRef v s.succ (NativeUseLayerBareSpectators v k Ref))))

/-- The actual placed native preparation acting on the joint reduced
working and retired register, with the resource supplied on demand. -/
noncomputable def nativeUseLayerBarePrepare {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10)) :
    Matrix (W v k × NativeUseLayerBareRegister v (k.val+1) Ref) (NativeUseLayerBareRegister v k Ref) ℂ :=
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  (nativeUseBarePrepare (Ref := NativeUseLayerBareSpectators v k Ref) v split tr π (b i) s).submatrix
    ((nativeUseLayerWordEquiv v k).prodCongr (nativeUseLayerBareOutputEquiv v k Ref)) (nativeUseLayerBareInputEquiv v k Ref)

/-- The original placed unitary decoded correction on the residual state
after its raw word is observed. -/
noncomputable def nativeUseLayerBareCorrection {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10)) :
    Matrix (NativeUseLayerBareRegister v (k.val+1) Ref) (NativeUseLayerBareRegister v (k.val+1) Ref) ℂ :=
  ((nativeUseBareFrame (Ref := NativeUseLayerBareSpectators v k Ref) v split tr (b (nativeUseLayerAddress k).1)
      (nativeUseLayerAddress k).2)ᴴ).submatrix (nativeUseLayerBareOutputEquiv v k Ref) (nativeUseLayerBareOutputEquiv v k Ref)

theorem nativeUseLayerBarePrepare_isometry {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10)) :
    let P := nativeUseLayerBarePrepare (Ref := Ref) v split tr π b k
    Pᴴ * P = 1 := by
  dsimp only [nativeUseLayerBarePrepare]
  rw [Matrix.conjTranspose_submatrix]
  let A := nativeUseBarePrepare (Ref := NativeUseLayerBareSpectators v k Ref) v split tr π
    (b (nativeUseLayerAddress k).1) (nativeUseLayerAddress k).2
  let C := nativeUseLayerBareInputEquiv v k Ref
  let B := (nativeUseLayerWordEquiv v k).prodCongr (nativeUseLayerBareOutputEquiv v k Ref)
  have h := Matrix.submatrix_mul_equiv Aᴴ A C B C
  have hu : Aᴴ * A = 1 := nativeUseBarePrepare_isometry v split tr π _ _
  rw [hu, Matrix.submatrix_one_equiv] at h
  exact h

theorem nativeUseLayerBareCorrection_isometry {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10)) :
    let F := nativeUseLayerBareCorrection (Ref := Ref) v split tr b k
    Fᴴ * F = 1 := by
  dsimp only [nativeUseLayerBareCorrection]
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_conjTranspose,
    nativeUseBareFrame_unitary, Matrix.submatrix_one_equiv]

/-- Evaluating the jointly placed reduced decoded branch is evaluation
of the addressed local reduced branch at the exact focus. -/
theorem nativeUseLayerBareStep_apply {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10))
    (ψ : NativeUseLayerBareRegister v k Ref → ℂ) (w : W v k)
    (x : NativeUseLayerBareRegister v (k.val+1) Ref) :
    let C := nativeUseLayerBareOutputEquiv v k Ref
    let D := nativeUseLayerBareInputEquiv v k Ref
    let E := nativeUseLayerWordEquiv v k
    let i := (nativeUseLayerAddress k).1
    let s := (nativeUseLayerAddress k).2
    (nativeUseLayerBareCorrection v split tr b k *ᵥ
      (measuredWordSlice w *ᵥ (nativeUseLayerBarePrepare v split tr π b k *ᵥ ψ))) x =
      ((nativeUseBareFrame v split tr (b i) s)ᴴ *ᵥ
        (measuredWordSlice (E w) *ᵥ (nativeUseBarePrepare v split tr π (b i) s *ᵥ (ψ ∘ D.symm)))) (C x) := by
  dsimp only
  let C := nativeUseLayerBareOutputEquiv v k Ref
  let D := nativeUseLayerBareInputEquiv v k Ref
  let E := nativeUseLayerWordEquiv v k
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let J := nativeUseBarePrepare (Ref := NativeUseLayerBareSpectators v k Ref) v split tr π (b i) s
  let F := (nativeUseBareFrame (Ref := NativeUseLayerBareSpectators v k Ref) v split tr (b i) s)ᴴ
  let φ := measuredWordSlice (E w) *ᵥ (J *ᵥ (ψ ∘ D.symm))
  have hRow : measuredWordSlice w *ᵥ (nativeUseLayerBarePrepare v split tr π b k *ᵥ ψ) = φ ∘ C := by
    funext y
    unfold φ
    simp only [nativeMeasuredWordSlice_mulVec,Function.comp_apply]
    exact congrFun (Matrix.submatrix_mulVec_equiv J ψ (E.prodCongr C) D) (w,y)
  rw [hRow]
  have ht := Matrix.submatrix_mulVec_equiv F (φ ∘ C) C C
  have hCancel : (φ ∘ C) ∘ C.symm = φ := by
    funext z
    simp only [Function.comp_apply,Equiv.apply_symm_apply]
  rw [hCancel] at ht
  exact congrFun ht x

end QSampVerif.CCZInjection
