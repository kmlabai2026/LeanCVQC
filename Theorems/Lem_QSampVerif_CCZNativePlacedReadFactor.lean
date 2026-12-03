import Theorems.Lem_QSampVerif_CCZNativePlacedPrelude
import Theorems.Lem_QSampVerif_CCZNativePlacedPadTransport

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

private theorem permMatrix_submatrix_columns {A : Type*} [DecidableEq A]
    (e : Equiv.Perm A) :
    e.permMatrix ℂ = (1 : Matrix A A ℂ).submatrix id e.symm := by
  ext a b
  unfold Equiv.Perm.permMatrix
  simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.eq_symm_apply, Matrix.submatrix_apply,
    Matrix.one_apply, id_eq]
  simp only [Option.mem_some, eq_comm]

private theorem prepare_submatrix_mul_prelude {A B C D : Type*}
    [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C]
    (P : Matrix B C ℂ) (row : D ≃ B) (load : A ≃ C) (prelude : Equiv.Perm A) :
    P.submatrix row (prelude.symm.trans load) = P.submatrix row load * prelude.permMatrix ℂ := by
  have hp : prelude.permMatrix ℂ =
      (1 : Matrix C C ℂ).submatrix load (prelude.symm.trans load) := by
    rw [permMatrix_submatrix_columns, ← Matrix.submatrix_one_equiv load]
    rfl
  rw [hp]
  exact ((Matrix.submatrix_mul_equiv P (1 : Matrix C C ℂ) row load (prelude.symm.trans load)).trans
    (congrArg (fun x : Matrix B C ℂ => x.submatrix row (prelude.symm.trans load)) (Matrix.mul_one P))).symm

private abbrev CutWord (v : ℕ) (s : Fin 10) := Fin (nativeUseLayerGroupWidth v s) → ZMod 2

private noncomputable instance {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (g : NativeUseGroup) :
    Fintype (g.loadedBasis v split tr Ref) := by
  cases g <;> dsimp [NativeUseGroup.loadedBasis] <;> infer_instance

private noncomputable instance {Ref : Type*} [Fintype Ref] (v : ℕ) (g : NativeUseGroup) :
    Fintype (g.survivingBasis v Ref) := by
  cases g <;> dsimp [NativeUseGroup.survivingBasis] <;> infer_instance

/-- The addressed physical read with its resources routed and output
coordinates restored. The separate prelude precedes this matrix. -/
noncomputable def nativeUseRoutedPrepare {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) :
    Matrix (CutWord v s × NativeUseRegister v split tr s.succ Ref)
      (NativeUseRegister v split tr s.castSucc Ref) ℂ :=
  let g := nativeUseLayerGroup s
  let a := loadedNativeUseRound (Ref := NativeUseCutSpectators v split tr s Ref) (Out := Unit)
    v split tr (Equiv.refl _) g default default 0
  let row := (Equiv.refl (CutWord v s)).prodCongr (nativeUseCutSurvivorEquiv v split tr s Ref).symm
  a.prepare.submatrix row (nativeUseCutLoadEquiv v split tr s Ref)

set_option backward.isDefEq.respectTransparency false in
/-- The concrete placed read factors into its literal prelude CNOTs and the
read with its original input and output addresses. -/
theorem nativeUsePlacedPrepare_eq_routed_mul_prelude {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) :
    nativeUsePlacedPrepare (Ref := Ref) v split tr s =
      nativeUseRoutedPrepare v split tr s * nativeUseCutPreludeMatrix v split tr s := by
  unfold nativeUsePlacedPrepare nativeUseRoutedPrepare nativeUseCutPreludeMatrix
  dsimp only
  apply prepare_submatrix_mul_prelude

/-- Raw word relabeling for the clear read commutes with the independent
prelude matrix on the input. -/
theorem nativeUsePlacedClearPrepare_eq_routed_mul_prelude {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : Fin 10) :
    let E := (nativeUseGroupClearWordEquiv v π (nativeUseLayerGroup s)).prodCongr
      (Equiv.refl (NativeUseRegister v split tr s.succ Ref))
    nativeUsePlacedClearPrepare (Ref := Ref) v split tr π s =
      (nativeUseRoutedPrepare v split tr s).submatrix E id * nativeUseCutPreludeMatrix v split tr s := by
  dsimp only
  unfold nativeUsePlacedClearPrepare
  rw [nativeUsePlacedPrepare_eq_routed_mul_prelude]
  exact (Matrix.submatrix_mul_equiv _ _
    ((nativeUseGroupClearWordEquiv v π (nativeUseLayerGroup s)).prodCongr (Equiv.refl _))
    (Equiv.refl _) (Equiv.refl _)).symm

end QSampVerif.CCZInjection
