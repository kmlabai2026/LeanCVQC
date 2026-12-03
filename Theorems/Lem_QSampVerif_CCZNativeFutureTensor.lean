import Theorems.Lem_QSampVerif_CCZNativeBareCut
import Theorems.Lem_QSampVerif_CCZNativeLoadedSpectators

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1100000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev W (v : ℕ) (s : Fin 10) := Fin ((nativeUseLayerGroup s).width v) → ZMod 2
private abbrev Tail (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) :=
  NativeUseResourceTail v split tr (s+1) (9-s)
private abbrev BareAux (v : ℕ) (s : Fin 10) (Ref : Type*) := RegisterBasis v (nativeUseLowerCount s.castSucc) × Ref

private noncomputable instance {R : Type*} [Fintype R] (v : ℕ)
    (s : Fin 8 ≃ Fin 4 ⊕ Fin 4) (t : Fin 4 ≃ Bool × Fin 2) (g : NativeUseGroup) :
    Fintype (g.loadedBasis v s t R) := by
  cases g <;> dsimp [NativeUseGroup.loadedBasis] <;> infer_instance

private noncomputable instance {R : Type*} [Fintype R] (v : ℕ) (g : NativeUseGroup) :
    Fintype (g.survivingBasis v R) := by
  cases g <;> dsimp [NativeUseGroup.survivingBasis] <;> infer_instance

/-- Forget only the yet-unused resource coordinates. -/
def nativeUseForgetFuture {Ref : Type*} (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 11) (x : NativeUseRegister v split tr s Ref) :
    NativeUseBareRegister v s Ref := (x.1,x.2.2)

/-- Attach the exact unopened resource tensor to an arbitrary amplitude of
the current working and retired ciphertext. -/
noncomputable def nativeUseFutureTensor {Ref : Type*} (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (s : Fin 11)
    (ψ : NativeUseBareRegister v s Ref → ℂ) (x : NativeUseRegister v split tr s Ref) : ℂ :=
  nativeUseClearResourceTail v split tr b s (10-s) x.2.1 * ψ (nativeUseForgetFuture v split tr s x)

private def loadedResourceOf {R : Type*} (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    (g : NativeUseGroup) → g.loadedBasis v split tr R → g.resources v split tr
  | .hadamard _, x => x.1
  | .controlled _, x => x.1
  | .direct _, _ => ()

private def loadedDataOf {R : Type*} (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    (g : NativeUseGroup) → g.loadedBasis v split tr R → RegisterBasis v (nativeUseLoadedWorkingCount g) × R
  | .hadamard _, x => x.2
  | .controlled _, x => x.2
  | .direct _, x => x

private theorem workspaceInclusion_apply {B R : Type*} [Fintype R] [DecidableEq R]
    (f : B → ℂ) (ψ : R → ℂ) (x : B × R) :
    (terminalWorkspaceInclusion f *ᵥ ψ) x = f x.1 * ψ x.2 := by
  simp only [terminalWorkspaceInclusion, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem nativeUseFreshSupply_onState {R : Type*} [Fintype R] [DecidableEq R]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord)
    (g : NativeUseGroup) (ψ : RegisterBasis v (nativeUseLoadedWorkingCount g) × R → ℂ)
    (x : g.loadedBasis v split tr R) :
    (nativeUseFreshSupply v split tr (nativeUseBareControl b g) g *ᵥ ψ) x =
      nativeUseClearResource v split tr b g (loadedResourceOf v split tr g x) * ψ (loadedDataOf v split tr g x) := by
  cases g with
  | hadamard h => exact workspaceInclusion_apply _ ψ x
  | controlled c => exact workspaceInclusion_apply _ ψ x
  | direct d =>
    let A := RegisterBasis v (nativeDirectCount d+1) × R
    change ((1 : Matrix A A ℂ) *ᵥ ψ) x = 1 * ψ x
    rw [Matrix.one_mulVec, one_mul]

private theorem bareResource_afterPrelude {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 10) (ψ : NativeUseBareRegister v s.castSucc Ref → ℂ)
    (x : (nativeUseLayerGroup s).loadedBasis v split tr (NativeUseCutSpectators v split tr s Ref)) :
    let P := nativeUseCutPrelude v split tr s Ref
    let L := nativeUseCutLoadEquiv v split tr s Ref
    let J := nativeUseBareInputEquiv v s Ref
    let B := (nativeUseBarePrelude v s).prodCongr (Equiv.refl (BareAux v s Ref))
    let r := nativeUseLoadedInputReference v split tr (nativeUseLayerGroup s) x
    let head := nativeUseClearResource v split tr b (nativeUseLayerGroup s)
      (loadedResourceOf v split tr (nativeUseLayerGroup s) (nativeUseLoadedMapReference v split tr Prod.snd (nativeUseLayerGroup s) x))
    let z := loadedDataOf v split tr (nativeUseLayerGroup s) (nativeUseLoadedMapReference v split tr Prod.snd (nativeUseLayerGroup s) x)
    nativeUseFutureTensor v split tr b s.castSucc ψ (P (L.symm x)) =
      (head * nativeUseClearResourceTail v split tr b (s+1) (9-s) r.1) * ψ (B (J.symm z)) := by
  dsimp only
  rw [nativeUseCutPrelude_bare]
  fin_cases s <;> rfl

private theorem bareResource_outputAddress {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10)
    (x : NativeUseRegister v split tr s.succ Ref) :
    nativeUseLoadedMapSurvivorReference v Prod.snd (nativeUseLayerGroup s)
      ((nativeUseCutSurvivorEquiv v split tr s Ref).symm x) =
      (nativeUseBareOutputEquiv v tr s Ref).symm (nativeUseForgetFuture v split tr s.succ x) := by
  fin_cases s <;> rfl

private theorem bareResource_outputTail {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord)
    (s : Fin 10) (x : NativeUseRegister v split tr s.succ Ref) :
    let t := nativeUseLoadedOutputReference v (nativeUseLayerGroup s)
      ((nativeUseCutSurvivorEquiv v split tr s Ref).symm x)
    nativeUseClearResourceTail v split tr b (s+1) (9-s) t.1 =
      nativeUseClearResourceTail v split tr b s.succ (10-(s.succ : ℕ)) x.2.1 := by
  fin_cases s <;> rfl

/-- The literal placed cutoff with a complete preloaded resource bank
agrees exactly with the same cutoff supplying just the current resource
and carrying the untouched future tensor outside the quantum operation. -/
theorem nativeUsePlacedClearPrepare_futureTensor {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10)
    (ψ : NativeUseBareRegister v s.castSucc Ref → ℂ) (w : W v s)
    (x : NativeUseRegister v split tr s.succ Ref) :
    (nativeUsePlacedClearPrepare v split tr π s *ᵥ nativeUseFutureTensor v split tr b s.castSucc ψ) (w,x) =
      nativeUseClearResourceTail v split tr b s.succ (10-(s.succ : ℕ)) x.2.1 *
      (nativeUseBarePrepare v split tr π b s *ᵥ ψ) (w,nativeUseForgetFuture v split tr s.succ x) := by
  let g := nativeUseLayerGroup s
  let R := NativeUseCutSpectators v split tr s Ref
  let Q := BareAux v s Ref
  let B := (nativeUseBarePrelude v s).prodCongr (Equiv.refl Q)
  let C := nativeUseBareInputEquiv v s Ref
  let β := ψ ∘ B ∘ C.symm
  let J := nativeUseFreshSupply (Ref := Q) v split tr (nativeUseBareControl b g) g
  let P := nativeUseCutPreludeMatrix (Ref := Ref) v split tr s
  let L := nativeUseCutLoadEquiv v split tr s Ref
  let T := nativeUseCutSurvivorEquiv v split tr s Ref
  let f (r : R) := nativeUseClearResourceTail v split tr b (s+1) (9-s) r.1
  have hLoaded : (P *ᵥ nativeUseFutureTensor v split tr b s.castSucc ψ) ∘ L.symm =
      (fun y : g.loadedBasis v split tr R =>
        f (nativeUseLoadedInputReference v split tr g y) *
          (J *ᵥ β) (nativeUseLoadedMapReference v split tr Prod.snd g y)) := by
    funext y
    simp only [Function.comp_apply, P, nativeUseCutPreludeMatrix, Matrix.permMatrix_mulVec]
    rw [show (J *ᵥ β) (nativeUseLoadedMapReference v split tr Prod.snd g y) = _ from
      nativeUseFreshSupply_onState v split tr b g β (nativeUseLoadedMapReference v split tr Prod.snd g y)]
    have h := bareResource_afterPrelude v split tr b s ψ y
    dsimp only at h
    rw [h]
    unfold β f
    simp only [Function.comp_apply]
    ring
  rw [nativeUsePlacedClearPrepare_route_mulVec, hLoaded]
  have hRead := nativeUseLoadedPrepare_mulRef v split tr g (J *ᵥ β) Prod.snd f
    (nativeUseGroupClearWordEquiv v π g w) (T.symm x)
  dsimp only at hRead
  rw [hRead, bareResource_outputAddress, show f (nativeUseLoadedOutputReference v g (T.symm x)) = _ from
    bareResource_outputTail v split tr b s x]
  unfold nativeUseBarePrepare
  dsimp only
  rw [Matrix.submatrix_mulVec_equiv, ← Matrix.mulVec_mulVec]
  rfl

end QSampVerif.CCZInjection
