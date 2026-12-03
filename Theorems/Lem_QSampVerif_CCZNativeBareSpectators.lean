import Theorems.Lem_QSampVerif_CCZNativeLoadedSpectators
import Theorems.Lem_QSampVerif_CCZNativeBareCut

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1100000

namespace QSampVerif.CCZInjection

open TrapCode Distillation GardenHose
open scoped Matrix Classical Kronecker

private abbrev W (v : ℕ) (s : Fin 10) := Fin ((nativeUseLayerGroup s).width v) → ZMod 2
private abbrev D (v : ℕ) (g : NativeUseGroup) := RegisterBasis v (nativeUseLoadedWorkingCount g)
private abbrev Old (v : ℕ) (s : Fin 10) := RegisterBasis v (nativeUseLowerCount s.castSucc)

def nativeUseBareMapRef {R S : Type*} (v : ℕ) (s : Fin 11) (project : R → S) :
    NativeUseBareRegister v s R → NativeUseBareRegister v s S :=
  fun x => (x.1,x.2.1,project x.2.2)

private noncomputable instance {R : Type*} [Fintype R] (v : ℕ)
    (s : Fin 8 ≃ Fin 4 ⊕ Fin 4) (t : Fin 4 ≃ Bool × Fin 2) (g : NativeUseGroup) :
    Fintype (g.loadedBasis v s t R) := by
  cases g <;> dsimp [NativeUseGroup.loadedBasis] <;> infer_instance

private noncomputable instance {R : Type*} [Fintype R] (v : ℕ) (g : NativeUseGroup) :
    Fintype (g.survivingBasis v R) := by
  cases g <;> dsimp [NativeUseGroup.survivingBasis] <;> infer_instance

private theorem workspace_apply {A B : Type*} [Fintype B] [DecidableEq B]
    (f : A → ℂ) (ψ : B → ℂ) (x : A × B) :
    (terminalWorkspaceInclusion f *ᵥ ψ) x = f x.1 * ψ x.2 := by
  simp only [terminalWorkspaceInclusion, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem nativeUseFreshSupply_mulRef {R S : Type*} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (g : NativeUseGroup) (c : Bool)
    (project : R → S) (f : R → ℂ) (φ : D v g × S → ℂ) (x : g.loadedBasis v split tr R) :
    (nativeUseFreshSupply v split tr c g *ᵥ (fun z : D v g × R => f z.2 * φ (z.1,project z.2))) x =
      f (nativeUseLoadedInputReference v split tr g x) *
        (nativeUseFreshSupply v split tr c g *ᵥ φ) (nativeUseLoadedMapReference v split tr project g x) := by
  cases g with
  | hadamard h =>
    let T (a : BellRecord v) := encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ a.1 a.2
    change (terminalWorkspaceInclusion T *ᵥ (fun z => f z.2 * φ (z.1,project z.2))) x =
      f x.2.2 * (terminalWorkspaceInclusion T *ᵥ φ) (x.1,x.2.1,project x.2.2)
    rw [workspace_apply,workspace_apply]
    exact mul_left_comm _ _ _
  | controlled c' =>
    let T (a : (BellResourceSite (controlledInputSites split tr) → Report v) × (Fin 4 → Report v)) :=
      controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) c a.1 a.2
    change (terminalWorkspaceInclusion T *ᵥ (fun z => f z.2 * φ (z.1,project z.2))) x =
      f x.2.2 * (terminalWorkspaceInclusion T *ᵥ φ) (x.1,x.2.1,project x.2.2)
    rw [workspace_apply,workspace_apply]
    exact mul_left_comm _ _ _
  | direct d =>
    let B := D v (.direct d)
    change ((1 : Matrix (B × R) (B × R) ℂ) *ᵥ (fun z => f z.2 * φ (z.1,project z.2))) x =
      f x.2 * ((1 : Matrix (B × S) (B × S) ℂ) *ᵥ φ) (x.1,project x.2)
    simp only [Matrix.one_mulVec]

private def bareIn (v : ℕ) (s : Fin 10) (R : Type*) :
    NativeUseBareRegister v s.castSucc R ≃ D v (nativeUseLayerGroup s) × (Old v s × R) :=
  ((nativeUseBarePrelude v s).prodCongr (Equiv.refl _)).symm.trans (nativeUseBareInputEquiv v s R)

private theorem bareIn_symm_mapRef {R S : Type*} (v : ℕ) (s : Fin 10) (project : R → S)
    (x : D v (nativeUseLayerGroup s) × (Old v s × R)) :
    nativeUseBareMapRef v s.castSucc project ((bareIn v s R).symm x) =
      (bareIn v s S).symm (x.1,x.2.1,project x.2.2) := by
  fin_cases s <;> rfl

private theorem bareIn_symm_ref {R : Type*} (v : ℕ) (s : Fin 10)
    (x : D v (nativeUseLayerGroup s) × (Old v s × R)) :
    ((bareIn v s R).symm x).2.2 = x.2.2 := by
  fin_cases s <;> rfl

private theorem bareOut_symm_mapRef {R S : Type*} (v : ℕ)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) (project : R → S) (x : NativeUseBareRegister v s.succ R) :
    nativeUseLoadedMapSurvivorReference v (fun r : Old v s × R => (r.1,project r.2))
      (nativeUseLayerGroup s) ((nativeUseBareOutputEquiv v tr s R).symm x) =
        (nativeUseBareOutputEquiv v tr s S).symm (nativeUseBareMapRef v s.succ project x) := by
  fin_cases s <;> rfl

private theorem bareOut_symm_ref {R : Type*} (v : ℕ)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) (x : NativeUseBareRegister v s.succ R) :
    (nativeUseLoadedOutputReference v (nativeUseLayerGroup s) ((nativeUseBareOutputEquiv v tr s R).symm x)).2 =
      x.2.2 := by
  fin_cases s <;> rfl

/-- The literal on-demand prepare preserves every multiplicative
spectator amplitude in an arbitrary additional reference. -/
theorem nativeUseBarePrepare_mulRef {R S : Type*} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10)
    (project : R → S) (f : R → ℂ) (φ : NativeUseBareRegister v s.castSucc S → ℂ)
    (w : W v s) (x : NativeUseBareRegister v s.succ R) :
    (nativeUseBarePrepare v split tr π b s *ᵥ
      (fun y : NativeUseBareRegister v s.castSucc R => f y.2.2 * φ (nativeUseBareMapRef v s.castSucc project y))) (w,x) =
      f x.2.2 * (nativeUseBarePrepare v split tr π b s *ᵥ φ) (w,nativeUseBareMapRef v s.succ project x) := by
  let g := nativeUseLayerGroup s
  let p (z : Old v s × R) := (z.1,project z.2)
  let gRef (z : Old v s × R) := f z.2
  let A := loadedNativeUseRound (Ref := Old v s × R) (Out := Unit) v split tr (Equiv.refl _) g default default 0
  let B := loadedNativeUseRound (Ref := Old v s × S) (Out := Unit) v split tr (Equiv.refl _) g default default 0
  let J := nativeUseFreshSupply (Ref := Old v s × R) v split tr (nativeUseBareControl b g) g
  let L := nativeUseFreshSupply (Ref := Old v s × S) v split tr (nativeUseBareControl b g) g
  let α (y : NativeUseBareRegister v s.castSucc R) := f y.2.2 * φ (nativeUseBareMapRef v s.castSucc project y)
  let β := φ ∘ (bareIn v s S).symm
  let Q := nativeUseBareOutputEquiv v tr s R
  let U := nativeUseBareOutputEquiv v tr s S
  have hα :
      α ∘ (bareIn v s R).symm = fun z : D v g × (Old v s × R) => gRef z.2 * β (z.1,p z.2) := by
    funext z
    simp only [α,β,gRef,p,Function.comp_apply,bareIn_symm_ref,bareIn_symm_mapRef]
  have hSupply : (J *ᵥ (α ∘ (bareIn v s R).symm)) =
      fun y => gRef (nativeUseLoadedInputReference v split tr g y) *
        (L *ᵥ β) (nativeUseLoadedMapReference v split tr p g y) := by
    funext y
    rw [hα]
    exact nativeUseFreshSupply_mulRef v split tr g (nativeUseBareControl b g) p gRef β y
  unfold nativeUseBarePrepare
  dsimp only
  rw [Matrix.submatrix_mulVec_equiv, Matrix.submatrix_mulVec_equiv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change (A.prepare *ᵥ (J *ᵥ (α ∘ (bareIn v s R).symm))) (nativeUseGroupClearWordEquiv v π g w,Q.symm x) =
    f x.2.2 * (B.prepare *ᵥ (L *ᵥ β)) (nativeUseGroupClearWordEquiv v π g w,U.symm (nativeUseBareMapRef v s.succ project x))
  rw [hSupply]
  have hh := nativeUseLoadedPrepare_mulRef v split tr g (L *ᵥ β) p gRef (nativeUseGroupClearWordEquiv v π g w) (Q.symm x)
  dsimp only at hh
  rw [hh,bareOut_symm_mapRef]
  unfold gRef Q
  rw [bareOut_symm_ref]

end QSampVerif.CCZInjection
