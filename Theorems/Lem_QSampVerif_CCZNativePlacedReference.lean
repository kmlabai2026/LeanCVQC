import Theorems.Lem_QSampVerif_CCZNativeLoadedSpectators

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1800000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev W (v : ℕ) (s : Fin 10) := Fin ((nativeUseLayerGroup s).width v) → ZMod 2

/-- Change only the last independent reference coordinate of a placed
physical invocation. -/
def nativeUseMapRef {R S : Type*} (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 11) (p : R → S)
    (x : NativeUseRegister v split tr s R) : NativeUseRegister v split tr s S :=
  (x.1,x.2.1,x.2.2.1,p x.2.2.2)

private def cutMapRef {R S : Type*} (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) (p : R → S)
    (x : NativeUseCutSpectators v split tr s R) : NativeUseCutSpectators v split tr s S :=
  (x.1,x.2.1,p x.2.2)

private noncomputable def loadEquiv (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) (Ref : Type*) :=
  (nativeUseCutPrelude v split tr s Ref).symm.trans (nativeUseCutLoadEquiv v split tr s Ref)

private theorem load_symm_ref {R S : Type*} (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) (p : R → S)
    (x : (nativeUseLayerGroup s).loadedBasis v split tr (NativeUseCutSpectators v split tr s R)) :
    (nativeUseMapRef v split tr s.castSucc p ((loadEquiv v split tr s R).symm x),
      ((loadEquiv v split tr s R).symm x).2.2.2) =
      ((loadEquiv v split tr s S).symm
        (nativeUseLoadedMapReference v split tr (cutMapRef v split tr s p) (nativeUseLayerGroup s) x),
        (nativeUseLoadedInputReference v split tr (nativeUseLayerGroup s) x).2.2) := by
  fin_cases s <;> rfl

private theorem survived_symm_ref {R S : Type*} (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 10) (p : R → S)
    (x : NativeUseRegister v split tr s.succ R) :
    (nativeUseLoadedMapSurvivorReference v (cutMapRef v split tr s p) (nativeUseLayerGroup s)
      ((nativeUseCutSurvivorEquiv v split tr s R).symm x),
      (nativeUseLoadedOutputReference v (nativeUseLayerGroup s)
        ((nativeUseCutSurvivorEquiv v split tr s R).symm x)).2.2) =
      ((nativeUseCutSurvivorEquiv v split tr s S).symm (nativeUseMapRef v split tr s.succ p x),x.2.2.2) := by
  fin_cases s <;> rfl

/-- The actual original loaded ciphertext read, including all preliminary
physical CNOT gates, operates trivially on its independent reference. -/
theorem nativeUsePlacedPrepare_mulRef {R S : Type*} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (s : Fin 10) (p : R → S) (f : R → ℂ) (φ : NativeUseRegister v split tr s.castSucc S → ℂ)
    (w : W v s) (x : NativeUseRegister v split tr s.succ R) :
    (nativeUsePlacedPrepare v split tr s *ᵥ
      (fun z : NativeUseRegister v split tr s.castSucc R => f z.2.2.2 * φ (nativeUseMapRef v split tr s.castSucc p z))) (w,x) =
      f x.2.2.2 * (nativeUsePlacedPrepare v split tr s *ᵥ φ) (w,nativeUseMapRef v split tr s.succ p x) := by
  let g := nativeUseLayerGroup s
  let R' := NativeUseCutSpectators v split tr s R
  let S' := NativeUseCutSpectators v split tr s S
  let A := loadedNativeUseRound (Ref := R') (Out := Unit) v split tr (Equiv.refl _) g default default 0
  let B := loadedNativeUseRound (Ref := S') (Out := Unit) v split tr (Equiv.refl _) g default default 0
  let P := loadEquiv v split tr s R
  let Q := loadEquiv v split tr s S
  let U := nativeUseCutSurvivorEquiv v split tr s R
  let V := nativeUseCutSurvivorEquiv v split tr s S
  let p' := cutMapRef v split tr s p
  let f' (z : R') := f z.2.2
  let χ (z : NativeUseRegister v split tr s.castSucc R) := f z.2.2.2 * φ (nativeUseMapRef v split tr s.castSucc p z)
  let rowR := (Equiv.refl (W v s)).prodCongr U.symm
  let rowS := (Equiv.refl (W v s)).prodCongr V.symm
  have hR := congrFun (Matrix.submatrix_mulVec_equiv A.prepare χ rowR P) (w,x)
  have hS := congrFun (Matrix.submatrix_mulVec_equiv B.prepare φ rowS Q) (w,nativeUseMapRef v split tr s.succ p x)
  have hInput : χ ∘ P.symm = fun z =>
      f' (nativeUseLoadedInputReference v split tr g z) *
        (φ ∘ Q.symm) (nativeUseLoadedMapReference v split tr p' g z) := by
    funext z
    have h := load_symm_ref v split tr s p z
    change f ((P.symm z).2.2.2) * φ (nativeUseMapRef v split tr s.castSucc p (P.symm z)) = _
    exact congrArg (fun y => f y.2 * φ y.1) h
  change (nativeUsePlacedPrepare v split tr s *ᵥ χ) (w,x) = _
  rw [show (nativeUsePlacedPrepare v split tr s *ᵥ χ) (w,x) = (A.prepare *ᵥ (χ ∘ P.symm)) (w,U.symm x) from hR]
  rw [show (nativeUsePlacedPrepare v split tr s *ᵥ φ) (w,nativeUseMapRef v split tr s.succ p x) =
    (B.prepare *ᵥ (φ ∘ Q.symm)) (w,V.symm (nativeUseMapRef v split tr s.succ p x)) from hS,hInput]
  have hh := nativeUseLoadedPrepare_mulRef v split tr g (φ ∘ Q.symm) p' f' w (U.symm x)
  dsimp only at hh
  exact hh.trans (congrArg (fun y => f y.2 * (B.prepare *ᵥ (φ ∘ Q.symm)) (w,y.1))
    (survived_symm_ref v split tr s p x))

end QSampVerif.CCZInjection
