import Theorems.Lem_QSampVerif_CCZNativeBareBranchMatrix
import Theorems.Lem_QSampVerif_CCZNativeBareDecodedSpectators

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2100000
set_option maxRecDepth 7500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

private theorem bareStageCast_reference {R : Type*} (v : ℕ) {a b : Fin 11}
    (e : a = b) (x : NativeUseBareRegister v a R) :
    ((Equiv.cast (congrArg (fun i => NativeUseBareRegister v i R) e)) x).2.2 = x.2.2 := by
  cases e
  rfl

private theorem bareStageCast_mapReference {R S : Type*} (v : ℕ) {a b : Fin 11}
    (e : a = b) (project : R → S) (x : NativeUseBareRegister v a R) :
    nativeUseBareMapRef v b project ((Equiv.cast (congrArg (fun i => NativeUseBareRegister v i R) e)) x) =
      (Equiv.cast (congrArg (fun i => NativeUseBareRegister v i S) e)) (nativeUseBareMapRef v a project x) := by
  cases e
  rfl

/-- Reindex a natural clock cut to its finite original CCZ address. -/
theorem nativeUseBareStepAt_reindexed {R : Type*} [Fintype R] [DecidableEq R]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10) (w : W v s)
    (ψ : NativeUseBareTime v s R → ℂ) (x : NativeUseBareTime v (s.val+1) R) :
    let before : nativeUseBareStage s = s.castSucc := Fin.ext (min_eq_left s.isLt.le)
    let after : nativeUseBareStage (s.val+1) = s.succ := Fin.ext (min_eq_left s.isLt)
    let E := Equiv.cast (congrArg (fun t => NativeUseBareRegister v t R) before)
    let F := Equiv.cast (congrArg (fun t => NativeUseBareRegister v t R) after)
    (nativeUseBareCorrectionAt v split tr b s *ᵥ (measuredWordSlice w *ᵥ
      (nativeUseBarePrepareAt v split tr π b s *ᵥ ψ))) x =
      ((nativeUseBareFrame v split tr b s)ᴴ *ᵥ (measuredWordSlice w *ᵥ
        (nativeUseBarePrepare v split tr π b s *ᵥ (ψ ∘ E.symm)))) (F x) := by
  intro before after E F
  let P := nativeUseBarePrepare (Ref := R) v split tr π b s
  let M := (nativeUseBareFrame (Ref := R) v split tr b s)ᴴ
  change ((M.submatrix F F) *ᵥ (measuredWordSlice w *ᵥ (P.submatrix ((Equiv.refl _).prodCongr F) E *ᵥ ψ))) x = _
  rw [Matrix.submatrix_mulVec_equiv]
  have h :
      (measuredWordSlice w *ᵥ (P.submatrix ((Equiv.refl _).prodCongr F) E *ᵥ ψ)) ∘ F.symm =
        measuredWordSlice w *ᵥ (P *ᵥ (ψ ∘ E.symm)) := by
    funext y
    rw [Function.comp_apply,nativeMeasuredWordSlice_mulVec,nativeMeasuredWordSlice_mulVec,Matrix.submatrix_mulVec_equiv]
    simp only [Function.comp_apply,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,Equiv.apply_symm_apply]
  rw [Function.comp_apply,h]

private theorem nativeUseBareStepAt_mulRef {R S : Type*} [Fintype R] [Fintype S]
    [DecidableEq R] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10)
    (project : R → S) (f : R → ℂ) (φ : NativeUseBareTime v s S → ℂ) (w : W v s)
    (x : NativeUseBareTime v (s.val+1) R) :
    let ψ (z : NativeUseBareTime v s R) := f z.2.2 * φ (nativeUseBareMapRef v (nativeUseBareStage s) project z)
    (nativeUseBareCorrectionAt v split tr b s *ᵥ (measuredWordSlice w *ᵥ
      (nativeUseBarePrepareAt v split tr π b s *ᵥ ψ))) x =
      f x.2.2 * (nativeUseBareCorrectionAt v split tr b s *ᵥ (measuredWordSlice w *ᵥ
        (nativeUseBarePrepareAt v split tr π b s *ᵥ φ)))
          (nativeUseBareMapRef v (nativeUseBareStage (s.val+1)) project x) := by
  intro ψ
  let before : nativeUseBareStage s = s.castSucc := Fin.ext (min_eq_left s.isLt.le)
  let after : nativeUseBareStage (s.val+1) = s.succ := Fin.ext (min_eq_left s.isLt)
  let ER := Equiv.cast (congrArg (fun t => NativeUseBareRegister v t R) before)
  let ES := Equiv.cast (congrArg (fun t => NativeUseBareRegister v t S) before)
  let FR := Equiv.cast (congrArg (fun t => NativeUseBareRegister v t R) after)
  let FS := Equiv.cast (congrArg (fun t => NativeUseBareRegister v t S) after)
  have hIn : ψ ∘ ER.symm = fun (y : NativeUseBareRegister v s.castSucc R) =>
      f y.2.2 * (φ ∘ ES.symm) (nativeUseBareMapRef v s.castSucc project y) := by
    funext y
    change f ((Equiv.cast (congrArg (fun t => NativeUseBareRegister v t R) before.symm)) y).2.2 *
      φ (nativeUseBareMapRef v (nativeUseBareStage s) project
        ((Equiv.cast (congrArg (fun t => NativeUseBareRegister v t R) before.symm)) y)) = _
    rw [bareStageCast_reference _ before.symm,bareStageCast_mapReference _ before.symm]
    rfl
  have hLeft := nativeUseBareStepAt_reindexed v split tr π b s w ψ x
  have hRight := nativeUseBareStepAt_reindexed v split tr π b s w φ (nativeUseBareMapRef v (nativeUseBareStage (s.val+1)) project x)
  change _ = ((nativeUseBareFrame v split tr b s)ᴴ *ᵥ (measuredWordSlice w *ᵥ
    (nativeUseBarePrepare v split tr π b s *ᵥ (ψ ∘ ER.symm)))) (FR x) at hLeft
  change _ = ((nativeUseBareFrame v split tr b s)ᴴ *ᵥ (measuredWordSlice w *ᵥ
    (nativeUseBarePrepare v split tr π b s *ᵥ (φ ∘ ES.symm))))
      (FS (nativeUseBareMapRef v (nativeUseBareStage (s.val+1)) project x)) at hRight
  rw [hLeft,hRight,hIn,nativeUseBareDecoded_mulRef]
  have hRef : (FR x).2.2 = x.2.2 := bareStageCast_reference v after x
  have hMap : nativeUseBareMapRef v s.succ project (FR x) =
      FS (nativeUseBareMapRef v (nativeUseBareStage (s.val+1)) project x) :=
    bareStageCast_mapReference v after project x
  rw [hRef,hMap]

/-- An entire strict on-demand CCZ branch preserves the original
spectator factors and acts only on the reduced live amplitude. -/
theorem nativeUseBareBranchMatrix_mulRef {R S : Type*} [Fintype R] [Fintype S]
    [DecidableEq R] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (mask : ∀ k, W v k)
    (k h : ℕ) (hK : k+h ≤ 10) (y : NativeUseBareBranchWords v π b k h)
    (project : R → S) (f : R → ℂ) (φ : NativeUseBareTime v k S → ℂ) :
    let lift (j : ℕ) (a : NativeUseBareTime v j S → ℂ) (x : NativeUseBareTime v j R) :=
      f x.2.2 * a (nativeUseBareMapRef v (nativeUseBareStage j) project x)
    nativeUseBareBranchMatrix v split tr π b mask k h hK y *ᵥ lift k φ =
      lift (physicalReadPathEnd k h) (nativeUseBareBranchMatrix v split tr π b mask k h hK y *ᵥ φ) := by
  intro lift
  induction h generalizing k with
  | zero =>
    change (1 : Matrix (NativeUseBareTime v k R) _ ℂ) *ᵥ lift k φ =
      lift k ((1 : Matrix (NativeUseBareTime v k S) _ ℂ) *ᵥ φ)
    simp only [Matrix.one_mulVec]
  | succ h ih =>
    let s : Fin 10 := ⟨k,by omega⟩
    let shifted : W v k := (y.1 : W v k)+mask k
    let rowR := nativeUseBareCorrectionAt v split tr b s *ᵥ
      (measuredWordSlice shifted *ᵥ (nativeUseBarePrepareAt v split tr π b s *ᵥ lift k φ))
    let rowS := nativeUseBareCorrectionAt v split tr b s *ᵥ
      (measuredWordSlice shifted *ᵥ (nativeUseBarePrepareAt v split tr π b s *ᵥ φ))
    have hRow : rowR = lift (k+1) rowS :=
      funext (nativeUseBareStepAt_mulRef v split tr π b s project f φ shifted)
    simp only [nativeUseBareBranchMatrix,← Matrix.mulVec_mulVec]
    change nativeUseBareBranchMatrix v split tr π b mask (k+1) h (by omega) y.2 *ᵥ rowR =
      lift (physicalReadPathEnd (k+1) h)
        (nativeUseBareBranchMatrix v split tr π b mask (k+1) h (by omega) y.2 *ᵥ rowS)
    rw [hRow]
    exact ih (k+1) (by omega) y.2 rowS

end QSampVerif.CCZInjection
