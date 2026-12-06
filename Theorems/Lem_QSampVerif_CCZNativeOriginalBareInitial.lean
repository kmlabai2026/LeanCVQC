import Theorems.Lem_QSampVerif_CCZNativeOriginalInitialArbitrary
import Theorems.Lem_QSampVerif_CCZNativeLayerFutureLayout

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Classical Matrix

private def stripInitialBare (v : ℕ) : NativeUseBareRegister v 0 Unit ≃ RegisterBasis v 6 where
  toFun := Prod.fst
  invFun r := (r,(fun i => i.elim0),())
  left_inv r := by
    obtain ⟨a,c,⟨⟩⟩ := r
    have h : (fun i : Fin 0 => i.elim0) = c := funext fun i => i.elim0
    change (a,(fun i : Fin 0 => i.elim0),()) = (a,c,())
    rw [h]
  right_inv _ := rfl

/-- The bare physical entry carrier contains the 84 original working
packet words and the complete unmeasured reference. -/
def nativeUseBareInitialEquiv (v : ℕ) (Ref : Type*) :
    NativeUseLayerBareRegister v 0 Ref ≃ (Fin 14 → RegisterBasis v 6) × Ref :=
  (Equiv.piCongrRight (fun i => (Equiv.cast (congrArg (fun s => NativeUseBareRegister v s Unit)
    (nativeUseLayerStage_initial i))).trans (stripInitialBare v))).prodCongr (Equiv.refl Ref)

private theorem nativeUseBareInitialEquiv_local (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (s : Fin 11) (hs : s = 0)
    (x : NativeUseRegister v split tr s Unit) :
    let y := cast (congrArg (fun k => NativeUseRegister v split tr k Unit) hs) x
    (stripInitialBare v (cast (congrArg (fun k => NativeUseBareRegister v k Unit) hs)
      (nativeUseForgetFuture v split tr s x))) = y.1 ∧
    nativeUseClearResourceTail v split tr b s (10-s) x.2.1 = nativeUseClearResourceTail v split tr b 0 10 y.2.1 := by
  subst s
  exact ⟨rfl,rfl⟩

/-- The bare original input tensor places the working words, all
future clear resource columns and the unchanged reference. -/
theorem nativeUseLayerFutureTensor_initial {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (ψ : NativeUseLayerBareRegister v 0 Ref → ℂ) (x : NativeUseLayerRegister v split tr 0 Ref) :
    let E := nativeUseLayerInitialEquiv v split tr Ref
    let L := nativeUseBareInitialEquiv v Ref
    nativeUseLayerFutureTensor v split tr b 0 ψ x =
      ψ (L.symm (fun i => ((E x).1 i).1,(E x).2)) *
        ∏ i, nativeUseClearResourceTail v split tr (b i) 0 10 ((E x).1 i).2 := by
  intro E L
  let X := nativeUseLayerForgetFuture v split tr 0 x
  have hWord (i : Fin 14) : (L X).1 i = ((E x).1 i).1 :=
    (nativeUseBareInitialEquiv_local v split tr (b i) (nativeUseLayerStage 0 i) (nativeUseLayerStage_initial i) (x.1 i)).1
  have hResource (i : Fin 14) : nativeUseClearResourceTail v split tr (b i) (nativeUseLayerStage 0 i)
        (10-(nativeUseLayerStage 0 i : ℕ)) (x.1 i).2.1 =
      nativeUseClearResourceTail v split tr (b i) 0 10 ((E x).1 i).2 :=
    (nativeUseBareInitialEquiv_local v split tr (b i) (nativeUseLayerStage 0 i) (nativeUseLayerStage_initial i) (x.1 i)).2
  have hX : L X = (fun i => ((E x).1 i).1,(E x).2) := Prod.ext (funext hWord) rfl
  unfold nativeUseLayerFutureTensor
  change (∏ i, _) * ψ X = _
  rw [← hX,Equiv.symm_apply_apply,mul_comm]
  exact congrArg (ψ X * ·) (Finset.prod_congr rfl fun i _ => hResource i)

/-- The original full physical entry pad applied to the on-demand
bare carrier acts exactly by the original working pad plus the
separate placed original selected resource columns. -/
theorem nativeUseLayerOriginalPadMatrix_futureTensor {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord)
    (ψ : NativeUseLayerBareRegister v 0 Ref → ℂ) (x : NativeUseLayerRegister v split tr 0 Ref) :
    let E := nativeUseLayerInitialEquiv v split tr Ref
    let L := nativeUseBareInitialEquiv v Ref
    let a (i : Fin 14) := ((E x).1 i).1
    let c (i : Fin 14) := ((E x).1 i).2
    (nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ nativeUseLayerFutureTensor v split tr b 0 ψ) x =
      (nativeUseInitialWorkingPadMatrix π p *ᵥ (fun u => ψ (L.symm (u,(E x).2)))) a *
        ∏ i, nativeUseOriginalCipherResourceTail v split tr π (p i) (b i) 0 10 (c i) := by
  intro E L a c
  have h := funext (nativeUseLayerFutureTensor_initial v split tr b ψ)
  rw [h]
  exact nativeUseLayerOriginalPadMatrix_initial_arbitrary v split tr π p b (fun u r => ψ (L.symm (u,r))) x

end QSampVerif.CCZInjection
