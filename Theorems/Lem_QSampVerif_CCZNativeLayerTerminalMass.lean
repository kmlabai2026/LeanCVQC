import Theorems.Lem_QSampVerif_CCZNativeLayerBareEncoding
import Theorems.Lem_QSampVerif_CCZNativeAdaptivePlainBudget

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private def emptyBank (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (s : Fin 11) (h : s = Fin.last 10) : NativeUseResourceTail v split tr s (10-(s : ℕ)) := by
  subst s
  exact ()

private theorem emptyBank_unique (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (s : Fin 11) (h : s = Fin.last 10) (x : NativeUseResourceTail v split tr s (10-(s : ℕ))) :
    x = emptyBank v split tr s h := by
  subst s
  cases x
  rfl

/-- The terminal full and reduced coordinate spaces agree exactly once
every unopened resource has been consumed. -/
def nativeUseLayerForgetFutureEquiv {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    NativeUseLayerRegister v split tr (14*10) Ref ≃ NativeUseLayerBareRegister v (14*10) Ref where
  toFun := nativeUseLayerForgetFuture v split tr (14*10)
  invFun x := (fun i => ((x.1 i).1,emptyBank v split tr _ (nativeUseLayerStage_terminal i),(x.1 i).2),x.2)
  left_inv x := by
    apply Prod.ext
    · funext i
      change ((x.1 i).1,emptyBank v split tr _ (nativeUseLayerStage_terminal i),(x.1 i).2.2) = x.1 i
      rw [← emptyBank_unique v split tr _ (nativeUseLayerStage_terminal i) (x.1 i).2.1]
    · rfl
  right_inv _ := rfl

/-- Removing the consumed bank preserves the original terminal branch
mass, including an arbitrary entangled reference. -/
theorem nativeUseLayerFutureTensor_finished_mass {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (ψ : NativeUseLayerBareRegister v (14*10) Ref → ℂ) :
    nativePlainMass (nativeUseLayerFutureTensor v split tr b (14*10) ψ) = nativePlainMass ψ := by
  rw [nativeUseLayerFutureTensor_finished]
  exact (nativeUseLayerForgetFutureEquiv (Ref := Ref) v split tr).sum_comp (fun a => ‖ψ a‖ ^ 2)

end QSampVerif.CCZInjection
