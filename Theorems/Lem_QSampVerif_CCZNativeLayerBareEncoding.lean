import Theorems.Lem_QSampVerif_CCZNativeLayerFutureLayout

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Classical

private theorem lowerWidth (s : Fin 11) : (nativeUseLowerCount s / 2) * 2 = nativeUseLowerCount s := by
  fin_cases s <;> decide

/-- The work and retired part of a canonical invocation, with the choice
of all unopened resources kept out of this local kernel. -/
noncomputable def nativeUseBareClearKernel (v : ℕ) (tr : Fin 4 ≃ Bool × Fin 2)
    (s : Fin 11) (a : Qubits (nativeUseWorkingCount s)) (x : NativeUseBareRegister v s Unit) : ℂ :=
  nativeUseClearLower v tr (nativeUseLowerCount s/2) (x.2.1 ∘ finCongr (lowerWidth s)) *
    encodeRegister v (nativeUseWorkingCount s) (Equiv.refl _) (fun _ => ⟨0,0⟩)
      (fun z (_ : Unit) => if z = a then 1 else 0) x.1 ()

private theorem nativeUseClearKernel_factor (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 11) (a : Qubits (nativeUseWorkingCount s))
    (x : NativeUseRegister v split tr s Unit) :
    nativeUseClearKernel v split tr b s a x =
      nativeUseClearResourceTail v split tr b s (10-s) x.2.1 *
        nativeUseBareClearKernel v tr s a (nativeUseForgetFuture v split tr s x) := by
  rcases x with ⟨data,bank,lower,⟨⟩⟩
  exact mul_assoc _ _ _

/-- The reduced honest data and retired packets are independent of the
decoded labels selecting still unopened banks. -/
noncomputable def nativeUseLayerBareEncode {Ref : Type*} (v : ℕ) (tr : Fin 4 ≃ Bool × Fin 2)
    (k : ℕ) (φ : NativeUseLayerLogical k → Ref → ℂ) (x : NativeUseLayerBareRegister v k Ref) : ℂ :=
  ∑ a : NativeUseLayerLogical k,
    (∏ i, nativeUseBareClearKernel v tr (nativeUseLayerStage k i) (a i) (x.1 i)) * φ a x.2

/-- Exact tensor factorization of the original canonical encoders, with
one common reduced amplitude for every selected decoded refinement. -/
theorem nativeUseClearLayerEncode_futureTensor {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (k : ℕ) (φ : NativeUseLayerLogical k → Ref → ℂ) :
    nativeUseClearLayerEncode v split tr b k φ =
      nativeUseLayerFutureTensor v split tr b k (nativeUseLayerBareEncode v tr k φ) := by
  funext x
  unfold nativeUseClearLayerEncode nativeUseLayerFutureTensor nativeUseLayerBareEncode
  simp only [nativeUseClearKernel_factor,Finset.prod_mul_distrib,nativeUseLayerForgetFuture,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact mul_assoc _ _ _

private theorem terminalResourceAmplitude (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 11) (h : s = 10)
    (x : NativeUseResourceTail v split tr s (10-s)) :
    nativeUseClearResourceTail v split tr b s (10-s) x = 1 := by
  subst s
  rfl

/-- Once all physical resource banks have been consumed, their amplitudes
are exactly one in the terminal full basis. -/
theorem nativeUseLayerFutureTensor_finished {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (ψ : NativeUseLayerBareRegister v (14*10) Ref → ℂ) :
    nativeUseLayerFutureTensor v split tr b (14*10) ψ =
      ψ ∘ nativeUseLayerForgetFuture v split tr (14*10) := by
  funext x
  have hx (i : Fin 14) := terminalResourceAmplitude v split tr (b i) _
    (nativeUseLayerStage_terminal i) (x.1 i).2.1
  simp only [nativeUseLayerFutureTensor,hx,Finset.prod_const_one,one_mul,Function.comp_apply]

end QSampVerif.CCZInjection
