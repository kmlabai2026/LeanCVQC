import Theorems.Lem_QSampVerif_CCZNativeFutureTensor
import Theorems.Lem_QSampVerif_CCZNativeLayerBareLayout
import Theorems.Lem_QSampVerif_CCZNativeBareDecodedSpectators
import Theorems.Lem_QSampVerif_CCZNativeLayerEntangledStep

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 850000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Classical

private abbrev G := Fin (14*10)
private abbrev Other (k : G) := {j : Fin 14 // j ≠ (nativeUseLayerAddress k).1}

/-- The actual unopened resource tensor at each of the fourteen physical
invocations. Removing these coordinates leaves the whole live state. -/
def nativeUseLayerForgetFuture {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : ℕ)
    (x : NativeUseLayerRegister v split tr k Ref) : NativeUseLayerBareRegister v k Ref :=
  (fun j => nativeUseForgetFuture v split tr (nativeUseLayerStage k j) (x.1 j),x.2)

/-- Independent selected unopened banks in the physical layer. The live
state may entangle all fourteen work registers, retired packets and the
additional reference. -/
noncomputable def nativeUseLayerFutureTensor {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (k : ℕ)
    (ψ : NativeUseLayerBareRegister v k Ref → ℂ) (x : NativeUseLayerRegister v split tr k Ref) : ℂ :=
  (∏ j, nativeUseClearResourceTail v split tr (b j) (nativeUseLayerStage k j)
    (10-(nativeUseLayerStage k j : ℕ)) (x.1 j).2.1) *
    ψ (nativeUseLayerForgetFuture v split tr k x)

/-- Strip only the other thirteen unopened resource banks in the focused
reference of an addressed invocation. -/
def nativeUseLayerOtherForget {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : G)
    (x : NativeUseLayerSpectators v split tr k Ref) : NativeUseLayerBareSpectators v k Ref :=
  (fun j => nativeUseForgetFuture v split tr (nativeUseLayerStage k j.1) (x.1 j),x.2)

noncomputable def nativeUseLayerOtherFuture {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord) (k : G)
    (x : NativeUseLayerSpectators v split tr k Ref) : ℂ :=
  ∏ j : Other k, nativeUseClearResourceTail v split tr (b j.1) (nativeUseLayerStage k j.1)
    (10-(nativeUseLayerStage k j.1 : ℕ)) (x.1 j).2.1

private theorem strip_cast (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    {s t : Fin 11} (h : s = t) (x : NativeUseRegister v split tr s Unit) :
    nativeUseForgetFuture v split tr t (cast (congrArg (fun j => NativeUseRegister v split tr j Unit) h) x) =
      cast (congrArg (fun j => NativeUseBareRegister v j Unit) h) (nativeUseForgetFuture v split tr s x) := by
  cases h
  rfl

private theorem resource_cast (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) {s t : Fin 11} (h : s = t) (x : NativeUseRegister v split tr s Unit) :
    nativeUseClearResourceTail v split tr b t (10-(t : ℕ))
      (cast (congrArg (fun j => NativeUseRegister v split tr j Unit) h) x).2.1 =
      nativeUseClearResourceTail v split tr b s (10-(s : ℕ)) x.2.1 := by
  cases h
  rfl

private theorem full_input_proj {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : G)
    (x : NativeUseLayerRegister v split tr k Ref) :
    nativeUseBareMapRef v (nativeUseLayerAddress k).2.castSucc (nativeUseLayerOtherForget v split tr k)
      (nativeUseForgetFuture v split tr (nativeUseLayerAddress k).2.castSucc
        (nativeUseLayerInputEquiv v split tr Ref k x)) =
      nativeUseLayerBareInputEquiv v k Ref (nativeUseLayerForgetFuture v split tr k x) := by
  let i := (nativeUseLayerAddress k).1
  let h := nativeUseLayerStage_before k
  let l := cast (congrArg (fun j => NativeUseRegister v split tr j Unit) h) (x.1 i)
  let r := cast (congrArg (fun j => NativeUseBareRegister v j Unit) h)
    (nativeUseForgetFuture v split tr (nativeUseLayerStage k i) (x.1 i))
  have hEq : nativeUseForgetFuture v split tr (nativeUseLayerAddress k).2.castSucc l = r :=
    strip_cast v split tr h (x.1 i)
  let rest := nativeUseLayerOtherForget v split tr k ((fun j : Other k => x.1 j.1),x.2)
  change ((nativeUseForgetFuture v split tr (nativeUseLayerAddress k).2.castSucc l).1,
    (nativeUseForgetFuture v split tr (nativeUseLayerAddress k).2.castSucc l).2.1,rest) =
      (r.1,r.2.1,rest)
  rw [hEq]

private theorem prod_at (i : Fin 14) (f : Fin 14 → ℂ) :
    (∏ j, f j) = f i * (∏ j : {j : Fin 14 // j ≠ i}, f j.1) := by
  rw [Fintype.prod_eq_mul_prod_compl i]
  exact congrArg (f i * ·) (Finset.prod_subtype ({i}ᶜ) (fun j => by simp) f)

/-- Focusing the original physical input presents the addressed resource
tensor to its own operation and moves all other unopened banks into a
multiplicative spectator. -/
theorem nativeUseLayerFutureTensor_inputFocus {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (k : G) (ψ : NativeUseLayerBareRegister v k Ref → ℂ) :
    let i := (nativeUseLayerAddress k).1
    let s := (nativeUseLayerAddress k).2
    let D := nativeUseLayerInputEquiv v split tr Ref k
    let C := nativeUseLayerBareInputEquiv v k Ref
    let φ (y : NativeUseBareRegister v s.castSucc (NativeUseLayerBareSpectators v k Ref)) := ψ (C.symm y)
    nativeUseLayerFutureTensor v split tr b k ψ ∘ D.symm =
      nativeUseFutureTensor v split tr (b i) s.castSucc
        (fun z : NativeUseBareRegister v s.castSucc (NativeUseLayerSpectators v split tr k Ref) =>
          nativeUseLayerOtherFuture v split tr b k z.2.2 *
            φ (nativeUseBareMapRef v s.castSucc (nativeUseLayerOtherForget v split tr k) z)) := by
  dsimp only
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let D := nativeUseLayerInputEquiv v split tr Ref k
  let C := nativeUseLayerBareInputEquiv v k Ref
  funext y
  obtain ⟨x,rfl⟩ := D.surjective y
  simp only [Function.comp_apply,D,Equiv.symm_apply_apply]
  have h := full_input_proj v split tr k x
  dsimp only [nativeUseFutureTensor]
  rw [h,Equiv.symm_apply_apply]
  unfold nativeUseLayerFutureTensor
  rw [prod_at i]
  let l := cast (congrArg (fun t => NativeUseRegister v split tr t Unit) (nativeUseLayerStage_before k)) (x.1 i)
  let f (j : Fin 14) := nativeUseClearResourceTail v split tr (b j) (nativeUseLayerStage k j)
    (10-(nativeUseLayerStage k j : ℕ)) (x.1 j).2.1
  let p := ∏ j : Other k, f j.1
  let z := ψ (nativeUseLayerForgetFuture v split tr k x)
  change f i * p * z =
      nativeUseClearResourceTail v split tr (b i) s.castSucc (10-(s.castSucc : ℕ)) l.2.1 * (p*z)
  rw [resource_cast v split tr (b i) (nativeUseLayerStage_before k)]
  exact mul_assoc _ _ _

private def fullOtherAfter {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : G)
    (x : NativeUseLayerRegister v split tr (k.val+1) Ref) :
    NativeUseLayerSpectators v split tr k Ref :=
  (fun j : Other k => cast (congrArg (fun s => NativeUseRegister v split tr s Unit)
    (nativeUseLayerStage_other k j.1 j.2)) (x.1 j.1),x.2)

private theorem full_output_proj {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : G)
    (x : NativeUseLayerRegister v split tr (k.val+1) Ref) :
    nativeUseBareMapRef v (nativeUseLayerAddress k).2.succ (nativeUseLayerOtherForget v split tr k)
      (nativeUseForgetFuture v split tr (nativeUseLayerAddress k).2.succ
        (nativeUseLayerOutputEquiv v split tr Ref k x)) =
      nativeUseLayerBareOutputEquiv v k Ref (nativeUseLayerForgetFuture v split tr (k.val+1) x) := by
  let i := (nativeUseLayerAddress k).1
  let h := nativeUseLayerStage_after k
  let l := cast (congrArg (fun j => NativeUseRegister v split tr j Unit) h) (x.1 i)
  let r := cast (congrArg (fun j => NativeUseBareRegister v j Unit) h)
    (nativeUseForgetFuture v split tr (nativeUseLayerStage (k.val+1) i) (x.1 i))
  have hEq : nativeUseForgetFuture v split tr (nativeUseLayerAddress k).2.succ l = r :=
    strip_cast v split tr h (x.1 i)
  let rest := nativeUseLayerOtherForget v split tr k (fullOtherAfter v split tr k x)
  let next := (fun j : Other k => cast (congrArg (fun s => NativeUseBareRegister v s Unit)
    (nativeUseLayerStage_other k j.1 j.2)) (nativeUseForgetFuture v split tr (nativeUseLayerStage (k.val+1) j.1) (x.1 j.1)),x.2)
  have hRest : rest = next := by
    refine Prod.ext ?_ ?_
    · funext j
      exact strip_cast v split tr (nativeUseLayerStage_other k j.1 j.2) (x.1 j.1)
    · rfl
  change ((nativeUseForgetFuture v split tr (nativeUseLayerAddress k).2.succ l).1,
    (nativeUseForgetFuture v split tr (nativeUseLayerAddress k).2.succ l).2.1,rest) = (r.1,r.2.1,next)
  rw [hEq,hRest]

/-- The actual output focus has the same product of the fourteen unopened
banks as the full joint physical basis. -/
theorem nativeUseLayerFutureTensor_outputFocus {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (k : G) (ψ : NativeUseLayerBareRegister v (k.val+1) Ref → ℂ) :
    let i := (nativeUseLayerAddress k).1
    let s := (nativeUseLayerAddress k).2
    let E := nativeUseLayerOutputEquiv v split tr Ref k
    let C := nativeUseLayerBareOutputEquiv v k Ref
    let φ (y : NativeUseBareRegister v s.succ (NativeUseLayerBareSpectators v k Ref)) := ψ (C.symm y)
    nativeUseLayerFutureTensor v split tr b (k.val+1) ψ =
      (nativeUseFutureTensor v split tr (b i) s.succ
        (fun z : NativeUseBareRegister v s.succ (NativeUseLayerSpectators v split tr k Ref) =>
          nativeUseLayerOtherFuture v split tr b k z.2.2 *
            φ (nativeUseBareMapRef v s.succ (nativeUseLayerOtherForget v split tr k) z))) ∘ E := by
  dsimp only
  funext x
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  have h := full_output_proj v split tr k x
  simp only [Function.comp_apply]
  dsimp only [nativeUseFutureTensor]
  rw [h,Equiv.symm_apply_apply]
  unfold nativeUseLayerFutureTensor
  rw [prod_at i]
  let l := cast (congrArg (fun t => NativeUseRegister v split tr t Unit) (nativeUseLayerStage_after k)) (x.1 i)
  let f (j : Fin 14) := nativeUseClearResourceTail v split tr (b j) (nativeUseLayerStage (k.val+1) j)
    (10-(nativeUseLayerStage (k.val+1) j : ℕ)) (x.1 j).2.1
  let p := ∏ j : Other k, f j.1
  let p' := nativeUseLayerOtherFuture v split tr b k (fullOtherAfter v split tr k x)
  let z := ψ (nativeUseLayerForgetFuture v split tr (k.val+1) x)
  change f i * p * z =
      nativeUseClearResourceTail v split tr (b i) s.succ (10-(s.succ : ℕ)) l.2.1 * (p'*z)
  have hp : p' = p := by
    apply Finset.prod_congr rfl
    intro j _
    exact resource_cast v split tr (b j.1) (nativeUseLayerStage_other k j.1 j.2) (x.1 j.1)
  rw [hp, resource_cast v split tr (b i) (nativeUseLayerStage_after k)]
  exact mul_assoc _ _ _

end QSampVerif.CCZInjection
