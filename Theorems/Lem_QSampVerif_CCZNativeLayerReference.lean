import Theorems.Lem_QSampVerif_CCZNativeLayerBareSuffix
import Theorems.Lem_QSampVerif_CCZNativeBareDecodedSpectators

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 900000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

private noncomputable instance {Ref : Type*} [Fintype Ref] (v : ℕ) (k : Fin (14*10)) :
    Fintype (NativeUseLayerBareSpectators v k Ref) := by
  unfold NativeUseLayerBareSpectators
  infer_instance

private noncomputable instance {Ref : Type*} (v : ℕ) (k : Fin (14*10)) :
    DecidableEq (NativeUseLayerBareSpectators v k Ref) := Classical.decEq _

/-- Change only the external reference coordinate of a reduced native layer. -/
def nativeUseLayerBareMapRef {R S : Type*} (v k : ℕ) (p : R → S)
    (x : NativeUseLayerBareRegister v k R) : NativeUseLayerBareRegister v k S :=
  (x.1,p x.2)

private def spectatorMap {R S : Type*} (v : ℕ) (k : Fin (14*10)) (p : R → S)
    (z : NativeUseLayerBareSpectators v k R) : NativeUseLayerBareSpectators v k S :=
  (z.1,p z.2)

private theorem map_input_symm {R S : Type*} (v : ℕ) (k : Fin (14*10)) (p : R → S)
    (x : NativeUseBareRegister v (nativeUseLayerAddress k).2.castSucc (NativeUseLayerBareSpectators v k R)) :
    nativeUseLayerBareMapRef v k p ((nativeUseLayerBareInputEquiv v k R).symm x) =
      (nativeUseLayerBareInputEquiv v k S).symm
        (nativeUseBareMapRef v (nativeUseLayerAddress k).2.castSucc (spectatorMap v k p) x) := by
  rcases x with ⟨a,t,h,r⟩
  rfl

private theorem map_output {R S : Type*} (v : ℕ) (k : Fin (14*10)) (p : R → S)
    (x : NativeUseLayerBareRegister v (k.val+1) R) :
    nativeUseBareMapRef v (nativeUseLayerAddress k).2.succ (spectatorMap v k p)
      ((nativeUseLayerBareOutputEquiv v k R) x) =
      (nativeUseLayerBareOutputEquiv v k S) (nativeUseLayerBareMapRef v (k.val+1) p x) := by
  rcases x with ⟨a,r⟩
  rfl

private theorem input_symm_ref {R : Type*} (v : ℕ) (k : Fin (14*10))
    (x : NativeUseBareRegister v (nativeUseLayerAddress k).2.castSucc (NativeUseLayerBareSpectators v k R)) :
    ((nativeUseLayerBareInputEquiv v k R).symm x).2 = x.2.2.2 := by
  rcases x with ⟨a,t,h,r⟩
  rfl

private theorem output_ref {R : Type*} (v : ℕ) (k : Fin (14*10))
    (x : NativeUseLayerBareRegister v (k.val+1) R) :
    ((nativeUseLayerBareOutputEquiv v k R) x).2.2.2 = x.2 := by
  rcases x with ⟨a,r⟩
  rfl

/-- One actual addressed reduced layer step preserves any external
spectator amplitude and acts on the reference component exactly as the
unextended native step. -/
theorem nativeUseLayerBareDecoded_mulRef {R S : Type*} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10))
    (p : R → S) (f : R → ℂ) (φ : NativeUseLayerBareRegister v k S → ℂ) (w : W v k)
    (x : NativeUseLayerBareRegister v (k.val+1) R) :
    let ψ (z : NativeUseLayerBareRegister v k R) := f z.2 * φ (nativeUseLayerBareMapRef v k p z)
    (nativeUseLayerBareCorrection v split tr b k *ᵥ
      (measuredWordSlice w *ᵥ (nativeUseLayerBarePrepare v split tr π b k *ᵥ ψ))) x =
      f x.2 * (nativeUseLayerBareCorrection v split tr b k *ᵥ
        (measuredWordSlice w *ᵥ (nativeUseLayerBarePrepare v split tr π b k *ᵥ φ)))
          (nativeUseLayerBareMapRef v (k.val+1) p x) := by
  dsimp only
  let ψ (z : NativeUseLayerBareRegister v k R) := f z.2 * φ (nativeUseLayerBareMapRef v k p z)
  let RD := nativeUseLayerBareInputEquiv v k R
  let SD := nativeUseLayerBareInputEquiv v k S
  let re := nativeUseLayerBareOutputEquiv v k R
  let se := nativeUseLayerBareOutputEquiv v k S
  let t := (nativeUseLayerAddress k).2
  let i := (nativeUseLayerAddress k).1
  let p' := spectatorMap v k p
  let f' (z : NativeUseLayerBareSpectators v k R) := f z.2
  have hInput : ψ ∘ RD.symm = fun z =>
      f' z.2.2 * (φ ∘ SD.symm) (nativeUseBareMapRef v t.castSucc p' z) := by
    funext z
    simp only [Function.comp_apply,ψ,RD,SD,f',p',t,input_symm_ref,map_input_symm]
  have hStepR := nativeUseLayerBareStep_apply v split tr π b k ψ w x
  have hStepS := nativeUseLayerBareStep_apply v split tr π b k φ w (nativeUseLayerBareMapRef v (k.val+1) p x)
  dsimp only at hStepR hStepS
  rw [hStepR, hStepS]
  change ((nativeUseBareFrame v split tr (b i) t)ᴴ *ᵥ (measuredWordSlice ((nativeUseLayerWordEquiv v k) w) *ᵥ
    (nativeUseBarePrepare v split tr π (b i) t *ᵥ (ψ ∘ RD.symm)))) (re x) = _
  rw [hInput, nativeUseBareDecoded_mulRef]
  rw [show f' (re x).2.2 = f x.2 from congrArg f (output_ref v k x)]
  rw [show nativeUseBareMapRef v t.succ p' (re x) =
    se (nativeUseLayerBareMapRef v (k.val+1) p x) from map_output v k p x]

/-- The entire reduced native trajectory is compatible with external
spectator amplitudes, including all shifted physical word choices. -/
theorem nativeUseLayerBareSuffix_mulRef {R S : Type*} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (mask : ∀ j, W v j) (k h : ℕ) (hK : k+h ≤ 14*10)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h)
    (p : R → S) (f : R → ℂ) (φ : NativeUseLayerBareRegister v k S → ℂ) :
    let ψ (z : NativeUseLayerBareRegister v k R) := f z.2 * φ (nativeUseLayerBareMapRef v k p z)
    nativeUseLayerBareSuffix v split tr π raw b mask k h hK y ψ =
      fun (x : NativeUseLayerBareRegister v (physicalReadPathEnd k h) R) =>
        f x.2 * nativeUseLayerBareSuffix v split tr π raw b mask k h hK y φ
          (nativeUseLayerBareMapRef v (physicalReadPathEnd k h) p x) := by
  dsimp only
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let j : Fin (14*10) := ⟨k,by omega⟩
    let w : W v k := (y.1 : W v k) + mask k
    let ψ (z : NativeUseLayerBareRegister v k R) := f z.2 * φ (nativeUseLayerBareMapRef v k p z)
    let nextR := nativeUseLayerBareCorrection v split tr b j *ᵥ
        (measuredWordSlice w *ᵥ (nativeUseLayerBarePrepare v split tr π b j *ᵥ ψ))
    let nextS := nativeUseLayerBareCorrection v split tr b j *ᵥ
        (measuredWordSlice w *ᵥ (nativeUseLayerBarePrepare v split tr π b j *ᵥ φ))
    have hNext : nextR = fun x => f x.2 * nextS (nativeUseLayerBareMapRef v (k+1) p x) := by
      funext x
      exact nativeUseLayerBareDecoded_mulRef v split tr π b j p f φ w x
    change nativeUseLayerBareSuffix v split tr π raw b mask (k+1) h (by omega) y.2 nextR = _
    rw [hNext]
    exact ih (k+1) (by omega) y.2 nextS

end QSampVerif.CCZInjection
