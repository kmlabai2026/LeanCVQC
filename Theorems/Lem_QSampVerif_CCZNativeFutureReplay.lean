import Theorems.Lem_QSampVerif_CCZNativeFutureFrameAction

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxRecDepth 3500
set_option maxHeartbeats 1100000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev W (v : ℕ) (s : Fin 10) := Fin ((nativeUseLayerGroup s).width v) → ZMod 2

/-- Extract the original measured row before applying the inverse frame,
keeping the future bank as a pure tensor factor of the live register. -/
theorem nativeUsePlacedDecoded_preFrame_futureTensor {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10)
    (ψ : NativeUseBareRegister v s.castSucc Ref → ℂ) (w : W v s) :
    let U := nativeUsePlacedDecodedPrepare (Ref := Ref) v split tr π s b
    let F := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b s
    let τ := measuredWordSlice w *ᵥ (nativeUseBarePrepare v split tr π b s *ᵥ ψ)
    measuredWordSlice w *ᵥ (U *ᵥ nativeUseFutureTensor v split tr b s.castSucc ψ) =
      Fᴴ *ᵥ nativeUseFutureTensor v split tr b s.succ τ := by
  dsimp only
  let T := measuredWordSlice (A := NativeUseRegister v split tr s.succ Ref) w
  let P := nativeUsePlacedClearPrepare (Ref := Ref) v split tr π s
  let F := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b s
  let U := nativeUsePlacedDecodedPrepare (Ref := Ref) v split tr π s b
  let z := nativeUseFutureTensor v split tr b s.castSucc ψ
  let τ := measuredWordSlice w *ᵥ (nativeUseBarePrepare v split tr π b s *ᵥ ψ)
  have hSlice : T * U = Fᴴ * (T * P) := nativeUsePlacedDecodedPrepare_slice v split tr π s b w
  have hOut : T *ᵥ (P *ᵥ z) = nativeUseFutureTensor v split tr b s.succ τ := by
    funext x
    change (measuredWordSlice w *ᵥ (P *ᵥ z)) x = _
    rw [nativeMeasuredWordSlice_mulVec]
    have h := nativeUsePlacedClearPrepare_futureTensor v split tr π b s ψ w x
    unfold nativeUseFutureTensor τ
    rw [nativeMeasuredWordSlice_mulVec]
    exact h
  calc
    T *ᵥ (U *ᵥ z) = (T*U) *ᵥ z := Matrix.mulVec_mulVec z T U
    _ = (Fᴴ*(T*P)) *ᵥ z := congrArg (fun M => M *ᵥ z) hSlice
    _ = Fᴴ *ᵥ ((T*P) *ᵥ z) := (Matrix.mulVec_mulVec z Fᴴ (T*P)).symm
    _ = Fᴴ *ᵥ (T *ᵥ (P *ᵥ z)) := congrArg (fun r => Fᴴ *ᵥ r) (Matrix.mulVec_mulVec z T P).symm
    _ = Fᴴ *ᵥ nativeUseFutureTensor v split tr b s.succ τ := congrArg (fun r => Fᴴ *ᵥ r) hOut

end QSampVerif.CCZInjection
