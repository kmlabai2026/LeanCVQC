import Theorems.Lem_QSampVerif_CCZNativeRawOutputPads
import Theorems.Lem_QSampVerif_CCZNativePlacedReadFactor

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev CutWord (v : ℕ) (s : Fin 10) := Fin ((nativeUseLayerGroup s).width v) → ZMod 2

/-- Clear measurement basis at the addressed read after its prelude.
The actual branch correction is subsequently applied to the survivors. -/
noncomputable def nativeUseRoutedClearPrepare {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (s : Fin 10) :
    Matrix (CutWord v s × NativeUseRegister v split tr s.succ Ref)
      (NativeUseRegister v split tr s.castSucc Ref) ℂ :=
  (nativeUseRoutedPrepare v split tr s).submatrix
    ((nativeUseGroupClearWordEquiv v π (nativeUseLayerGroup s)).prodCongr (Equiv.refl _)) id

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compose the exact original prelude, raw read, and decoded correction
while retaining the actual measured pad and all untouched ciphertext. -/
theorem nativeUsePlacedPadTransport_of_raw {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord) (s : Fin 10)
    (T : Matrix Ref Ref ℂ) (key : CutWord v s × CutWord v s)
    (hRaw : let W := nativeUseRoutedPrepare v split tr s
      let U := nativeUseRoutedClearPrepare v split tr π s
      let P₀ := nativeUsePostPreludePadMatrix v split tr π p b s T
      let P₁ := nativeUseRawOutputPadMatrix v split tr π p b s T
      ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U)) :
    let W := nativeUsePlacedPrepare (Ref := Ref) v split tr s
    let U := nativeUsePlacedDecodedPrepare (Ref := Ref) v split tr π s b
    let P₀ := nativeUseBoundaryPadMatrix v split tr π p b s.castSucc T
    let P₁ := nativeUseBoundaryPadMatrix v split tr π p b s.succ T
    ∃ phase, W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) := by
  let W := nativeUseRoutedPrepare (Ref := Ref) v split tr s
  let U := nativeUseRoutedClearPrepare (Ref := Ref) v split tr π s
  let P₀ := nativeUseBoundaryPadMatrix v split tr π p b s.castSucc T
  let Q := nativeUsePostPreludePadMatrix v split tr π p b s T
  let R := nativeUseRawOutputPadMatrix v split tr π p b s T
  let P₁ := nativeUseBoundaryPadMatrix v split tr π p b s.succ T
  let V := nativeUseCutPreludeMatrix (Ref := Ref) v split tr s
  let F := nativeUseOutputFrameMatrix (Ref := Ref) v split tr b s
  obtain ⟨phase, h⟩ := hRaw
  obtain ⟨correction, hF⟩ := nativeUseRawOutputPadMatrix_absorb v split tr π p b s T
  have hV : V * P₀ = Q * V := nativeUseCutPreludeMatrix_pad_transport v split tr π p b s T
  have hRead : (W * V) * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ R) * (U * V)) :=
    nativePadTransport_prepend W U V P₀ Q R key phase hV h
  have hp := nativePadTransport_absorbOutput (W * V) (U * V) P₀ R P₁ F key phase correction hRead hF
  have hw : nativeUsePlacedPrepare (Ref := Ref) v split tr s = W * V :=
    nativeUsePlacedPrepare_eq_routed_mul_prelude v split tr s
  have hu : nativeUsePlacedClearPrepare (Ref := Ref) v split tr π s = U * V :=
    nativeUsePlacedClearPrepare_eq_routed_mul_prelude v split tr π s
  refine ⟨phase + correction,?_⟩
  rw [hw, nativeUsePlacedDecodedPrepare, hu]
  exact hp

end QSampVerif.CCZInjection
