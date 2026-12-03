import Theorems.Lem_QSampVerif_CCZNativeBareCut

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open TrapCode
open scoped Matrix

/-- Every controlled native supply is selected by the original direct
outcome at an earlier cut. -/
theorem nativeUseBareControl_usesPrefix (b b' : UseDecodedRecord) (s : Fin 10)
    (h : nativeUsePrefixAgreement s b b') :
    nativeUseBareControl b (nativeUseLayerGroup s) = nativeUseBareControl b' (nativeUseLayerGroup s) := by
  fin_cases s
  · rfl
  · rfl
  · rfl
  · exact h 1 (by decide)
  · rfl
  · rfl
  · exact h 5 (by decide)
  · rfl
  · exact h 7 (by decide)
  · rfl

/-- Replacing all future decoded labels leaves the already selected
physical preparation matrix unchanged. -/
theorem nativeUseBarePrepare_usesPrefix {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b b' : UseDecodedRecord) (s : Fin 10)
    (h : nativeUsePrefixAgreement s b b') :
    nativeUseBarePrepare (Ref := Ref) v split tr π b s = nativeUseBarePrepare v split tr π b' s := by
  dsimp only [nativeUseBarePrepare]
  rw [nativeUseBareControl_usesPrefix b b' s h]

/-- The adjusted survivor frame needs no decoded label after the current
physical measurement. -/
theorem nativeUseBareFrame_usesPrefix {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b b' : UseDecodedRecord) (s : Fin 10) (h : nativeUsePrefixAgreement (s.val+1) b b') :
    nativeUseBareFrame (Ref := Ref) v split tr b s = nativeUseBareFrame v split tr b' s := by
  unfold nativeUseBareFrame
  rw [nativeUseWorkingFrame_usesPrefix split tr b b' s h,nativeUseLowerFrame_usesPrefix split tr b b' s h]

end QSampVerif.CCZInjection
