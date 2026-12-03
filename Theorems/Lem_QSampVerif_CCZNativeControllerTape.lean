import Theorems.Lem_QSampVerif_CCZNativeAdaptiveReadController

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open TrapCode Distillation

private def gatherHadamard (f : ∀ s : Fin 10, NativeUseReadLabel (nativeUseLayerGroup s)) :
    Fin 4 → BellLabel :=
  ![f 0,f 2,f 4,f 9]

private def gatherControlled (f : ∀ s : Fin 10, NativeUseReadLabel (nativeUseLayerGroup s)) :
    Fin 3 → Fin 8 → BellLabel :=
  ![f 3,f 6,f 8]

/-- The grouped chronological label tape is exactly the original decoded
verifier record, with the ten labels in their measured order. -/
noncomputable def nativeUseLabelTapeEquiv :
    UseDecodedRecord ≃ (∀ s : Fin 10, NativeUseReadLabel (nativeUseLayerGroup s)) where
  toFun b := fun s => nativeUseLabel b (nativeUseLayerGroup s)
  invFun f := (gatherHadamard f,gatherControlled f,(f 1,f 5,f 7))
  left_inv b := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · funext j
      fin_cases j <;> rfl
    · funext j
      fin_cases j <;> rfl
  right_inv f := by
    funext j
    fin_cases j <;> rfl

/-- Record exactly the label obtained at the current physical cut. -/
noncomputable def nativeUseRecordUpdate (b : UseDecodedRecord) (s : Fin 10)
    (label : NativeUseReadLabel (nativeUseLayerGroup s)) : UseDecodedRecord :=
  nativeUseLabelTapeEquiv.symm (Function.update (nativeUseLabelTapeEquiv b) s label)

theorem nativeUseLabel_update_same (b : UseDecodedRecord) (s : Fin 10)
    (label : NativeUseReadLabel (nativeUseLayerGroup s)) :
    nativeUseLabel (nativeUseRecordUpdate b s label) (nativeUseLayerGroup s) = label := by
  have h := congrFun (nativeUseLabelTapeEquiv.apply_symm_apply
    (Function.update (nativeUseLabelTapeEquiv b) s label)) s
  exact h.trans (Function.update_self _ _ _)

theorem nativeUseLabel_update_other (b : UseDecodedRecord) (s t : Fin 10) (h : t ≠ s)
    (label : NativeUseReadLabel (nativeUseLayerGroup s)) :
    nativeUseLabel (nativeUseRecordUpdate b s label) (nativeUseLayerGroup t) =
      nativeUseLabel b (nativeUseLayerGroup t) := by
  have h' := congrFun (nativeUseLabelTapeEquiv.apply_symm_apply
    (Function.update (nativeUseLabelTapeEquiv b) s label)) t
  exact h'.trans (Function.update_of_ne h _ _)

/-- A prefix filled with arbitrary guesses at unread positions agrees
with the complete accepted decoded refinement after recording the
actual current label. -/
theorem nativeUsePrefixAgreement_update (prior full : UseDecodedRecord) (s : Fin 10)
    (h : nativeUsePrefixAgreement s prior full) :
    nativeUsePrefixAgreement (s.val+1)
      (nativeUseRecordUpdate prior s (nativeUseLabel full (nativeUseLayerGroup s))) full := by
  intro j hj
  by_cases e : j = s
  · subst j
    exact nativeUseLabel_update_same prior s _
  · rw [nativeUseLabel_update_other prior s j e]
    apply h j
    have ne : j.val ≠ s.val := fun q => e (Fin.ext q)
    omega

/-- Updating one cut gives a bijection of refinement conditions: exactly
the previous compatible records with this new label survive. -/
theorem nativeUsePrefixAgreement_update_iff (prior full : UseDecodedRecord) (s : Fin 10)
    (label : NativeUseReadLabel (nativeUseLayerGroup s)) :
    nativeUsePrefixAgreement (s.val+1) (nativeUseRecordUpdate prior s label) full ↔
      nativeUsePrefixAgreement s prior full ∧ label = nativeUseLabel full (nativeUseLayerGroup s) := by
  constructor
  · intro h
    refine ⟨?_, (nativeUseLabel_update_same prior s label).symm.trans (h s (Nat.lt_succ_self _))⟩
    intro j hj
    have hNe : j ≠ s := fun he => by subst j; exact (Nat.lt_irrefl _) hj
    exact (nativeUseLabel_update_other prior s j hNe label).symm.trans (h j (by omega))
  · rintro ⟨h,rfl⟩
    exact nativeUsePrefixAgreement_update prior full s h

/-- At the terminal cut no unread slots remain, so an agreeing prefix
record is the full original verifier refinement. -/
theorem nativeUsePrefixAgreement_terminal {a b : UseDecodedRecord}
    (h : nativeUsePrefixAgreement 10 a b) : a = b := by
  apply nativeUseLabelTapeEquiv.injective
  funext j
  exact h j j.isLt

end QSampVerif.CCZInjection
