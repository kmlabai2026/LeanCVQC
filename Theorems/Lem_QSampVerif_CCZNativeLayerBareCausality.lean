import Theorems.Lem_QSampVerif_CCZNativeLayerBareAdaptive

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open TrapCode
open scoped Matrix Classical

private abbrev Group := Fin (14*10)

/-- The value of one original grouped measurement in a complete decoded
record across all fourteen invocations. -/
noncomputable def nativeUseLayerLabel (b : Fin 14 → UseDecodedRecord) (k : Group) :
    NativeUseReadLabel (nativeUseLayerGroup (nativeUseLayerAddress k).2) :=
  nativeUseLabel (b (nativeUseLayerAddress k).1) (nativeUseLayerGroup (nativeUseLayerAddress k).2)

/-- Agreement on the already measured globally addressed rows. -/
def nativeUseLayerPrefixAgreement (k : ℕ) (b b' : Fin 14 → UseDecodedRecord) : Prop :=
  ∀ j : Group, j.val < k → nativeUseLayerLabel b j = nativeUseLayerLabel b' j

private theorem address_val (k : Group) :
    k.val = (nativeUseLayerAddress k).2.val + 10*(nativeUseLayerAddress k).1.val :=
  (congrArg Fin.val (finProdFinEquiv.apply_symm_apply k)).symm

private theorem priorAgreement_local (b b' : Fin 14 → UseDecodedRecord) (k : Group) (n : ℕ)
    (h : nativeUseLayerPrefixAgreement (k.val+n) b b') :
    nativeUsePrefixAgreement ((nativeUseLayerAddress k).2.val+n)
      (b (nativeUseLayerAddress k).1) (b' (nativeUseLayerAddress k).1) := by
  intro s hs
  let i := (nativeUseLayerAddress k).1
  let j := finProdFinEquiv (i,s)
  have hA : nativeUseLayerAddress j = (i,s) := finProdFinEquiv.symm_apply_apply _
  have hj : j.val < k.val+n := by
    change s.val + 10*i.val < k.val+n
    rw [address_val k]
    unfold i
    omega
  have hi := h j hj
  unfold nativeUseLayerLabel at hi
  rw [hA] at hi
  exact hi

theorem nativeUseLayerBarePrepare_usesPrefix {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b b' : Fin 14 → UseDecodedRecord) (k : Group)
    (h : nativeUseLayerPrefixAgreement k b b') :
    nativeUseLayerBarePrepare (Ref := Ref) v split tr π b k = nativeUseLayerBarePrepare v split tr π b' k := by
  dsimp only [nativeUseLayerBarePrepare]
  rw [nativeUseBarePrepare_usesPrefix (Ref := NativeUseLayerBareSpectators v k Ref) v split tr π _ _ _
    (priorAgreement_local b b' k 0 h)]

theorem nativeUseLayerBareCorrection_usesPrefix {Ref : Type*} [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b b' : Fin 14 → UseDecodedRecord) (k : Group) (h : nativeUseLayerPrefixAgreement (k.val+1) b b') :
    nativeUseLayerBareCorrection (Ref := Ref) v split tr b k = nativeUseLayerBareCorrection v split tr b' k := by
  dsimp only [nativeUseLayerBareCorrection]
  rw [nativeUseBareFrame_usesPrefix (Ref := NativeUseLayerBareSpectators v k Ref) v split tr _ _ _
    (priorAgreement_local b b' k 1 h)]

theorem nativeUseLayerLabel_update_same (b : Fin 14 → UseDecodedRecord) (s : Group)
    (label : NativeUseReadLabel (nativeUseLayerGroup (nativeUseLayerAddress s).2)) :
    nativeUseLayerLabel (nativeUseLayerRecordUpdate b s label) s = label := by
  dsimp only [nativeUseLayerLabel,nativeUseLayerRecordUpdate]
  rw [Function.update_self]
  exact nativeUseLabel_update_same _ _ _

theorem nativeUseLayerLabel_update_other (b : Fin 14 → UseDecodedRecord) (s t : Group) (h : t ≠ s)
    (label : NativeUseReadLabel (nativeUseLayerGroup (nativeUseLayerAddress s).2)) :
    nativeUseLayerLabel (nativeUseLayerRecordUpdate b s label) t = nativeUseLayerLabel b t := by
  dsimp only [nativeUseLayerLabel,nativeUseLayerRecordUpdate]
  by_cases hi : (nativeUseLayerAddress t).1 = (nativeUseLayerAddress s).1
  · have hS : (nativeUseLayerAddress t).2 ≠ (nativeUseLayerAddress s).2 := by
      intro eq
      apply h
      exact finProdFinEquiv.symm.injective (Prod.ext hi eq)
    rw [hi,Function.update_self]
    exact nativeUseLabel_update_other _ _ _ hS _
  · rw [Function.update_of_ne hi]

/-- Refine one global transcript position. All compatible complete
records with that saved label form exactly the new prefix fiber. -/
theorem nativeUseLayerPrefixAgreement_update_iff (prior full : Fin 14 → UseDecodedRecord) (s : Group)
    (label : NativeUseReadLabel (nativeUseLayerGroup (nativeUseLayerAddress s).2)) :
    nativeUseLayerPrefixAgreement (s.val+1) (nativeUseLayerRecordUpdate prior s label) full ↔
      nativeUseLayerPrefixAgreement s prior full ∧ label = nativeUseLayerLabel full s := by
  constructor
  · intro h
    refine ⟨?_, (nativeUseLayerLabel_update_same prior s label).symm.trans (h s (Nat.lt_succ_self _))⟩
    intro j hj
    have hNe : j ≠ s := fun he => by subst j; exact (Nat.lt_irrefl _) hj
    exact (nativeUseLayerLabel_update_other prior s j hNe label).symm.trans (h j (by omega))
  · rintro ⟨h,hlabel⟩ j hj
    by_cases e : j = s
    · subst j
      exact (nativeUseLayerLabel_update_same prior s label).trans hlabel
    · rw [nativeUseLayerLabel_update_other prior s j e label]
      apply h j
      have ne : j.val ≠ s.val := fun q => e (Fin.ext q)
      omega

theorem nativeUseLayerPrefixAgreement_terminal {b b' : Fin 14 → UseDecodedRecord}
    (h : nativeUseLayerPrefixAgreement (14*10) b b') : b = b' := by
  funext i
  apply nativeUsePrefixAgreement_terminal
  intro s _
  let j := finProdFinEquiv (i,s)
  have hj : nativeUseLayerAddress j = (i,s) := finProdFinEquiv.symm_apply_apply _
  have hi := h j j.isLt
  unfold nativeUseLayerLabel at hi
  rw [hj] at hi
  exact hi

end QSampVerif.CCZInjection
