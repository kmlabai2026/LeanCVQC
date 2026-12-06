import Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterCleanOutput

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms.Complexity HonestSourceEval Distillation
open scoped Classical

/-- Choose one passing measured key tape on the original raw path.
The original key equivalence fills every kept-root fiber with the same
measured tape, so the literal later readout uses one common choice. -/
theorem originalRosterKeptReadout_measuredFiber {Raw Leaves Roots Measured A : Type*} [Zero A]
    (book : Leaves ≃ Roots × Measured) (passes : Raw → Measured → Prop) (readout : Raw → Leaves → A)
    (hReadout : ∀ a l l', passes a (book l).2 → passes a (book l').2 →
      (book l).1 = (book l').1 → readout a l = readout a l')
    (a : Raw) (root : Roots) :
    originalRosterKeptReadout (fun l => (book l).1) (fun a l => passes a (book l).2) readout a root =
      if h : ∃ m, passes a m then readout a (book.symm (root,h.choose)) else 0 := by
  split
  next h =>
    let l := book.symm (root,h.choose)
    have hPair : book l = (root,h.choose) := book.apply_symm_apply _
    have hPass : passes a (book l).2 := (congrArg Prod.snd hPair).symm ▸ h.choose_spec
    have hRoot : (book l).1 = root := congrArg Prod.fst hPair
    have hAgree := originalRosterKeptReadout_agrees (fun l => (book l).1)
      (fun a l => passes a (book l).2) readout hReadout a l hPass
    rw [hRoot] at hAgree
    exact hAgree.symm
  next h =>
    have hNone : ¬∃ l, (book l).1 = root ∧ passes a (book l).2 := by
      rintro ⟨l,_,hPass⟩
      exact h ⟨(book l).2,hPass⟩
    rw [originalRosterKeptReadout,dif_neg hNone]

/-- Re-expressing the same original recorded book at a common private
suffix preserves every selected wire and decoded retained pad. -/
theorem originalRoster_eq_of_recordedData {v d bits base ambient source source' gates reports : ℕ}
    {π π' : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes tapes' keys keys' : List Str}
    (L : FourRosterReplay v d bits base ambient source gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient source' gates reports π' jobs tapes' keys')
    (hSource : source = source') (hPerm : π = π') (hTapes : tapes = tapes') (hKeys : keys = keys') :
    L.originalWirePlacement = R.originalWirePlacement ∧ L.originalLeafPads = R.originalLeafPads ∧
      L.originalJobSecret = R.originalJobSecret ∧ L.originalRosterKeyTape = R.originalRosterKeyTape := by
  subst source'
  subst π'
  subst tapes'
  subst keys'
  cases L
  cases R
  exact ⟨rfl,rfl,rfl,rfl⟩

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
