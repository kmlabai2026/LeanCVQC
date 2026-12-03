import Theorems.Lem_QSampVerif_ProtocolGadgetTerminalDispatch
import Theorems.Lem_QSampVerif_ProtocolDistillationKeyBank

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif

open QAlgorithms.Complexity

private theorem castLeafSelected {k k' : PreparationTreeKind} {v base ambient sourceRounds : ℕ}
    {plans : List MBQCCopyPlan} (h : k = k') (L : PreparationLeafPlacement k v base ambient sourceRounds plans) :
    (h ▸ L : PreparationLeafPlacement k' v base ambient sourceRounds plans).selected = L.selected := by
  cases h
  rfl

private theorem castLeafRecord {k k' : PreparationTreeKind} {v base ambient sourceRounds : ℕ}
    {plans : List MBQCCopyPlan} (h : k = k') (L : PreparationLeafPlacement k v base ambient sourceRounds plans)
    (copies : List MBQCVerifierCopy) (keys : List Str) :
    let R : PreparationLeafPlacement k' v base ambient sourceRounds plans := h ▸ L
    preparationSelectedRunBank k' v base R.first copies keys R.selected =
      preparationSelectedRunBank k v base L.first copies keys L.selected := by
  cases h
  rfl

/-- Interpret the terminal ordinal as its selected original CNOT leaf bank.
The endpoint and key order are those of the accepted preparation record. -/
noncomputable def preparationRosterGadgetPlacement (v depth bits base ambient sourceRounds : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length)
    (i : Fin (gadgetTerminalJobIndices jobs).length) :
    PreparationLeafPlacement .cnotPair v base ambient sourceRounds (preparationRosterPlans v depth bits π jobs tapes) :=
  let h := gadgetTerminalJobIndices_valid jobs _ (List.getElem_mem i.isLt)
  let j : Fin jobs.length := ⟨(gadgetTerminalJobIndices jobs)[i],h.1⟩
  have hk : jobs[j] = .cnotPair := by
    have hd := h.2
    change jobs.getD j.val .ccz = .cnotPair at hd
    rwa [List.getD_eq_getElem _ _ j.isLt] at hd
  hk ▸ preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys
    hLen hData hKeys j

theorem preparationRosterGadgetPlacement_record (v depth bits base ambient sourceRounds : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
    (hLen : jobs.length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length)
    (i : Fin (gadgetTerminalJobIndices jobs).length) :
    let R := preparationRosterGadgetPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys i
    let copies := mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)
    let reveals := preparationRosterRevealRows v depth bits π jobs tapes
    let j := (gadgetTerminalJobIndices jobs)[i]
    R.selected.length = 4^depth ∧
      (preparationSelectedRosterBank v base jobs reveals copies keys)[j]? =
        some (tup (preparationSelectedRunBank .cnotPair v base R.first copies keys R.selected)) := by
  intro R copies reveals position
  have hj := gadgetTerminalJobIndices_valid jobs position (List.getElem_mem i.isLt)
  let j : Fin jobs.length := ⟨position,hj.1⟩
  have hKind : jobs[j] = .cnotPair := by
    have hd := hj.2
    change jobs.getD j.val .ccz = .cnotPair at hd
    rwa [List.getD_eq_getElem _ _ j.isLt] at hd
  let L := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys j
  have hR : R = (hKind ▸ L) := rfl
  have hAt := preparationRosterLeafPlacement_at v depth bits base ambient sourceRounds π jobs tapes keys
    hLen hData hKeys j
  have hCount := preparationRosterLeafPlacement_count v depth bits base ambient sourceRounds π jobs tapes keys
    hLen hData hKeys j
  have hNonCCZ : jobs[j] ≠ .ccz := by rw [hKind]; decide
  constructor
  · change L.selected.length = (jobs[j]).realCopies depth at hCount
    rw [hR,castLeafSelected hKind L,hCount,(jobs[j]).realCopies_of_four depth hNonCCZ]
  · rw [hR,castLeafRecord hKind L copies keys]
    exact hAt

end QSampVerif
