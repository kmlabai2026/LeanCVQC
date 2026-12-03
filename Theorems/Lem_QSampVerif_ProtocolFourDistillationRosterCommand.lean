import Theorems.Lem_QSampVerif_ProtocolFourDistillationCommand
import Theorems.Lem_QSampVerif_ProtocolDistillationKeyBank

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Distillation

/-- The command selector acts on the literal accepted preparation roster.
Its resource kind, public addresses and physical register come from
that same job's original real-copy disclosure. -/
theorem fourDistillationRosterCommand_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (v depth bits base ambient sourceRounds gates reports round : ℕ)
      (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
      (hLen : jobs.length = tapes.length)
      (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
      (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
        MBQCVerifierCopy.terminalRounds).sum ≤ keys.length)
      (j : Fin jobs.length) (i : Fin (fourTreeNodeOrder depth).length)
      (hRange : round < (fourPreparationJobIndices jobs).length*distillationRounds depth)
      (hAddr : fourDistillationRoundAddress jobs depth round = (j.val,i.val)),
      let k := jobs[j]
      let L := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys j
      let copies := mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)
      let reveals := preparationRosterRevealRows v depth bits π jobs tapes
      let roster := preparationSelectedRosterBank v base jobs reveals copies keys
      let hKind : k ≠ .ccz := by
        have h := (fourDistillationRoundAddress_valid jobs depth round hRange).2.1
        rw [hAddr,List.getD_eq_getElem _ _ j.isLt] at h
        exact h
      let hLeaves : L.selected.length = 4^depth :=
        (preparationRosterLeafPlacement_count v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys j).trans
          (k.realCopies_of_four depth hKind)
      6*k.resourceRows v ≤ gates → 3*k.resourceRows v ≤ reports →
      f (tup [preparationJobsCode jobs,unary (4^depth),unary round,unary (7^v),unary ambient,
        unary gates,unary reports,tup roster]) =
        ((fourTreeNodeOrder depth)[i]).program (k.distillationOrientation v) (L.fourPlacement hLeaves) gates reports := by
  obtain ⟨f,hf,h⟩ := fourDistillationCommand_polytime
  refine ⟨f,hf,?_⟩
  intro v depth bits base ambient sourceRounds gates reports round π jobs tapes keys hLen hData hKeys j i hRange hAddr
    k L copies reveals roster hKind hLeaves hGates hReports
  have hRoster : roster.length = jobs.length := by
    simp only [roster,preparationSelectedRosterBank,List.length_map,List.length_range]
  have hR := preparationRosterLeafPlacement_at v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys j
  exact h jobs roster depth v base ambient sourceRounds gates reports round
    (preparationRosterPlans v depth bits π jobs tapes) keys j L i hLeaves hRange hAddr hRoster hR hGates hReports

end QSampVerif
