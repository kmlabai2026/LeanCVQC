import Theorems.Lem_QSampVerif_ProtocolGraphOriginalSelectedColumn

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical

noncomputable section

variable {v depth bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- Every binary terminal pad disclosed by an original selected copy
is one coordinate of the associated leaf product chart. -/
theorem originalRosterTerminalByLeaf_covers (i : Fin jobs.length) (s : ℕ)
    (hSelect : s ∈ ((preparationRosterRevealRows v depth bits π jobs tapes).getD i.val ([],[])).2)
    {a : Fin (preparationRosterPlans v depth bits π jobs tapes).length}
    (r : Fin ((preparationRosterPlans v depth bits π jobs tapes)[a]).shape.rows)
    (hCopy : a.val = preparationRevealCopyOffset (preparationRosterRevealRows v depth bits π jobs tapes) i.val+s)
    (hRow : r.val < jobs[i].resourceRows v) :
    ∃ x : Σ l : PreparationRosterLeaf depth jobs, Fin (jobs[l.1].resourceRows v),
      R.originalRosterTerminalByLeaf x = ⟨a,r⟩ := by
  let L := R.originalRosterJobLeaves i
  change s ∈ L.selected at hSelect
  obtain ⟨n,hn,hs⟩ := List.mem_iff_getElem.mp hSelect
  let j : Fin L.selected.length := ⟨n,hn⟩
  let l := Fin.cast (R.originalRosterJobLeaves_count i) j
  let t : Fin (jobs[i].resourceRows v) := ⟨r.val,hRow⟩
  let co := R.originalRosterTerminalByLeaf ⟨⟨i,l⟩,t⟩
  have hIndex : R.originalRosterSelectedIndex i l = j := Fin.ext rfl
  have hCo : co = L.terminalEmbedding (j,t) := by
    change R.originalRosterTerminalByLeaf ⟨⟨i,l⟩,t⟩ = _
    rw [originalRosterTerminalByLeaf_apply]
    change L.terminalEmbedding (R.originalRosterSelectedIndex i l,t) = _
    rw [hIndex]
  refine ⟨⟨⟨i,l⟩,t⟩,?_⟩
  change co = ⟨a,r⟩
  rw [hCo]
  have hFirst : (L.terminalEmbedding (j,t)).1 = a := by
    apply Fin.ext
    change L.first+L.selected[j] = a.val
    exact (congrArg (L.first+·) hs).trans hCopy.symm
  have hWidth := congrArg (fun q : Fin (preparationRosterPlans v depth bits π jobs tapes).length =>
    ((preparationRosterPlans v depth bits π jobs tapes)[q]).shape.rows) hFirst
  exact Sigma.ext hFirst ((Fin.heq_ext_iff hWidth).mpr rfl)

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
