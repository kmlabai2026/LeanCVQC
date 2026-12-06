import Theorems.Lem_QSampVerif_ProtocolGraphFourOriginalSelectedInput
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSelectedFaultCount

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical

noncomputable section

variable {v depth bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)

private abbrev Plans (v depth bits : ℕ) (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) :=
  preparationRosterPlans v depth bits π jobs tapes

include R in
private theorem graphBankFits (j : Fin jobs.length) :
    ((jobs.take j.val).map fun k => k.copies depth).sum + jobs[j].copies depth ≤ (Plans v depth bits π jobs tapes).length := by
  let widths := jobs.map (fun k => k.copies depth)
  have hLen : (Plans v depth bits π jobs tapes).length = widths.sum := by
    have hGeo := congrArg List.length (preparationRosterPlans_geometry v depth bits π jobs tapes R.rows)
    change ((Plans v depth bits π jobs tapes).map MBQCCopyPlan.dimensions).length =
      (preparationGeometry v depth jobs).length at hGeo
    simpa only [List.length_map,preparationGeometry,List.length_flatMap,List.length_replicate,widths] using hGeo
  have hi : j.val < widths.length := by simpa only [widths,List.length_map] using j.isLt
  have hBound : (widths.take (j.val+1)).sum ≤ widths.sum := by
    conv_rhs => rw [← List.take_append_drop (j.val+1) widths]
    simp only [List.sum_append,Nat.le_add_right]
  rw [List.take_succ_eq_append_getElem hi,List.sum_append,List.sum_singleton] at hBound
  rw [hLen,List.map_take]
  change (widths.take j.val).sum + jobs[j.val].copies depth ≤ widths.sum
  simpa only [widths,List.getElem_map] using hBound

/-- Each job's original bank keeps its contiguous set of real/test
copy indices independently of the private selected subset. -/
def originalRosterJobCopyBank (j : Fin jobs.length) : Finset (Fin (Plans v depth bits π jobs tapes).length) :=
  let start := ((jobs.take j.val).map fun k => k.copies depth).sum
  Finset.univ.map
    { toFun := fun a : Fin (jobs[j].copies depth) =>
        ⟨start+a.val,(Nat.add_lt_add_left a.isLt start).trans_le (R.graphBankFits j)⟩
      inj' := fun a b e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)) }

theorem originalRosterJobCopyBank_card (j : Fin jobs.length) :
    (R.originalRosterJobCopyBank j).card = 2*jobs[j].realCopies depth := by
  rw [originalRosterJobCopyBank,Finset.card_map]
  change (Finset.univ : Finset (Fin (jobs[j].copies depth))).card = _
  rw [Finset.card_univ,Fintype.card_fin]
  rfl

theorem originalRosterLeafCopy_mem_jobBank (j : Fin jobs.length) (l : Fin (jobs[j].realCopies depth)) :
    R.originalRosterLeafCopyEmbedding ⟨j,l⟩ ∈ R.originalRosterJobCopyBank j := by
  let L := R.originalRosterJobLeaves j
  let i := R.originalRosterSelectedIndex j l
  let a : Fin (jobs[j].copies depth) := ⟨L.selected[i],
    preparationRosterRevealRows_selected v depth bits π jobs tapes R.rows j L.selected[i] (List.getElem_mem i.isLt)⟩
  unfold originalRosterJobCopyBank
  apply Finset.mem_map.mpr
  refine ⟨a,Finset.mem_univ _,Fin.ext ?_⟩
  change ((jobs.take j.val).map fun k => k.copies depth).sum + a.val = L.first+L.selected[i]
  have hFirst : L.first = ((jobs.take j.val).map fun k => k.copies depth).sum :=
    preparationRevealCopyOffset_eq v depth bits π jobs tapes R.rows j.val
  rw [hFirst]

/-- The number of original selected leaves of one job requiring
arbitrary clear factors is bounded by its marked source copies plus
its detectable graph fault support. -/
theorem originalRosterSelectedFaultCount_le
    (j : Fin jobs.length) (changed : Finset (Fin (Plans v depth bits π jobs tapes).length))
    (q : ∀ k, NativeMeasuredWord (mbqcOriginalRosterGraphWidth (Plans v depth bits π jobs tapes) k) ×
      NativeMeasuredWord (mbqcOriginalRosterGraphWidth (Plans v depth bits π jobs tapes) k)) :
    let plans := Plans v depth bits π jobs tapes
    let flip := mbqcOriginalRosterSiteFlip plans q
    let bank := R.originalRosterJobCopyBank j
    let selected (l : Fin (jobs[j].realCopies depth)) := R.originalRosterLeafCopyEmbedding ⟨j,l⟩
    ((Finset.univ : Finset (Fin (jobs[j].realCopies depth))).filter
      (fun l => selected l ∈ changed ∨ ∃ k, flip (selected l) k = true)).card ≤
      (bank ∩ changed).card + (mbqcOriginalRosterDetectableSupport plans bank changed q).card := by
  intro plans flip bank selected
  let e : Fin (jobs[j].realCopies depth) ↪ Fin plans.length :=
    { toFun := selected
      inj' := fun a b h => by
        have he := R.originalRosterLeafCopyEmbedding.injective h
        change (⟨j,a⟩ : PreparationRosterLeaf depth jobs) = ⟨j,b⟩ at he
        exact Fin.ext (congrArg (fun x : PreparationRosterLeaf depth jobs => x.2.val) he) }
  exact mbqcOriginalSelectedFaultCount_le plans e bank changed q (R.originalRosterLeafCopy_mem_jobBank j)

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
