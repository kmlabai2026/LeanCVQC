import Theorems.Lem_QSampVerif_ProtocolGraphOriginalSelectedBadJob
import Theorems.Lem_QSampVerif_ProtocolOriginalGraphJobBank

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 10900

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

noncomputable section

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

private abbrev Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) :=
  preparationRosterPlans v d bits π jobs tapes
private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length

/-- Restrict the witnessed exceptional graph leaves to the original
Four leaf numbering of each non-CCZ job. -/
def originalRosterGraphFourFault {K : ℕ} (marks : Finset (Fin K))
    (q : ∀ j, NativeMeasuredWord (mbqcOriginalRosterGraphWidth (Plans v d bits π jobs tapes) j) ×
      NativeMeasuredWord (mbqcOriginalRosterGraphWidth (Plans v d bits π jobs tapes) j))
    (i : FourJobs jobs) (l : Fin (4^d)) : Bool :=
  decide (⟨originalRosterJobIndex jobs i,fourLeafIndex d i l⟩ ∈ R.originalRosterGraphRecordBad marks q)

/-- The witnessed number of exceptional inputs in the exact original
Four frontier is bounded by the charge budget of that compiled job. -/
theorem originalRosterGraphFourFault_card_le {K : ℕ} (marks : Finset (Fin K))
    (q : ∀ j, NativeMeasuredWord (mbqcOriginalRosterGraphWidth (Plans v d bits π jobs tapes) j) ×
      NativeMeasuredWord (mbqcOriginalRosterGraphWidth (Plans v d bits π jobs tapes) j))
    (i : FourJobs jobs) :
    let plans := Plans v d bits π jobs tapes
    let changed := mbqcTouchedCopies plans marks
    let j := originalRosterJobIndex jobs i
    let bank := R.originalRosterJobCopyBank j
    ((Finset.univ : Finset (Fin (4^d))).filter (fun l => R.originalRosterGraphFourFault marks q i l = true)).card ≤
      (bank ∩ changed).card + (mbqcOriginalRosterDetectableSupport plans bank changed q).card := by
  intro plans changed j bank
  let E := (fourLeafIndex d i).toEmbedding
  let bad := R.originalRosterGraphRecordBad marks q
  let fault := (Finset.univ : Finset (Fin (4^d))).filter (fun l => R.originalRosterGraphFourFault marks q i l = true)
  let target := (Finset.univ : Finset (Fin (jobs[j].realCopies d))).filter (fun l => ⟨j,l⟩ ∈ bad)
  have hMap : fault.map E ⊆ target := by
    intro a ha
    obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp ha
    have ht : R.originalRosterGraphFourFault marks q i l = true := (Finset.mem_filter.mp hl).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,of_decide_eq_true ht⟩
  exact (Finset.card_map E).symm.trans_le ((Finset.card_le_card hMap).trans
    (R.originalRosterGraphRecordBad_job_card_le marks q j bank (R.originalRosterLeafCopy_mem_jobBank j)))

/-- The same numbered Four inputs are the true normalized original code
columns off that witnessed exceptional set. -/
theorem originalRosterGraphFourFault_clean {K : ℕ} (marks : Finset (Fin K))
    (q : ∀ j, NativeMeasuredWord (mbqcOriginalRosterGraphWidth (Plans v d bits π jobs tapes) j) ×
      NativeMeasuredWord (mbqcOriginalRosterGraphWidth (Plans v d bits π jobs tapes) j))
    (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → (Fin (jobs[j].resourceRows v) → ZMod 2) → ℂ)
    (hClean : ∀ a : PreparationRosterLeaf d jobs, a ∉ R.originalRosterGraphRecordBad marks q →
      ∃ z : ℂ, columns a.1 a.2 = z • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π) :
    ∀ (i : FourJobs jobs) (l : Fin (4^d)), R.originalRosterGraphFourFault marks q i l = false →
      let j := originalRosterJobIndex jobs i
      ∃ z : ℂ, columns j (fourLeafIndex d i l) = z • jobs[j].plainResourceColumn v ((secrets tapes).getD j.val false) π := by
  intro i l hf j
  have hNot : (⟨j,fourLeafIndex d i l⟩ : PreparationRosterLeaf d jobs) ∉ R.originalRosterGraphRecordBad marks q := by
    intro h
    exact Bool.false_ne_true (hf.symm.trans (decide_eq_true h))
  have hSecret : (secrets tapes).getD j.val false = R.originalJobSecret j := by
    have hPos : j.val < (secrets tapes).length := by
      rw [secrets,List.length_map,← R.rows]
      exact j.isLt
    exact List.getD_eq_getElem _ _ hPos
  rw [hSecret]
  exact hClean ⟨j,fourLeafIndex d i l⟩ hNot

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
