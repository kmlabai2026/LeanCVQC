import Theorems.Lem_QSampVerif_ProtocolGraphOriginalSelectedRecord

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

/-- For one original job, each exceptional selected leaf charges a
distinct copy in that job's bank. Source marks are counted only on the
copies in that bank, together with the detectable physical Pauli word. -/
theorem originalRosterGraphRecordBad_job_card_le {K : ℕ} (marks : Finset (Fin K))
    (q : ∀ j, NativeMeasuredWord (mbqcOriginalRosterGraphWidth (Plans v d bits π jobs tapes) j) ×
      NativeMeasuredWord (mbqcOriginalRosterGraphWidth (Plans v d bits π jobs tapes) j))
    (j : Fin jobs.length) (bank : Finset (Fin (Plans v d bits π jobs tapes).length))
    (hBank : ∀ l : Fin (jobs[j].realCopies d), R.originalRosterLeafCopyEmbedding ⟨j,l⟩ ∈ bank) :
    let plans := Plans v d bits π jobs tapes
    let changed := mbqcTouchedCopies plans marks
    let bad := R.originalRosterGraphRecordBad marks q
    ((Finset.univ : Finset (Fin (jobs[j].realCopies d))).filter (fun l => ⟨j,l⟩ ∈ bad)).card ≤
      (bank ∩ changed).card + (mbqcOriginalRosterDetectableSupport plans bank changed q).card := by
  intro plans changed bad
  let leaf : Fin (jobs[j].realCopies d) ↪ PreparationRosterLeaf d jobs :=
    ⟨fun l => ⟨j,l⟩,fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  let selected := leaf.trans R.originalRosterLeafCopyEmbedding
  have hCount := mbqcOriginalSelectedFaultCount_le plans selected bank changed q hBank
  let faults := (Finset.univ : Finset (Fin (jobs[j].realCopies d))).filter fun l =>
    selected l ∈ changed ∨ ∃ w, mbqcOriginalRosterSiteFlip plans q (selected l) w = true
  have hSubset : ((Finset.univ : Finset (Fin (jobs[j].realCopies d))).filter (fun l => ⟨j,l⟩ ∈ bad)) ⊆ faults := by
    intro l hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ l,(Finset.mem_filter.mp (Finset.mem_filter.mp hl).2).2⟩
  exact (Finset.card_le_card hSubset).trans hCount

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
