import Theorems.Lem_QSampVerif_ProtocolOriginalGraphJobBank
import Theorems.Lem_QSampVerif_MBQCSourceFaultSupport

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical

noncomputable section

variable {v depth bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)

private abbrev Plans (v depth bits : ℕ) (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) :=
  preparationRosterPlans v depth bits π jobs tapes

/-- The original selected leaf faults of a cross term are below the
distillation threshold when its two source supports and actual
detectable graph support obey the original cutoffs. -/
theorem originalRosterSelectedFaultCount_below {K μ : ℕ}
    (hDepth : depth = Nat.clog 2 (μ^3+2*(8*μ)+1))
    (left right : Finset (Fin K)) (hLeft : left.card ≤ 8*μ) (hRight : right.card ≤ 8*μ)
    (j : Fin jobs.length)
    (q : ∀ k, NativeMeasuredWord (mbqcOriginalRosterGraphWidth (Plans v depth bits π jobs tapes) k) ×
      NativeMeasuredWord (mbqcOriginalRosterGraphWidth (Plans v depth bits π jobs tapes) k)) :
    let plans := Plans v depth bits π jobs tapes
    let changed := mbqcTouchedCopies plans (left ∪ right)
    let bank := R.originalRosterJobCopyBank j
    let selected (l : Fin (jobs[j].realCopies depth)) := R.originalRosterLeafCopyEmbedding ⟨j,l⟩
    let flip := mbqcOriginalRosterSiteFlip plans q
    (mbqcOriginalRosterDetectableSupport plans bank changed q).card ≤ μ^3 →
    ((Finset.univ : Finset (Fin (jobs[j].realCopies depth))).filter
      (fun l => selected l ∈ changed ∨ ∃ k, flip (selected l) k = true)).card < 2^depth := by
  intro plans changed bank selected flip hSupport
  have hChanged : changed.card ≤ 2*(8*μ) := (mbqcTouchedCopies_card_le plans (left ∪ right)).trans
    ((Finset.card_union_le _ _).trans (by omega))
  have hBank : (bank ∩ changed).card ≤ 2*(8*μ) :=
    (Finset.card_le_card Finset.inter_subset_right).trans hChanged
  have hFound := R.originalRosterSelectedFaultCount_le j changed q
  have hTotal : (bank ∩ changed).card+(mbqcOriginalRosterDetectableSupport plans bank changed q).card ≤ μ^3+2*(8*μ) := by omega
  have hThreshold : μ^3+2*(8*μ) < 2^depth := by
    rw [hDepth]
    exact Nat.le_pow_clog (by decide : 1 < 2) (μ^3+2*(8*μ)+1)
  exact (hFound.trans hTotal).trans_lt hThreshold

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
