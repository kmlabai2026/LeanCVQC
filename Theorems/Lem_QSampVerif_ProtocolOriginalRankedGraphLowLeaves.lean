import Theorems.Lem_QSampVerif_ProtocolOriginalRankedJobSupport
import Theorems.Lem_QSampVerif_ProtocolGraphOriginalFourFault
import Theorems.Lem_QSampVerif_ProtocolGraphOriginalCCZLeafKeys

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript TriorthogonalCCZ
open scoped Classical

noncomputable section

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

private abbrev Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) :=
  preparationRosterPlans v d bits π jobs tapes
private abbrev Pauli (p : List MBQCCopyPlan) :=
  ∀ j, NativeMeasuredWord (mbqcOriginalRosterGraphWidth p j) × NativeMeasuredWord (mbqcOriginalRosterGraphWidth p j)
private abbrev Roots (jobs : List PreparationTreeKind) := Fin (cczRootJobIndices jobs).length

/-- The physical high event for an original preparation job uses its
unrevealed copy bank and excludes the marked source copies. -/
def originalRosterGraphHighEvent {K : ℕ} (j : Fin jobs.length) (marks : Finset (Fin K))
    (pauli : Pauli (Plans v d bits π jobs tapes)) (cutoff : ℕ) : Bool :=
  decide (cutoff < (mbqcOriginalRosterDetectableSupport (Plans v d bits π jobs tapes)
    (R.originalRosterJobCopyBank j) (mbqcTouchedCopies (Plans v d bits π jobs tapes) marks) pauli).card)

/-- The event charged in a conditional rank and color average is the
same event that controls the accepted roster's selected leaves. -/
theorem originalRosterGraphHighEvent_ranked {K : ℕ} (j : Fin jobs.length)
    (before after : List MBQCCopyPlan) (order : Bool)
    (rank : Equiv.Perm (Fin (jobs[j].copies d))) (colors : Qubits (jobs[j].copies d))
    (hBefore : before.length = ((jobs.take j.val).map fun k => k.copies d).sum)
    (marks : Finset (Fin K)) (cutoff : ℕ) :
    let p := Plans v d bits π jobs tapes
    let q := originalRankedPreparationPlans jobs[j] v d bits π before after order rank colors
    ∀ (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (pauli : Pauli p),
    let addr := originalRankedPreparationCopy jobs[j] v d bits π before after order rank colors
    R.originalRosterGraphHighEvent j marks pauli cutoff =
      decide (cutoff+1 ≤ (originalRankedPreparationDetectedSupport q addr marks
        (mbqcOriginalRosterGeometryPauli h pauli)).card) := by
  intro p q h pauli addr
  unfold originalRosterGraphHighEvent
  rw [R.originalRankedPreparationDetectedSupport_literal j before after order rank colors hBefore marks h pauli]
  rfl

private theorem originalRosterGraphLowBudget {K μ : ℕ} (hDepth : d = Nat.clog 2 (μ^3+2*(8*μ)+1))
    (marks : Finset (Fin K)) (hMarks : marks.card ≤ 2*(8*μ))
    (pauli : Pauli (Plans v d bits π jobs tapes)) (j : Fin jobs.length)
    (hLow : R.originalRosterGraphHighEvent j marks pauli (μ^3) = false) :
    let p := Plans v d bits π jobs tapes
    let bank := R.originalRosterJobCopyBank j
    let touched := mbqcTouchedCopies p marks
    (bank ∩ touched).card + (mbqcOriginalRosterDetectableSupport p bank touched pauli).card < 2^d := by
  intro p bank touched
  have hSelected : (bank ∩ touched).card ≤ 2*(8*μ) :=
    (Finset.card_le_card Finset.inter_subset_right).trans ((mbqcTouchedCopies_card_le p marks).trans hMarks)
  have hDetected : (mbqcOriginalRosterDetectableSupport p bank touched pauli).card ≤ μ^3 :=
    Nat.le_of_not_gt (of_decide_eq_false hLow)
  have hDepthBound : μ^3+2*(8*μ)+1 ≤ 2^d := by
    rw [hDepth]
    exact Nat.le_pow_clog (by decide : 1 < 2) _
  omega

/-- The actual retained original Four leaves on a low graph record
carry fewer arbitrary factors than the distillation distance. -/
theorem originalRosterGraphFourFault_below_of_low {K μ : ℕ} (hDepth : d = Nat.clog 2 (μ^3+2*(8*μ)+1))
    (marks : Finset (Fin K)) (hMarks : marks.card ≤ 2*(8*μ))
    (pauli : Pauli (Plans v d bits π jobs tapes)) (i : Fin (fourPreparationJobIndices jobs).length)
    (hLow : R.originalRosterGraphHighEvent (originalRosterJobIndex jobs i) marks pauli (μ^3) = false) :
    ((Finset.univ : Finset (Fin (4^d))).filter (fun l => R.originalRosterGraphFourFault marks pauli i l = true)).card < 2^d :=
  (R.originalRosterGraphFourFault_card_le marks pauli i).trans_lt
    (R.originalRosterGraphLowBudget hDepth marks hMarks pauli (originalRosterJobIndex jobs i) hLow)

/-- Restrict the same witnessed set of original graph faults to the
native CCZ root and leaf order of the original forest. -/
def originalRosterGraphCCZFault {K : ℕ} (marks : Finset (Fin K)) (pauli : Pauli (Plans v d bits π jobs tapes))
    (i : Roots jobs) (l : Fin (14^d)) : Bool :=
  decide (⟨originalCCZRosterJobIndex jobs i,originalCCZRosterLeafIndex d i l⟩ ∈ R.originalRosterGraphRecordBad marks pauli)

/-- The original graph columns outside the witnessed bad set are
clean in the exact root and leaf order of the unopened CCZ forest. -/
theorem originalRosterGraphCCZFault_clean {K : ℕ} (marks : Finset (Fin K)) (pauli : Pauli (Plans v d bits π jobs tapes))
    (columns : ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → (Fin (jobs[j].resourceRows v) → ZMod 2) → ℂ)
    (hClean : ∀ a : PreparationRosterLeaf d jobs, a ∉ R.originalRosterGraphRecordBad marks pauli →
      ∃ c : ℂ, columns a.1 a.2 = c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π) :
    ∀ (i : Roots jobs) (l : Fin (14^d)), R.originalRosterGraphCCZFault marks pauli i l = false →
      let j := originalCCZRosterJobIndex jobs i
      ∃ c : ℂ, columns j (originalCCZRosterLeafIndex d i l) = c • jobs[j].plainResourceColumn v (R.originalJobSecret j) π := by
  intro i l hf j
  exact hClean ⟨j,originalCCZRosterLeafIndex d i l⟩ (of_decide_eq_false hf)

/-- The actual unopened CCZ leaves inherit the low-event bound in
the same numbering used by the forest's initial pad ledger. -/
theorem originalRosterGraphCCZFault_below_of_low {K μ : ℕ} (hDepth : d = Nat.clog 2 (μ^3+2*(8*μ)+1))
    (marks : Finset (Fin K)) (hMarks : marks.card ≤ 2*(8*μ)) (pauli : Pauli (Plans v d bits π jobs tapes))
    (i : Roots jobs)
    (hLow : R.originalRosterGraphHighEvent (originalCCZRosterJobIndex jobs i) marks pauli (μ^3) = false) :
    ((Finset.univ : Finset (Fin (14^d))).filter (fun l => R.originalRosterGraphCCZFault marks pauli i l = true)).card < 2^d := by
  let j := originalCCZRosterJobIndex jobs i
  let E := (originalCCZRosterLeafIndex d i).toEmbedding
  let bad := R.originalRosterGraphRecordBad marks pauli
  let fault := (Finset.univ : Finset (Fin (14^d))).filter fun l => R.originalRosterGraphCCZFault marks pauli i l = true
  let target := (Finset.univ : Finset (Fin (jobs[j].realCopies d))).filter fun l => ⟨j,l⟩ ∈ bad
  have hMap : fault.map E ⊆ target := by
    intro l hl
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,of_decide_eq_true (Finset.mem_filter.mp ha).2⟩
  have hCount := R.originalRosterGraphRecordBad_job_card_le marks pauli j _ (R.originalRosterLeafCopy_mem_jobBank j)
  have hBudget := R.originalRosterGraphLowBudget hDepth marks hMarks pauli j hLow
  exact (Finset.card_map E).symm.trans_lt ((Finset.card_le_card hMap).trans_lt (hCount.trans_lt hBudget))

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
