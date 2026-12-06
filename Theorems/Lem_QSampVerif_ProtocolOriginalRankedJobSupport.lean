import Theorems.Lem_QSampVerif_ProtocolOriginalRankedJobFiber
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedCoherentTrapBank
import Theorems.Lem_QSampVerif_ProtocolOriginalGraphJobBank

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

noncomputable section

/-- The number of copies in an actual roster prefix is the original
sum of its job widths, independently of the decoded private run words. -/
theorem preparationRosterPlans_copyCount (v depth bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) (hLen : jobs.length = tapes.length) :
    (preparationRosterPlans v depth bits π jobs tapes).length = (jobs.map fun k => k.copies depth).sum := by
  have h := congrArg List.length (preparationRosterPlans_geometry v depth bits π jobs tapes hLen)
  simpa only [List.length_map,preparationGeometry,List.length_flatMap,List.length_replicate] using h

namespace FourRosterReplay

variable {v depth bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)

private abbrev literalPlans (v depth bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobs : List PreparationTreeKind) (tapes : List Str) := preparationRosterPlans v depth bits π jobs tapes

/-- The abstract ranked run's detectable support counts the same
copies as the original accepted roster's literal job bank. -/
theorem originalRankedPreparationDetectedSupport_literal {K : ℕ} (j : Fin jobs.length)
    (before after : List MBQCCopyPlan) (order : Bool)
    (rank : Equiv.Perm (Fin (jobs[j].copies depth))) (colors : Qubits (jobs[j].copies depth))
    (hBefore : before.length = ((jobs.take j.val).map fun k => k.copies depth).sum)
    (marks : Finset (Fin K)) :
    let p := literalPlans v depth bits π jobs tapes
    let q := originalRankedPreparationPlans jobs[j] v depth bits π before after order rank colors
    ∀ (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
      (pauli : ∀ k, NativeMeasuredWord (mbqcOriginalRosterGraphWidth p k) × NativeMeasuredWord (mbqcOriginalRosterGraphWidth p k)),
    let addr := originalRankedPreparationCopy jobs[j] v depth bits π before after order rank colors
    (mbqcOriginalRosterDetectableSupport p (R.originalRosterJobCopyBank j) (mbqcTouchedCopies p marks) pauli).card =
      (originalRankedPreparationDetectedSupport q addr marks (mbqcOriginalRosterGeometryPauli h pauli)).card := by
  intro p q h pauli addr
  let E := mbqcOriginalRosterGeometryCopies h
  let e := E.toEmbedding
  let actual := R.originalRosterJobCopyBank j
  have hBank : actual.map e = Finset.univ.map addr := by
    have hI := show ∀ i : Fin (jobs[j].copies depth), (addr i).val =
        ((jobs.take j.val).map fun k => k.copies depth).sum+i.val from fun i => by
      change before.length + i.val = _
      rw [hBefore]
    ext z
    constructor
    · rintro hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hi
      refine Finset.mem_map.mpr ⟨a,Finset.mem_univ _,Fin.ext ?_⟩
      change (addr a).val = i.val
      exact (hI a).trans (congrArg Fin.val ha)
    · rintro hz
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hz
      let i : Fin p.length := E.symm (addr a)
      refine Finset.mem_map.mpr ⟨i,Finset.mem_map.mpr ⟨a,Finset.mem_univ _,Fin.ext ?_⟩,E.apply_symm_apply _⟩
      have hi : i.val = (addr a).val := by
        have hValue := congrArg Fin.val (E.apply_symm_apply (addr a))
        exact hValue
      exact (hI a).symm.trans hi.symm
  have hTouch : (mbqcTouchedCopies p marks).map e = mbqcTouchedCopies q marks := by
    ext z
    obtain ⟨i,rfl⟩ := E.surjective z
    have hi : E i ∈ (mbqcTouchedCopies p marks).map e ↔ i ∈ mbqcTouchedCopies p marks := by
      constructor
      · intro hs
        obtain ⟨x,hx,hEq⟩ := Finset.mem_map.mp hs
        exact (E.injective hEq) ▸ hx
      · intro hs
        exact Finset.mem_map.mpr ⟨i,hs,rfl⟩
    exact hi.trans (mbqcTouchedCopies_geometry h marks i).symm
  have hSupport := congrArg Finset.card (mbqcOriginalRosterDetectableSupport_geometry h actual
    (mbqcTouchedCopies p marks) pauli)
  change ((mbqcOriginalRosterDetectableSupport p actual (mbqcTouchedCopies p marks) pauli).map e).card =
    (mbqcOriginalRosterDetectableSupport q (actual.map e) ((mbqcTouchedCopies p marks).map e)
      (mbqcOriginalRosterGeometryPauli h pauli)).card at hSupport
  rw [Finset.card_map,hBank,hTouch] at hSupport
  exact hSupport.trans (originalRankedPreparationDetectedSupport_card q addr marks
    (mbqcOriginalRosterGeometryPauli h pauli)).symm

end FourRosterReplay

end

end QSampVerif.HNTest.NativeMeasurement
