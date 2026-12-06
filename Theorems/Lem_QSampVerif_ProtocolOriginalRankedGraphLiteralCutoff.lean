import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphLiteralHigh
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphLowLeaves
import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphCentered

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript CCZInjection Distillation RSPMBQCSharedReplay
open scoped Classical Matrix

noncomputable section

private abbrev W := NativeMeasuredWord
private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Live (p : List MBQCCopyPlan) := ∀ i : Fin p.length, MBQCOriginalRosterCopyWords p 0 i
private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := Fin (protocolPreparationJobs lam C).length
private abbrev Depth (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Copies (lam : ℕ) (C : TargetCircuit) (j : Jobs lam C) := (protocolPreparationJobs lam C)[j].copies (Depth lam C)
private abbrev Roster (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C)

/-- Recover the same original Pauli word after transporting its
physical site chart and then reading it on the base ranked roster. -/
theorem mbqcOriginalRosterGeometryPauli_symm {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (label : ∀ j, W (mbqcOriginalRosterGraphWidth p j) × W (mbqcOriginalRosterGraphWidth p j)) :
    mbqcOriginalRosterGeometryPauli h.symm (mbqcOriginalRosterGeometryPauli h label) = label := by
  funext j
  let e := congrFun (mbqcOriginalRosterGraphWidth_geometry h) j
  let e' := congrFun (mbqcOriginalRosterGraphWidth_geometry h.symm) j
  let E := Equiv.cast (congrArg W e)
  let E' := Equiv.cast (congrArg W e')
  have hinv : E' = E.symm := by
    have he : e' = e.symm := Subsingleton.elim _ _
    unfold E E'
    rw [he]
    exact Equiv.cast_symm _
  change (E' (E (label j).1), E' (E (label j).2)) = label j
  rw [hinv,E.symm_apply_apply,E.symm_apply_apply]

/-- The high event on a genuine original Four roster at the
transported recorded path is exactly the base ranked fiber event.
The original threshold retains its strict inequality. -/
theorem FourRosterReplay.originalRosterGraphHighEvent_fromRankedPath
    {P : Prover} {S : Type*} [Fintype S] [DecidableEq S] {cap start K v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (j : Fin jobs.length) (before after : List MBQCCopyPlan) (order : Bool)
    (rank : Equiv.Perm (Fin (jobs[j].copies d))) (colors : Qubits (jobs[j].copies d))
    (hBefore : before.length = ((jobs.take j.val).map fun k => k.copies d).sum)
    (marks : Finset (Fin K)) (cutoff : ℕ) :
    let p := originalRankedPreparationPlans jobs[j] v d bits π before after order rank colors
    let q := preparationRosterPlans v d bits π jobs tapes
    ∀ (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
      (r : MBQCOriginalRankedGraphRecord P p S cap start),
    let addr := originalRankedPreparationCopy jobs[j] v d bits π before after order rank colors
    R.originalRosterGraphHighEvent j marks (r.transport h).pauli cutoff =
      decide (cutoff+1 ≤ (originalRankedPreparationDetectedSupport p addr marks r.pauli).card) := by
  intro p q h r addr
  have hCut := R.originalRosterGraphHighEvent_ranked j before after order rank colors hBefore marks cutoff h.symm
    (r.transport h).pauli
  change R.originalRosterGraphHighEvent j marks (mbqcOriginalRosterGeometryPauli h r.pauli) cutoff =
    decide (cutoff+1 ≤ (originalRankedPreparationDetectedSupport p addr marks
      (mbqcOriginalRosterGeometryPauli h.symm (mbqcOriginalRosterGeometryPauli h r.pauli))).card) at hCut
  rwa [mbqcOriginalRosterGeometryPauli_symm] at hCut

end

end QSampVerif.HNTest.NativeMeasurement
