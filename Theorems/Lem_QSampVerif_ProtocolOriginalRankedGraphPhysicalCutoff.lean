import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPhysicalFiber

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 11900
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript CCZInjection Distillation RSPMBQCSharedReplay
open scoped Classical

noncomputable section

/-- The strict original per-job high guard on the actual ranked
physical record is the same guard used in the common raw-path
rank/color inequality. Both retain the untrimmed edge and terminal
records. -/
theorem FourRosterReplay.originalRosterGraphHighEvent_onMaster
    {P : Prover} {S : Type*} [Fintype S] [DecidableEq S]
    {cap start K v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (F : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (j : Fin jobs.length) (before after : List MBQCCopyPlan) (order : Bool)
    (rank : Equiv.Perm (Fin (jobs[j].copies d))) (colors : Qubits (jobs[j].copies d))
    (hBefore : before.length = ((jobs.take j.val).map fun k => k.copies d).sum)
    (marks : Finset (Fin K)) (cutoff : ℕ)
    {p : List MBQCCopyPlan} (master : MBQCOriginalRankedGraphRecord P p S cap start) :
    let r := originalRankedPreparationPlans jobs[j] v d bits π before after order rank colors
    let q := preparationRosterPlans v d bits π jobs tapes
    let address := originalRankedPreparationCopy jobs[j] v d bits π before after order rank colors
    ∀ (hBase : p.map MBQCCopyPlan.dimensions = r.map MBQCCopyPlan.dimensions)
      (hRank : r.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
      (f : master.LiteralPhysicalPath),
    let basis := (master.onPath f.1 f.2.1 master.terminal).transport hBase
    let moved := (master.onPath f.1 f.2.1 f.2.2).transport (hBase.trans hRank)
    F.originalRosterGraphHighEvent j marks moved.pauli cutoff =
      decide (cutoff+1 ≤ (originalRankedPreparationDetectedSupport r address marks basis.pauli).card) := by
  intro r q address hBase hRank f basis moved
  have hActual := F.originalRosterGraphHighEvent_fromRankedPath j before after order rank colors hBefore marks cutoff hRank basis
  have hChart : moved.pauli = (basis.transport hRank).pauli := by
    have h := (master.onPath f.1 f.2.1 f.2.2).transport_trans hBase hRank
    exact (congrArg (fun t : MBQCOriginalRankedGraphRecord P q S cap start => t.pauli) h).symm
  exact (congrArg (fun a => F.originalRosterGraphHighEvent j marks a cutoff) hChart).trans hActual

end

end QSampVerif.HNTest.NativeMeasurement
