import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphActualFiber
import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceRecordedCopyAgreement

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 12600
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection NativeLabel
open scoped Classical Matrix

noncomputable section

/-- Compare the cutoff of the common raw master record with the
accepted original replay at the literal selected roster. The
transported record retains both the Pauli and terminal replies. -/
theorem FourRosterReplay.originalRosterGraphHighEvent_contiguousMaster
    {P : Prover} {S : Type*} [Fintype S] [DecidableEq S] {K cap start v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (F : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    {p : List MBQCCopyPlan} (master : MBQCOriginalRankedGraphRecord P p S cap start)
    (geom : p.map MBQCCopyPlan.dimensions = (preparationRosterPlans v d bits π jobs tapes).map MBQCCopyPlan.dimensions)
    (f : master.LiteralPhysicalPath) (j : Fin jobs.length) (marks : Finset (Fin K)) (cutoff : ℕ) :
    let r := (master.onPath f.1 f.2.1 f.2.2).transport geom
    let first := ((jobs.take j.val).map fun k => k.copies d).sum
    F.originalRosterGraphHighEvent j marks r.pauli cutoff =
      originalGraphContiguousBankHigh p first (jobs[j].copies d) marks (master.onPath f.1 f.2.1 master.terminal).pauli cutoff := by
  intro r first
  have hGeom := originalGraphContiguousBankHigh_geometry geom first (jobs[j].copies d) marks
    (master.onPath f.1 f.2.1 master.terminal).pauli cutoff
  exact (F.originalRosterGraphHighEvent_contiguous j marks r.pauli cutoff).trans hGeom.symm

private abbrev Ref (r m : ℕ) (S : Type*) := Qubits (r*r-m) × S
private abbrev Source (P : Prover) (r : ℕ) [NeZero r] (S : Type*) := Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × S) ℂ

/-- On the common original chart, the exact same copy vectors occur
outside the actual marked source support in both signed arms. The
bound counts those copy indices once, before the private roster mean. -/
theorem originalRankedGraphSourceCopyVectors_agree {P : Prover} {S : Type*} [Fintype S] [DecidableEq S]
    {cap start r m : ℕ} [NeZero r] {p q : List MBQCCopyPlan}
    (master : MBQCOriginalRankedGraphRecord P p (Ref r m S) cap start)
    (geom : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hq : m = mbqcPlanVertices q) (fit : m ≤ r*r) (marks : Finset (Fin (r*r))) (equatorial : Fin (r*r) → Prop)
    (H : Matrix (Qubits P.n) (Qubits P.n) ℂ) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4)
    (count bound : ℕ) (η : Ref r m S → ℂ)
    (L R : OriginalGraphSourceLabels q (hq ▸ fit) marks equatorial → Source P r S)
    (ν ω : OriginalGraphSourceLabels q (hq ▸ fit) marks equatorial)
    (columns : ∀ i : Fin q.length, 0 < q[i].shape.columns) (leftFrame rightFrame : ℕ → Bool) :
    let E := mbqcOriginalGraphMarkedEmbedding q (originalGraphSourceEquator q (hq ▸ fit) marks equatorial)
    let r' := master.transport geom
    (∀ j < r'.count, leftFrame j = true → j ∈ mbqcOriginalMarkedFrameClocks E) →
    (∀ j < r'.count, rightFrame j = true → j ∈ mbqcOriginalMarkedFrameClocks E) →
    let u := originalGraphSourceCommonSide q hq fit marks equatorial H conjugate pauli count bound η L ν
    let v := originalGraphSourceCommonSide q hq fit marks equatorial H conjugate pauli count bound η R ω
    let copies := mbqcOriginalRosterGeometryCopies geom
    ∀ i ∉ mbqcTouchedCopies p marks, r'.copyVector columns leftFrame u (copies i) = r'.copyVector columns rightFrame v (copies i) := by
  intro E r' hLeft hRight u v copies i hi
  exact originalGraphSourceCommonSide_copyVector_agrees q hq fit marks equatorial H conjugate pauli count bound η L R ν ω
    r' columns leftFrame rightFrame hLeft hRight (copies i) (fun h => hi ((mbqcTouchedCopies_geometry geom marks i).mp h))

end

end QSampVerif.HNTest.NativeMeasurement
