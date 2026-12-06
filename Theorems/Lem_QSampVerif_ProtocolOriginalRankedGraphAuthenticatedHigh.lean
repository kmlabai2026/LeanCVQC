import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPhysicalFiber
import Theorems.Lem_QSampVerif_ProtocolNativeGraphPauliRecordedOutput

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 11800
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel RSPMBQCSharedReplay
open Distillation CCZInjection MBQCPadWord
open scoped Classical Matrix

noncomputable section

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Live (p : List MBQCCopyPlan) := ∀ i : Fin p.length, MBQCOriginalRosterCopyWords p 0 i
private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ
private abbrev Seed (p : List MBQCCopyPlan) := (Fin (mbqcPlanVertices p) → Key) × Qubits (mbqcPlanVertices p)

/-- The supported original Bell, graph and terminal witnesses give
the same positive observer on every reindexed physical raw path. -/
theorem protocolNativeGraphOriginalRecordedObserverSupported.onPhysicalPath
    {A O S : Type*} [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S]
    {front prior Vfy : ClassicalVerifier} {P : Prover} {lam : ℕ} {C : TargetCircuit}
    {stop r cap : ℕ} [NeZero r] {decode : Str → Option O} {p q : List MBQCCopyPlan}
    (master : MBQCOriginalRankedGraphRecord P p S cap (stop+1))
    (geom : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    {columns : ∀ i : Fin q.length, 0 < q[i].shape.columns} {selected : A ↪ Rows q}
    {log : RSPAttemptLog} {witness : Seed q → Str × Transcript}
    {read : Outcome P.steps[stop]? → Path P (stop+1) (mbqcPlanEdgeRounds q) →
      Path P (stop+1+mbqcPlanEdgeRounds q) (mbqcOriginalTerminalSizes q).sum →
        (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ)}
    (hObserve : protocolNativeGraphOriginalRecordedObserverSupported (Ref := S) front prior Vfy P lam C
      stop r decode q columns witness log selected read)
    (a : Outcome P.steps[stop]?) (f : master.LiteralPhysicalPath) :
    let t := master.literalPhysicalPathEquiv geom f
    ProtocolNativeSelectedGraphObserver front prior Vfy P lam C decode (read a t.1 t.2.2) := by
  intro t
  exact hObserve.toSelectedGraphObserver a t.1 t.2.2

end

end QSampVerif.HNTest.NativeMeasurement
