import Theorems.Lem_QSampVerif_ProtocolNativeGraphPauliRecordedOutput
import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedFourier

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 11700
set_option cleanup.letToHave false

namespace QSampVerif.MBQCOriginalRankedGraphRecord

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript Distillation CCZInjection
open HNTest HNTest.NativeMeasurement HNTest.RSPMBQCSharedReplay
open scoped Classical Matrix

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev Seed (p : List MBQCCopyPlan) := (Fin (mbqcPlanVertices p) → MBQCPadWord.Key) × Qubits (mbqcPlanVertices p)
private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

/-- The diagonal of the actual selected graph record is nonnegative
and its total accepted mass is bounded by its own graph trace. -/
theorem selectedPairedOutput_positive_of_recordedObserver
    {A O Ref : Type*} [Fintype A] [Fintype O] [DecidableEq O] [Fintype Ref] [DecidableEq Ref]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (stop r : ℕ) [NeZero r] (decode : Str → Option O) (plans : List MBQCCopyPlan)
    (hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (w : Seed plans → Str × Transcript) (priorLog : RSPAttemptLog)
    (selected : A ↪ Rows plans)
    (observe : Outcome P.steps[stop]? → Path P (stop+1) (mbqcPlanEdgeRounds plans) →
      Path P (stop+1+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum →
        (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ))
    (hObserve : protocolNativeGraphOriginalRecordedObserverSupported (Ref := Ref) front prior V P lam C
      stop r decode plans hCols w priorLog selected observe)
    (a : Outcome P.steps[stop]?) (edge : Path P (stop+1) (mbqcPlanEdgeRounds plans))
    (terminal : Path P (stop+1+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (record : MBQCOriginalRankedGraphRecord P plans Ref (V.msgBound (commonInput lam C)) (stop+1))
    (u : MBQCOriginalRosterCoherentSide P.n plans Ref 0) (aux : Matrix Ref Ref ℂ) :
    let obs := observe a edge terminal
    let out := record.selectedPairedOutput hCols u u record.frames record.frames selected aux obs
    (∀ z, out z = ((out z).re : ℂ) ∧ 0 ≤ (out z).re) ∧
      acceptedL1 out ≤ record.selectedTrace hCols u selected aux := by
  intro obs out
  have hPositive : ProtocolNativeSelectedGraphObserver front prior V P lam C decode obs :=
    hObserve.toSelectedGraphObserver a edge terminal
  unfold out
  rw [record.selectedPairedOutput_diag]
  exact ⟨record.selectedPositiveOutput_positive hCols u selected aux obs hPositive,
    record.selectedPositiveOutput_le hCols u selected aux obs hPositive⟩

end QSampVerif.MBQCOriginalRankedGraphRecord
