import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedActorTransport

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel MBQCPadWord
open scoped Matrix

private abbrev Rows (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, Fin plans[i].shape.rows
private abbrev Seed (plans : List MBQCCopyPlan) := (Fin (mbqcPlanVertices plans) → Key) × Qubits (mbqcPlanVertices plans)

/-- The original observer still evaluates its genuine physical transcript
after transport of the attempt clock and recorded majority. -/
theorem protocolNativeGraphOriginalRecordedObserverRepresents_transport {A O Ref : Type*}
    [Fintype O] [DecidableEq O] [Fintype Ref] [DecidableEq Ref]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    {N N' : ℕ} {majority majority' : Bool} (hN : N = N') (hMajority : majority = majority')
    (r : ℕ) [NeZero r] (decode : Str → Option O) (plans : List MBQCCopyPlan)
    (columns : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (witness : Seed plans → Str × Transcript) (log : RSPAttemptLog) (selected : A ↪ Rows plans)
    (observe : NativeRecordedGraphObserver P N majority plans A O) :
    protocolNativeGraphOriginalRecordedObserverRepresents (Ref := Ref) front prior V (nativeRecordedGraphProver P majority)
      lam C (2*N) r decode plans columns witness log selected observe ↔
    protocolNativeGraphOriginalRecordedObserverRepresents (Ref := Ref) front prior V (nativeRecordedGraphProver P majority')
      lam C (2*N') r decode plans columns witness log selected
        (nativeRecordedGraphObserverEquiv P plans A O hN hMajority observe) := by
  cases hN
  cases hMajority
  rfl

/-- Changing the common input width along the actual original
placement equality preserves the represented terminal table. -/
theorem protocolNativeGraphOriginalRecordedObserverRepresents_commonWidth {A O S : Type*}
    [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S]
    {r m stop : ℕ} [NeZero r] {P : Prover} {front prior V : ClassicalVerifier}
    {lam : ℕ} {C : TargetCircuit} {decode : Str → Option O}
    {plans : List MBQCCopyPlan} (hm : m = mbqcPlanVertices plans)
    {columns : ∀ i : Fin plans.length, 0 < plans[i].shape.columns} {witness : Seed plans → Str × Transcript}
    {log : RSPAttemptLog} {selected : A ↪ Rows plans}
    {observe : Outcome P.steps[stop]? → Path P (stop+1) (mbqcPlanEdgeRounds plans) →
      Path P (stop+1+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum →
        (A → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ)} :
    protocolNativeGraphOriginalRecordedObserverRepresents (Ref := Qubits (r*r-mbqcPlanVertices plans) × S)
      front prior V P lam C stop r decode plans columns witness log selected observe ↔
    protocolNativeGraphOriginalRecordedObserverRepresents (Ref := Qubits (r*r-m) × S)
      front prior V P lam C stop r decode plans columns witness log selected observe := by
  subst m
  rfl

end QSampVerif.HNTest.NativeMeasurement
