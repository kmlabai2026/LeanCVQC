import Theorems.Lem_QSampVerif_ProtocolNativeGraphSeedObserverReindex

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 11800

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RSPMBQCSharedReplay MBQCPadWord
open scoped Matrix Classical

noncomputable section

attribute [local irreducible] protocolNativeTargetCutOutput originalGraphSeedHistory
  mbqcOriginalRosterSeedTerminalPads NativeFixedTranscript.Path

private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)
private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

/-- The authenticated original graph continuation expressed directly
on the analytic seed index of each genuinely realizing source tape.
The original source and Bell transcript is retained at the literal cut. -/
theorem protocolNativeTargetCutOutput_graphSeedObserver_onSeed
    {A O Ref : Type*} [Fintype O] [DecidableEq O] [Fintype Ref] [DecidableEq Ref]
    (P : Prover) (plans : List MBQCCopyPlan) (front prior V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (start bits : ℕ) (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (edge : Path P start (mbqcPlanEdgeRounds plans))
    (terminal : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (selected : A ↪ (Σ j : Fin plans.length, Fin plans[j].shape.rows))
    (w : Seed plans → Str × Transcript) (log : Seed plans → RSPAttemptLog)
    (bell : Seed plans → Str × Str) (decode : Str → Option O)
    (hSeed : ∀ i, originalRSPGraphSeed plans (log i) (w i).1 bits = i) :
    let x := commonInput lam C
    let m := mbqcPlanVertices plans
    let oldSeed i := originalRSPGraphSeed plans (log i) (w i).1 bits
    let keys i := rspMBQCKeyList (log i) m (mbqcKeyTape (w i).1 bits m)
    let mask i := mbqcMaskTape (w i).1 bits m
    let oldTail i := originalGraphSeedHistory P plans front x start edge terminal (keys i) (mask i)
    let tail (i : Seed plans) := originalGraphSeedHistory P plans front x start edge terminal (List.ofFn i.1) (List.ofFn i.2)
    let history i tail := (w i).2++[bell i]++tail
    let pad s := mbqcOriginalRosterSeedTerminalPads P plans Ref front x start hCols edge s ∘ selected
    let oldGuard i := validateCopies plans 0 (keys i) (mask i) front x (oldTail i) = true
    let guard i := validateCopies plans 0 (List.ofFn i.1) (List.ofFn i.2) front x (tail i) = true
    let read (i : Seed plans) (tail : Transcript) : Den P →ₗ[ℂ] (O → ℂ) :=
      protocolNativeTargetCutOutput front prior V P lam C (w i).1 (front.rounds x) (history i tail) decode
    let accepted i tail := (front.output (front.view x (w i).1 (history i tail))).isSome = true
    (∃ observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ),
      (∀ table, observe table = 0 ∨ ∃ i, accepted i (oldTail i) ∧ pad (oldSeed i) = table ∧
        observe table = read i (oldTail i)) ∧
      ∀ i, oldGuard i → observe (pad (oldSeed i)) = read i (oldTail i)) →
    ∃ observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ),
      (∀ table, observe table = 0 ∨ ∃ i, accepted i (tail i) ∧ pad i = table ∧
        observe table = read i (tail i)) ∧
      ∀ i, guard i → observe (pad i) = read i (tail i) := by
  intro x m oldSeed keys mask oldTail tail history pad oldGuard guard read accepted h
  exact originalGraphSeedObserver_reindex (I := Seed plans) (A := A) (O := O) (Ref := Ref)
    P plans front x start bits hCols edge terminal selected (fun i => (w i).1) log id read accepted hSeed h

end

end QSampVerif.HNTest.NativeMeasurement
