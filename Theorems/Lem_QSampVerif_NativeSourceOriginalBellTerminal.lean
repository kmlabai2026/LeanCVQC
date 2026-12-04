import Theorems.Lem_QSampVerif_NativeSourceBellCopiedSuffix
import Theorems.Lem_QSampVerif_NativeSourceBellTerminalInput
import Theorems.Lem_QSampVerif_NativeSourceOriginalBranchPlacement

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeMeasurement NativeFixedTranscript IndependentEnsembleHybrid
open scoped Classical Matrix

private theorem nativeSourceBellQuad_trace {n : ℕ} (E : Matrix (Qubits n) (Qubits n) ℂ) (ψ : QState n) :
    (E * Matrix.vecMulVec ψ (star ψ)).trace.re = (quad E ψ).re := by
  rw [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,quad,dotProduct_comm]

/-- The copied native Bell and post-Bell circuit gives the original
accepted suffix on the exact Bell report, including omitted steps. -/
theorem nativeSourceOriginalBellTerminal_event {size tape p : ℕ}
    (V : ClassicalVerifier) (P : Prover) (D : QDistinguisher) (x actualTape : Str) (width stop rounds : ℕ)
    (history : Transcript) (msg : Str) (check : Str → Bool)
    (slot : Fin size ↪ Fin tape) (record : Qubits size) (ψ : QState P.n)
    (C : Layered (P.n+tape)) (ok : Fin tape) (place : Fin (P.n+tape) ↪ Fin p) (W : Layered p) (answer : Fin p) :
    let first := markedOriginalStep P stop
    let seed := Steane.replaceBits slot (fun _ => false) record
    let entry := (nativeSourceTapeSlicePlacement P.n slot).trans (sourceTapeChartPlacement (coreWire P.n p) tape)
    ∀ (write : Qubits first.outW.length → Qubits tape),
      Function.Injective write →
      (runLayered C (withPacket ψ seed) = ∑ raw : Qubits first.outW.length,
        withPacket (response (some first) msg ψ raw) (write raw)) →
      (∀ raw, write raw ok = check (List.ofFn raw)) →
      (∀ raw : Qubits first.outW.length, check (List.ofFn raw) = true → ∀ tail : Transcript, tail.length = rounds →
        ∀ s, V.output (V.view x actualTape ((history++[(msg,List.ofFn raw)])++tail)) = some s → s.length = width) →
      (∀ raw, check (List.ofFn raw) = true → ∀ φ : QState P.n,
        (∑ y : Qubits p, if y answer then ‖runLayered W (Steane.onRegister place (withPacket φ (write raw))) y‖^2 else 0) =
          acceptedExpectation D (fun s => (verifierAcceptedSuffix V P x actualTape (stop+1) rounds
            (history++[(msg,List.ofFn raw)]) (Matrix.vecMulVec φ (star φ)) s).re)) →
      let bell := Steane.embedCircuit (sourceTapeChartPlacement (coreWire P.n p) tape) C
      let suffix := nativeSourceOrderedCopiedTerminal (Function.Embedding.refl (Fin P.n)) place W
      let e := (nativeSourceTerminalPlacement (coreWire P.n tape) ((coreWire P.n tape).trans place)).trans
        (nativeSourceTerminalOrder P.n tape p).toEmbedding
      let checks : List (Fin (P.n+p+tape) × Bool) := [(packetWire (P.n+p) tape ok,true),(e answer,true)]
      (∑ y : Qubits (P.n+p+tape), if checks.all (fun t => y t.1 == t.2) then
        ‖runLayered (bell++suffix) (Steane.onRegister entry (withPacket ψ record)) y‖^2 else 0) =
      ∑ raw : Outcome P.steps[stop]?,
        let report := reply P.steps[stop]? raw
        let φ := response P.steps[stop]? msg ψ raw
        if check report then acceptedExpectation D (fun s =>
          (verifierAcceptedSuffix V P x actualTape (stop+1) rounds (history++[(msg,report)])
            (Matrix.vecMulVec φ (star φ)) s).re) else 0 := by
  intro first seed entry write hWrite hBell hVote hWidth hPost bell suffix e checks
  let send (tr : Transcript) := (V.next (V.view x actualTape tr)).take (V.msgBound x)
  let output (tr : Transcript) := nativeOutputWord width (V.output (V.view x actualTape tr))
  let weight (o : Qubits width) := D.accept (some (nativeOutputBits width o))
  let before (raw : Qubits first.outW.length) := history++[(msg,List.ofFn raw)]
  let E (raw : Qubits first.outW.length) := nativeAcceptedWeightedEffect P send output (stop+1) rounds (before raw) weight
  have hBorn (r : Qubits first.outW.length) (hr : check (List.ofFn r) = true) (φ : QState P.n) :
      acceptedExpectation D (fun s =>
        (verifierAcceptedSuffix V P x actualTape (stop+1) rounds (before r) (Matrix.vecMulVec φ (star φ)) s).re) =
        (quad (E r) φ).re := by
    rw [acceptedExpectation_verifierAcceptedSuffix D V P x actualTape (stop+1) rounds width (before r) _ (hWidth r hr)]
    exact nativeSourceBellQuad_trace (E r) φ
  have hAcceptance (y : Qubits (P.n+p+tape)) :
      checks.all (fun t => y t.1 == t.2) = (y (packetWire (P.n+p) tape ok) && y (e answer)) := by
    simp [checks]
  have hInit : Steane.onRegister entry (withPacket ψ record) =
      withPacket (Steane.onRegister (coreWire P.n p) ψ) seed :=
    nativeSourceBellTerminal_initial slot record ψ
  simp only [hAcceptance,hInit]
  have h := nativeSourceBellCopiedSuffix_event_onPass C ok seed ψ write hWrite
    (fun r => response (some first) msg ψ r) (fun r => check (List.ofFn r)) hBell hVote
    place W (fun y => y answer) E (fun raw hPass φ => (hPost raw hPass φ).trans (hBorn raw hPass φ))
  refine h.trans ?_
  let equiv := originalStepOutcomeEquiv P stop
  let eval (r : Qubits first.outW.length) := if check (List.ofFn r) then
    (quad (E r) (response (some first) msg ψ r)).re else 0
  change (∑ r, eval r) = _
  rw [← equiv.sum_comp eval]
  refine Finset.sum_congr rfl fun raw _ => ?_
  unfold eval
  rw [originalStepOutcomeEquiv_response]
  by_cases hPass : check (List.ofFn (equiv raw)) = true
  · rw [if_pos hPass]
    have hWord := originalStepOutcomeEquiv_word P stop raw
    have hCheck : check (reply P.steps[stop]? raw) = true :=
      (congrArg check hWord).symm.trans hPass
    rw [if_pos hCheck]
    have h := (hBorn (equiv raw) hPass (response P.steps[stop]? msg ψ raw)).symm
    simpa only [before,equiv,originalStepOutcomeEquiv_word] using h
  · have hWord := originalStepOutcomeEquiv_word P stop raw
    have hCheck : check (reply P.steps[stop]? raw) ≠ true :=
      fun h => hPass ((congrArg check hWord).trans h)
    rw [if_neg hPass,if_neg hCheck]

end QSampVerif.HNTest.NativeLabel
