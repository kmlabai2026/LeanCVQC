import Theorems.Lem_QSampVerif_ProtocolNativeSourceTerminalCircuit
import Theorems.Lem_QSampVerif_NativeSourceRetainedGroupedCut

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9900

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement HonestSourceEval NativePacket NativeFixedTranscript
open NativeTapeTemplate IndependentEnsembleHybrid
open scoped Classical Matrix
attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape

/-- The fixed-advice challenge keeps the physical terminal and its
protected ports when the selected ciphertext is supplied externally.
Its readout is the original grouped verifier effect on every supported
record, including those formed by a reconstructed phase. -/
theorem protocolNativeSourceChallengeTerminal_read
    {S : QFHEScheme} (p : RSPPublicSetup) (V : ClassicalVerifier) (x : Str)
    (P : Prover) (D : QDistinguisher) (width : ℕ) (later : Str)
    (A : RSPPreparedSourceAdvice S p.security p.depth (V.msgBound x)) (hCode : p.evalCode = sourceCircuit.code)
    {packetSize data gates reports : ℕ} (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hCap : reports ≤ V.msgBound x) (hNine : 9 ≤ V.msgBound x)
    (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits) {tape u : ℕ}
    (label : ℕ → Fin 9 → Fin tape) (terminal : Layered u) (entry : Fin (P.n+tape) ↪ Fin u)
    (checks : List (Fin u × Bool)) :
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let request := rspIndexedRequest p.calibration p.defect p.modes coins
    let output (log : RSPAttemptLog) := protocolGroupedSourceEffect S p V x P (fun z => nativeOutputWord width (some z))
      (fun o => D.accept (some (nativeOutputBits width o))) later log
    let E (records : List (Qubits 9)) := output
      (nativeSourceProtectedLog K records.length request (fun i => records.getD i (fun _ => false)))
    let value (record : Qubits tape) (ψ : QState P.n) :=
      ∑ y : Qubits u, if checks.all (fun t => y t.1 == t.2) then
        ‖runLayered terminal (Steane.onRegister entry (withPacket ψ record)) y‖^2 else 0
    (∀ record : Qubits tape, let log := nativeSourceProtectedLog K N request (fun i j => record (label i j))
      (∃ witness, ProtocolSourceLogRealized S p (V.msgBound x) later log witness) →
      ∀ ψ : QState P.n, value record ψ = (quad (output log) ψ).re) →
    ∀ (live : ℕ → ℕ) (size : Fin N → ℕ)
      (T : ∀ i : Fin N, NativeSourceLoggedCall (live i.val) (live (i.val+1)) (size i))
      (slot : ∀ i : Fin N, Fin (size i) ↪ Fin tape),
      (∀ i : Fin N, ∀ j, label i.val j = slot i ((T i).ports j)) →
      (∀ (i : Fin N) (trial : Trial 9), request i.val = .test trial →
        ∃ r s : ℕ, ∃ e : (Qubits r × Qubits s) ≃ (T i).call.Report,
          ∀ a b, (T i).label ((T i).call.record (e (a,b))) 0 =
            trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder sourceCircuit.code) (.test trial)
              (coins i.val) (List.ofFn a)) (List.ofFn b)) →
      ∀ record : Qubits tape,
        (∀ i, ∃ row : (T i).call.Report, record ∘ slot i = (T i).call.record row) →
        ∀ ψ : QState P.n, value record ψ =
          (quad (E (nativeSourceTapeHistoryPrefix slot (fun i => (T i).label) N record)) ψ).re := by
  intro K N request output E value hRun live size T slot hPorts hTests record hRecord ψ
  have hReal := nativeSourceTerminalPlacedLog_realized p (V.msgBound x) A hCode hPackets hCap hNine
    coins later record live size T slot label hPorts hRecord hTests
  refine (hRun record hReal ψ).trans ?_
  apply congrArg (fun log => (quad (output log) ψ).re)
  exact (nativeSourceTapeHistoryPrefix_placedLog K request slot (fun i => (T i).ports) label hPorts record).symm

end QSampVerif.HNTest.NativeLabel
