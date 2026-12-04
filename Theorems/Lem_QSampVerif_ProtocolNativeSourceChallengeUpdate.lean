import Theorems.Lem_QSampVerif_NativeSourceChallengeProtectedTests

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 8400

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement HonestSourceEval NativePacket NativeFixedTranscript
open NativeTapeTemplate IndependentEnsembleHybrid
open scoped Classical Matrix
attribute [local irreducible] protocolGroupedSourceEffect

/-- Replacing the selected retained preparation reuses the physical
terminal's original protected record and guarded output readout. -/
theorem protocolNativeSourceChallengeUpdate_read
    {S : QFHEScheme} (p : RSPPublicSetup) (V : ClassicalVerifier) (x : Str)
    (P : Prover) (D : QDistinguisher) (width : ℕ) (later : Str)
    (A : RSPPreparedSourceAdvice S p.security p.depth (V.msgBound x)) (hCode : p.evalCode = sourceCircuit.code)
    {packetSize data gates reports : ℕ} (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hCap : reports ≤ V.msgBound x) (hNine : 9 ≤ V.msgBound x)
    (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits) {tape u : ℕ}
    (label : ℕ → Fin 9 → Fin tape) (terminal : Layered u) (entry : Fin (P.n+tape) ↪ Fin u)
    (checks : List (Fin u × Bool)) :
    let K := p.modes.length
    let count := rspAttemptCount p.calibration K p.defect
    let request := rspIndexedRequest p.calibration p.defect p.modes coins
    let output (log : RSPAttemptLog) := protocolGroupedSourceEffect S p V x P (fun z => nativeOutputWord width (some z))
      (fun o => D.accept (some (nativeOutputBits width o))) later log
    let E (records : List (Qubits 9)) := output
      (nativeSourceProtectedLog K records.length request (fun i => records.getD i (fun _ => false)))
    let value (record : Qubits tape) (ψ : QState P.n) :=
      ∑ y : Qubits u, if checks.all (fun t => y t.1 == t.2) then
        ‖runLayered terminal (Steane.onRegister entry (withPacket ψ record)) y‖^2 else 0
    (∀ record : Qubits tape, let log := nativeSourceProtectedLog K count request (fun i j => record (label i j))
      (∃ witness, ProtocolSourceLogRealized S p (V.msgBound x) later log witness) →
      ∀ ψ : QState P.n, value record ψ = (quad (output log) ψ).re) →
    ∀ (N : ℕ), N = count →
    ∀ (live : ℕ → ℕ) (size : Fin N → ℕ)
      (T : ∀ i : Fin N, NativeSourceLoggedCall (live i.val) (live (i.val+1)) (size i))
      (slot : ∀ i : Fin N, Fin (size i) ↪ Fin tape)
      (cut : Fin N) (U : NativeSourceLoggedCall (live cut.val) (live (cut.val+1)) (size cut)),
      (∀ i : Fin N, ∀ j, label i.val j = slot i ((T i).ports j)) →
      U.ports = (T cut).ports →
      (∃ axes, request cut.val = .prepare axes) →
      (∀ (i : Fin N) (trial : Trial 9), i ≠ cut → request i.val = .test trial →
        ∃ r s : ℕ, ∃ e : (Qubits r × Qubits s) ≃ (T i).call.Report,
          ∀ a b, (T i).label ((T i).call.record (e (a,b))) 0 =
            trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder sourceCircuit.code) (.test trial)
              (coins i.val) (List.ofFn a)) (List.ofFn b)) →
      let R := Function.update T cut U
      ∀ record : Qubits tape,
        (∀ i, ∃ row : (R i).call.Report, record ∘ slot i = (R i).call.record row) →
        ∀ ψ : QState P.n, value record ψ =
          (quad (E (nativeSourceTapeHistoryPrefix slot (fun i => (T i).label) N record)) ψ).re := by
  intro K count request output E value hRun N hN
  subst N
  intro live size T slot cut U hPort hStatic hCut hTests R record hRecord ψ
  have hPortEq (i : Fin count) : (R i).ports = (T i).ports := by
    by_cases hi : i = cut
    · subst i
      exact (congrArg NativeSourceLoggedCall.ports (Function.update_self cut U T)).trans hStatic
    · exact congrArg NativeSourceLoggedCall.ports (Function.update_of_ne hi U T)
  have hPort' (i : Fin count) (j : Fin 9) : label i.val j = slot i ((R i).ports j) :=
    (hPort i j).trans (congrArg (fun port => slot i (port j)) (hPortEq i).symm)
  have hTests' := nativeSourceChallengeProtectedTests live size T coins request cut U hCut hTests
  have hRead := protocolNativeSourceChallengeTerminal_read p V x P D width later A hCode hPackets hCap hNine
    coins label terminal entry checks hRun live size R slot hPort' hTests' record hRecord ψ
  have hLabel (i : Fin count) : (R i).label = (T i).label :=
    congrArg (fun ports (a : Qubits (size i)) => a ∘ ports) (hPortEq i)
  have hLog : nativeSourceTapeHistoryPrefix slot (fun i => (R i).label) count record =
      nativeSourceTapeHistoryPrefix slot (fun i => (T i).label) count record :=
    congrArg (fun f => nativeSourceTapeHistoryPrefix slot f count record) (funext hLabel)
  exact hRead.trans (congrArg (fun log => (quad (E log) ψ).re) hLog)

end QSampVerif.HNTest.NativeLabel
