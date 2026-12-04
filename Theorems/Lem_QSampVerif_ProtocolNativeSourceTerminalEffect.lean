import Theorems.Lem_QSampVerif_NativeSourceOriginalBellTerminal
import Theorems.Lem_QSampVerif_ProtocolNativeSourceGuardedTail

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeLabel NativePacket NativeFixedTranscript IndependentEnsembleHybrid HonestSourceEval
open scoped Classical Matrix
attribute [local irreducible] protocolScale protocolPreparationFrontSetup

/-- For every realized source record the genuinely guarded Bell
circuit and original post-Bell circuit evaluate the grouped source
effect used by the protocol's accepted string test. -/
theorem ProtocolNativeSourceSuffixCallbacks.groupedEffect_nativeTerminal
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hCap : V.msgBound = front.msgBound)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (D : QDistinguisher) (P : Prover) (lam : ℕ) (C : TargetCircuit) (actualTape later : Str)
    (history : Transcript) (log : RSPAttemptLog) (width : ℕ) (ψ : QState P.n)
    (hRounds : front.rounds (commonInput lam C) ≤ V.rounds (commonInput lam C))
    (hWidth : ∀ tr : Transcript, tr.length = V.rounds (commonInput lam C) → ∀ s,
      V.output (V.view (commonInput lam C) actualTape tr) = some s → s.length = width)
    {size tape m : ℕ} (slot : Fin size ↪ Fin tape) (record : Qubits size)
    (B : Layered (P.n+tape)) (ok : Fin tape) (place : Fin (P.n+tape) ↪ Fin m) (W : Layered m) (answer : Fin m) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length actualTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let stop := 2*N
    let rounds := V.rounds x-(stop+1)
    let msg := (rspFixedBellRequest p.calibration p.modes.length p.defect p.side N
      (fun i => rspAttemptCoinsAt S p.security p.depth p.bits i actualTape)).take (V.msgBound x)
    let side : NeZero p.side := ⟨(hFront lam C actualTape).2.2.2.1.2.2.2.1.ne'⟩
    let check (raw : Str) := rspAttemptChecks p.calibration p.defect p.modes.length log &&
      @rspTagReplyAccepted p.side side log (raw.take (V.msgBound x))
    let first := markedOriginalStep P stop
    let seed := Steane.replaceBits slot (fun _ => false) record
    let entry := (nativeSourceTapeSlicePlacement P.n slot).trans (sourceTapeChartPlacement (coreWire P.n m) tape)
    ProtocolSourceLogRealized S p (V.msgBound x) later log (actualTape,history) →
    ∀ (write : Qubits first.outW.length → Qubits tape),
      Function.Injective write →
      (runLayered B (withPacket ψ seed) = ∑ raw : Qubits first.outW.length,
        withPacket (response (some first) msg ψ raw) (write raw)) →
      (∀ raw, write raw ok = check (List.ofFn raw)) →
      (∀ raw, check (List.ofFn raw) = true → ∀ φ : QState P.n,
        (∑ y : Qubits m, if y answer then ‖runLayered W (Steane.onRegister place (withPacket φ (write raw))) y‖^2 else 0) =
          acceptedExpectation D (fun s => (verifierAcceptedSuffix V P x actualTape (stop+1) rounds
            (history++[(msg,List.ofFn raw)]) (Matrix.vecMulVec φ (star φ)) s).re)) →
      let bell := Steane.embedCircuit (sourceTapeChartPlacement (coreWire P.n m) tape) B
      let ending := nativeSourceOrderedCopiedTerminal (Function.Embedding.refl (Fin P.n)) place W
      let e := (nativeSourceTerminalPlacement (coreWire P.n tape) ((coreWire P.n tape).trans place)).trans
        (nativeSourceTerminalOrder P.n tape m).toEmbedding
      let checks : List (Fin (P.n+m+tape) × Bool) := [(packetWire (P.n+m) tape ok,true),(e answer,true)]
      let E := protocolGroupedSourceEffect S p V x P (fun s => nativeOutputWord width (some s))
        (fun o => D.accept (some (nativeOutputBits width o))) later log
      (∑ y : Qubits (P.n+m+tape), if checks.all (fun t => y t.1 == t.2) then
        ‖runLayered (bell++ending) (Steane.onRegister entry (withPacket ψ record)) y‖^2 else 0) = (quad E ψ).re := by
  intro x plans p N stop rounds msg side check first seed entry hReal write hWrite hBell hVote hPost bell ending e checks E
  obtain ⟨_,_,_,_,_,_,hFrontRounds,_,_,_⟩ := hFront lam C actualTape
  have hStart : stop+1 ≤ V.rounds x := by
    change front.rounds x = stop+1+mbqcPlanEdgeRounds plans+
      ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum at hFrontRounds
    have h := hRounds
    change front.rounds x ≤ V.rounds x at h
    omega
  have hLength : history.length = stop := hReal.1
  have hOutput (raw : Qubits first.outW.length) (_ : check (List.ofFn raw) = true)
      (tail : Transcript) (hTail : tail.length = rounds) (s : Str)
      (hSome : V.output (V.view x actualTape ((history++[(msg,List.ofFn raw)])++tail)) = some s) : s.length = width := by
    apply hWidth _ _ _ hSome
    simp only [List.length_append,List.length_singleton,hLength,hTail,rounds]
    exact Nat.add_sub_cancel' hStart
  have hNative := nativeSourceOriginalBellTerminal_event V P D x actualTape width stop rounds history msg check
    slot record ψ B ok place W answer write hWrite hBell hVote hOutput hPost
  have hGrouped := hSuffix.groupedEffect_guarded_bell hFront hCap hPrior hNext D P lam C actualTape later history log width ψ
    hRounds hWidth hReal
  refine hNative.trans (hGrouped.symm.trans ?_)
  change (E * Matrix.vecMulVec ψ (star ψ)).trace.re = (quad E ψ).re
  rw [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,quad,dotProduct_comm]

end QSampVerif.HNTest.NativeMeasurement
