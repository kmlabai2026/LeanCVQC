import Theorems.Lem_QSampVerif_NativeSourceCanonicalBell
import Theorems.Lem_QSampVerif_ProtocolNativeProtectedBellSuffix
import Theorems.Lem_QSampVerif_ProtocolNativeSourceTerminalEffect

set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 9700

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement HonestSourceEval NativePacket NativeFixedTranscript
open NativeTapeTemplate IndependentEnsembleHybrid TriorthogonalCCZ
open scoped Classical Matrix
attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape

/-- The Bell template consumes the original protected reply ports in
order and clips the result at the verifier's original message cap. -/
theorem nativeSourceBellRawTemplate_read {r tape : ℕ} (dst : Fin r ↪ Fin tape)
    (cap : ℕ) (a : Qubits tape) (u : Qubits r) (h : a ∘ dst = u) :
    instantiate a (nativeSourceBellRawTemplate dst cap) = (List.ofFn u).take cap := by
  unfold nativeSourceBellRawTemplate instantiate
  rw [List.map_take,List.map_ofFn]
  exact congrArg (fun z => (List.ofFn z).take cap) h

/-- The combined terminal writes the original Bell reply and evaluates
the genuine grouped accepted-string test. The public setup and Bell
question can both be fixed independently of the ciphertext. -/
theorem protocolNativeSourceTerminal_groupedReplay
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
    (lam : ℕ) (C : TargetCircuit) (base : Str) (P : Prover) (D : QDistinguisher) (width : ℕ)
    (hRounds : front.rounds (commonInput lam C) ≤ V.rounds (commonInput lam C))
    (hWidth : ∀ (tape : Str) (tr : Transcript), tr.length = V.rounds (commonInput lam C) → ∀ s,
      V.output (V.view (commonInput lam C) tape tr) = some s → s.length = width)
    {size tape m : ℕ} (sourceSlot : Fin size ↪ Fin tape) (label : ℕ → Fin 9 → Fin size)
    (B : Layered (P.n+tape)) (ok : Fin tape) (place : Fin (P.n+tape) ↪ Fin m) (W : Layered m) (answer : Fin m) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length base
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let cap := V.msgBound x
    let later := base.drop sourceBits
    let stop := 2*N
    let start := stop+1
    let after := V.rounds x-start
    let s := markedOriginalStep P stop
    let side : NeZero p.side := ⟨(hFront lam C base).2.2.2.1.2.2.2.1.ne'⟩
    ∀ (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits)
      (record : Qubits size) (actualTape : Str) (history : Transcript),
      let request := rspIndexedRequest p.calibration p.defect p.modes coins
      let log := nativeSourceProtectedLog K N request (fun i j => record (label i j))
      let msg := (rspFixedBellRequest p.calibration K p.defect p.side N coins).take cap
      let seed := Steane.replaceBits sourceSlot (fun _ => false) record
      let check (raw : Str) := rspAttemptChecks p.calibration p.defect K log &&
        @rspTagReplyAccepted p.side side log (raw.take cap)
      ProtocolSourceLogRealized S p cap later log (actualTape,history) →
      ∀ (write : Qubits s.outW.length → Qubits tape),
        Function.Injective write →
        (∀ raw, write raw ok = check (List.ofFn raw)) →
        (∀ ψ : QState P.n, runLayered B (withPacket ψ seed) =
          ∑ raw : Qubits s.outW.length, withPacket (response (some s) msg ψ raw) (write raw)) →
        (∀ raw, check (List.ofFn raw) = true → ∀ φ : QState P.n,
          (∑ y : Qubits m, if y answer then ‖runLayered W (Steane.onRegister place (withPacket φ (write raw))) y‖^2 else 0) =
            acceptedExpectation D (fun z => (verifierAcceptedSuffix V P x actualTape start after
              (history++[(msg,List.ofFn raw)]) (Matrix.vecMulVec φ (star φ)) z).re)) →
        let entry := (nativeSourceTapeSlicePlacement P.n sourceSlot).trans
          (sourceTapeChartPlacement (coreWire P.n m) tape)
        let bell := Steane.embedCircuit (sourceTapeChartPlacement (coreWire P.n m) tape) B
        let ending := nativeSourceOrderedCopiedTerminal (Function.Embedding.refl (Fin P.n)) place W
        let e := (nativeSourceTerminalPlacement (coreWire P.n tape) ((coreWire P.n tape).trans place)).trans
          (nativeSourceTerminalOrder P.n tape m).toEmbedding
        let checks : List (Fin (P.n+m+tape) × Bool) := [(packetWire (P.n+m) tape ok,true),(e answer,true)]
        let E := protocolGroupedSourceEffect S p V x P (fun word => nativeOutputWord width (some word))
          (fun o => D.accept (some (nativeOutputBits width o))) later log
        ∀ ψ : QState P.n,
          (∑ y : Qubits (P.n+m+tape), if checks.all (fun t => y t.1 == t.2) then
            ‖runLayered (bell++ending) (Steane.onRegister entry (withPacket ψ record)) y‖^2 else 0) = (quad E ψ).re := by
  intro x plans p K N sourceBits cap later stop start after s side coins record actualTape history request log msg seed check
    hReal write hWrite hVote hBell hPost entry bell ending e checks E ψ
  have hBoundary : sourceBits ≤ (offset x).length := hFront.sourceCoins_le_preparationOffset lam C base
  have hPlans : protocolRosterPlansFromTape lam C (offset x).length actualTape = plans :=
    protocolRosterPlansFromTape_eq_of_drop lam C sourceBits (offset x).length actualTape base hBoundary hReal.2.1
  have hMsg : (rspFixedBellRequest p.calibration K p.defect p.side N
      (fun i => rspAttemptCoinsAt S p.security p.depth p.bits i actualTape)).take cap = msg := by
    exact congrArg (List.take cap) (hReal.fixedBellMessage.symm.trans
      (nativeSourceProtectedLog_fixedBell p.calibration p.defect p.side N p.modes coins _))
  let pActual := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
    (protocolRosterPlansFromTape lam C (offset x).length actualTape)
  have hSetup : pActual = p :=
    congrArg (protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length) hPlans
  let Spec (q : RSPPublicSetup) : Prop :=
    let r := rspAttemptCount q.calibration q.modes.length q.defect
    let first := markedOriginalStep P (2*r)
    let sent := (rspFixedBellRequest q.calibration q.modes.length q.defect q.side r
      (fun i => rspAttemptCoinsAt S q.security q.depth q.bits i actualTape)).take cap
    ∀ side' : NeZero q.side,
      let decision (raw : Str) := rspAttemptChecks q.calibration q.defect q.modes.length log &&
        @rspTagReplyAccepted q.side side' log (raw.take cap)
      ProtocolSourceLogRealized S q cap later log (actualTape,history) →
      ∀ (write' : Qubits first.outW.length → Qubits tape),
        Function.Injective write' →
        (runLayered B (withPacket ψ seed) = ∑ raw : Qubits first.outW.length,
          withPacket (response (some first) sent ψ raw) (write' raw)) →
        (∀ raw, write' raw ok = decision (List.ofFn raw)) →
        (∀ raw, decision (List.ofFn raw) = true → ∀ φ : QState P.n,
          (∑ y : Qubits m, if y answer then ‖runLayered W (Steane.onRegister place (withPacket φ (write' raw))) y‖^2 else 0) =
            acceptedExpectation D (fun z => (verifierAcceptedSuffix V P x actualTape (2*r+1) (V.rounds x-(2*r+1))
              (history++[(sent,List.ofFn raw)]) (Matrix.vecMulVec φ (star φ)) z).re)) →
        (∑ y : Qubits (P.n+m+tape), if checks.all (fun t => y t.1 == t.2) then
          ‖runLayered (bell++ending) (Steane.onRegister entry (withPacket ψ record)) y‖^2 else 0) =
          (quad (protocolGroupedSourceEffect S q V x P (fun z => nativeOutputWord width (some z))
            (fun o => D.accept (some (nativeOutputBits width o))) later log) ψ).re
  have hActual : Spec pActual := by
    unfold Spec
    dsimp only
    intro side'
    exact hSuffix.groupedEffect_nativeTerminal hFront hCap hPrior hNext D P lam C actualTape later history log
      width ψ hRounds (hWidth actualTape) sourceSlot record B ok place W answer
  have hFixed : Spec p := Eq.mp (congrArg Spec hSetup) hActual
  refine hFixed side hReal write hWrite ?_ hVote ?_
  · exact (hBell ψ).trans (congrArg (fun packet => ∑ raw : Qubits s.outW.length,
      withPacket (response (some s) packet ψ raw) (write raw)) hMsg.symm)
  · intro raw hAccept φ
    exact (hPost raw hAccept φ).trans (congrArg (fun packet =>
      acceptedExpectation D (fun z => (verifierAcceptedSuffix V P x actualTape start after
        (history++[(packet,List.ofFn raw)]) (Matrix.vecMulVec φ (star φ)) z).re)) hMsg.symm)

end QSampVerif.HNTest.NativeLabel
