import Theorems.Lem_QSampVerif_ProtocolSyntheticPostBellCompiler
import Theorems.Lem_QSampVerif_RSPSyntheticTerminalArena

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 10000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeTapeTemplate
open SyntheticSuffixData
attribute [local irreducible] protocolScale rspProtectedAdviceRows

private theorem replayRequest_eq (x later : Str)
    (payload : (Fin 9 → Axis) → Qubits 9 → Str × Str) (padding : List (Str × Str))
    (cap : ℕ) (measured : List RSPRetainedPreparation) (bell : Str) (tail : Transcript) :
    rspProtectedSyntheticReplayRequest x later payload padding cap
      ([(tup (measured.map rspProtectedPreparationWord),bell)]++tail) =
      rspProtectedSyntheticRequest x later payload measured padding bell
        (tup ((replayTail true tail).flatMap (fun row => [row.1.take cap,row.2.take cap]))) := by
  rfl

/-- Read the protected initial label/Bell row and every copied later
reply through the native synthetic controller. The actual verifier
commands on live prefixes and the accepted terminal sample agree. -/
theorem protocolSyntheticResidualTail_polytime {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolPostBellSuffixCallbacksWith S b V suffix offset family true) (hV : V.IsPPT) :
    ∃ send clipped finish normalized : Str → Str,
      PolyTimeComputable clipped ∧ PolyTimeComputable normalized ∧
      (∀ (cap : ℕ) (request : Str), clipped (tup [unary cap,request]) = (send request).take cap) ∧
      (∀ request, normalized request = encOpt (targetVerifierOption (finish request))) ∧
      ∀ (lam : ℕ) (C : TargetCircuit) (originalTape : Str) (original : Transcript) (measured : RSPAttemptLog),
        let x := commonInput lam C
        let plans := protocolRosterPlansFromTape lam C (offset x).length originalTape
        let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
        let N := rspAttemptCount p.calibration p.modes.length p.defect
        let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
        let start := 2*N+1
        let cap := V.msgBound x
        let raw := original.map (fun row => row.2.take cap)
        let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
          (sourceFirstDecoder p.evalCode) originalTape raw
        let bell := raw.getD (2*N) []
        let after := V.rounds x-start
        ∀ (A : RSPPreparedSourceAdvice S p.security p.depth cap) (seed : Qubits p.bits),
          original.length = start → measured.retainedLabels = log.retainedLabels →
          rspChoosePreparation p.calibration p.modes.length p.defect seed = true →
          (∀ _ : NeZero p.side, rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
            (sourceFirstDecoder p.evalCode) originalTape raw = true) →
          ∀ {header : ℕ} (labelPorts bellPorts : Template header) (a : Qubits header),
            instantiate a labelPorts = tup (measured.retained.reverse.map rspProtectedPreparationWord) →
            instantiate a bellPorts = bell →
            let data : SyntheticSuffixData header := ⟨x,originalTape.drop sourceBits,A.attemptRow seed,
              A.attemptPadding seed (N-p.modes.length),cap,labelPorts,bellPorts⟩
            let right := protectedInitialRecord labelPorts bellPorts a
            (∀ tail : Transcript, tail.length = after →
              V.output (V.view x originalTape (original++tail)) = data.terminalDecision finish (right++tail)) ∧
            (∀ tail : Transcript, tail.length < after →
              (∃ extra : Transcript, (tail++extra).length = after ∧ (V.output (V.view x originalTape (original++tail++extra))).isSome = true) →
              (V.next (V.view x originalTape (original++tail))).take cap =
                syntheticReplayNext send data.common data.later data.row data.padding data.messageCap (right++tail)) := by
  obtain ⟨send,finish,hSend,hFinish,hCallbacks⟩ := protocolSyntheticPostBellCallbacksWith_polytime hFront hSuffix hV
  obtain ⟨clip,hClip,hClipAt⟩ := clippedCallback_polytime hSend
  let normalized := (fun w => encOpt (targetVerifierOption w)) ∘ finish
  have hNormalized : PolyTimeComputable normalized := targetVerifierOption_polytime.comp hFinish
  refine ⟨send,clip,finish,normalized,hClip,hNormalized,hClipAt,fun _ => rfl,?_⟩
  intro lam C originalTape original measured x plans p N sourceBits start cap raw log bell after A seed hSize hMeasured hSeed hPass
    header labelPorts bellPorts a hLabels hBell data right
  let words := measured.retained.reverse
  let request (tail : Transcript) := rspProtectedSyntheticRequest x (originalTape.drop sourceBits)
    (A.attemptRow seed) words (A.attemptPadding seed (N-p.modes.length)) bell
    (tup ((replayTail true tail).flatMap (fun row => [row.1.take cap,row.2.take cap])))
  have hCall :
      (∀ tail : Transcript, tail.length = after →
        finish (request tail) = encOpt (V.output (V.view x originalTape (original++tail)))) ∧
      (∀ tail : Transcript, tail.length < after →
        (∃ extra : Transcript, (tail++extra).length = after ∧ (V.output (V.view x originalTape (original++tail++extra))).isSome = true) →
        send (request tail) = V.next (V.view x originalTape (original++tail))) :=
    hCallbacks lam C originalTape original measured A seed hSize hMeasured hSeed hPass
  have hRight : right = [(tup (words.map rspProtectedPreparationWord),bell)] := by
    change [(instantiate a labelPorts,instantiate a bellPorts)] = _
    rw [hLabels,hBell]
  have hRequest (tail : Transcript) : rspProtectedSyntheticReplayRequest data.common data.later data.row data.padding data.messageCap (right++tail) =
      request tail := by
    rw [hRight,replayRequest_eq]
  constructor
  · intro tail hLen
    change _ = targetVerifierOption (finish (rspProtectedSyntheticReplayRequest data.common data.later data.row
      data.padding data.messageCap (right++tail)))
    rw [hRequest]
    have h := congrArg targetVerifierOption (hCall.1 tail hLen)
    rw [targetVerifierOption_encOpt] at h
    exact h.symm
  · intro tail hLen hLive
    change _ = (send (rspProtectedSyntheticReplayRequest data.common data.later data.row data.padding data.messageCap (right++tail))).take cap
    rw [hRequest]
    have h := hCall.2 tail hLen hLive
    exact (congrArg (List.take cap) h).symm

end QSampVerif.HNTest.NativeMeasurement
