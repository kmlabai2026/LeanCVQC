import Theorems.Lem_QSampVerif_NativeSourceProtectedLog
import Theorems.Lem_QSampVerif_ProtocolSyntheticResidualTail

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeTapeTemplate NativeMeasurement

/-- The same bounded-stack continuation reads every protected retained
label and the genuine raw Bell reply, with the original later tape and
the original prover's later responses. -/
noncomputable def nativeSourcePostBellData {S : QFHEScheme} {κ L bits cap tape : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (x later : Str)
    (K N : ℕ) (request : ℕ → RSPAttemptRequest) (label : ℕ → Fin 9 → Fin tape) (bell : Template tape) :
    SyntheticSuffixData tape :=
  ⟨x,later,A.attemptRow seed,A.attemptPadding seed (N-K),cap,nativeSourceRetainedHeader K N request label,bell⟩

/-- A fixed pair of polynomial-time machines evaluates the actual
verifier on the protected synthetic history. Its record format is
exactly the one built from the source circuit and the Bell round. -/
theorem nativeSourcePostBellData_callbacks (V : ClassicalVerifier) (hV : V.IsPPT) :
    ∃ send clipped finish normalized : Str → Str,
      PolyTimeComputable clipped ∧ PolyTimeComputable normalized ∧
      (∀ (cap : ℕ) (request : Str), clipped (tup [unary cap,request]) = (send request).take cap) ∧
      (∀ request, normalized request = encOpt (targetVerifierOption (finish request))) ∧
      ∀ {S : QFHEScheme} {κ L bits cap tape : ℕ}
        (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (x later : Str)
        (K N : ℕ) (request : ℕ → RSPAttemptRequest) (label : ℕ → Fin 9 → Fin tape) (bell : Template tape)
        (a : Qubits tape) (tail : Transcript),
        let data := nativeSourcePostBellData A seed x later K N request label bell
        let log := nativeSourceProtectedLog K N request (fun i j => a (label i j))
        let rows := (log.retained.reverse.map fun row => A.attemptRow seed row.axes row.label)++
          A.attemptPadding seed (N-K)
        let view := rspSyntheticView x later rows (instantiate a bell)
          (tup ((replayTail true tail).flatMap (fun row => [row.1.take cap,row.2.take cap])))
        let right := protectedInitialRecord data.measured data.bell a
        data.terminalDecision finish (right++tail) = V.output view ∧
          syntheticReplayNext send data.common data.later data.row data.padding data.messageCap (right++tail) =
            (V.next view).take cap := by
  obtain ⟨send,finish,hSend,hFinish,hCallbacks⟩ := rspProtectedSyntheticCallbacks_polytime V hV
  obtain ⟨clipped,hClipped,hClip⟩ := clippedCallback_polytime hSend
  let normalized := (fun w => encOpt (targetVerifierOption w)) ∘ finish
  refine ⟨send,clipped,finish,normalized,hClipped,targetVerifierOption_polytime.comp hFinish,hClip,fun _ => rfl,?_⟩
  intro S κ L bits cap tape A seed x later K N request label bell a tail data log rows view right
  let encodedTail := tup ((replayTail true tail).flatMap (fun row => [row.1.take cap,row.2.take cap]))
  let msg := rspProtectedSyntheticRequest x later data.row log.retained.reverse data.padding (instantiate a bell) encodedTail
  have hRight : right = [(tup (log.retained.reverse.map rspProtectedPreparationWord),instantiate a bell)] := by
    change [(instantiate a (nativeSourceRetainedHeader K N request label),instantiate a bell)] = _
    rw [nativeSourceRetainedHeader_instantiate]
  have hMessage : rspProtectedSyntheticReplayRequest data.common data.later data.row data.padding data.messageCap (right++tail) = msg := by
    rw [hRight]
    rfl
  have hCallbacksAt := hCallbacks x later (A.attemptRow seed) log.retained.reverse (A.attemptPadding seed (N-K))
    (instantiate a bell) encodedTail
  change send msg = V.next view ∧ finish msg = encOpt (V.output view) at hCallbacksAt
  constructor
  · unfold SyntheticSuffixData.terminalDecision
    rw [hMessage,hCallbacksAt.2,targetVerifierOption_encOpt]
  · unfold syntheticReplayNext
    rw [hMessage,hCallbacksAt.1]
    rfl

end QSampVerif.HNTest.NativeLabel
