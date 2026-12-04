import Theorems.Lem_QSampVerif_NativeSourceProtectedLog
import Theorems.Lem_QSampVerif_NativeAdaptiveRoundIntoTape

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeTapeTemplate UnaryTupleArithmetic
open Turing BoundedStackExecution E261Clock NativeFixedTranscript
open NativePacket (withPacket)
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- Feed the original verifier's clipping bound into the physical
program that sends the score-controlled Bell packet. -/
noncomputable def nativeSourceLoggedBellSendTemplate {tape : ℕ} (cap C₀ d K r N : ℕ)
    (request : ℕ → RSPAttemptRequest) (label : ℕ → Fin 9 → Fin tape) : Template tape :=
  tuple [literal (unary cap),nativeSourceLoggedTagTemplate C₀ d K r N request label]

theorem nativeSourceLoggedBellSendTemplate_machine :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∀ {tape : ℕ} (cap C₀ d K r N : ℕ) (request : ℕ → RSPAttemptRequest) (label : ℕ → Fin 9 → Fin tape)
        (a : Qubits tape),
        let log := nativeSourceProtectedLog K N request (fun i j => a (label i j))
        f (instantiate a (nativeSourceLoggedBellSendTemplate cap C₀ d K r N request label)) =
          (if rspAttemptChecks C₀ d K log then rspVerifierTagMessage r log else []).take cap := by
  obtain ⟨build,M,hBuild⟩ := nativeSourceLoggedTagTemplate_machine
  obtain ⟨take,hTake,ht⟩ := takePrefix_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  have hBuildTime : PolyTimeComputable build := ⟨M⟩
  let f (w : Str) := take (tup [field 0 w,field 0 (build (field 1 w))])
  have hf : PolyTimeComputable f := hTake.comp ((hField 0).tup2 ((hField 0).comp (hBuildTime.comp (hField 1))))
  obtain ⟨MF⟩ := hf
  refine ⟨f,MF,?_⟩
  intro tape cap C₀ d K r N request label a log
  simp only [f,nativeSourceLoggedBellSendTemplate,instantiate_tuple,List.map_cons,List.map_nil,instantiate_literal]
  let input := instantiate a (nativeSourceLoggedTagTemplate C₀ d K r N request label)
  let w := tup [unary cap,input]
  have h0 : field 0 w = unary cap := hF 0 ![unary cap,input]
  have h1 : field 1 w = input := hF 1 ![unary cap,input]
  let msg := if rspAttemptChecks C₀ d K log then rspVerifierTagMessage r log else []
  have hField0 : field 0 (tup [msg,rspLoggedRetainedWord log]) = msg := hF 0 ![msg,rspLoggedRetainedWord log]
  change take (tup [field 0 w,field 0 (build (field 1 w))]) = msg.take cap
  rw [h0,h1,show build input = tup [msg,rspLoggedRetainedWord log] from hBuild C₀ d K r N request label a]
  rw [hField0,ht]

/-- At the original Bell round the native controller sends the compiled
log's exact packet, runs the prover's unmodified round and preserves the
literal raw result in its own bank. All earlier source records remain
available to the subsequent test. -/
theorem nativeSourceLoggedBellRound_sum {tape width : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (P : Prover) (k N cap time msgBound C₀ d K r : ℕ)
    (request : ℕ → RSPAttemptRequest) (label : ℕ → Fin 9 → Fin width)
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap time))
    (scratch : Fin ((nativeOriginalSourceStep P k N false).inW.length+4) ↪ Fin tape)
    (hSize : (nativeOriginalSourceStep P k N false).inW.length ≤ 2*cap)
    (hOff : ∀ j, scratch j ∉ Set.range L.work)
    (dst : Fin (nativeOriginalSourceStep P k N false).outW.length ↪ Fin tape)
    (hDstOff : ∀ j, dst j ∉ Set.range L.work)
    (a : Qubits tape) (hZero : ∀ j, a (L.work j) = false) (hScratch : ∀ j, a (scratch j) = false)
    (hDst : ∀ j, a (dst j) = false) :
    let W := nativeSourceLoggedBellSendTemplate msgBound C₀ d K r N request label
    let log := nativeSourceProtectedLog K N request (fun i j => a (L.source (label i j)))
    let msg := (if rspAttemptChecks C₀ d K log then rspVerifierTagMessage r log else []).take msgBound
    let s := nativeOriginalSourceStep P k N false
    M.time.eval W.length ≤ time → W.length+time*pushMax M.tm.m ≤ cap →
    f (instantiate (a ∘ L.source) W) = msg →
    ∃ b : Qubits tape,
      (∀ raw : Qubits s.outW.length, ∀ j, j ∉ Set.range L.work → j ∉ Set.range dst → Steane.replaceBits dst b raw j = a j) ∧
      ∀ ψ : QState (nativeSourceWidth P.n k),
        runLayered (adaptiveRoundIntoTape M s cap time L W scratch hSize hOff dst) (withPacket ψ a) =
          ∑ raw : Qubits s.outW.length, withPacket (response (some s) msg ψ raw) (Steane.replaceBits dst b raw) := by
  intro W log msg s hTime hCap hSend
  obtain ⟨b,hProtected,hRound⟩ := adaptiveRoundIntoTape_sum M s cap time L W scratch hSize hOff dst hDstOff
    a hZero hScratch hDst hTime hCap
  rw [hSend] at hRound
  exact ⟨b,hProtected,hRound⟩

end QSampVerif.HNTest.NativeLabel
