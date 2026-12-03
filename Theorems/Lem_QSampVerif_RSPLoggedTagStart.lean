import Theorems.Lem_QSampVerif_RSPLoggedRetainedFields
import Theorems.Lem_QSampVerif_RSPCounterDecision

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- Both source counters and the protected retained addresses are
available once the last source reply has been recorded. -/
def rspLoggedTagStartInput (C₀ d K r : ℕ) (log : RSPAttemptLog) : Str :=
  tup [tup [unary C₀,unary K,unary d,unary log.retained.length,unary log.tests,unary log.wins],
    tup [unary r,rspLoggedRetainedWord log]]

/-- The first post-source callback sends the literal Bell packet exactly
when the grouped score and kept-count predicates pass. -/
theorem rspLoggedTagStart_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d K r : ℕ) (log : RSPAttemptLog),
        f (rspLoggedTagStartInput C₀ d K r log) =
          if rspAttemptChecks C₀ d K log then rspVerifierTagMessage r log else [] := by
  obtain ⟨score,hScore,hs⟩ := rspLoggedAttemptChecks_polytime
  obtain ⟨send,hSend,hb⟩ := rspLoggedTagMessage_polytime
  obtain ⟨emit,hEmit,he⟩ := RepeatEmitter.repeatPayload_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let frame := TicketWordAssembly.affineField 1 0
  let args (w : Str) := frame (score (field 0 w)) ++ send (field 1 w)
  have hArgs : PolyTimeComputable args :=
    ((TicketWordAssembly.affineField_polytime _ _).comp (hScore.comp (hField 0))).append
      (hSend.comp (hField 1))
  refine ⟨emit ∘ args,hEmit.comp hArgs,?_⟩
  intro C₀ d K r log
  let counts := tup [unary C₀,unary K,unary d,unary log.retained.length,unary log.tests,unary log.wins]
  let sendInput := tup [unary r,rspLoggedRetainedWord log]
  let w := tup [counts,sendInput]
  have hCount : field 0 w = counts := hF 0 ![counts,sendInput]
  have hPacket : field 1 w = sendInput := hF 1 ![counts,sendInput]
  change emit (args w) = _
  unfold args frame
  rw [hCount,hPacket,show score counts = _ from hs C₀ d K log,show send sendInput = _ from hb r log,
    TicketWordAssembly.affineField_spec,Nat.one_mul,Nat.add_zero,he]
  cases rspAttemptChecks C₀ d K log <;> simp [RepeatEmitter.repeatPayload]

/-- On every complete original source prefix the logged callback agrees
with the original verifier, including rejection on its score check. -/
theorem rspLoggedTagStart_exact {S : QFHEScheme} :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (κ L bits C₀ d r : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
        (tape : Str) (raw : List Str),
        raw.length = 2*rspAttemptCount C₀ modes.length d →
        let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw
        f (rspLoggedTagStartInput C₀ d modes.length r log) =
          rspVerifierNext S κ L bits C₀ d r modes decode tape raw := by
  obtain ⟨f,hTime,hf⟩ := rspLoggedTagStart_polytime
  refine ⟨f,hTime,?_⟩
  intro κ L bits C₀ d r modes decode tape raw hLen log
  let N := rspAttemptCount C₀ modes.length d
  have hCount : log.attempts = N := by
    rw [show log.attempts = raw.length/2 from rspVerifierPrefixLog_count S κ L bits C₀ d modes decode tape raw,hLen]
    change (2*N)/2 = N
    omega
  rw [hf]
  change _ = rspVerifierNext S κ L bits C₀ d r modes decode tape raw
  unfold rspVerifierNext
  change _ = if log.attempts < N then _ else if raw.length = 2*N ∧ rspAttemptChecks C₀ d modes.length log then
    rspVerifierTagMessage r log else []
  have hRaw : raw.length = 2*N := hLen
  simp only [hCount,lt_self_iff_false,if_false,hRaw,true_and]

end QSampVerif.HNTest
