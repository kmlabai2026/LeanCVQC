import Theorems.Lem_QSampVerif_RSPIndexedReplay
import Theorems.Lem_QSampVerif_NativeFixedTranscript

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

/-- Before the tag message, the literal verifier packet or follow-up question
can be read from the fixed private tape and its round number. -/
def rspIndexedMessage (S : QFHEScheme) (κ L bits C₀ d : ℕ)
    (modes : List RSPComputationMode) (tape : Str) (round : ℕ) : Str :=
  let coins := fun i => rspAttemptCoinsAt S κ L bits i tape
  let request := rspIndexedRequest C₀ d modes coins (round / 2)
  if round % 2 = 0 then rspAttemptFirstPacket request (coins (round / 2)) else request.secondMessage

theorem rspVerifierNext_eq_indexedMessage (S : QFHEScheme) (κ L bits C₀ d r : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (raw : List Str)
    (hPrefix : raw.length < 2 * rspAttemptCount C₀ modes.length d) :
    rspVerifierNext S κ L bits C₀ d r modes decode tape raw =
      rspIndexedMessage S κ L bits C₀ d modes tape raw.length := by
  let coins := fun i => rspAttemptCoinsAt S κ L bits i tape
  let state := rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw
  have hCount : state.attempts = raw.length / 2 := rspVerifierPrefixLog_count S κ L bits C₀ d modes decode tape raw
  have hRetained : state.retained.length =
      (rspKeptIndices (rspIndexedChoice C₀ modes.length d coins) modes.length (raw.length / 2)).length := by
    unfold state
    rw [rspVerifierPrefixLog_eq_indexed]
    simp [rspIndexedLog, coins]
  have hReq : rspAttemptRequest C₀ d modes state (coins state.attempts) =
      rspIndexedRequest C₀ d modes coins (raw.length / 2) := by
    change rspAttemptRequestAtCount C₀ d modes state.retained.length (coins state.attempts) = _
    rw [hRetained, hCount]
    rfl
  have hEarly : state.attempts < rspAttemptCount C₀ modes.length d := by rw [hCount]; omega
  change (if state.attempts < rspAttemptCount C₀ modes.length d then _ else _) = _
  rw [if_pos hEarly]
  change (if raw.length % 2 = 0 then rspAttemptFirstPacket
    (rspAttemptRequest C₀ d modes state (coins state.attempts)) (coins state.attempts)
    else (rspAttemptRequest C₀ d modes state (coins state.attempts)).secondMessage) = _
  rw [hReq, hCount]
  rfl

/-- On a fixed private tape, use the actual verifier prefix messages and
test an arbitrary counter event of the original completed-attempt log. -/
def rspPrefixTapeParty (S : QFHEScheme) (κ L bits C₀ d r : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str)
    (event : RSPAttemptLog → Bool) : ClassicalParty :=
  NativeFixedTranscript.party
    (fun tr => rspVerifierNext S κ L bits C₀ d r modes decode tape (tr.map Prod.snd))
    (fun tr => event (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape (tr.map Prod.snd)))

/-- Physical transcript probabilities of the original verifier prefix are the
Born masses of its indexed-message path states, with the original reply words. -/
theorem rspPrefixTapeParty_eq_paths (S : QFHEScheme) (κ L bits C₀ d r : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str)
    (event : RSPAttemptLog → Bool) (P : Prover) (rounds : ℕ)
    (hRounds : rounds ≤ 2 * rspAttemptCount C₀ modes.length d) :
    let msgs := rspIndexedMessage S κ L bits C₀ d modes tape
    runParty (rspPrefixTapeParty S κ L bits C₀ d r modes decode tape event) P rounds (some [true]) =
      ∑ a : NativeFixedTranscript.Path P 0 rounds,
        if event (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape
          ((NativeFixedTranscript.pathTranscript P msgs 0 rounds a).map Prod.snd))
        then bornWeight (NativeFixedTranscript.pathState P msgs 0 rounds a (zeroState P.n)) else 0 := by
  dsimp only
  unfold runParty rspPrefixTapeParty
  exact NativeFixedTranscript.runFrom_eq_paths P _ _ _ (2 * rspAttemptCount C₀ modes.length d)
    (fun tr h => by
      simpa only [List.length_map] using rspVerifierNext_eq_indexedMessage S κ L bits C₀ d r modes decode
        tape (tr.map Prod.snd) (by simpa only [List.length_map] using h))
    0 rounds [] rfl (by simpa only [Nat.zero_add] using hRounds) _

end QSampVerif.HNTest
