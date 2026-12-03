import Theorems.Lem_QSampVerif_NativeRuntimeTranscript
import Theorems.Lem_QSampVerif_RSPPhysicalPrefixReplay

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open NativeFixedTranscript

/-- The literal prefix shares the original capped verifier view. The raw
report stays in full on physical wires and only its classical use is capped. -/
def rspClippedPrefixParty (S : QFHEScheme) (κ L bits C₀ d r clip : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str)
    (event : RSPAttemptLog → Bool) : ClassicalParty :=
  party
    (fun tr => rspVerifierNext S κ L bits C₀ d r modes decode tape (tr.map fun p => p.2.take clip))
    (fun tr => event (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape (tr.map fun p => p.2.take clip)))

/-- Once the private requests have been generated into the native tape,
a single read-only runtime circuit reproduces every prefix counter event
of the literal source protocol for any quantum prover. -/
theorem rspClippedPrefixParty_eq_runtimeCircuit (S : QFHEScheme) (κ L bits C₀ d r clip : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str)
    (event : RSPAttemptLog → Bool) (P : Prover) {width : ℕ}
    (bank : (i : Fin P.steps.length) → MessageBank (P.steps[i.val]).inW.length width)
    (a : Qubits width) (rounds : ℕ) (hRounds : rounds ≤ 2 * rspAttemptCount C₀ modes.length d)
    (ready : RuntimeReady P bank a (rspIndexedMessage S κ L bits C₀ d modes tape) rounds) :
    let R := runtimeProver P width bank
    let go : ℕ → Str := fun _ => []
    let out := runLayered (coherentCircuit R go 0 rounds)
      (Steane.onRegister (coherentDataWire R 0 rounds) (NativePacket.withPacket (zeroState P.n) a))
    runParty (rspClippedPrefixParty S κ L bits C₀ d r clip modes decode tape event) P rounds (some [true]) =
      ∑ x : Qubits (coherentWidth R 0 rounds),
        if event (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape
          ((pathTranscript R go 0 rounds (coherentPath R 0 rounds x)).map fun p => p.2.take clip))
        then ‖out x‖ ^ 2 else 0 := by
  let msgs := rspIndexedMessage S κ L bits C₀ d modes tape
  let decideRaw (raw : List Str) := event (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape
    (raw.map fun report => report.take clip))
  let actualNext (tr : Transcript) := rspVerifierNext S κ L bits C₀ d r modes decode tape
    (tr.map fun p => p.2.take clip)
  let actualDecision (tr : Transcript) := event (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape
    (tr.map fun p => p.2.take clip))
  have hDecoded (tr : Transcript) : decideRaw (tr.map Prod.snd) = actualDecision tr := by
    simp [decideRaw, actualDecision, List.map_map, Function.comp_def]
  have hIndexed (tr : Transcript) (htr : tr.length < 2 * rspAttemptCount C₀ modes.length d) :
      actualNext tr = msgs tr.length := by
    simpa only [actualNext, msgs, List.length_map] using
      rspVerifierNext_eq_indexedMessage S κ L bits C₀ d r modes decode tape
        (tr.map fun p => p.2.take clip) (by simpa only [List.length_map] using htr)
  dsimp only
  change runFrom (party actualNext actualDecision) P (some [true]) 0 rounds [] (zeroState P.n) = _
  have hAct := runFrom_eq_paths P actualNext actualDecision msgs _ hIndexed
    0 rounds [] rfl (by omega) (zeroState P.n)
  have hStatic := runFrom_eq_paths P (fun tr => msgs tr.length) (fun tr => decideRaw (tr.map Prod.snd))
    msgs rounds (fun _ _ => rfl) 0 rounds [] rfl (by omega) (zeroState P.n)
  have hQ := runtimeCircuit_event P bank a msgs rounds ready decideRaw (zeroState P.n)
  have hBridge : runFrom (party actualNext actualDecision) P (some [true]) 0 rounds [] (zeroState P.n) =
      runFrom (party (fun tr => msgs tr.length) (fun tr => decideRaw (tr.map Prod.snd)))
        P (some [true]) 0 rounds [] (zeroState P.n) := by
    rw [hAct, hStatic]
    simp only [hDecoded]
  rw [hBridge, hQ]
  simp only [hDecoded, actualDecision]

end QSampVerif.HNTest
