import Theorems.Lem_QSampVerif_RSPPhysicalPrefixReplay
import Theorems.Lem_QSampVerif_NativePhysicalTranscript

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open NativeFixedTranscript

/-- One native, fixed-tape simulation has the same counter-event probability
as the literal pre-tag interaction. The retained data and original reports
remain available on disjoint wires. -/
theorem rspPrefixTapeParty_eq_coherent (S : QFHEScheme) (κ L bits C₀ d r : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str)
    (event : RSPAttemptLog → Bool) (P : Prover) (rounds : ℕ)
    (hRounds : rounds ≤ 2 * rspAttemptCount C₀ modes.length d) :
    let msgs := rspIndexedMessage S κ L bits C₀ d modes tape
    let c := coherentCircuit P msgs 0 rounds
    let detect := fun x =>
      event (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape
        ((pathTranscript P msgs 0 rounds (coherentPath P 0 rounds x)).map Prod.snd))
    runParty (rspPrefixTapeParty S κ L bits C₀ d r modes decode tape event) P rounds (some [true]) =
      ∑ x : Qubits (coherentWidth P 0 rounds),
        if detect x then ‖runLayered c (zeroState (coherentWidth P 0 rounds)) x‖ ^ 2 else 0 := by
  dsimp only
  rw [rspPrefixTapeParty_eq_paths S κ L bits C₀ d r modes decode tape event P rounds hRounds]
  let msgs := rspIndexedMessage S κ L bits C₀ d modes tape
  let decideLog : Transcript → Bool := fun tr =>
    event (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape (tr.map Prod.snd))
  exact (by
    simpa only [Steane.onRegister_zero] using (coherentCircuit_event P msgs 0 rounds (zeroState P.n) decideLog).symm)

end QSampVerif.HNTest
