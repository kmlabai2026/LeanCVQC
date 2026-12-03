import Theorems.Lem_QSampVerif_RSPNativeRuntimePrefix
import Theorems.Lem_QSampVerif_RSPNativeTapeCompilation

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity Turing
open BoundedStackExecution E261Clock NativeTapeTemplate NativeFixedTranscript
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The native prefix starts by running the literal classical packet program
inside the read-only tape block, then records the prover's measured responses. -/
def rspCompiledPrefix {tape : ℕ} (P : Prover)
    (bank : (i : Fin P.steps.length) → MessageBank (P.steps[i.val]).inW.length tape)
    (generator : Layered tape) (rounds : ℕ) : Layered (coherentWidth (runtimeProver P tape bank) 0 rounds) :=
  let R := runtimeProver P tape bank
  Steane.embedCircuit (coherentDataWire R 0 rounds)
    (Steane.embedCircuit (NativePacket.packetWire P.n tape) generator) ++
      coherentCircuit R (fun _ => []) 0 rounds

theorem rspCompiledPrefix_run {tape : ℕ} (P : Prover)
    (bank : (i : Fin P.steps.length) → MessageBank (P.steps[i.val]).inW.length tape)
    (generator : Layered tape) (rounds : ℕ) (before after : Qubits tape)
    (hGen : runLayered generator (basisAmplitudes before) = basisAmplitudes after) (ψ : QState P.n) :
    let R := runtimeProver P tape bank
    let data := coherentDataWire R 0 rounds
    runLayered (rspCompiledPrefix P bank generator rounds)
      (Steane.onRegister data (NativePacket.withPacket ψ before)) =
    runLayered (coherentCircuit R (fun _ => []) 0 rounds)
      (Steane.onRegister data (NativePacket.withPacket ψ after)) := by
  dsimp only
  have hAppend {n : ℕ} (c d : Layered n) (φ : QState n) :
      runLayered (c ++ d) φ = runLayered d (runLayered c φ) := List.foldl_append
  rw [rspCompiledPrefix, hAppend, Steane.run_onRegister,
    NativePacket.withPacket_compute generator before after hGen ψ]

variable {S : QFHEScheme} {f : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- A complete runtime quantum prefix with the literal classical packet
generator and the original raw reports. The tape computation is the same
circuit for every coin assignment. -/
theorem rspCompiledPrefix_counter {tape size rounds : ℕ} (cap t κ L bits C₀ d r clip : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (event : RSPAttemptLog → Bool)
    (P : Prover) (layout : ProgramListLayout tape size rounds (Padded.width M.toTM2ComputableAux cap t))
    (bank : (i : Fin P.steps.length) → MessageBank (P.steps[i.val]).inW.length tape)
    (hPorts : ∀ i : Fin P.steps.length, ∀ hi : i.val < rounds, ∀ j : Fin P.steps[i.val].inW.length,
      ∃ hj : j.val < 2 * cap, (bank i).input j = readyOutput M cap t layout ⟨i.val, hi⟩ ⟨j.val, hj⟩)
    (hApart : ∀ i j, (bank i).scratch j ∉ Set.range layout.workspace)
    (hMessage : ∀ coins i, f (instantiate coins (rspIndexedMessageTemplate size C₀ d κ L bits i modes)) =
      rspIndexedMessage S κ L bits C₀ d modes (List.ofFn coins) i)
    (a : Qubits tape) (hZero : ∀ i j, a ((layout.slot i).work j) = false)
    (hScratch : ∀ i j, a ((bank i).scratch j) = false)
    (hTime : ∀ i : Fin rounds, M.time.eval (rspIndexedMessageTemplate size C₀ d κ L bits i.val modes).length ≤ t)
    (hCap : ∀ i : Fin rounds,
      (rspIndexedMessageTemplate size C₀ d κ L bits i.val modes).length + t * pushMax M.tm.m ≤ cap)
    (hRounds : rounds ≤ 2 * rspAttemptCount C₀ modes.length d) :
    let R := runtimeProver P tape bank
    let rawTape := List.ofFn (a ∘ layout.source)
    let gen := rspMessageTapeCircuit M cap t C₀ d κ L bits modes layout
    let out := runLayered (rspCompiledPrefix P bank gen rounds)
      (Steane.onRegister (coherentDataWire R 0 rounds) (NativePacket.withPacket (zeroState P.n) a))
    runParty (rspClippedPrefixParty S κ L bits C₀ d r clip modes decode rawTape event) P rounds (some [true]) =
      ∑ x : Qubits (coherentWidth R 0 rounds),
        if event (rspVerifierPrefixLog S κ L bits C₀ d modes decode rawTape
          ((pathTranscript R (fun _ => []) 0 rounds (coherentPath R 0 rounds x)).map fun p => p.2.take clip))
        then ‖out x‖ ^ 2 else 0 := by
  let rawTape := List.ofFn (a ∘ layout.source)
  let R := runtimeProver P tape bank
  obtain ⟨after, hGen, hOff, hOutput⟩ := rspMessageTapeCircuit_basis M cap t C₀ d κ L bits modes layout
    hMessage a hZero hTime hCap
  have hReady : RuntimeReady P bank after (rspIndexedMessage S κ L bits C₀ d modes rawTape) rounds := by
    intro i hi
    constructor
    · intro j
      obtain ⟨hj, hLoc⟩ := hPorts i hi j
      rw [hLoc]
      exact congrFun (hOutput ⟨i.val, hi⟩) ⟨j.val, hj⟩
    · intro j
      exact (hOff ((bank i).scratch j) (hApart i j)).trans (hScratch i j)
  dsimp only
  rw [rspCompiledPrefix_run P bank _ rounds a after hGen (zeroState P.n)]
  exact rspClippedPrefixParty_eq_runtimeCircuit S κ L bits C₀ d r clip modes decode rawTape event P bank after
    rounds hRounds hReady

end QSampVerif.HNTest
