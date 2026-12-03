import Theorems.Lem_QSampVerif_RSPNativePrefixCompiled
import Theorems.Lem_QSampVerif_NativeFairTape

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity Turing
open BoundedStackExecution E261Clock NativeTapeTemplate NativeFixedTranscript
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

variable {S : QFHEScheme} {f : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- The native prefix draws all verifier coins coherently, generates each
literal packet, and reproduces the uniform average of the capped quantum
interaction, with all recorded tape assignments and raw reports intact. -/
theorem rspCompiledPrefix_fair_counter {tape size rounds : ℕ} (cap t κ L bits C₀ d r clip : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (event : RSPAttemptLog → Bool)
    (P : Prover) (layout : ProgramListLayout tape size rounds (Padded.width M.toTM2ComputableAux cap t))
    (bank : (i : Fin P.steps.length) → MessageBank (P.steps[i.val]).inW.length tape)
    (hPorts : ∀ i : Fin P.steps.length, ∀ hi : i.val < rounds, ∀ j : Fin P.steps[i.val].inW.length,
      ∃ hj : j.val < 2 * cap, (bank i).input j = readyOutput M cap t layout ⟨i.val, hi⟩ ⟨j.val, hj⟩)
    (hScratchOff : ∀ i j, (bank i).scratch j ∉ Set.range layout.workspace ∧
      (bank i).scratch j ∉ Set.range layout.source)
    (hMessage : ∀ coins i, f (instantiate coins (rspIndexedMessageTemplate size C₀ d κ L bits i modes)) =
      rspIndexedMessage S κ L bits C₀ d modes (List.ofFn coins) i)
    (hTime : ∀ i : Fin rounds, M.time.eval (rspIndexedMessageTemplate size C₀ d κ L bits i.val modes).length ≤ t)
    (hCap : ∀ i : Fin rounds,
      (rspIndexedMessageTemplate size C₀ d κ L bits i.val modes).length + t * pushMax M.tm.m ≤ cap)
    (hRounds : rounds ≤ 2 * rspAttemptCount C₀ modes.length d) :
    let R := runtimeProver P tape bank
    let tapeWire := (layout.source.trans (NativePacket.packetWire P.n tape)).trans (coherentDataWire R 0 rounds)
    let gen := rspMessageTapeCircuit M cap t C₀ d κ L bits modes layout
    let quantum := rspCompiledPrefix P bank gen rounds
    let out := runLayered quantum (runLayered (fairTapeCircuit tapeWire) (zeroState (coherentWidth R 0 rounds)))
    (∑ x : Qubits (coherentWidth R 0 rounds),
        if event (rspVerifierPrefixLog S κ L bits C₀ d modes decode (List.ofFn (x ∘ tapeWire))
          ((pathTranscript R (fun _ => []) 0 rounds (coherentPath R 0 rounds x)).map fun p => p.2.take clip))
        then ‖out x‖ ^ 2 else 0) =
      (2 ^ size : ℝ)⁻¹ * ∑ a : Qubits size, runParty
        (rspClippedPrefixParty S κ L bits C₀ d r clip modes decode (List.ofFn a) event) P rounds (some [true]) := by
  let R := runtimeProver P tape bank
  let data := coherentDataWire R 0 rounds
  let packet := NativePacket.packetWire P.n tape
  let tapeWire := (layout.source.trans packet).trans data
  let gen := rspMessageTapeCircuit M cap t C₀ d κ L bits modes layout
  let quantum := rspCompiledPrefix P bank gen rounds
  let initial (a : Qubits size) := Steane.replaceBits layout.source (fun _ => false) a
  let logOf (coins : Qubits size) (x : Qubits (coherentWidth R 0 rounds)) :=
    rspVerifierPrefixLog S κ L bits C₀ d modes decode (List.ofFn coins)
      ((pathTranscript R (fun _ => []) 0 rounds (coherentPath R 0 rounds x)).map fun p => p.2.take clip)
  have hInput (a : Qubits size) :
      basisAmplitudes (Steane.replaceBits tapeWire (fun _ => false) a) =
        Steane.onRegister data (NativePacket.withPacket (zeroState P.n) (initial a)) := by
    rw [withPacket_zero_basis, show basisAmplitudes (initial a) = Steane.onRegister layout.source (basisAmplitudes a)
      from initializedTape_basis layout.source a, Steane.onRegister_comp, Steane.onRegister_comp]
    exact initializedTape_basis tapeWire a
  have hRaw (a : Qubits size) : initial a ∘ layout.source = a := funext (Steane.replaceBits_inside layout.source (fun _ => false) a)
  have hZero (a : Qubits size) (i : Fin rounds) (j : Fin (Padded.width M.toTM2ComputableAux cap t)) :
      initial a ((layout.slot i).work j) = false :=
    Steane.replaceBits_outside _ _ _ _ (fun ⟨v, hv⟩ => layout.disjoint v (i, j) hv)
  have hScratch (a : Qubits size) (i : Fin P.steps.length) (j : Fin ((P.steps[i.val]).inW.length + 4)) :
      initial a ((bank i).scratch j) = false :=
    Steane.replaceBits_outside _ _ _ _ (hScratchOff i j).2
  have hPreserved (a : Qubits size) (x : Qubits (coherentWidth R 0 rounds))
      (hAmp : runLayered quantum (basisAmplitudes (Steane.replaceBits tapeWire (fun _ => false) a)) x ≠ 0) :
      x ∘ tapeWire = a := by
    obtain ⟨after, hGen, hOff, hOutput⟩ := rspMessageTapeCircuit_basis M cap t C₀ d κ L bits modes layout
      hMessage (initial a) (hZero a) hTime hCap
    have hReady : RuntimeReady P bank after
        (rspIndexedMessage S κ L bits C₀ d modes (List.ofFn (initial a ∘ layout.source))) rounds := by
      intro i hi
      constructor
      · intro j
        obtain ⟨hj, he⟩ := hPorts i hi j
        rw [he]
        exact congrFun (hOutput ⟨i.val, hi⟩) ⟨j.val, hj⟩
      · intro j
        exact (hOff _ (hScratchOff i j).1).trans (hScratch a i j)
    rw [hInput, rspCompiledPrefix_run P bank gen rounds (initial a) after hGen (zeroState P.n)] at hAmp
    have hAfter := runtimeCircuit_tape_support P bank after _ rounds hReady (zeroState P.n) x hAmp
    funext j
    have hTape : after (layout.source j) = a j :=
      (hOff _ (fun ⟨p, he⟩ => layout.disjoint j p he.symm)).trans (congrFun (hRaw a) j)
    exact (congrFun hAfter (layout.source j)).trans hTape
  dsimp only
  have hUniform := fairTapeCircuit_event tapeWire quantum (fun x => x ∘ tapeWire)
    (fun x => event (logOf (x ∘ tapeWire) x)) hPreserved
  refine hUniform.trans ?_
  apply congrArg (fun p : ℝ => (2 ^ size : ℝ)⁻¹ * p)
  apply Finset.sum_congr rfl
  intro a _
  have hBranch (x : Qubits (coherentWidth R 0 rounds)) :
      (if event (logOf (x ∘ tapeWire) x) then
        ‖runLayered quantum (basisAmplitudes (Steane.replaceBits tapeWire (fun _ => false) a)) x‖ ^ 2 else 0) =
      (if event (logOf a x) then
        ‖runLayered quantum (basisAmplitudes (Steane.replaceBits tapeWire (fun _ => false) a)) x‖ ^ 2 else 0) := by
    by_cases h : runLayered quantum (basisAmplitudes (Steane.replaceBits tapeWire (fun _ => false) a)) x = 0
    · simp only [h, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), ite_self]
    · rw [hPreserved a x h]
  have hOrig := rspCompiledPrefix_counter M cap t κ L bits C₀ d r clip modes decode event P layout bank hPorts
    (fun i j => (hScratchOff i j).1) hMessage (initial a) (hZero a) (hScratch a) hTime hCap hRounds
  rw [hRaw] at hOrig
  trans ∑ x : Qubits (coherentWidth R 0 rounds), if event (logOf a x) then
    ‖runLayered quantum (Steane.onRegister data (NativePacket.withPacket (zeroState P.n) (initial a))) x‖ ^ 2 else 0
  · apply Finset.sum_congr rfl
    intro x _
    exact (hBranch x).trans (by rw [hInput])
  · exact hOrig.symm

end QSampVerif.HNTest
