import Theorems.Lem_QSampVerif_BoundedStackPaddedIO
import Theorems.Lem_QSampVerif_FiniteStackAlphabet

set_option autoImplicit false

namespace QSampVerif.BoundedStackExecution.Padded

open QAlgorithms QAlgorithms.Complexity Turing E261Clock

noncomputable section

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private def firstBank (a b c : ℕ) : Fin a ↪ Fin (a + b + c) :=
  Fin.castLEEmb (by omega)

private def middleBank (a b c : ℕ) : Fin b ↪ Fin (a + b + c) :=
  (Fin.natAddEmb a).trans (Fin.castAddEmb c)

private def lastBank (a b c : ℕ) : Fin c ↪ Fin (a + b + c) :=
  Fin.natAddEmb (a + b)

private theorem first_ne_middle {a b c : ℕ} (i : Fin a) (j : Fin b) :
    firstBank a b c i ≠ middleBank a b c j := by
  intro he
  have h := congrArg Fin.val he
  change i.val = a + j.val at h
  have hi := i.isLt
  omega

private theorem first_ne_last {a b c : ℕ} (i : Fin a) (j : Fin c) :
    firstBank a b c i ≠ lastBank a b c j := by
  intro he
  have h := congrArg Fin.val he
  change i.val = a + b + j.val at h
  have hi := i.isLt
  omega

private theorem middle_ne_last {a b c : ℕ} (i : Fin b) (j : Fin c) :
    middleBank a b c i ≠ lastBank a b c j := by
  intro he
  have h := congrArg Fin.val he
  change a + i.val = a + b + j.val at h
  have hi := i.isLt
  omega

private def copy {n k : ℕ} (i o : Fin k ↪ Fin n) (h : ∀ a b, i a ≠ o b) :
    NativeWireGather.Layout n k k := ⟨i, o, h, some⟩

private theorem copy_on_zero {n k : ℕ} (L : NativeWireGather.Layout n k k)
    (hRoute : ∀ i, L.route i = some i) (x : Qubits n) (hz : ∀ j, x (L.output j) = false) :
    NativeWireGather.gatherBasis L x = Steane.replaceBits L.output x (x ∘ L.input) := by
  funext j
  by_cases hj : ∃ a, L.output a = j
  · obtain ⟨a, rfl⟩ := hj
    rw [NativeWireGather.gatherBasis_output, hz, Bool.false_xor, Steane.replaceBits_inside]
    simp [NativeWireGather.gathered, hRoute]
  · rw [NativeWireGather.gatherBasis_outside _ _ _ hj, Steane.replaceBits_outside _ _ _ _ hj]

private theorem replace_off {n m k : ℕ} (e : Fin n ↪ Fin m) (f : Fin k ↪ Fin m)
    (h : ∀ i j, e i ≠ f j) (x : Qubits m) (y : Qubits n) :
    Steane.replaceBits e x y ∘ f = x ∘ f := by
  funext j
  exact Steane.replaceBits_outside _ _ _ _ (fun ⟨i, he⟩ => h i j he)

private theorem replace_composed {k n m : ℕ} (e : Fin k ↪ Fin n) (f : Fin n ↪ Fin m)
    (x : Qubits m) (y : Qubits k) :
    Steane.replaceBits (e.trans f) x y ∘ f = Steane.replaceBits e (x ∘ f) y := by
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    exact (Steane.replaceBits_inside (e.trans f) x y i).trans (Steane.replaceBits_inside e _ y i).symm
  · have hf : ¬∃ i, (e.trans f) i = f j := fun ⟨i, hi⟩ => hj ⟨i, f.injective hi⟩
    change Steane.replaceBits (e.trans f) x y (f j) = _
    rw [Steane.replaceBits_outside _ _ _ _ hf, Steane.replaceBits_outside _ _ _ _ hj]
    rfl

section Pipeline

variable (A : TM2ComputableAux Bool Bool)
variable [∀ k, Fintype (A.tm.Γ k)]

/-- Disjoint frontend, simulation and readout blocks. -/
abbrev width (cap t : ℕ) :=
  inputCodecWidth A cap + historyWidth A.tm.m cap t + outputCodecWidth A cap

private abbrev frontend (cap t : ℕ) :=
  firstBank (inputCodecWidth A cap) (historyWidth A.tm.m cap t) (outputCodecWidth A cap)

private abbrev worker (cap t : ℕ) :=
  middleBank (inputCodecWidth A cap) (historyWidth A.tm.m cap t) (outputCodecWidth A cap)

private abbrev backend (cap t : ℕ) :=
  lastBank (inputCodecWidth A cap) (historyWidth A.tm.m cap t) (outputCodecWidth A cap)

/-- Padded input bank of the assembled circuit. -/
def inputWire (cap t : ℕ) : Fin (2 * cap) ↪ Fin (width A cap t) :=
  (inputCodecLayout A cap).gather.input.trans (frontend A cap t)

/-- Padded output bank of the assembled circuit. -/
def outputWire (cap t : ℕ) : Fin (2 * cap) ↪ Fin (width A cap t) :=
  (NativeRoutedLookup.dataWire (outputCodecLayout A cap)).trans (backend A cap t)

private def startCopy (cap t : ℕ) :
    NativeWireGather.Layout (width A cap t) (fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap)
      (fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap) :=
  copy ((NativeRoutedLookup.dataWire (inputCodecLayout A cap)).trans (frontend A cap t))
    ((historySource A.tm.m cap t 0).trans (worker A cap t))
    (fun _ _ => first_ne_middle _ _)

private def finishCopy (cap t : ℕ) :
    NativeWireGather.Layout (width A cap t) (fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap)
      (fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap) :=
  copy ((historySource A.tm.m cap t (Fin.last t)).trans (worker A cap t))
    ((outputCodecLayout A cap).gather.input.trans (backend A cap t))
    (fun _ _ => middle_ne_last _ _)

/-- Native padded input conversion, stack execution and padded output conversion. -/
def circuit (cap t : ℕ) : Layered (width A cap t) :=
  Steane.embedCircuit (frontend A cap t) (inputCodec A cap) ++
    NativeWireGather.circuit (startCopy A cap t) ++
    Steane.embedCircuit (worker A cap t) (historyCircuit A.tm.m cap t) ++
    NativeWireGather.circuit (finishCopy A cap t) ++
    Steane.embedCircuit (backend A cap t) (outputCodec A cap)

/-- Initialize the entire circuit from the padded classical input. -/
def initialBasis (cap t : ℕ) (w : Str) : Qubits (width A cap t) :=
  Steane.replaceBits (inputWire A cap t) (fun _ => false) (paddedBank cap w)

private theorem run_append {n : ℕ} (c d : Layered n) (ψ : QState n) :
    runLayered (c ++ d) ψ = runLayered d (runLayered c ψ) :=
  List.foldl_append ..

private theorem read_front_zero (cap t : ℕ) (w : Str) (j : Fin
    (NativeProgramInterpreter.width (fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap)
      (fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap) 2)) :
    initialBasis A cap t (w) (frontend A cap t ((inputCodecLayout A cap).lookup j)) = false := by
  apply Steane.replaceBits_outside
  rintro ⟨i, hi⟩
  have he := congrArg Fin.val ((frontend A cap t).injective hi)
  change i.val = 2 * cap + j.val at he
  have hi' := i.isLt
  omega

theorem circuit_valid (cap t : ℕ) : ∀ l ∈ circuit A cap t, LayerOk l := by
  intro l hl
  simp only [circuit, List.mem_append] at hl
  rcases hl with (((hl | hl) | hl) | hl) | hl
  · exact NativeRoutedLookup.embedCircuit_valid _ _ (inputCodec_valid A cap) _ hl
  · exact NativeWireGather.circuit_valid _ _ hl
  · exact NativeRoutedLookup.embedCircuit_valid _ _ (historyCircuit_valid A.tm.m cap t) _ hl
  · exact NativeWireGather.circuit_valid _ _ hl
  · exact NativeRoutedLookup.embedCircuit_valid _ _ (outputCodec_valid A cap) _ hl

private theorem numInstr_append {n : ℕ} (a b : Layered n) : numInstr (a ++ b) = numInstr a + numInstr b := by
  simp [numInstr]

/-- The frontend and readout use a constant number of gates per bit, plus one
CNOT per configuration field at each transfer. -/
theorem circuit_numInstr_le (cap t : ℕ) :
    numInstr (circuit A cap t) ≤ t * (numInstr (nativeStep A.tm.m cap) +
      fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap) + 131922 * fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap + 131920 * (2 * cap) := by
  simp only [circuit, numInstr_append, NativeRoutedLookup.embedCircuit_numInstr]
  have hIn := inputCodec_numInstr_le A cap
  have hStart := NativeWireGather.circuit_numInstr_le (startCopy A cap t)
  have hWork := historyCircuit_numInstr_le A.tm.m cap t
  have hFinish := NativeWireGather.circuit_numInstr_le (finishCopy A cap t)
  have hOut := outputCodec_numInstr_le A cap
  change numInstr (inputCodec A cap) ≤ 131920 * fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap at hIn
  omega

end Pipeline

section Correctness

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- The actual fixed native circuit reads the padded message and yields the exact
padded result, with no host-side decisions during circuit execution. -/
theorem circuit_padded_correct (w : Str) (t cap : ℕ) (hTime : M.time.eval w.length ≤ t)
    (hCap : w.length + t * pushMax M.tm.m ≤ cap) :
    ∃ y, runLayered (circuit M.toTM2ComputableAux cap t)
      (basisAmplitudes (initialBasis M.toTM2ComputableAux cap t w)) = basisAmplitudes y ∧
      y ∘ outputWire M.toTM2ComputableAux cap t = paddedBank cap (f w) := by
  let A := M.toTM2ComputableAux
  let original := initialBasis A cap t w
  let inBox := frontend A cap t
  let runBox := worker A cap t
  let outBox := backend A cap t
  let start := startCopy A cap t
  let finish := finishCopy A cap t
  let initial := inputRegisters A cap w
  let terminal := outputRegisters A cap (f w)
  let inLocal := original ∘ inBox
  let inNew := Steane.replaceBits (NativeRoutedLookup.dataWire (inputCodecLayout A cap)) inLocal (pack initial)
  let a := Steane.replaceBits inBox original inNew
  have hInput : inLocal ∘ (inputCodecLayout A cap).gather.input = paddedBank cap w :=
    funext (Steane.replaceBits_inside (inputWire A cap t) (fun _ => false) (paddedBank cap w))
  have hA : runLayered (Steane.embedCircuit inBox (inputCodec A cap)) (basisAmplitudes original) =
      basisAmplitudes a :=
    Steane.runEmbedded_basis _ _ _ _ (inputCodec_basis A cap w inLocal hInput (read_front_zero A cap t w))
  have hARun : a ∘ runBox = fun _ => false := by
    rw [show a ∘ runBox = original ∘ runBox from replace_off inBox runBox first_ne_middle _ _]
    funext j
    exact Steane.replaceBits_outside (inputWire A cap t) (fun _ => false) (paddedBank cap w) (runBox j)
      (fun ⟨i, hi⟩ => first_ne_middle ((inputCodecLayout A cap).gather.input i) j hi)
  have hAOut : a ∘ outBox = fun _ => false := by
    rw [show a ∘ outBox = original ∘ outBox from replace_off inBox outBox first_ne_last _ _]
    funext j
    exact Steane.replaceBits_outside (inputWire A cap t) (fun _ => false) (paddedBank cap w) (outBox j)
      (fun ⟨i, hi⟩ => first_ne_last ((inputCodecLayout A cap).gather.input i) j hi)
  have hStart : a ∘ start.input = pack initial := by
    funext j
    change a (inBox (NativeRoutedLookup.dataWire (inputCodecLayout A cap) j)) = _
    exact (Steane.replaceBits_inside _ _ _ _).trans (Steane.replaceBits_inside _ _ _ _)
  let b := Steane.replaceBits start.output a (pack initial)
  have hB : runLayered (NativeWireGather.circuit start) (basisAmplitudes a) = basisAmplitudes b := by
    have hZero (i : Fin (fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap)) : a (start.output i) = false :=
      congrFun hARun (historySource A.tm.m cap t 0 i)
    rw [NativeWireGather.run_basis, copy_on_zero start (fun _ => rfl) _ hZero, hStart]
  have hBRun : b ∘ runBox = historyInput A.tm.m cap t initial := by
    change Steane.replaceBits ((historySource A.tm.m cap t 0).trans runBox) a (pack initial) ∘ runBox = _
    rw [replace_composed, hARun]
    rfl
  obtain ⟨endRun, hCRun, hEndRun⟩ := historyCircuit_witness M w t cap hTime hCap
  change runLayered (historyCircuit A.tm.m cap t) (basisAmplitudes (historyInput A.tm.m cap t initial)) =
    basisAmplitudes endRun at hCRun
  let c := Steane.replaceBits runBox b endRun
  have hC : runLayered (Steane.embedCircuit runBox (historyCircuit A.tm.m cap t)) (basisAmplitudes b) =
      basisAmplitudes c := Steane.runEmbedded_basis _ _ _ _ (by rwa [hBRun])
  have hCOut : c ∘ outBox = fun _ => false := by
    rw [show c ∘ outBox = b ∘ outBox from replace_off runBox outBox middle_ne_last _ _]
    rw [show b ∘ outBox = a ∘ outBox from replace_off start.output outBox (fun _ _ => middle_ne_last _ _) _ _]
    exact hAOut
  have hFinish : c ∘ finish.input = pack terminal := by
    funext i
    change Steane.replaceBits runBox b endRun (runBox (historySource A.tm.m cap t (Fin.last t) i)) = _
    rw [Steane.replaceBits_inside]
    exact hEndRun i
  let d := Steane.replaceBits finish.output c (pack terminal)
  have hD : runLayered (NativeWireGather.circuit finish) (basisAmplitudes c) = basisAmplitudes d := by
    have hZero (i : Fin (fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap)) : c (finish.output i) = false :=
      congrFun hCOut ((outputCodecLayout A cap).gather.input i)
    rw [NativeWireGather.run_basis, copy_on_zero finish (fun _ => rfl) _ hZero, hFinish]
  let outLocal := d ∘ outBox
  have hOutShape : outLocal = Steane.replaceBits (outputCodecLayout A cap).gather.input
      (fun _ => false) (pack terminal) := by
    change Steane.replaceBits ((outputCodecLayout A cap).gather.input.trans outBox) c (pack terminal) ∘ outBox = _
    rw [replace_composed, hCOut]
  have hOutInput : outLocal ∘ (outputCodecLayout A cap).gather.input = pack terminal := by
    rw [hOutShape]
    exact funext (Steane.replaceBits_inside _ _ _)
  have hOutFresh (j : Fin (NativeProgramInterpreter.width (2 * cap) (2 * cap) 2)) :
      outLocal ((outputCodecLayout A cap).lookup j) = false := by
    rw [hOutShape]
    apply Steane.replaceBits_outside
    rintro ⟨i, hi⟩
    have he := congrArg Fin.val hi
    change i.val = fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap + j.val at he
    have hi' : i.val < fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap := i.isLt
    omega
  let outNew := Steane.replaceBits (NativeRoutedLookup.dataWire (outputCodecLayout A cap)) outLocal
    (paddedBank cap (f w))
  let y := Steane.replaceBits outBox d outNew
  have hY : runLayered (Steane.embedCircuit outBox (outputCodec A cap)) (basisAmplitudes d) =
      basisAmplitudes y :=
    Steane.runEmbedded_basis _ _ _ _ (outputCodec_basis A cap (f w) outLocal hOutInput hOutFresh)
  refine ⟨y, ?_, ?_⟩
  · change runLayered (circuit A cap t) (basisAmplitudes original) = _
    rw [circuit, run_append, run_append, run_append, run_append, hA, hB, hC, hD, hY]
  · funext i
    exact (Steane.replaceBits_inside _ _ _ _).trans (Steane.replaceBits_inside _ _ _ _)

/-- The ordered report can be decoded to the original variable-length result. -/
theorem circuit_correct (w : Str) (t cap : ℕ) (hTime : M.time.eval w.length ≤ t)
    (hCap : w.length + t * pushMax M.tm.m ≤ cap) :
    ∃ y, runLayered (circuit M.toTM2ComputableAux cap t)
      (basisAmplitudes (initialBasis M.toTM2ComputableAux cap t w)) = basisAmplitudes y ∧
      unpadBank (y ∘ outputWire M.toTM2ComputableAux cap t) = f w := by
  obtain ⟨y, hRun, hRead⟩ := circuit_padded_correct M w t cap hTime hCap
  refine ⟨y, hRun, ?_⟩
  rw [hRead, unpadBank_paddedBank, List.take_of_length_le (witness_output_fits M w t cap hTime hCap)]

end Correctness

end

end QSampVerif.BoundedStackExecution.Padded
