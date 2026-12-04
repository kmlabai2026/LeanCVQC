import Theorems.Lem_QSampVerif_NativeSourceRetainedCutCircuit
import Theorems.Lem_QSampVerif_NativeSourceFixedAdviceComparison

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

private theorem historyMixingWire_embed {n m : ℕ} (e : Fin n ↪ Fin m) (g : Instr n) :
    historyMixingWire (Steane.embedInstr e g) = (historyMixingWire g).map e := by
  cases g <;> rfl

private theorem nativeSourceProtectedAddress_embed {n m : ℕ} (e : Fin n ↪ Fin m) (C : Layered n)
    (p : Fin n) (hOff : ∀ l ∈ C, ∀ g ∈ l, historyMixingWire g ≠ some p)
    (l : List (Instr m)) (hl : l ∈ Steane.embedCircuit e C) (g : Instr m) (hg : g ∈ l) :
    historyMixingWire g ≠ some (e p) := by
  intro h
  obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hl
  obtain ⟨gate,hgate,rfl⟩ := List.mem_map.mp hg
  cases hMix : historyMixingWire gate with
  | none => simp [historyMixingWire_embed,hMix] at h
  | some z =>
    have hz : e z = e p := by simpa only [historyMixingWire_embed,hMix,Option.map_some,Option.some.injEq] using h
    exact hOff row hrow gate hgate ((e.injective hz) ▸ hMix)

def nativeSourceRetainedCutCore {n m : ℕ} (chart : Fin (regularTagWidth n) ↪ Fin m) (tape : ℕ) : Fin n ↪ Fin (m+tape) :=
  ((regularTagInputWire n).trans chart).trans (coreWire m tape)

private theorem nativeSourceRetainedCutCore_ne {n m tape : ℕ} (chart : Fin (regularTagWidth n) ↪ Fin m)
    (i : Fin n) (p : Fin tape) : nativeSourceRetainedCutCore chart tape i ≠ packetWire m tape p := by
  intro h
  have hx := congrArg Fin.val h
  change (chart (regularTagInputWire n i)).val = m+p.val at hx
  omega

/-- Place the selected retained operation on the genuine final chart.
The QFHE challenge is sent only through the original first response.
The chosen word then uses the same physical extractor, label recorder,
and reserved second response in both ciphertext experiments. -/
def nativeSourceRetainedCutExperiment {n m tape : ℕ} (chart : Fin (regularTagWidth n) ↪ Fin m)
    (first next : RoundStep n) (prep : Layered (n+tape)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (firstRaw : Fin first.outW.length ↪ Fin tape) (answer : Fin 9 ↪ Fin tape)
    (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape)
    (tail : Layered (m+tape)) (tests : List (Fin (m+tape) × Bool)) : NativeSourceGuardedExperiment :=
  let live := (regularTagInputWire n).trans chart
  let before := sourceTapeChartPlacement live tape
  let after := sourceTapeChartPlacement chart tape
  let core := nativeSourceRetainedCutCore chart tape
  let dst := firstRaw.trans (packetWire m tape)
  let C := NativeWireGather.circuit (nativeSourceSelectedReplyLayout core first.outW dst
    (fun i j => nativeSourceRetainedCutCore_ne chart i (firstRaw j)))
  { before := n+tape
    ambient := m+tape
    first := placeSourceRound (coreWire n tape) first
    prepare := prep
    core := before
    afterReply := fun word => C ++ (Steane.embedCircuit after
      (nativeSourceTapeRetainedWord next anchor (word.circuit n axes) answer secondRaw) ++ tail)
    tests := tests }

/-- The original ciphertext distribution applied to an exact fixed
native word circuit. Raw responses are part of each Born probability. -/
noncomputable def nativeSourceFixedCutValue {m : ℕ} (S : QFHEScheme) (κ L : ℕ) (q : Question 9)
    (C : Str → Layered m) (tests : List (Fin m × Bool)) : ℝ :=
  ((2 : ℝ)^S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
    let keys := S.gen κ L (List.ofFn g)
    ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹ * ∑ c : Qubits (S.encCoins κ (Question.frameWidth 9)),
      let msg := tup [keys.2, S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn c)]
      ∑ x : Qubits m, if tests.all (fun p => x p.1 == p.2) then ‖runLayered (C msg) (zeroState _) x‖^2 else 0

theorem nativeSourceFixedCutValue_congr {m : ℕ} (S : QFHEScheme) (κ L : ℕ) (q : Question 9)
    (C D : Str → Layered m) (tests : List (Fin m × Bool)) (h : ∀ msg, C msg = D msg) :
    nativeSourceFixedCutValue S κ L q C tests = nativeSourceFixedCutValue S κ L q D tests :=
  congrArg (fun H => nativeSourceFixedCutValue S κ L q H tests) (funext h)

/-- The common continuation pays only for the copied first raw reply,
the original retained word and reserved reply, and its actual tail. -/
theorem nativeSourceRetainedCutExperiment_body_size {n m tape : ℕ} (chart : Fin (regularTagWidth n) ↪ Fin m)
    (first next : RoundStep n) (prep : Layered (n+tape)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (firstRaw : Fin first.outW.length ↪ Fin tape) (answer : Fin 9 ↪ Fin tape)
    (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape)
    (tail : Layered (m+tape)) (tests : List (Fin (m+tape) × Bool)) (word : PublicSourceResidualWord) :
    let T := nativeSourceRetainedCutExperiment chart first next prep anchor axes firstRaw answer secondRaw tail tests
    let stage := reentryResponseStep next anchor []
    numInstr (T.afterReply word) ≤ first.outW.length+numInstr (nativeMarkedExtraction next anchor)+48904+18+
      regularTagWidth n+numInstr stage.circ+stage.outW.length+numInstr tail := by
  intro T stage
  let core := nativeSourceRetainedCutCore chart tape
  let dst := firstRaw.trans (packetWire m tape)
  let C := nativeSourceSelectedReplyLayout core first.outW dst (fun i j => nativeSourceRetainedCutCore_ne chart i (firstRaw j))
  let after := sourceTapeChartPlacement chart tape
  have hAppend (U V : Layered (m+tape)) : numInstr (U++V) = numInstr U+numInstr V := by simp [numInstr]
  have hCopy := NativeWireGather.circuit_numInstr_le C
  have hRetain := nativeSourceTapeRetainedWord_size_le next anchor axes word answer secondRaw
  change _ ≤ numInstr (nativeMarkedExtraction next anchor)+48904+18+regularTagWidth n+numInstr stage.circ+stage.outW.length at hRetain
  change numInstr (NativeWireGather.circuit C ++ (Steane.embedCircuit after
    (nativeSourceTapeRetainedWord next anchor (word.circuit n axes) answer secondRaw) ++ tail)) ≤ _
  rw [hAppend,hAppend,NativeRoutedLookup.embedCircuit_numInstr]
  omega

/-- The placed two-round comparator's acceptance is the original
complete stopped-word circuit through the selected ciphertext, with
past and future guards evaluated together and all raw fibers inside
the measured probability. -/
theorem nativeSourceRetainedCutExperiment_value {n m tape : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (chart : Fin (regularTagWidth n) ↪ Fin m) (first next : RoundStep n) (prep : Layered (n+tape))
    (anchor : Fin 9) (axes : SourceAxisRequest)
    (firstRaw : Fin first.outW.length ↪ Fin tape) (answer : Fin 9 ↪ Fin tape)
    (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape)
    (tail : Layered (m+tape)) (tests : List (Fin (m+tape) × Bool))
    (hPrep : ∀ l ∈ prep, ∀ g ∈ l, ∀ i, historyMixingWire g ≠ some (packetWire n tape (firstRaw i)))
    (hAnswer : ∀ i, firstRaw i ∉ Set.range answer) (hSecond : ∀ i, firstRaw i ∉ Set.range secondRaw)
    (hTail : ∀ l ∈ tail, ∀ g ∈ l, ∀ i, historyMixingWire g ≠ some (packetWire m tape (firstRaw i)))
    (word : PublicSourceResidualWord) (q : Question 9) :
    let T := nativeSourceRetainedCutExperiment chart first next prep anchor axes firstRaw answer secondRaw tail tests
    let before := sourceTapeChartPlacement ((regularTagInputWire n).trans chart) tape
    let after := sourceTapeChartPlacement chart tape
    T.value S κ L word q =
      nativeSourceFixedCutValue S κ L q (fun msg => Steane.embedCircuit before prep ++ Steane.embedCircuit after
        (nativeSourceTapeFixedRetainedWord first next msg anchor (word.circuit n axes) firstRaw answer secondRaw) ++ tail) tests := by
  intro T before after
  let live := (regularTagInputWire n).trans chart
  let core := nativeSourceRetainedCutCore chart tape
  let dst := firstRaw.trans (packetWire m tape)
  let reply := placeSourceRound (coreWire n tape) first
  let hOff (i : Fin n) (j : Fin first.outW.length) := nativeSourceRetainedCutCore_ne chart i (firstRaw j)
  let copy := NativeWireGather.circuit (nativeSourceSelectedReplyLayout core first.outW dst hOff)
  let W (w : PublicSourceResidualWord) := Steane.embedCircuit after
    (nativeSourceTapeRetainedWord next anchor (w.circuit n axes) answer secondRaw) ++ tail
  have hBefore : (coreWire n tape).trans before = core := by
    apply Function.Embedding.ext
    intro i
    exact sourceTapeChartPlacement_data live i
  have hOut : reply.outW.map before = first.outW.map core := by
    change (first.outW.map (coreWire n tape)).map before = _
    rw [List.map_map]
    exact congrArg (fun e : Fin n ↪ Fin (m+tape) => first.outW.map e) hBefore
  have hPreserve (msg : Str) (l : List (Instr (m+tape)))
      (hl : l ∈ Steane.embedCircuit before (prep++reply.nativeResponse msg)) (g : Instr (m+tape)) (hg : g ∈ l)
      (j : Fin (m+tape)) (hj : historyMixingWire g = some j) (i : Fin first.outW.length) : dst i ≠ j := by
    intro he
    have he' : before (packetWire n tape (firstRaw i)) = j :=
      (sourceTapeChartPlacement_history live (firstRaw i)).trans he
    rw [native_embedCircuit_append] at hl
    rcases List.mem_append.mp hl with h | h
    · exact nativeSourceProtectedAddress_embed before prep (packetWire n tape (firstRaw i))
        (fun l hl g hg => hPrep l hl g hg i) l h g hg (he'.symm ▸ hj)
    · have hMono : StrictMono (coreWire n tape) := fun _ _ hr => hr
      have hReply : reply.nativeResponse msg = Steane.embedCircuit (coreWire n tape) (first.nativeResponse msg) :=
        placeSourceRound_nativeResponse (coreWire n tape) hMono first msg
      rw [hReply,native_embedCircuit_trans,hBefore] at h
      obtain ⟨z,hEq⟩ := embeddedSuffix_mixing_mem _ _ l h g hg _ hj
      exact nativeSourceRetainedCutCore_ne chart z (firstRaw i) (hEq.trans he.symm)
  have hW (w : PublicSourceResidualWord) (l : List (Instr (m+tape))) (hl : l ∈ W w)
      (g : Instr (m+tape)) (hg : g ∈ l) (j : Fin (m+tape)) (hj : historyMixingWire g = some j)
      (i : Fin first.outW.length) : dst i ≠ j := by
    intro he
    rcases List.mem_append.mp hl with h | h
    · have he' := (sourceTapeChartPlacement_history chart (firstRaw i)).trans he
      exact nativeSourceProtectedAddress_embed after _ (packetWire (regularTagWidth n) tape (firstRaw i))
        (nativeSourceTapeRetainedWord_preserves_tape next anchor _ answer secondRaw (firstRaw i) (hAnswer i) (hSecond i))
        l h g hg (he'.symm ▸ hj)
    · exact hTail l h g hg i (he.symm ▸ hj)
  have hFull (msg : Str) : Steane.embedCircuit before (prep++reply.nativeResponse msg) ++ copy ++ W word =
      Steane.embedCircuit before prep ++ Steane.embedCircuit after
        (nativeSourceTapeFixedRetainedWord first next msg anchor (word.circuit n axes) firstRaw answer secondRaw) ++ tail := by
    have hCut : Steane.embedCircuit after
        (nativeSourceTapeFixedRetainedWord first next msg anchor (word.circuit n axes) firstRaw answer secondRaw) =
        Steane.embedCircuit before (reply.nativeResponse msg) ++ copy ++
          Steane.embedCircuit after (nativeSourceTapeRetainedWord next anchor (word.circuit n axes) answer secondRaw) :=
      nativeSourceTapeFixedRetainedWord_cut_placed chart first next msg anchor (word.circuit n axes) firstRaw answer secondRaw
    simp only [hCut,W,native_embedCircuit_append,List.append_assoc]
  have hShape : T.value S κ L word q = nativeSourceGuardedWordValue S κ L reply prep before (fun w => copy ++ W w) tests word q := rfl
  have hProbability := nativeSourceGuardedWordValue_recorded_on S κ L reply prep before core first.outW hOut dst hOff
    (nativeSourceFreshReply_of_mixOff reply prep before dst hPreserve) W tests hW word q
  change nativeSourceGuardedWordValue S κ L reply prep before (fun w => copy ++ W w) tests word q =
    nativeSourceFixedCutValue S κ L q (fun msg => Steane.embedCircuit before (prep++reply.nativeResponse msg) ++ copy ++ W word) tests at hProbability
  refine hShape.trans (hProbability.trans ?_)
  exact nativeSourceFixedCutValue_congr S κ L q _ _ tests hFull

end QSampVerif.HNTest.NativeLabel
