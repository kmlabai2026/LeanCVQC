import Theorems.Lem_QSampVerif_NativeSourceRetainedLoggedCut
import Theorems.Lem_QSampVerif_NativeSourceFixedCipherTerminal

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript NativeMeasurement IndependentEnsembleHybrid
open scoped Classical Matrix

/-- The original physical challenge can finish using the grouped effect
on exactly the local raw records produced by its circuit. -/
theorem nativeSourceRetainedGroupedCut_labels_onRecords {N n m p r : ℕ}
    (S : QFHEScheme) (κ L : ℕ) (q : Question 9) (live : ℕ → ℕ) (width : Fin N → ℕ)
    (T : ∀ j : Fin N, NativeSourceLoggedCall (live j.val) (live (j.val+1)) (width j))
    (cut : Fin N) (U : Str → NativeSourceLoggedCall (live cut.val) (live (cut.val+1)) (width cut))
    (charts : ∀ j, Fin (live j) ↪ Fin m)
    (hCharts : ∀ j, (T j).call.input.trans (charts (j.val+1)) = charts j.val)
    (early : ∀ j : Fin cut.val, Fin (live ((Fin.castLE cut.isLt.le j).val+1)) ↪ Fin n)
    (chart : Fin (regularTagWidth n) ↪ Fin m)
    (hEarly : ∀ j, (early j).trans ((regularTagInputWire n).trans chart) =
      charts ((Fin.castLE cut.isLt.le j).val+1))
    (hSeed : ∀ msg, (U msg).call.seed = (T cut).call.seed)
    (hInput : ∀ msg, (U msg).call.input = (T cut).call.input)
    (hPorts : ∀ msg, (U msg).ports = (T cut).ports) (hChecks : ∀ msg, (U msg).tests = (T cut).tests)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (word : PublicSourceResidualWord)
    (core : Fin r ↪ Fin (live N)) :
    let tape := Fintype.card (NativeSourceTapeCells width)
    let slot := nativeSourceTapeSlice width
    let a := nativeSourceTapeSeed width (fun j => (T j).call.seed)
    let read := nativeSourceTapeHistoryPrefix slot (fun i => (T i).label)
    let late (j : ℕ) := (charts j).trans (coreWire m p)
    let source := core.trans (charts N)
    let main := chart.trans (coreWire m p)
    let calls (msg : Str) := Function.update T cut (U msg)
    ∀ (firstRaw : Fin first.outW.length ↪ Fin tape) (answer : Fin 9 ↪ Fin tape)
      (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape)
      (place : Fin (r+tape) ↪ Fin p) (W : Layered p) (terminal : List (Fin p × Bool))
      (E : List (Qubits 9) → Matrix (Qubits r) (Qubits r) ℂ)
      (finish : (List (Qubits 9) →₀ Matrix (Qubits (live N)) (Qubits (live N)) ℂ) →ₗ[ℝ] ℝ),
      (∀ log ρ, finish (Finsupp.single log ρ) = (E log * referenceMarginal core ρ).trace.re) →
      (∀ (msg : Str) (record : Qubits tape),
        (∀ i, ∃ raw : (calls msg i).call.Report, record ∘ slot i = (calls msg i).call.record raw) →
        ∀ φ : QState r, (∑ y : Qubits p, if terminal.all (fun t => y t.1 == t.2) then
          ‖runLayered W (Steane.onRegister place (withPacket φ record)) y‖^2 else 0) =
          (quad (E (read N record)) φ).re) →
      (∀ j, firstRaw j ∈ Set.range (slot cut)) → (∀ j, a (firstRaw j) = false) →
      (∀ j, firstRaw j ∉ Set.range answer) → (∀ j, firstRaw j ∉ Set.range secondRaw) →
      (∀ msg, ((U msg).call.placed (late (cut.val+1)) (slot cut)).circuit =
        Steane.embedCircuit (sourceTapeChartPlacement main tape)
          (nativeSourceTapeFixedRetainedWord first next msg anchor (word.circuit n axes) firstRaw answer secondRaw)) →
      let e := (nativeSourceTerminalPlacement (source.trans (coreWire m tape)) ((coreWire r tape).trans place)).trans
        (nativeSourceTerminalOrder m tape p).toEmbedding
      let ending := nativeSourceOrderedCopiedTerminal source place W
      let checks := (List.ofFn fun j => (T j).placedTests (m+p) (slot j)).flatten ++ terminal.map (fun t => (e t.1,t.2))
      let stages := List.ofFn fun j => (T j).call.placed (late (j.val+1)) (slot j)
      let prep := nativeSourceTapeOrderedPrefix (fun j : Fin (N+1) => live j.val) width (fun j => (T j).call) slot cut early a
      let tail := (stages.drop (cut.val+1)).flatMap NativeSourceRecordedStage.circuit ++ ending
      let experiment := nativeSourceRetainedCutExperiment main first next prep anchor axes firstRaw answer secondRaw tail checks
      experiment.value S κ L word q =
        ∑ b : RSPAttemptCipherCoins S κ L,
          let keys := S.gen κ L (List.ofFn b.1)
          let msg := tup [keys.2,S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn b.2)]
          nativeSourceCipherWeight S κ L * finish (
            dependentChronologicalApply (fun k => List (Qubits 9) →₀ Matrix (Qubits (live k)) (Qubits (live k)) ℂ)
              (Finsupp.single [] (Matrix.vecMulVec (zeroState (live 0)) (star (zeroState (live 0))))) N
              (fun i => (Function.update T cut (U msg) i).labelStep)) := by
  intro tape slot a read late source main calls firstRaw answer secondRaw place W terminal E finish hFinish hEffect
    hRaw hBlank hAnswer hSecond hSelected e ending checks stages prep tail experiment
  have hEarlyPlaced (j : Fin cut.val) :
      (early j).trans ((regularTagInputWire n).trans main) = late ((Fin.castLE cut.isLt.le j).val+1) := by
    apply Function.Embedding.ext
    intro k
    exact congrArg (fun f : Fin (live ((Fin.castLE cut.isLt.le j).val+1)) ↪ Fin m => coreWire m p (f k)) (hEarly j)
  have hTape := nativeSourceOrderedCopiedTerminal_preserves source place W
  have hOrdered := nativeSourceRetainedCutExperiment_ordered_value S κ L q
    (fun j : Fin (N+1) => live j.val) width (fun j => (T j).call) cut early
    (fun j => late j.val) main hEarlyPlaced (fun msg => (U msg).call) hSeed first next anchor axes word
    firstRaw answer secondRaw ending checks hRaw hBlank hAnswer hSecond hTape hSelected
  let steps (msg : Str) := List.ofFn fun j => (calls msg j).call.placed (late (j.val+1)) (slot j)
  let seed (msg : Str) := nativeSourceTapeSeed width (fun j => (calls msg j).call.seed)
  let C (msg : Str) := nativeSourceTapeInitialize (seed msg) ++ ((steps msg).flatMap NativeSourceRecordedStage.circuit ++ ending)
  have hTapeValue : experiment.value S κ L word q = nativeSourceFixedCutValue S κ L q C checks := by
    refine hOrdered.trans (nativeSourceFixedCutValue_congr S κ L q _ C checks fun msg => ?_)
    have hCall (j : Fin N) : (Function.update (fun j => (T j).call) cut (U msg).call) j = (calls msg j).call := by
      by_cases hj : j = cut
      · subst j
        simp only [calls,Function.update_self]
      · simp only [calls,Function.update_of_ne hj]
    simp only [C,seed,steps,hCall,slot,Fin.val_succ]
  exact hTapeValue.trans (nativeSourceFixedCipherTerminal_labels_onRecords S κ L q live width T cut U charts hCharts
    hInput hPorts hChecks core place W terminal E finish hFinish hEffect)

/-- The selected retained challenge runs inside the ordered source
circuit and is measured by the original grouped terminal, with the
rest of the source advice fixed. -/
theorem nativeSourceRetainedGroupedCut_labels {N n m p r : ℕ}
    (S : QFHEScheme) (κ L : ℕ) (q : Question 9) (live : ℕ → ℕ) (width : Fin N → ℕ)
    (T : ∀ j : Fin N, NativeSourceLoggedCall (live j.val) (live (j.val+1)) (width j))
    (cut : Fin N) (U : Str → NativeSourceLoggedCall (live cut.val) (live (cut.val+1)) (width cut))
    (charts : ∀ j, Fin (live j) ↪ Fin m)
    (hCharts : ∀ j, (T j).call.input.trans (charts (j.val+1)) = charts j.val)
    (early : ∀ j : Fin cut.val, Fin (live ((Fin.castLE cut.isLt.le j).val+1)) ↪ Fin n)
    (chart : Fin (regularTagWidth n) ↪ Fin m)
    (hEarly : ∀ j, (early j).trans ((regularTagInputWire n).trans chart) =
      charts ((Fin.castLE cut.isLt.le j).val+1))
    (hSeed : ∀ msg, (U msg).call.seed = (T cut).call.seed)
    (hInput : ∀ msg, (U msg).call.input = (T cut).call.input)
    (hPorts : ∀ msg, (U msg).ports = (T cut).ports) (hChecks : ∀ msg, (U msg).tests = (T cut).tests)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (word : PublicSourceResidualWord)
    (core : Fin r ↪ Fin (live N)) :
    let tape := Fintype.card (NativeSourceTapeCells width)
    let slot := nativeSourceTapeSlice width
    let a := nativeSourceTapeSeed width (fun j => (T j).call.seed)
    let read := nativeSourceTapeHistoryPrefix slot (fun i => (T i).label)
    let late (j : ℕ) := (charts j).trans (coreWire m p)
    let source := core.trans (charts N)
    let main := chart.trans (coreWire m p)
    ∀ (firstRaw : Fin first.outW.length ↪ Fin tape) (answer : Fin 9 ↪ Fin tape)
      (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape)
      (place : Fin (r+tape) ↪ Fin p) (W : Layered p) (terminal : List (Fin p × Bool))
      (E : List (Qubits 9) → Matrix (Qubits r) (Qubits r) ℂ)
      (finish : (List (Qubits 9) →₀ Matrix (Qubits (live N)) (Qubits (live N)) ℂ) →ₗ[ℝ] ℝ),
      (∀ log ρ, finish (Finsupp.single log ρ) = (E log * referenceMarginal core ρ).trace.re) →
      (∀ (record : Qubits tape) (φ : QState r),
        (∑ y : Qubits p, if terminal.all (fun t => y t.1 == t.2) then
          ‖runLayered W (Steane.onRegister place (withPacket φ record)) y‖^2 else 0) =
          (quad (E (read N record)) φ).re) →
      (∀ j, firstRaw j ∈ Set.range (slot cut)) → (∀ j, a (firstRaw j) = false) →
      (∀ j, firstRaw j ∉ Set.range answer) → (∀ j, firstRaw j ∉ Set.range secondRaw) →
      (∀ msg, ((U msg).call.placed (late (cut.val+1)) (slot cut)).circuit =
        Steane.embedCircuit (sourceTapeChartPlacement main tape)
          (nativeSourceTapeFixedRetainedWord first next msg anchor (word.circuit n axes) firstRaw answer secondRaw)) →
      let e := (nativeSourceTerminalPlacement (source.trans (coreWire m tape)) ((coreWire r tape).trans place)).trans
        (nativeSourceTerminalOrder m tape p).toEmbedding
      let ending := nativeSourceOrderedCopiedTerminal source place W
      let checks := (List.ofFn fun j => (T j).placedTests (m+p) (slot j)).flatten ++ terminal.map (fun t => (e t.1,t.2))
      let stages := List.ofFn fun j => (T j).call.placed (late (j.val+1)) (slot j)
      let prep := nativeSourceTapeOrderedPrefix (fun j : Fin (N+1) => live j.val) width (fun j => (T j).call) slot cut early a
      let tail := (stages.drop (cut.val+1)).flatMap NativeSourceRecordedStage.circuit ++ ending
      let experiment := nativeSourceRetainedCutExperiment main first next prep anchor axes firstRaw answer secondRaw tail checks
      experiment.value S κ L word q =
        ∑ b : RSPAttemptCipherCoins S κ L,
          let keys := S.gen κ L (List.ofFn b.1)
          let msg := tup [keys.2,S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn b.2)]
          nativeSourceCipherWeight S κ L * finish (
            dependentChronologicalApply (fun k => List (Qubits 9) →₀ Matrix (Qubits (live k)) (Qubits (live k)) ℂ)
              (Finsupp.single [] (Matrix.vecMulVec (zeroState (live 0)) (star (zeroState (live 0))))) N
              (fun i => (Function.update T cut (U msg) i).labelStep)) := by
  intro tape slot a read late source main firstRaw answer secondRaw place W terminal E finish hFinish hEffect
  exact nativeSourceRetainedGroupedCut_labels_onRecords S κ L q live width T cut U charts hCharts
    early chart hEarly hSeed hInput hPorts hChecks first next anchor axes word core
    firstRaw answer secondRaw place W terminal E finish hFinish (fun _ record _ φ => hEffect record φ)

end QSampVerif.HNTest.NativeLabel
