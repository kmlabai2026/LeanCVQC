import Theorems.Lem_QSampVerif_NativeSourceLoggedComparator

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

/-- In the selected retained comparison, the actual protected third
and later work stays in the common suffix. Every raw source history
is counted inside its genuine selected ciphertext probability. -/
theorem nativeSourceRetainedLoggedCut_average {n final N : ℕ} (S : QFHEScheme) (κ L : ℕ) (q : Question 9)
    (live : ℕ → ℕ) (width : Fin N → ℕ)
    (T : ∀ j : Fin N, NativeSourceLoggedCall (live j.val) (live (j.val+1)) (width j))
    (cut : Fin N) (U : Str → NativeSourceLoggedCall (live cut.val) (live (cut.val+1)) (width cut))
    (late : ∀ j, Fin (live j) ↪ Fin final) (hLate : ∀ j, (T j).call.input.trans (late (j.val+1)) = late j.val)
    (early : ∀ j : Fin cut.val, Fin (live ((Fin.castLE cut.isLt.le j).val+1)) ↪ Fin n)
    (chart : Fin (regularTagWidth n) ↪ Fin final)
    (hEarly : ∀ j, (early j).trans ((regularTagInputWire n).trans chart) = late ((Fin.castLE cut.isLt.le j).val+1))
    (hSeed : ∀ msg, (U msg).call.seed = (T cut).call.seed)
    (hInput : ∀ msg, (U msg).call.input = (T cut).call.input)
    (hPorts : ∀ msg, (U msg).ports = (T cut).ports) (hChecks : ∀ msg, (U msg).tests = (T cut).tests)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (word : PublicSourceResidualWord) :
    let tape := Fintype.card (NativeSourceTapeCells width)
    let slot := nativeSourceTapeSlice width
    let a := nativeSourceTapeSeed width (fun j => (T j).call.seed)
    let checks := (List.ofFn fun j => (T j).placedTests final (slot j)).flatten
    let stages := List.ofFn fun j => (T j).call.placed (late (j.val+1)) (slot j)
    ∀ (firstRaw : Fin first.outW.length ↪ Fin tape) (answer : Fin 9 ↪ Fin tape)
      (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape)
      (W : Layered (final+tape)) (terminal : List (Fin (final+tape) × Bool)),
      (∀ j, firstRaw j ∈ Set.range (slot cut)) →
      (∀ j, a (firstRaw j) = false) →
      (∀ j, firstRaw j ∉ Set.range answer) → (∀ j, firstRaw j ∉ Set.range secondRaw) →
      (∀ l ∈ W, ∀ g ∈ l, ∀ j, historyMixingWire g ≠ some (packetWire final tape j)) →
      (∀ msg, ((U msg).call.placed (late (cut.val+1)) (slot cut)).circuit =
        Steane.embedCircuit (sourceTapeChartPlacement chart tape)
          (nativeSourceTapeFixedRetainedWord first next msg anchor (word.circuit n axes) firstRaw answer secondRaw)) →
      let base (j : Fin (N+1)) := live j.val
      let prep := nativeSourceTapeOrderedPrefix base width (fun j => (T j).call) slot cut early a
      let tail := (stages.drop (cut.val+1)).flatMap NativeSourceRecordedStage.circuit ++ W
      let E := nativeSourceRetainedCutExperiment chart first next prep anchor axes firstRaw answer secondRaw tail (checks++terminal)
      let calls (msg : Str) := Function.update T cut (U msg)
      let steps (msg : Str) := List.ofFn fun j => ((calls msg j).call.placed (late (j.val+1)) (slot j))
      let seed (msg : Str) := nativeSourceTapeSeed width (fun j => (calls msg j).call.seed)
      let accept (x : Qubits (final+tape)) := terminal.all (fun t => x t.1 == t.2)
      E.value S κ L word q = ∑ z : RSPAttemptCipherCoins S κ L,
        let keys := S.gen κ L (List.ofFn z.1)
        let msg := tup [keys.2,S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn z.2)]
        nativeSourceCipherWeight S κ L * NativeSourceRecordedStage.terminalEvent (steps msg) (seed msg) (zeroState final) W accept := by
  intro tape slot a checks stages firstRaw answer secondRaw W terminal hRaw hBlank hAnswer hSecond hW hSelected base prep tail E calls steps seed accept
  let C (msg : Str) := nativeSourceTapeInitialize (seed msg) ++ ((steps msg).flatMap NativeSourceRecordedStage.circuit ++ W)
  calc
    _ = nativeSourceFixedCutValue S κ L q C (checks++terminal) := by
      have h := nativeSourceRetainedCutExperiment_ordered_value S κ L q base width (fun j => (T j).call) cut early
        (fun j => late j.val) chart hEarly (fun msg => (U msg).call) hSeed first next anchor axes word
        firstRaw answer secondRaw W (checks++terminal) hRaw hBlank hAnswer hSecond hW hSelected
      refine h.trans (nativeSourceFixedCutValue_congr S κ L q _ C _ fun msg => ?_)
      have hCall (j : Fin N) : (Function.update (fun j => (T j).call) cut (U msg).call) j = (calls msg j).call := by
        by_cases hj : j = cut
        · subst j
          simp only [calls,Function.update_self]
        · simp only [calls,Function.update_of_ne hj]
      simp only [C,seed,steps,hCall,slot,Fin.val_succ]
    _ = _ := nativeSourceLoggedComparator_average S κ L q live width T cut U late hLate hInput hPorts hChecks W terminal hW

end QSampVerif.HNTest.NativeLabel
