import Theorems.Lem_QSampVerif_NativeSourceChallengeSlot
import Theorems.Lem_QSampVerif_NativeSourceSelectedWordDyad
import Theorems.Lem_QSampVerif_NativeSourceCutBudget

set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 9500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript NativeMeasurement IndependentEnsembleHybrid
open scoped Classical Matrix

/-- A common polynomial for the real clock, gated terminal, and the
native IND-CPA challenge compiler. -/
noncomputable def nativeSourceClockChallengeBudget : Polynomial ℕ :=
  Classical.choose nativeSourceRetainedCut_budget_polynomial

/-- Install one selected ciphertext in the original growing schedule.
All signed words share the exact prefix, later attempts and genuinely
guarded terminal. The native test and the normalized fixed-cipher
chronology then give the same weighted output. -/
theorem nativeSourceClockChallengeExperiment_exact {n coreWidth endWidth : ℕ}
    (S : QFHEScheme) (κ L : ℕ) (windows : RSPKeepWindows)
    (width : Fin windows.tagged.length → ℕ)
    (T : ∀ j : Fin windows.tagged.length,
      NativeSourceLoggedCall (nativeSourceWidth n (nativeSourceAttemptRank windows j.val))
        (nativeSourceWidth n (nativeSourceAttemptRank windows (j.val+1))) (width j))
    (cut : Fin windows.tagged.length) (hTag : (windows.tagged.get cut).2 = true)
    (first next : RoundStep (nativeSourceWidth n (nativeSourceAttemptRank windows cut.val)))
    (anchor : Fin 9) (axes : SourceAxisRequest) (work : ℕ)
    (core : Fin coreWidth ↪ Fin (nativeSourceWidth n (nativeSourceAttemptRank windows windows.tagged.length))) :
    let N := windows.tagged.length
    let m := nativeSourceWidth n windows.before.length
    let rank := nativeSourceAttemptRank windows
    let live (j : ℕ) := nativeSourceWidth n (rank j)
    let grown := live cut.val
    let charts := nativeSourceAttemptChart n windows
    let e : regularTagWidth grown = live (cut.val+1) := by
      have hRank : nativeSourceAttemptRank windows cut.val+1 = nativeSourceAttemptRank windows (cut.val+1) := by
        rw [nativeSourceAttemptRank_succ,hTag]
        rfl
      exact congrArg (nativeSourceWidth n) hRank
    let tape := Fintype.card (NativeSourceTapeCells width)
    let slot := nativeSourceTapeSlice width
    let read := nativeSourceTapeHistoryPrefix slot (fun i => (T i).label)
    ∀ (hWidth : nativeSourceAttemptTapeWidth first.outW.length (reentryResponseStep next anchor []).outW.length work = width cut)
      (place : Fin (coreWidth+tape) ↪ Fin endWidth) (W : Layered endWidth) (passed : List (Fin endWidth × Bool))
      (E : List (Qubits 9) → Matrix (Qubits coreWidth) (Qubits coreWidth) ℂ)
      (finish : (List (Qubits 9) →₀ Matrix (Qubits (live N)) (Qubits (live N)) ℂ) →ₗ[ℝ] ℝ),
      let U (word : PublicSourceResidualWord) (msg : Str) :=
        nativeSourceSelectedClockCall first next msg anchor (word.circuit grown axes) work e hWidth
      let calls (word : PublicSourceResidualWord) (msg : Str) := Function.update T cut (U word msg)
      (∀ j, (T j).call.input.trans (charts (j.val+1)) = charts j.val) →
      T cut = nativeSourceSelectedClockCall first next [] anchor [] work e hWidth →
      (∀ log ρ, finish (Finsupp.single log ρ) = (E log * referenceMarginal core ρ).trace.re) →
      (∀ (word : PublicSourceResidualWord) (msg : Str) (record : Qubits tape),
        (∀ i, ∃ raw : (calls word msg i).call.Report, record ∘ slot i = (calls word msg i).call.record raw) →
        ∀ φ : QState coreWidth, (∑ y : Qubits endWidth, if passed.all (fun t => y t.1 == t.2) then
          ‖runLayered W (Steane.onRegister place (withPacket φ record)) y‖^2 else 0) = (quad (E (read N record)) φ).re) →
      ∃ experiment : NativeSourceGuardedExperiment,
        (∀ K C budget : ℕ,
          (∀ j, numInstr (T j).call.circuit ≤ budget) → N ≤ budget → m+endWidth+tape ≤ budget →
          (∑ i, (T i).tests.length)+passed.length ≤ budget →
          first.inW.length+numInstr first.circ+first.outW.length ≤ budget →
          numInstr (nativeMarkedExtraction next anchor)+regularTagWidth grown+
            numInstr (reentryResponseStep next anchor []).circ+(reentryResponseStep next anchor []).outW.length ≤ budget →
          tape+numInstr W ≤ budget → K ≤ budget → C ≤ budget →
          ∀ word, experiment.cost K C word ≤ nativeSourceClockChallengeBudget.eval budget) ∧
        ∀ (word : PublicSourceResidualWord) (q : Question 9),
          experiment.value S κ L word q =
            ∑ cipher : RSPAttemptCipherCoins S κ L, nativeSourceCipherWeight S κ L * finish (
              dependentChronologicalApply (fun k => List (Qubits 9) →₀ Matrix (Qubits (live k)) (Qubits (live k)) ℂ)
                (Finsupp.single [] (Matrix.vecMulVec (zeroState (live 0)) (star (zeroState (live 0))))) N
                (fun i => (calls word (nativeSourceSelectedMessage S κ L q cipher) i).labelStep)) := by
  intro N m rank live grown charts e tape slot read hWidth place W passed E finish U calls hCharts hBase hFinish hEffect
  let early (j : Fin cut.val) := nativeSourceAttemptChartTo n windows (j.val+1) cut.val j.isLt
  let chart := (finCongr e).toEmbedding.trans (charts (cut.val+1))
  let main := chart.trans (coreWire m endWidth)
  let put := ((finCongr hWidth).toEmbedding.trans (slot cut))
  let raw := (nativeSourceAttemptFirstRaw first.outW.length (reentryResponseStep next anchor []).outW.length work).trans put
  let answer := (nativeSourceAttemptAnswer first.outW.length (reentryResponseStep next anchor []).outW.length work).trans put
  let second := (nativeSourceAttemptSecondRaw first.outW.length (reentryResponseStep next anchor []).outW.length work).trans put
  let source := core.trans (charts N)
  let endCircuit := nativeSourceOrderedCopiedTerminal source place W
  let marked := (nativeSourceTerminalPlacement (source.trans (coreWire m tape)) ((coreWire coreWidth tape).trans place)).trans
    (nativeSourceTerminalOrder m tape endWidth).toEmbedding
  let tests := (List.ofFn fun j => (T j).placedTests (m+endWidth) (slot j)).flatten ++ passed.map (fun t => (marked t.1,t.2))
  let stages := List.ofFn fun j => (T j).call.placed ((charts (j.val+1)).trans (coreWire m endWidth)) (slot j)
  let a := nativeSourceTapeSeed width (fun j => (T j).call.seed)
  let prep := nativeSourceTapeOrderedPrefix (fun j : Fin (N+1) => live j.val) width (fun j => (T j).call) slot cut early a
  let tail := (stages.drop (cut.val+1)).flatMap NativeSourceRecordedStage.circuit ++ endCircuit
  refine ⟨nativeSourceRetainedCutExperiment main first next prep anchor axes raw answer second tail tests,?_,?_⟩
  · intro K C budget hLocal hCount hArena hChecks hFirst hNext hEnd hK hC word
    have hCheckCount : tests.length ≤ budget := by
      simpa only [tests,List.length_append,List.length_map,List.length_flatten,List.map_ofFn,List.sum_ofFn,
        NativeSourceLoggedCall.placedTests,Function.comp_def] using hChecks
    have hEndCount : numInstr endCircuit ≤ budget :=
      (nativeSourceOrderedCopiedTerminal_size source place W).trans hEnd
    exact Classical.choose_spec nativeSourceRetainedCut_budget_polynomial
      (fun j : Fin (N+1) => live j.val) width (fun j => (T j).call) slot cut early
      (fun j => (charts j.val).trans (coreWire m endWidth)) main a first next anchor axes raw answer second
      endCircuit tests K C budget word hLocal hCount hArena hCheckCount hFirst hNext hEndCount hK hC
  · intro word q
    have hEarly (j : Fin cut.val) :
        (early j).trans ((regularTagInputWire grown).trans chart) = charts (j.val+1) :=
      nativeSourceAttemptCut_prefix_chart n windows cut hTag (j.val+1) j.isLt
    have hStatic (msg : Str) : (U word msg).call.seed = (T cut).call.seed ∧ (U word msg).call.input = (T cut).call.input ∧
        (U word msg).ports = (T cut).ports ∧ (U word msg).tests = (T cut).tests := by
      rw [hBase]
      exact nativeSourceSelectedClockCall_static first next msg [] anchor (word.circuit grown axes) [] work e hWidth
    have hSeed : (T cut).call.seed ∘ (finCongr hWidth).toEmbedding =
        nativeSourceAttemptSeed first.outW.length (reentryResponseStep next anchor []).outW.length work := by
      rw [hBase]
      exact nativeSourceSelectedClockCall_seed first next [] anchor [] work e hWidth
    obtain ⟨hRaw,hBlank,hAnswer,hSecond⟩ :=
      nativeSourceChallengeSlot_ready width cut first next anchor work (fun j => (T j).call.seed) hWidth hSeed
    have hPlaced (msg : Str) :
        ((U word msg).call.placed ((charts (cut.val+1)).trans (coreWire m endWidth)) (slot cut)).circuit =
          Steane.embedCircuit (sourceTapeChartPlacement main tape)
            (nativeSourceTapeFixedRetainedWord first next msg anchor (word.circuit grown axes) raw answer second) :=
      nativeSourceSelectedClockCall_placed first next msg anchor (word.circuit grown axes) work e hWidth
        ((charts (cut.val+1)).trans (coreWire m endWidth)) (slot cut)
    exact nativeSourceRetainedGroupedCut_labels_onRecords S κ L q live width T cut (U word) charts hCharts
      early chart hEarly (fun msg => (hStatic msg).1) (fun msg => (hStatic msg).2.1)
      (fun msg => (hStatic msg).2.2.1) (fun msg => (hStatic msg).2.2.2) first next anchor axes word core
      raw answer second place W passed E finish hFinish (hEffect word) hRaw hBlank hAnswer hSecond hPlaced

end QSampVerif.HNTest.NativeLabel
