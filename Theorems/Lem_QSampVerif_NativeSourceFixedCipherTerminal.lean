import Theorems.Lem_QSampVerif_NativeSourceLoggedTerminalDensity
import Theorems.Lem_QSampVerif_NativeSourceLoggedComparator

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeMeasurement IndependentEnsembleHybrid
open scoped Classical Matrix

/-- For a fixed selected ciphertext the grouped terminal needs to
match only the raw records produced by the corresponding local calls. -/
theorem nativeSourceFixedCipherTerminal_labels_onRecords {N m p r : ℕ} (S : QFHEScheme) (κ L : ℕ) (q : Question 9)
    (live : ℕ → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLoggedCall (live i.val) (live (i.val+1)) (width i))
    (cut : Fin N) (U : Str → NativeSourceLoggedCall (live cut.val) (live (cut.val+1)) (width cut))
    (chart : ∀ i, Fin (live i) ↪ Fin m)
    (hChart : ∀ i, (T i).call.input.trans (chart (i.val+1)) = chart i.val)
    (hInput : ∀ msg, (U msg).call.input = (T cut).call.input)
    (hPorts : ∀ msg, (U msg).ports = (T cut).ports) (hTests : ∀ msg, (U msg).tests = (T cut).tests)
    (core : Fin r ↪ Fin (live N)) :
    let tape := Fintype.card (NativeSourceTapeCells width)
    let slot := nativeSourceTapeSlice width
    let read := nativeSourceTapeHistoryPrefix slot (fun i => (T i).label)
    let calls (msg : Str) := Function.update T cut (U msg)
    ∀ (place : Fin (r+tape) ↪ Fin p) (W : Layered p) (terminal : List (Fin p × Bool))
      (E : List (Qubits 9) → Matrix (Qubits r) (Qubits r) ℂ)
      (finish : (List (Qubits 9) →₀ Matrix (Qubits (live N)) (Qubits (live N)) ℂ) →ₗ[ℝ] ℝ),
      (∀ log ρ, finish (Finsupp.single log ρ) = (E log * referenceMarginal core ρ).trace.re) →
      (∀ (msg : Str) (record : Qubits tape),
        (∀ i, ∃ raw : (calls msg i).call.Report, record ∘ slot i = (calls msg i).call.record raw) →
        ∀ φ : QState r, (∑ y : Qubits p, if terminal.all (fun t => y t.1 == t.2) then
          ‖runLayered W (Steane.onRegister place (withPacket φ record)) y‖^2 else 0) =
          (quad (E (read N record)) φ).re) →
      let late (i : ℕ) := (chart i).trans (coreWire m p)
      let source := core.trans (chart N)
      let e := (nativeSourceTerminalPlacement (source.trans (coreWire m tape)) ((coreWire r tape).trans place)).trans
        (nativeSourceTerminalOrder m tape p).toEmbedding
      let tail := nativeSourceOrderedCopiedTerminal source place W
      let checks := (List.ofFn fun i => (T i).placedTests (m+p) (slot i)).flatten ++ terminal.map (fun t => (e t.1,t.2))
      let stages (msg : Str) := List.ofFn fun i => (calls msg i).call.placed (late (i.val+1)) (slot i)
      let seed (msg : Str) := nativeSourceTapeSeed width (fun i => (calls msg i).call.seed)
      let C (msg : Str) := nativeSourceTapeInitialize (seed msg) ++ ((stages msg).flatMap NativeSourceRecordedStage.circuit ++ tail)
      nativeSourceFixedCutValue S κ L q C checks =
        ∑ a : RSPAttemptCipherCoins S κ L,
          let keys := S.gen κ L (List.ofFn a.1)
          let msg := tup [keys.2,S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn a.2)]
          nativeSourceCipherWeight S κ L * finish (
            dependentChronologicalApply (fun k => List (Qubits 9) →₀ Matrix (Qubits (live k)) (Qubits (live k)) ℂ)
              (Finsupp.single [] (Matrix.vecMulVec (zeroState (live 0)) (star (zeroState (live 0))))) N
              (fun i => (calls msg i).labelStep)) := by
  intro tape slot read calls place W terminal E finish hFinish hEffect late source e tail checks stages seed C
  let accept (y : Qubits p) := terminal.all (fun t => y t.1 == t.2)
  let flags := terminal.map fun t => (e t.1,t.2)
  have hLate (i : Fin N) : (T i).call.input.trans (late (i.val+1)) = late i.val := by
    apply Function.Embedding.ext
    intro j
    exact congrArg (fun f : Fin (live i.val) ↪ Fin m => coreWire m p (f j)) (hChart i)
  have hTape := nativeSourceOrderedCopiedTerminal_preserves source place W
  have h := nativeSourceLoggedComparator_average S κ L q live width T cut U late hLate hInput hPorts hTests tail flags hTape
  refine h.trans (Finset.sum_congr rfl fun a _ => ?_)
  let keys := S.gen κ L (List.ofFn a.1)
  let msg := tup [keys.2,S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn a.2)]
  apply congrArg (fun z => nativeSourceCipherWeight S κ L * z)
  have hAt (i : Fin N) : (calls msg i).call.input.trans (chart (i.val+1)) = chart i.val := by
    by_cases hi : i = cut
    · subst i
      simpa only [calls,Function.update_self,hInput] using hChart cut
    · simpa only [calls,Function.update_of_ne hi] using hChart i
  have hSame := (NativeSourceLoggedCall.update_preserves_terminal (m := m) live width T cut (U msg) slot
    (hPorts msg) (hTests msg)).1
  have hReader (record : Qubits tape) :
      nativeSourceTapeHistoryPrefix slot (fun i => (calls msg i).label) N record = read N record := by
    have hLabel : (fun i => (calls msg i).label) = fun i => (T i).label := by
      funext i a
      change a ∘ (calls msg i).ports = a ∘ (T i).ports
      exact congrArg (fun ports => a ∘ ports) (hSame i)
    rw [hLabel]
  have hEnding := nativeSourceOrderedLoggedTerminal_labels_onRecords live width (calls msg) chart hAt (zeroState (live 0)) core
    place W accept E finish hFinish (fun record hRecord ψ => by
      rw [hReader record]
      exact hEffect msg record hRecord ψ)
  dsimp only at hEnding
  rw [Steane.onRegister_zero] at hEnding
  change NativeSourceRecordedStage.terminalEvent (stages msg) (seed msg) (zeroState (m+p)) tail
    (fun x => flags.all (fun t => x t.1 == t.2)) =
      finish (dependentChronologicalApply
        (fun k => List (Qubits 9) →₀ Matrix (Qubits (live k)) (Qubits (live k)) ℂ)
        (Finsupp.single [] (Matrix.vecMulVec (zeroState (live 0)) (star (zeroState (live 0))))) N
        (fun i => (calls msg i).labelStep))
  have hFlags : (fun x : Qubits (m+p+tape) => flags.all (fun t => x t.1 == t.2)) =
      fun x => accept (x ∘ e) := by
    funext x
    simp only [flags,accept,List.all_map,Function.comp_apply]
    rfl
  rw [hFlags]
  exact hEnding

/-- The selected ciphertext changes exactly its original local
response. The same complete native terminal then evaluates the
original grouped label effect on every such fixed-cipher run. -/
theorem nativeSourceFixedCipherTerminal_labels {N m p r : ℕ} (S : QFHEScheme) (κ L : ℕ) (q : Question 9)
    (live : ℕ → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLoggedCall (live i.val) (live (i.val+1)) (width i))
    (cut : Fin N) (U : Str → NativeSourceLoggedCall (live cut.val) (live (cut.val+1)) (width cut))
    (chart : ∀ i, Fin (live i) ↪ Fin m)
    (hChart : ∀ i, (T i).call.input.trans (chart (i.val+1)) = chart i.val)
    (hInput : ∀ msg, (U msg).call.input = (T cut).call.input)
    (hPorts : ∀ msg, (U msg).ports = (T cut).ports) (hTests : ∀ msg, (U msg).tests = (T cut).tests)
    (core : Fin r ↪ Fin (live N)) :
    let tape := Fintype.card (NativeSourceTapeCells width)
    let slot := nativeSourceTapeSlice width
    let read := nativeSourceTapeHistoryPrefix slot (fun i => (T i).label)
    ∀ (place : Fin (r+tape) ↪ Fin p) (W : Layered p) (terminal : List (Fin p × Bool))
      (E : List (Qubits 9) → Matrix (Qubits r) (Qubits r) ℂ)
      (finish : (List (Qubits 9) →₀ Matrix (Qubits (live N)) (Qubits (live N)) ℂ) →ₗ[ℝ] ℝ),
      (∀ log ρ, finish (Finsupp.single log ρ) = (E log * referenceMarginal core ρ).trace.re) →
      (∀ (record : Qubits tape) (φ : QState r), (∑ y : Qubits p, if terminal.all (fun t => y t.1 == t.2) then
        ‖runLayered W (Steane.onRegister place (withPacket φ record)) y‖^2 else 0) = (quad (E (read N record)) φ).re) →
      let late (i : ℕ) := (chart i).trans (coreWire m p)
      let source := core.trans (chart N)
      let e := (nativeSourceTerminalPlacement (source.trans (coreWire m tape)) ((coreWire r tape).trans place)).trans
        (nativeSourceTerminalOrder m tape p).toEmbedding
      let tail := nativeSourceOrderedCopiedTerminal source place W
      let checks := (List.ofFn fun i => (T i).placedTests (m+p) (slot i)).flatten ++ terminal.map (fun t => (e t.1,t.2))
      let calls (msg : Str) := Function.update T cut (U msg)
      let stages (msg : Str) := List.ofFn fun i => (calls msg i).call.placed (late (i.val+1)) (slot i)
      let seed (msg : Str) := nativeSourceTapeSeed width (fun i => (calls msg i).call.seed)
      let C (msg : Str) := nativeSourceTapeInitialize (seed msg) ++ ((stages msg).flatMap NativeSourceRecordedStage.circuit ++ tail)
      nativeSourceFixedCutValue S κ L q C checks =
        ∑ a : RSPAttemptCipherCoins S κ L,
          let keys := S.gen κ L (List.ofFn a.1)
          let msg := tup [keys.2,S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn a.2)]
          nativeSourceCipherWeight S κ L * finish (
            dependentChronologicalApply (fun k => List (Qubits 9) →₀ Matrix (Qubits (live k)) (Qubits (live k)) ℂ)
              (Finsupp.single [] (Matrix.vecMulVec (zeroState (live 0)) (star (zeroState (live 0))))) N
              (fun i => (calls msg i).labelStep)) := by
  intro tape slot read place W terminal E finish hFinish hEffect
  exact nativeSourceFixedCipherTerminal_labels_onRecords S κ L q live width T cut U chart hChart
    hInput hPorts hTests core place W terminal E finish hFinish (fun _ record _ φ => hEffect record φ)

end QSampVerif.HNTest.NativeLabel
