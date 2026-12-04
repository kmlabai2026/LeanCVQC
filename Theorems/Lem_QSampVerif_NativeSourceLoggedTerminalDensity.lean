import Theorems.Lem_QSampVerif_NativeSourceClockLabelDensity
import Theorems.Lem_QSampVerif_NativeSourceTerminalOrderDensity
import Theorems.Lem_QSampVerif_NativeSourcePathRecordSupport

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 6200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket IndependentEnsembleHybrid NativeMeasurement
open scoped Classical Matrix

/-- The copied terminal uses only the original local records that
remain in their allocated source slices after the last attempt. -/
theorem nativeSourceOrderedLoggedTerminal_labels_onRecords {N m p r : ℕ}
    (live : ℕ → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLoggedCall (live i.val) (live (i.val+1)) (width i))
    (chart : ∀ i, Fin (live i) ↪ Fin m)
    (hChart : ∀ i, (T i).call.input.trans (chart (i.val+1)) = chart i.val)
    (ψ : QState (live 0)) (core : Fin r ↪ Fin (live N)) :
    let tape := Fintype.card (NativeSourceTapeCells width)
    let slot := nativeSourceTapeSlice width
    let seed := nativeSourceTapeSeed width (fun i => (T i).call.seed)
    let read := nativeSourceTapeHistoryPrefix slot (fun i => (T i).label)
    ∀ (place : Fin (r+tape) ↪ Fin p) (W : Layered p) (accept : Qubits p → Bool)
      (E : List (Qubits 9) → Matrix (Qubits r) (Qubits r) ℂ)
      (finish : (List (Qubits 9) →₀ Matrix (Qubits (live N)) (Qubits (live N)) ℂ) →ₗ[ℝ] ℝ),
      (∀ log ρ, finish (Finsupp.single log ρ) = (E log * referenceMarginal core ρ).trace.re) →
      (∀ (record : Qubits tape),
        (∀ i, ∃ raw : (T i).call.Report, record ∘ slot i = (T i).call.record raw) →
        ∀ φ : QState r, (∑ y : Qubits p, if accept y then
          ‖runLayered W (Steane.onRegister place (withPacket φ record)) y‖^2 else 0) =
          (quad (E (read N record)) φ).re) →
      let late (i : ℕ) := (chart i).trans (coreWire m p)
      let stages := List.ofFn fun i => (T i).call.placed (late (i.val+1)) (slot i)
      let source := core.trans (chart N)
      let emb := (nativeSourceTerminalPlacement (source.trans (coreWire m tape)) ((coreWire r tape).trans place)).trans
        (nativeSourceTerminalOrder m tape p).toEmbedding
      let tail := nativeSourceOrderedCopiedTerminal source place W
      let θ := Steane.onRegister (late 0) ψ
      NativeSourceRecordedStage.terminalEvent stages seed θ tail (fun x => accept (x ∘ emb)) =
        finish (dependentChronologicalApply (fun k => List (Qubits 9) →₀ Matrix (Qubits (live k)) (Qubits (live k)) ℂ)
          (Finsupp.single [] (Matrix.vecMulVec ψ (star ψ))) N (fun i => (T i).labelStep)) := by
  intro tape slot seed read place W accept E finish hFinish hEffect late stages source emb tail θ
  let write (i : Fin N) (prev : List (Qubits 9)) (raw : (T i).call.Report) :=
    prev++[(T i).label ((T i).call.record raw)]
  have hRead (i : Fin N) (a : Qubits tape) (raw : (T i).call.Report) :
      read (i.val+1) (Steane.replaceBits (slot i) a ((T i).call.record raw)) = write i (read i.val a) raw :=
    NativeSourceLoggedCall.read_placed live width T chart slot
      (fun _ _ h => nativeSourceTapeSlice_off width h) i a raw
  have h := nativeSourceOrderedCalls_copiedTerminal_density_onPaths N live width (fun i => (T i).call) chart slot hChart
    read write hRead seed ψ core place W accept E finish hFinish (fun path φ =>
      hEffect _ (nativeSourceOrderedCalls_recordSupport live width (fun i => (T i).call) late slot
        (fun _ _ hij => nativeSourceTapeSlice_off width hij) seed θ path) φ)
  have hEmpty : read 0 seed = [] := by simp [read,nativeSourceTapeHistoryPrefix]
  change NativeSourceRecordedStage.terminalEvent stages seed θ tail (fun x => accept (x ∘ emb)) =
    finish (dependentChronologicalApply (fun k => List (Qubits 9) →₀ Matrix (Qubits (live k)) (Qubits (live k)) ℂ)
      (Finsupp.single (read 0 seed) (Matrix.vecMulVec ψ (star ψ))) N (fun i => (T i).labelStep)) at h
  rw [hEmpty] at h
  exact h

/-- Every guarded physical source attempt contributes the label it
actually wrote in its original slice, and the copied native terminal
reads the correct marginal after all those attempts. -/
theorem nativeSourceOrderedLoggedTerminal_labels {N m p r : ℕ}
    (live : ℕ → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLoggedCall (live i.val) (live (i.val+1)) (width i))
    (chart : ∀ i, Fin (live i) ↪ Fin m)
    (hChart : ∀ i, (T i).call.input.trans (chart (i.val+1)) = chart i.val)
    (ψ : QState (live 0)) (core : Fin r ↪ Fin (live N)) :
    let tape := Fintype.card (NativeSourceTapeCells width)
    let slot := nativeSourceTapeSlice width
    let seed := nativeSourceTapeSeed width (fun i => (T i).call.seed)
    let read := nativeSourceTapeHistoryPrefix slot (fun i => (T i).label)
    ∀ (place : Fin (r+tape) ↪ Fin p) (W : Layered p) (accept : Qubits p → Bool)
      (E : List (Qubits 9) → Matrix (Qubits r) (Qubits r) ℂ)
      (finish : (List (Qubits 9) →₀ Matrix (Qubits (live N)) (Qubits (live N)) ℂ) →ₗ[ℝ] ℝ),
      (∀ log ρ, finish (Finsupp.single log ρ) = (E log * referenceMarginal core ρ).trace.re) →
      (∀ (record : Qubits tape) (φ : QState r), (∑ y : Qubits p, if accept y then
        ‖runLayered W (Steane.onRegister place (withPacket φ record)) y‖^2 else 0) = (quad (E (read N record)) φ).re) →
      let late (i : ℕ) := (chart i).trans (coreWire m p)
      let stages := List.ofFn fun i => (T i).call.placed (late (i.val+1)) (slot i)
      let source := core.trans (chart N)
      let emb := (nativeSourceTerminalPlacement (source.trans (coreWire m tape)) ((coreWire r tape).trans place)).trans
        (nativeSourceTerminalOrder m tape p).toEmbedding
      let tail := nativeSourceOrderedCopiedTerminal source place W
      let θ := Steane.onRegister (late 0) ψ
      NativeSourceRecordedStage.terminalEvent stages seed θ tail (fun x => accept (x ∘ emb)) =
        finish (dependentChronologicalApply (fun k => List (Qubits 9) →₀ Matrix (Qubits (live k)) (Qubits (live k)) ℂ)
          (Finsupp.single [] (Matrix.vecMulVec ψ (star ψ))) N (fun i => (T i).labelStep)) := by
  intro tape slot seed read place W accept E finish hFinish hEffect
  exact nativeSourceOrderedLoggedTerminal_labels_onRecords live width T chart hChart ψ core
    place W accept E finish hFinish (fun record _ φ => hEffect record φ)

end QSampVerif.HNTest.NativeLabel
