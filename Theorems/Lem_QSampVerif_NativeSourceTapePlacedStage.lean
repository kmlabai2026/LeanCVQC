import Theorems.Lem_QSampVerif_NativeSourceTapeSlicePlacement
import Theorems.Lem_QSampVerif_NativeSourceTapeRecordPlacement

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

/-- Advance one live source chart while leaving its complete source
tape intact. The guard is read from the original physical wires, and
every future chart cell starts blank. -/
theorem nativeSourceTapeChartPlacement_guarded_run {n m size : ℕ} {R : Type*} [Fintype R]
    (data : Fin n ↪ Fin m) (C : Layered (n+size)) (a : Qubits size) (ψ : QState n)
    (guard : Qubits (n+size) → Bool) (record : R → Qubits size) (ket : R → QState n)
    (hLocal : markedHistoryFiber guard true (runLayered C (withPacket ψ a)) =
      ∑ r, withPacket (ket r) (record r)) :
    let e := sourceTapeChartPlacement data size
    markedHistoryFiber (fun x => guard (x ∘ e)) true
      (runLayered (Steane.embedCircuit e C) (withPacket (Steane.onRegister data ψ) a)) =
      ∑ r, withPacket (Steane.onRegister data (ket r)) (record r) := by
  intro e
  have hInput : withPacket (Steane.onRegister data ψ) a = Steane.onRegister e (withPacket ψ a) :=
    (sourceTapeChartPlacement_withPacket data ψ a).symm
  rw [hInput,Steane.run_onRegister]
  have hProject (u : QState (n+size)) :
      markedHistoryFiber (fun x => guard (x ∘ e)) true (Steane.onRegister e u) =
        Steane.onRegister e (markedHistoryFiber guard true u) := by
    funext x
    simp only [Steane.onRegister,markedHistoryFiber]
    by_cases h : guard (x ∘ e) = true <;> simp [h]
  rw [hProject,hLocal]
  have hSum : Steane.onRegister e (∑ r, withPacket (ket r) (record r)) =
      ∑ r, Steane.onRegister e (withPacket (ket r) (record r)) := by
    funext x
    simp only [Steane.onRegister,Finset.sum_apply]
    split <;> simp_all
  rw [hSum]
  exact Finset.sum_congr rfl (fun r _ => sourceTapeChartPlacement_withPacket data (ket r) (record r))

/-- Place the whole guarded attempt in the common source arena. The
quantum chart can grow and the attempt uses only its own tape slice.
Earlier raw histories and phase guards remain in the untouched tape. -/
theorem nativeSourceTapePlacedStage_guarded_run {n m size tape : ℕ} {R : Type*} [Fintype R]
    (data : Fin n ↪ Fin m) (destination : Fin size ↪ Fin tape)
    (C : Layered (n+size)) (a : Qubits tape) (ψ : QState n)
    (guard : Qubits (n+size) → Bool) (record : R → Qubits size) (ket : R → QState n)
    (hLocal : markedHistoryFiber guard true (runLayered C (withPacket ψ (a ∘ destination))) =
      ∑ r, withPacket (ket r) (record r)) :
    let chart := sourceTapeChartPlacement data size
    let slice := nativeSourceTapeSlicePlacement m destination
    let G := Steane.embedCircuit slice (Steane.embedCircuit chart C)
    markedHistoryFiber (fun x => guard ((x ∘ slice) ∘ chart)) true
      (runLayered G (withPacket (Steane.onRegister data ψ) a)) =
      ∑ r, withPacket (Steane.onRegister data (ket r)) (Steane.replaceBits destination a (record r)) := by
  intro chart slice G
  apply nativeSourceTapeSlicePlacement_guarded_run destination (Steane.embedCircuit chart C) a (Steane.onRegister data ψ)
    record (fun r => Steane.onRegister data (ket r)) (fun x => guard (x ∘ chart))
  exact nativeSourceTapeChartPlacement_guarded_run data C (a ∘ destination) ψ guard record ket hLocal

/-- Putting a stage on its physical local chart and tape does not
create any new mixing target on another stage's tape slice. -/
theorem nativeSourceTapePlacedStage_preserves_unallocated {n m size tape : ℕ}
    (data : Fin n ↪ Fin m) (destination : Fin size ↪ Fin tape)
    (C : Layered (n+size)) (j : Fin tape) (hj : j ∉ Set.range destination) :
    let chart := sourceTapeChartPlacement data size
    let slice := nativeSourceTapeSlicePlacement m destination
    ∀ l ∈ Steane.embedCircuit slice (Steane.embedCircuit chart C),
      ∀ g ∈ l, historyMixingWire g ≠ some (packetWire m tape j) := by
  intro chart slice l hl g hg h
  exact nativeSourceTapeSlicePlacement_packet_off destination j hj
    (embeddedSuffix_mixing_mem slice (Steane.embedCircuit chart C) l hl g hg _ h)

end QSampVerif.HNTest.NativeLabel
