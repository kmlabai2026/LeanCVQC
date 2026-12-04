import Theorems.Lem_QSampVerif_NativeSourceTapeSlicePlacement
import Theorems.Lem_QSampVerif_NativeSourceTerminalOrder

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

/-- Placing a protected source record in the terminal tape initializes
only the extra Bell and verifier work cells to zero. -/
theorem nativeSourceTapeSlicePlacement_initial {n size tape : ℕ} (slot : Fin size ↪ Fin tape)
    (record : Qubits size) (ψ : QState n) :
    Steane.onRegister (nativeSourceTapeSlicePlacement n slot) (withPacket ψ record) =
      withPacket ψ (Steane.replaceBits slot (fun _ => false) record) := by
  let place := nativeSourceTapeSlicePlacement n slot
  funext x
  have hCore : (x ∘ place) ∘ coreWire n size = x ∘ coreWire n tape :=
    funext fun j => congrArg x (nativeSourceTapeSlicePlacement_core slot j)
  have hRecord : (x ∘ place) ∘ packetWire n size = (x ∘ packetWire n tape) ∘ slot :=
    funext fun j => congrArg x (nativeSourceTapeSlicePlacement_packet slot j)
  have hOutside : Steane.outsideZero place x ↔ ∀ j, j ∉ Set.range slot → x (packetWire n tape j) = false := by
    constructor
    · intro h j hj
      exact h _ (nativeSourceTapeSlicePlacement_packet_off slot j hj)
    · intro h j hj
      revert hj
      refine Fin.addCases ?_ ?_ j
      · intro i hi
        exact (hi ⟨coreWire n size i,nativeSourceTapeSlicePlacement_core slot i⟩).elim
      · intro i hi
        apply h i
        rintro ⟨k,hk⟩
        exact hi ⟨packetWire n size k,(nativeSourceTapeSlicePlacement_packet slot k).trans (congrArg (packetWire n tape) hk)⟩
  have hTape : x ∘ packetWire n tape = Steane.replaceBits slot (fun _ => false) record ↔
      ((x ∘ packetWire n tape) ∘ slot = record ∧ Steane.outsideZero place x) := by
    constructor
    · intro h
      refine ⟨funext fun j => (congrFun h (slot j)).trans (Steane.replaceBits_inside slot _ record j),?_⟩
      apply hOutside.mpr
      intro j hj
      exact (congrFun h j).trans (Steane.replaceBits_outside slot _ record j hj)
    · rintro ⟨h,hOff⟩
      funext j
      by_cases hj : j ∈ Set.range slot
      · obtain ⟨i,rfl⟩ := hj
        exact (congrFun h i).trans (Steane.replaceBits_inside slot _ record i).symm
      · exact (hOutside.mp hOff j hj).trans (Steane.replaceBits_outside slot (fun _ => false) record j hj).symm
  change Steane.onRegister place (withPacket ψ record) x =
    withPacket ψ (Steane.replaceBits slot (fun _ => false) record) x
  simp only [Steane.onRegister,withPacket,hCore,hRecord,hTape]
  by_cases h : Steane.outsideZero place x <;> simp only [h,if_true,if_false,and_true,and_false]

/-- The Bell circuit and the copied post-Bell continuation share
the same initialized source record and original prover core. -/
theorem nativeSourceBellTerminal_initial {n size tape p : ℕ} (slot : Fin size ↪ Fin tape)
    (record : Qubits size) (ψ : QState n) :
    let entry := (nativeSourceTapeSlicePlacement n slot).trans (sourceTapeChartPlacement (coreWire n p) tape)
    Steane.onRegister entry (withPacket ψ record) =
      withPacket (Steane.onRegister (coreWire n p) ψ) (Steane.replaceBits slot (fun _ => false) record) := by
  intro entry
  rw [← Steane.onRegister_comp,nativeSourceTapeSlicePlacement_initial,sourceTapeChartPlacement_withPacket]

end QSampVerif.HNTest.NativeLabel
