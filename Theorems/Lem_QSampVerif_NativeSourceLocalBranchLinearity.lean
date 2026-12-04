import Theorems.Lem_QSampVerif_NativeSourceTapeOrderedPlacement

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace QSampVerif.HNTest.NativeLabel.NativeSourceLocalCall

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

variable {before after tape : ℕ}

/-- The exact raw branch is the live amplitude on its own protected
tape fiber of the unchanged physical circuit. -/
theorem ket_apply (T : NativeSourceLocalCall before after tape) (r : T.Report) (ψ : QState before)
    (x : Qubits after) :
    let y : Qubits (after+tape) := Fin.addCases x (T.record r)
    T.ket r ψ x = markedHistoryFiber (fun u => T.guard (u ∘ packetWire after tape)) true
      (runLayered T.circuit (withPacket (Steane.onRegister T.input ψ) T.seed)) y := by
  intro y
  let _ := T.finiteReport
  have hData : y ∘ coreWire after tape = x := by
    funext i
    change Fin.addCases (motive := fun _ => Bool) x (T.record r) (Fin.castAdd tape i) = x i
    exact Fin.addCases_left i
  have hTape : y ∘ packetWire after tape = T.record r := by
    funext i
    change Fin.addCases (motive := fun _ => Bool) x (T.record r) (Fin.natAdd after i) = T.record r i
    exact Fin.addCases_right i
  rw [T.replay ψ,Finset.sum_apply,Finset.sum_eq_single r]
  · simp only [withPacket,hTape,hData,if_true]
  · intro s _ hs
    have hRecord : T.record r ≠ T.record s := fun h => hs (T.distinct h).symm
    simp only [withPacket,hTape,if_neg hRecord]
  · simp

private theorem run_input_smul (input : Fin before ↪ Fin after) (a : Qubits tape) (c : ℂ) (ψ : QState before) :
    withPacket (Steane.onRegister input (c • ψ)) a = c • withPacket (Steane.onRegister input ψ) a := by
  funext x
  by_cases h : x ∘ packetWire after tape = a
  · by_cases hClean : Steane.outsideZero input (x ∘ coreWire after tape) <;>
      simp [withPacket,Steane.onRegister,h,hClean]
  · simp [withPacket,h]

/-- Private coin amplitudes can move through any later physical
source call on the same raw branch. The independent coefficients can
therefore move to the final Born weight after all raw paths are summed. -/
theorem ket_smul (T : NativeSourceLocalCall before after tape) (r : T.Report) (c : ℂ) (ψ : QState before) :
    T.ket r (c • ψ) = c • T.ket r ψ := by
  funext x
  rw [Pi.smul_apply,T.ket_apply r (c • ψ) x,T.ket_apply r ψ x,run_input_smul,Steane.runLayered_smul]
  simp only [markedHistoryFiber,Pi.smul_apply,smul_eq_mul]
  split <;> simp

/-- Embedding on the original larger chart preserves scalar linearity
even while earlier protected reply cells are being kept. -/
theorem placed_state_smul {m history : ℕ} (T : NativeSourceLocalCall before after tape)
    (chart : Fin after ↪ Fin m) (slot : Fin tape ↪ Fin history)
    (a : Qubits history) (r : T.Report) (c : ℂ) (ψ : QState m) :
    (T.placed chart slot).state a r (c • ψ) = c • (T.placed chart slot).state a r ψ := by
  let read (φ : QState m) (b : Qubits before) :=
    φ (Steane.replaceBits (T.input.trans chart) (fun _ => false) b)
  change Steane.onRegister chart (T.ket r (read (c • ψ))) = c • Steane.onRegister chart (T.ket r (read ψ))
  rw [show read (c • ψ) = c • read ψ from rfl,T.ket_smul]
  funext x
  by_cases h : Steane.outsideZero chart x <;> simp [Steane.onRegister,h]

end QSampVerif.HNTest.NativeLabel.NativeSourceLocalCall
