import Theorems.Lem_QSampVerif_HNNativeRetainedDefectFlag
import Theorems.Lem_QSampVerif_NativeControlledWord

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativeControlledGates
open scoped Classical

private theorem embedCircuit_flatten {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) :
    (Steane.embedCircuit e c).flatten = c.flatten.map (Steane.embedInstr e) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    simp [Steane.embedCircuit, List.flatten_cons, List.map_append]

/-- Apply the complete G/B instrument only at an active marked position.
The active bit is an immutable control outside the instrument's data. -/
def controlledRetainedDefectCircuit {n m : ℕ} (C : ControlledWordLayout (regularTagWidth n) m)
    (axes : Fin 9 → Axis) (v : Qubits 9) : Layered m :=
  C.circuit (defectCircuit (retainedDefectLayout n v) axes).flatten

theorem controlledRetainedDefectCircuit_apply {n m : ℕ}
    (C : ControlledWordLayout (regularTagWidth n) m) (axes : Fin 9 → Axis) (v : Qubits 9)
    (ψ : QState m) (x : Qubits m) (hScratch : x C.scratch = false) :
    runLayered (controlledRetainedDefectCircuit C axes v) ψ x =
      if x C.control then runLayered (Steane.embedCircuit C.data
        (defectCircuit (retainedDefectLayout n v) axes)) ψ x else ψ x := by
  rw [controlledRetainedDefectCircuit, ControlledWordLayout.run _ _ _ _ hScratch,
    runLayered_eq_runLayer_flatten, embedCircuit_flatten]

theorem controlledRetainedDefectCircuit_valid {n m : ℕ} (C : ControlledWordLayout (regularTagWidth n) m)
    (axes : Fin 9 → Axis) (v : Qubits 9) :
    ∀ l ∈ controlledRetainedDefectCircuit C axes v, LayerOk l := C.circuit_valid _

theorem controlledRetainedDefectCircuit_numInstr_le {n m : ℕ} (C : ControlledWordLayout (regularTagWidth n) m)
    (axes : Fin 9 → Axis) (v : Qubits 9) :
    numInstr (controlledRetainedDefectCircuit C axes v) ≤ 75 * 96066 := by
  apply (C.circuit_numInstr_le _).trans
  apply Nat.mul_le_mul_left
  simpa only [numInstr, List.length_flatten] using retainedDefectCircuit_numInstr_le n axes v

set_option maxHeartbeats 400000 in
/-- On each spectator fiber, active marks have the exact complete G/B
Kraus projections. An inactive mark acts as identity and its fresh outcome
bit remains clean. -/
theorem controlledRetainedDefectCircuit_slice {n m : ℕ} (C : ControlledWordLayout (regularTagWidth n) m)
    (axes : Fin 9 → Axis) (v : Qubits 9) (ψ : QState m) (x : Qubits m)
    (hScratch : x C.scratch = false)
    (hClean : ∀ (y : Qubits (regularTagWidth n)) j,
      y (cleanWire (n + 1) regularTagCount j) = true → ψ (Steane.replaceBits C.data x y) = 0)
    (b : Bool) :
    let flag := retainedDefectWire n
    let y := x ∘ C.data
    let φ : QState (regularTagWidth n) := fun z => ψ (Steane.replaceBits C.data x z)
    let good := applySiteEffects (retainedDefectLayout n v).rotation axes v φ (List.finRange 9)
    runLayered (controlledRetainedDefectCircuit C axes v) ψ (Function.update x (C.data flag) b) =
      if x C.control then (if b then good else φ - good) (Function.update y flag false)
      else if b then 0 else φ (Function.update y flag false) := by
  let flag := retainedDefectWire n
  let y := x ∘ C.data
  let z := Function.update x (C.data flag) b
  let φ : QState (regularTagWidth n) := fun a => ψ (Steane.replaceBits C.data x a)
  let good := applySiteEffects (retainedDefectLayout n v).rotation axes v φ (List.finRange 9)
  have hCtrl : z C.control = x C.control := Function.update_of_ne (C.controlOffData flag) b x
  have hS : z C.scratch = false := (Function.update_of_ne (C.scratchOffData flag) b x).trans hScratch
  have hRead : z ∘ C.data = Function.update y flag b := by
    funext j
    by_cases h : j = flag
    · subst j
      exact (Function.update_self (C.data flag) b x).trans (Function.update_self flag b y).symm
    · exact (Function.update_of_ne (fun he => h (C.data.injective he)) b x).trans
        (Function.update_of_ne h b y).symm
  have hFiber : (fun a => ψ (Steane.replaceBits C.data z a)) = φ := by
    funext a
    apply congrArg ψ
    funext j
    by_cases h : j ∈ Set.range C.data
    · obtain ⟨i, rfl⟩ := h
      rw [Steane.replaceBits_inside, Steane.replaceBits_inside]
    · rw [Steane.replaceBits_outside _ _ _ _ h, Steane.replaceBits_outside _ _ _ _ h]
      exact Function.update_of_ne (fun he => h ⟨flag, he.symm⟩) b x
  have hReplace : Steane.replaceBits C.data x (z ∘ C.data) = z := by
    funext j
    by_cases h : j ∈ Set.range C.data
    · obtain ⟨i, rfl⟩ := h
      exact Steane.replaceBits_inside _ _ _ i
    · exact (Steane.replaceBits_outside _ _ _ _ h).trans
        (Function.update_of_ne (fun he => h ⟨flag, he.symm⟩) b x).symm
  change runLayered (controlledRetainedDefectCircuit C axes v) ψ z =
    if x C.control then (if b then good else φ - good) (Function.update y flag false)
    else if b then 0 else φ (Function.update y flag false)
  rw [controlledRetainedDefectCircuit_apply C axes v ψ z hS, hCtrl]
  apply if_congr Iff.rfl ?_ ?_
  · rw [Steane.runEmbedded_apply, hFiber, hRead]
    exact retainedDefectCircuit_slice axes v φ hClean b y
  · have hCompletion : ψ z = φ (Function.update y flag b) := by
      rw [← hRead]
      exact (congrArg ψ hReplace).symm
    apply hCompletion.trans
    cases b
    · rfl
    · exact hClean (Function.update y flag true) 1 (Function.update_self flag true y)

end QSampVerif.HNTest.NativeLabel
