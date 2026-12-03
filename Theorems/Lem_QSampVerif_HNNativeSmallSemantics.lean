import Theorems.Lem_QSampVerif_HNNativeObservables
import Theorems.Lem_QSampVerif_NativeResponse

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity

noncomputable section

def parityAction (p : ParityLabel 9) (ψ : QState observableWidth) : QState observableWidth :=
  runLayer ((parityWord p).map (Steane.embedInstr sourceData)) ψ

private theorem data_off_flag (i : Fin 9) : sourceData i ≠ conjugationWire :=
  (conjugationControl.controlOffData i).symm

private theorem data_off_scratch (i : Fin 9) : sourceData i ≠ conjugationScratch :=
  (conjugationControl.scratchOffData i).symm

private theorem flag_off_scratch : conjugationWire ≠ conjugationScratch := conjugationControl.distinct

private theorem x_square (ψ : QState observableWidth) (x : Qubits observableWidth) :
    (Instr.x conjugationWire).apply ((Instr.x conjugationWire).apply ψ) x = ψ x := by
  rw [x_apply_update, x_apply_update, Function.update_self, Bool.not_not, Function.update_idem,
    Function.update_eq_self]

private theorem parity_flip (p : ParityLabel 9) (ψ : QState observableWidth) (x : Qubits observableWidth) :
    parityAction p ((Instr.x conjugationWire).apply ψ) x =
      (Instr.x conjugationWire).apply (parityAction p ψ) x := by
  rw [x_apply_update]
  have he := embedRun_update sourceData (parityWord p) conjugationWire (fun i => (data_off_flag i).symm) ψ x
    (!x conjugationWire)
  change runLayer ((parityWord p).map (Steane.embedInstr sourceData)) (Instr.apply (.x conjugationWire) ψ) x =
    runLayer ((parityWord p).map (Steane.embedInstr sourceData)) ψ (Function.update x conjugationWire (!x conjugationWire))
  rw [he]
  change runLayered (Steane.embedCircuit sourceData [parityWord p]) (Instr.apply (.x conjugationWire) ψ) x =
    runLayered (Steane.embedCircuit sourceData [parityWord p])
      (fun y => ψ (Function.update y conjugationWire (!x conjugationWire))) x
  rw [Steane.runEmbedded_apply, Steane.runEmbedded_apply]
  congr 2
  funext y
  rw [x_apply_update, Steane.replaceBits_outside _ _ _ _ (fun ⟨i, hi⟩ => data_off_flag i hi)]

private def flipControl (p : ParityLabel 9) : List (Instr observableWidth) :=
  [.x conjugationWire] ++ (conjugationControl.circuit (parityWord p)).flatten ++ [.x conjugationWire]

private theorem flipControl_run (p : ParityLabel 9) (ψ : QState observableWidth)
    (x : Qubits observableWidth) (hScratch : x conjugationScratch = false) :
    runLayer (flipControl p) ψ x = if x conjugationWire then ψ x else parityAction p ψ x := by
  have hApp (u v : List (Instr observableWidth)) (φ : QState observableWidth) :
      runLayer (u ++ v) φ = runLayer v (runLayer u φ) := List.foldl_append ..
  rw [flipControl, hApp, hApp]
  change (Instr.x conjugationWire).apply
    (runLayer (conjugationControl.circuit (parityWord p)).flatten ((Instr.x conjugationWire).apply ψ)) x = _
  rw [← runLayered_eq_runLayer_flatten, x_apply_update]
  let y := Function.update x conjugationWire (!x conjugationWire)
  have hy : y conjugationScratch = false := by
    change Function.update x conjugationWire (!x conjugationWire) conjugationScratch = false
    rwa [Function.update_of_ne flag_off_scratch.symm]
  have hControlled := conjugationControl.run (parityWord p) ((Instr.x conjugationWire).apply ψ) y hy
  change runLayered (conjugationControl.circuit (parityWord p)) ((Instr.x conjugationWire).apply ψ) y =
    (if y conjugationWire then parityAction p ((Instr.x conjugationWire).apply ψ) y else
      (Instr.x conjugationWire).apply ψ y) at hControlled
  rw [hControlled]
  have hY : y conjugationWire = !x conjugationWire := Function.update_self ..
  rw [hY, parity_flip]
  have hX (φ : QState observableWidth) : (Instr.x conjugationWire).apply φ y = φ x := by
    rw [← x_square φ x]
    exact (x_apply_update conjugationWire ((Instr.x conjugationWire).apply φ) x).symm
  rw [hX, hX]
  cases h : x conjugationWire <;> simp

/-- The physical auxiliary flag coherently chooses the first or second
specified parity. The flag is left in the same computational sector. -/
theorem smallConjugate_run (a b : ParityLabel 9) (ψ : QState observableWidth)
    (x : Qubits observableWidth) (hScratch : x conjugationScratch = false) :
    runLayer (smallWord (.conjugate a b)) ψ x =
      if x conjugationWire then parityAction b ψ x else parityAction a ψ x := by
  let φ := runLayer (flipControl a) ψ
  have hApp : runLayer (smallWord (.conjugate a b)) ψ =
      runLayer (conjugationControl.circuit (parityWord b)).flatten φ := List.foldl_append ..
  rw [hApp, ← runLayered_eq_runLayer_flatten]
  have hGate := conjugationControl.run (parityWord b) φ x hScratch
  change runLayered (conjugationControl.circuit (parityWord b)) φ x =
    (if x conjugationWire then parityAction b φ x else φ x) at hGate
  rw [hGate]
  by_cases h : x conjugationWire = true
  · rw [if_pos h, if_pos h]
    unfold parityAction
    change runLayered (Steane.embedCircuit sourceData [parityWord b]) φ x =
      runLayered (Steane.embedCircuit sourceData [parityWord b]) ψ x
    rw [Steane.runEmbedded_apply, Steane.runEmbedded_apply]
    congr 2
    funext y
    let u := Steane.replaceBits sourceData x y
    have hU : u conjugationWire = true :=
      (Steane.replaceBits_outside _ _ _ _ (fun ⟨i, hi⟩ => data_off_flag i hi)).trans h
    have hS : u conjugationScratch = false :=
      (Steane.replaceBits_outside _ _ _ _ (fun ⟨i, hi⟩ => data_off_scratch i hi)).trans hScratch
    exact (flipControl_run a ψ u hS).trans (if_pos hU)
  · rw [if_neg h, if_neg h]
    exact (flipControl_run a ψ x hScratch).trans (if_neg h)

/-- Product-X acts by the source parity and the auxiliary X on separate wires. -/
theorem smallProductX_run (p : ParityLabel 9) (ψ : QState observableWidth) (x : Qubits observableWidth) :
    runLayer (smallWord (.productX p)) ψ x = parityAction p ((Instr.x conjugationWire).apply ψ) x := by
  have hApp : runLayer (smallWord (.productX p)) ψ =
      (Instr.x conjugationWire).apply (parityAction p ψ) := List.foldl_append ..
  rw [hApp]
  exact (parity_flip p ψ x).symm

end

end QSampVerif.HNTest.NativeMeasurement
