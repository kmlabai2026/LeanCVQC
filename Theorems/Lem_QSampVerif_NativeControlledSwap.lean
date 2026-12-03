import Theorems.Lem_QSampVerif_NativeControlledGates

set_option autoImplicit false

namespace QSampVerif.NativeControlledGates

open QAlgorithms QAlgorithms.Complexity

/-- Native controlled swap on three distinct wires. -/
def controlledSwap {n : ℕ} (control a b : Fin n) (hca : control ≠ a) (hcb : control ≠ b)
    (hab : a ≠ b) : List (Instr n) :=
  [.cnot a b hab] ++ toffoli control b a hcb hca hab.symm ++ [.cnot a b hab]

theorem controlledSwap_length {n : ℕ} (control a b : Fin n) (hca : control ≠ a) (hcb : control ≠ b)
    (hab : a ≠ b) : (controlledSwap control a b hca hcb hab).length = 39 := by
  simp [controlledSwap, toffoli_length]

/-- Swap the two wire values on the selected fiber. -/
def controlledSwapBasis {n : ℕ} (control a b : Fin n) (x : Qubits n) : Qubits n :=
  if x control then Function.update (Function.update x a (x b)) b (x a) else x

private theorem run_word_append {n : ℕ} (l r : List (Instr n)) (ψ : QState n) :
    runLayer (l ++ r) ψ = runLayer r (runLayer l ψ) := List.foldl_append ..

private theorem run_single_controlledSwap_cnot {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (ψ : QState n) (x : Qubits n) :
    runLayer [.cnot a b hab] ψ x = ψ (Function.update x b (xor (x b) (x a))) := rfl

/-- The controlled swap acts coherently on an arbitrary amplitude vector. -/
theorem run_controlledSwap {n : ℕ} (control a b : Fin n) (hca : control ≠ a) (hcb : control ≠ b)
    (hab : a ≠ b) (ψ : QState n) (x : Qubits n) :
    runLayer (controlledSwap control a b hca hcb hab) ψ x =
      ψ (controlledSwapBasis control a b x) := by
  simp only [controlledSwap, run_word_append, run_single_controlledSwap_cnot, run_toffoli]
  apply congrArg ψ
  funext i
  simp only [Function.update_of_ne hcb,
    Function.update_of_ne hab, Function.update_of_ne hab.symm, Function.update_self]
  by_cases ha : i = a
  · subst i
    simp only [Function.update_of_ne hab, Function.update_self]
    cases hc : x control <;> cases hx : x a <;> cases hy : x b <;>
      simp [controlledSwapBasis, hc, hx, hy, Function.update_of_ne hab]
  · by_cases hb : i = b
    · subst i
      simp only [Function.update_self]
      cases hc : x control <;> cases hx : x a <;> cases hy : x b <;>
        simp [controlledSwapBasis, hc, hx, hy]
    · simp only [Function.update_of_ne ha, Function.update_of_ne hb, controlledSwapBasis]
      split <;> simp [Function.update_of_ne ha, Function.update_of_ne hb]


theorem controlledSwapBasis_left {n : ℕ} (control a b : Fin n) (hab : a ≠ b) (x : Qubits n) :
    controlledSwapBasis control a b x a = if x control then x b else x a := by
  by_cases h : x control <;> simp [controlledSwapBasis, h, Function.update_of_ne hab]

theorem controlledSwapBasis_right {n : ℕ} (control a b : Fin n) (x : Qubits n) :
    controlledSwapBasis control a b x b = if x control then x a else x b := by
  by_cases h : x control <;> simp [controlledSwapBasis, h]

theorem controlledSwapBasis_off {n : ℕ} (control a b : Fin n) (x : Qubits n) (i : Fin n)
    (hia : i ≠ a) (hib : i ≠ b) : controlledSwapBasis control a b x i = x i := by
  by_cases h : x control <;> simp [controlledSwapBasis, h, Function.update_of_ne hia, Function.update_of_ne hib]

theorem controlledSwapBasis_involutive {n : ℕ} (control a b : Fin n) (hca : control ≠ a)
    (hcb : control ≠ b) (hab : a ≠ b) : Function.Involutive (controlledSwapBasis control a b) := by
  intro x
  funext i
  have hc := controlledSwapBasis_off control a b x control hca hcb
  by_cases hia : i = a
  · subst i
    rw [controlledSwapBasis_left _ _ _ hab, hc, controlledSwapBasis_right,
      controlledSwapBasis_left _ _ _ hab]
    cases x control <;> rfl
  · by_cases hib : i = b
    · subst i
      rw [controlledSwapBasis_right, hc, controlledSwapBasis_left _ _ _ hab, controlledSwapBasis_right]
      cases x control <;> rfl
    · rw [controlledSwapBasis_off _ _ _ _ _ hia hib, controlledSwapBasis_off _ _ _ _ _ hia hib]

end QSampVerif.NativeControlledGates
