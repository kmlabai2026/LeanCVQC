import Theorems.Lem_QSampVerif_NativeControlledSwap
import Theorems.Lem_QSampVerif_NativeGateEncoding

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeControlledGates

def secretControlPhaseSlots {n : ℕ} (control : Fin n) (enable : Bool) : List (Option (Instr n)) :=
  List.replicate 4 (if enable then some (.t control) else none)

/-- Four public phase slots prepare the control, and the same four slots
undo that phase after the fixed controlled SWAP. -/
def fixedSecretControlledSwap {n : ℕ} (control a b : Fin n) (hca : control ≠ a) (hcb : control ≠ b)
    (hab : a ≠ b) (enable : Bool) : List (Option (Instr n)) :=
  secretControlPhaseSlots control enable ++ [some (.h control)] ++
    (controlledSwap control a b hca hcb hab).map some ++ [some (.h control)] ++ secretControlPhaseSlots control enable

@[simp] theorem fixedSecretControlledSwap_length {n : ℕ} (control a b : Fin n) (hca : control ≠ a)
    (hcb : control ≠ b) (hab : a ≠ b) (enable : Bool) :
    (fixedSecretControlledSwap control a b hca hcb hab enable).length = 49 := by
  simp [fixedSecretControlledSwap,secretControlPhaseSlots,controlledSwap_length]

def secretSwapBasis {n : ℕ} (a b : Fin n) (enable : Bool) (x : Qubits n) : Qubits n :=
  if enable then Function.update (Function.update x a (x b)) b (x a) else x

private noncomputable def invRootTwo : ℂ := (↑(Real.sqrt 2) : ℂ)⁻¹

private theorem invRootTwo_squares : (2 : ℂ)*invRootTwo*invRootTwo = 1 := by
  have hSq : (↑(Real.sqrt 2) : ℂ)^2 = 2 := by exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  have hNe : (↑(Real.sqrt 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  unfold invRootTwo
  field_simp
  linear_combination -hSq

private theorem runControlPhase {n : ℕ} (control : Fin n) (enable : Bool) (ψ : QState n) (x : Qubits n) :
    runLayer ((secretControlPhaseSlots control enable).filterMap id) ψ x =
      (if enable && x control then -1 else 1)*ψ x := by
  cases enable
  · have hNil : ((secretControlPhaseSlots control false).filterMap id) = [] := rfl
    rw [hNil]
    simp [runLayer]
  · change runLayer (List.replicate 4 (.t control)) ψ x = _
    rw [runFourPhaseGates,Bool.true_and]

private theorem applyControlH {n : ℕ} (control : Fin n) (ψ : QState n) (x : Qubits n) :
    (Instr.h control).apply ψ x = invRootTwo * (ψ (Function.update x control false) +
      (if x control then -1 else 1)*ψ (Function.update x control true)) := by
  change apply1 hMat control ψ x = _
  rw [apply1,Fintype.sum_bool]
  cases x control <;> simp [hMat,invRootTwo] <;> ring

private theorem prepareSecretControl {n : ℕ} (control : Fin n) (enable : Bool) (ψ : QState n)
    (hPlus : ∀ x bit, ψ (Function.update x control bit) = ψ x) (x : Qubits n) :
    (Instr.h control).apply (runLayer ((secretControlPhaseSlots control enable).filterMap id) ψ) x =
      if x control = enable then (2*invRootTwo)*ψ x else 0 := by
  rw [applyControlH,runControlPhase,runControlPhase,Function.update_self,Function.update_self,hPlus,hPlus]
  cases enable <;> cases x control <;> simp <;> ring

private theorem secretSwapBasis_update_control {n : ℕ} (control a b : Fin n) (hca : control ≠ a) (hcb : control ≠ b)
    (enable : Bool) (x : Qubits n) (bit : Bool) :
    secretSwapBasis a b enable (Function.update x control bit) = Function.update (secretSwapBasis a b enable x) control bit := by
  cases enable
  · rfl
  · simp only [secretSwapBasis,if_true,Function.update_of_ne hca.symm,Function.update_of_ne hcb.symm]
    funext j
    by_cases h : j = control
    · subst j
      simp [Function.update_of_ne hca,Function.update_of_ne hcb]
    · simp only [Function.update_of_ne h]
      by_cases ha : j = a <;> by_cases hb : j = b <;> simp [Function.update_apply,ha,hb,h]

/-- With the control initially in the plus state, the fixed circuit
effects the requested neighboring swap and restores the control. The
amplitude formula allows arbitrary coherent data and spectators. -/
theorem runFixedSecretControlledSwap {n : ℕ} (control a b : Fin n) (hca : control ≠ a) (hcb : control ≠ b)
    (hab : a ≠ b) (enable : Bool) (ψ : QState n)
    (hPlus : ∀ x bit, ψ (Function.update x control bit) = ψ x) (x : Qubits n) :
    runLayer ((fixedSecretControlledSwap control a b hca hcb hab enable).filterMap id) ψ x =
      ψ (secretSwapBasis a b enable x) := by
  let phase := (secretControlPhaseSlots control enable).filterMap id
  let prepared := (Instr.h control).apply (runLayer phase ψ)
  let swapped := runLayer (controlledSwap control a b hca hcb hab) prepared
  have hFiber (y : Qubits n) : swapped y = if y control = enable then (2*invRootTwo)*ψ (secretSwapBasis a b enable y) else 0 := by
    change runLayer (controlledSwap control a b hca hcb hab) prepared y = _
    rw [run_controlledSwap]
    dsimp only [prepared,phase]
    rw [prepareSecretControl control enable ψ hPlus]
    rw [controlledSwapBasis_off _ _ _ _ _ hca hcb]
    split
    · rename_i hy
      simp only [controlledSwapBasis,secretSwapBasis,hy]
    · rfl
  have hUpdate (bit : Bool) : swapped (Function.update x control bit) =
      if bit = enable then (2*invRootTwo)*ψ (secretSwapBasis a b enable x) else 0 := by
    rw [hFiber,Function.update_self,secretSwapBasis_update_control control a b hca hcb,hPlus]
  have hWord : ((fixedSecretControlledSwap control a b hca hcb hab enable).filterMap id) =
      phase ++ [Instr.h control] ++ controlledSwap control a b hca hcb hab ++ [Instr.h control] ++ phase := by
    simp only [fixedSecretControlledSwap,List.filterMap_append,List.filterMap_cons,id,List.filterMap_some,
      List.filterMap_nil,List.filterMap_map,Function.comp_def]
    rfl
  rw [hWord]
  have hAppend (l r : List (Instr n)) (φ : QState n) : runLayer (l++r) φ = runLayer r (runLayer l φ) := List.foldl_append ..
  simp only [hAppend]
  change runLayer phase ((Instr.h control).apply swapped) x = _
  rw [runControlPhase,applyControlH,hUpdate false,hUpdate true]
  let v := ψ (secretSwapBasis a b enable x)
  rw [show ψ (secretSwapBasis a b enable x) = v from rfl]
  cases enable <;> cases x control <;> simp <;>
    linear_combination v * invRootTwo_squares

end QSampVerif
