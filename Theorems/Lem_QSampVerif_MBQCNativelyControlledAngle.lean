import Theorems.Lem_QSampVerif_NativeControlledGates
import Theorems.Lem_QSampVerif_MBQCPadWord

set_option autoImplicit false

namespace QSampVerif.MBQCPadWord

open QAlgorithms QAlgorithms.Complexity NativeControlledGates
open scoped Matrix

/-- Three classical phase bits control one physical T exponent using one
clean scratch qubit. All command and scratch wires are preserved. -/
structure AngleLayout (n : ℕ) where
  command : Fin 3 ↪ Fin n
  target : Fin n
  scratch : Fin n
  commandTarget : ∀ i, command i ≠ target
  commandScratch : ∀ i, command i ≠ scratch
  targetScratch : target ≠ scratch

namespace AngleLayout

def turn {n : ℕ} (L : AngleLayout n) : List (Instr n) :=
  controlledZ (L.command 0) L.target (L.commandTarget 0) ++
    controlledPhase false (L.command 1) L.target L.scratch (L.commandTarget 1) (L.commandScratch 1) L.targetScratch ++
    controlledPhase true (L.command 2) L.target L.scratch (L.commandTarget 2) (L.commandScratch 2) L.targetScratch

theorem turn_length {n : ℕ} (L : AngleLayout n) : L.turn.length = 153 := by
  simp only [turn,List.length_append,controlledPhase_length,controlledZ]
  rfl

private theorem update_same_of {n : ℕ} (x : Qubits n) (q : Fin n) (b : Bool) (h : x q = b) :
    Function.update x q b = x := by rw [← h,Function.update_eq_self]

private theorem apply_controlledPhase_diag {n : ℕ} (isT : Bool) (c t a : Fin n) (hct : c ≠ t)
    (hca : c ≠ a) (hta : t ≠ a) (ψ : QState n) (x : Qubits n) (ha : x a = false) :
    runLayer (controlledPhase isT c t a hct hca hta) ψ x =
      (if x c && x t then if isT then eighthRoot else Complex.I else 1) * ψ x := by
  rw [run_controlledPhase isT c t a hct hca hta ψ x ha]
  cases isT <;> cases hc : x c <;> cases ht : x t <;>
    simp [ht,Instr.apply,apply1,sMat,tMat,eighthRoot,update_same_of _ _ _ ht]

private theorem gateT_apply_power {n : ℕ} (q : Fin n) (k : ℕ) (ψ : QState n) (x : Qubits n) :
    apply1 (gateT ^ k) q ψ x = (if x q then eighthRoot ^ k else 1) * ψ x := by
  cases hq : x q <;> simp [hq,apply1,gateT,Matrix.diagonal_pow,eighthRoot,update_same_of _ _ _ hq]

private theorem exponent_bits (b : Qubits 3) :
    (readPhase b).val = (b 0).toNat * 4 + (b 1).toNat * 2 + (b 2).toNat := by
  revert b
  decide

private theorem root_sign : eighthRoot ^ 4 = -1 := by
  rw [show (4 : ℕ) = 2*2 by decide,pow_mul,eighthRoot_sq]
  exact Complex.I_sq

private theorem root_terms (a b c : Bool) :
    (if a then (-1 : ℂ) else 1) * (if b then Complex.I else 1) * (if c then eighthRoot else 1) =
      eighthRoot ^ (a.toNat*4 + b.toNat*2 + c.toNat) := by
  rw [pow_add,pow_add]
  cases a <;> cases b <;> cases c <;> simp [root_sign,eighthRoot_sq]

/-- Exact semantics on each classical command fiber, for arbitrary quantum
data and arbitrary entangled spectators. -/
theorem run_turn {n : ℕ} (L : AngleLayout n) (ψ : QState n) (x : Qubits n)
    (hScratch : x L.scratch = false) :
    runLayer L.turn ψ x = apply1 (gateT ^ (readPhase fun j => x (L.command j)).val) L.target ψ x := by
  simp only [turn,List.foldl_append,runLayer] at ⊢
  change runLayer (controlledPhase true (L.command 2) L.target L.scratch (L.commandTarget 2)
    (L.commandScratch 2) L.targetScratch) (runLayer (controlledPhase false (L.command 1) L.target L.scratch
      (L.commandTarget 1) (L.commandScratch 1) L.targetScratch)
      (runLayer (controlledZ (L.command 0) L.target (L.commandTarget 0)) ψ)) x = _
  rw [apply_controlledPhase_diag _ _ _ _ _ _ _ _ _ hScratch,apply_controlledPhase_diag _ _ _ _ _ _ _ _ _ hScratch,
    run_controlledZ,gateT_apply_power,exponent_bits]
  cases x L.target
  · simp
  · simp only [Bool.and_true,if_true,Bool.false_eq_true,if_false]
    rw [← root_terms]
    have sign (b : Bool) (z : ℂ) : (if b then -z else z) = (if b then -1 else 1) * z := by
      cases b <;> simp
    rw [sign]
    ring

private theorem hMat_eq_hadamard : hMat = hadamard := by
  ext a b
  cases a <;> cases b <;> simp [hMat,hadamard,Complex.ofReal_inv]

private theorem apply1_comp {n : ℕ} (A B : Matrix Bool Bool ℂ) (i : Fin n) (ψ : QState n) :
    apply1 A i (apply1 B i ψ) = apply1 (A * B) i ψ := by
  funext x
  simp only [apply1,Function.update_self,Function.update_idem,Matrix.mul_apply,
    Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

/-- A horizontal edge applies the prescribed CZ, turns the left wire by
the received exponent, and applies H before reporting that wire. -/
def horizontal {n : ℕ} (L : AngleLayout n) (successor : Fin n) (h : L.target ≠ successor) : List (Instr n) :=
  controlledZ L.target successor h ++ L.turn ++ [.h L.target]

theorem run_horizontal {n : ℕ} (L : AngleLayout n) (successor : Fin n) (h : L.target ≠ successor)
    (ψ : QState n) (x : Qubits n) (hScratch : x L.scratch = false) :
    runLayer (L.horizontal successor h) ψ x =
      apply1 (hadamard * gateT ^ (readPhase fun j => x (L.command j)).val) L.target
        (runLayer (controlledZ L.target successor h) ψ) x := by
  let state := runLayer (controlledZ L.target successor h) ψ
  have hWord : runLayer (L.horizontal successor h) ψ = apply1 hMat L.target (runLayer L.turn state) := by
    unfold horizontal runLayer
    rw [List.foldl_append,List.foldl_append]
    rfl
  rw [hWord,hMat_eq_hadamard,← apply1_comp]
  unfold apply1
  apply Finset.sum_congr rfl
  intro b _
  let y := Function.update x L.target b
  have hY : y L.scratch = false := (Function.update_of_ne L.targetScratch.symm b x).trans hScratch
  have hCmd : (fun j => y (L.command j)) = fun j => x (L.command j) := by
    funext j
    exact Function.update_of_ne (L.commandTarget j) b x
  have hTurn := L.run_turn state y hY
  rw [hCmd] at hTurn
  exact congrArg (hadamard (x L.target) b * ·) hTurn

end AngleLayout

end QSampVerif.MBQCPadWord
