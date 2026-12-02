import Theorems.Lem_QSampVerif_DistillationTrapPairs

set_option autoImplicit false

namespace QSampVerif.Distillation

open QAlgorithms Steane CSS

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev HalfWidth (v : ℕ) := 3 * 7 ^ v

/-- The coordinatewise pullback of the reversed-control circuit on the second halves. -/
def transversalBackwardReverse {n : ℕ} (x : Fin 4 → Word n) : Fin 4 → Word n :=
  ![x 0 + x 1, x 1, (x 2 + x 0) + x 3, x 3]

theorem transversalBackwardReverse_coordinate {n : ℕ} (x : Fin 4 → Word n) (copy : Fin 4) (j : Fin n) :
    decide (transversalBackwardReverse x copy j = 1) =
      backwardReverseControls (fun k => decide (x k j = 1)) copy := by
  have h : ∀ a b : ZMod 2, decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by decide
  fin_cases copy <;> simp [transversalBackwardReverse, backwardReverseControls, h]

/-- The exact aligned physical CNOT pattern for the Hadamard-pair circuit. -/
def trapHadamardBackward {n : ℕ} (x : Fin 4 → Word (2 * n)) (j : Fin 4) : Word (2 * n) :=
  pairJoin ![transversalBackward (fun k => pairBlock (x k) 0) j,
    transversalBackwardReverse (fun k => pairBlock (x k) 1) j]

private def halfLegal (v : ℕ) : AddSubgroup (Word (HalfWidth v)) where
  carrier := {x | trapBlock x 0 ∈ binDual (checks v) ∧ trapBlock x 1 = 0}
  zero_mem' := ⟨(binDual (checks v)).zero_mem, rfl⟩
  add_mem' := by
    intro x y hx hy
    change trapBlock x 0 ∈ binDual (checks v) ∧ trapBlock x 1 = 0 at hx
    change trapBlock y 0 ∈ binDual (checks v) ∧ trapBlock y 1 = 0 at hy
    change trapBlock x 0 + trapBlock y 0 ∈ binDual (checks v) ∧ trapBlock x 1 + trapBlock y 1 = 0
    exact ⟨(binDual (checks v)).add_mem hx.1 hy.1, by rw [hx.2, hy.2, zero_add]⟩
  neg_mem' := by
    intro x hx
    change trapBlock x 0 ∈ binDual (checks v) ∧ trapBlock x 1 = 0 at hx
    change -trapBlock x 0 ∈ binDual (checks v) ∧ -trapBlock x 1 = 0
    exact ⟨(binDual (checks v)).neg_mem hx.1, by rw [hx.2, neg_zero]⟩

private theorem transversalBackwardReverse_iff {n : ℕ} (V : AddSubgroup (Word n))
    (x : Fin 4 → Word n) : (∀ j, transversalBackwardReverse x j ∈ V) ↔ ∀ j, x j ∈ V := by
  constructor
  · intro h
    have h₁ : x 1 ∈ V := h 1
    have h₃ : x 3 ∈ V := h 3
    have h₀ : x 0 ∈ V := (V.add_mem_cancel_right h₁).mp (h 0)
    have h₂ : x 2 ∈ V := (V.add_mem_cancel_right h₀).mp ((V.add_mem_cancel_right h₃).mp (h 2))
    intro j
    fin_cases j <;> assumption
  · intro h j
    fin_cases j <;> simp [transversalBackwardReverse, h, V.add_mem]

private theorem transversalBackward_iff {n : ℕ} (V : AddSubgroup (Word n))
    (x : Fin 4 → Word n) : (∀ j, transversalBackward x j ∈ V) ↔ ∀ j, x j ∈ V := by
  constructor
  · intro h
    have h₂ : x 2 ∈ V := h 2
    have h₃ : x 3 ∈ V := (V.add_mem_cancel_right h₂).mp (h 3)
    have h₀ : x 0 ∈ V := (V.add_mem_cancel_right h₂).mp (h 0)
    have h₁ : x 1 ∈ V := (V.add_mem_cancel_right (V.add_mem h₀ h₂)).mp (h 1)
    intro j
    fin_cases j <;> assumption
  · intro h j
    fin_cases j <;> simp [transversalBackward, h, V.add_mem]

private def dataParity {n : ℕ} (x : Word (3 * n)) : ZMod 2 := ∑ j, trapBlock x 0 j

@[simp] private theorem dataParity_add {n : ℕ} (x y : Word (3 * n)) :
    dataParity (x + y) = dataParity x + dataParity y := by
  simp [dataParity, trapBlock, Finset.sum_add_distrib]

private theorem mixed_parity_preserved {n : ℕ} (a b : Fin 4 → Word (3 * n)) :
    (∑ j : Fin 4, dataParity (transversalBackward a j) * dataParity (transversalBackwardReverse b j)) =
      ∑ j : Fin 4, dataParity (a j) * dataParity (b j) := by
  simp [Fin.sum_univ_four, transversalBackward, transversalBackwardReverse]
  ring_nf
  simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero]

/-- Computational-basis amplitudes of the trap-encoded Hadamard pair before the frame
rotation. The two encoded logical labels have the paper's Hadamard sign. -/
noncomputable def trapHadamardAmplitudes (v : ℕ) (x : Word (2 * HalfWidth v)) : ℂ :=
  open Classical in
  if pairBlock x 0 ∈ halfLegal v ∧ pairBlock x 1 ∈ halfLegal v then
    ((1 / 2 : ℂ) * (logicalNormalization v * plusTrapAmplitude (7 ^ v)) ^ 2) *
      PauliBinary.sign (dataParity (pairBlock x 0) * dataParity (pairBlock x 1))
  else 0

private theorem phase_eq_parity_bit {n : ℕ} (x : Word (3 * n)) :
    dataParity x = if logicalParity (trapBlock x 0) then 1 else 0 := by
  change dataParity x = if decide (dataParity x = 1) then 1 else 0
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (dataParity x) with h | h <;> simp [h]

/-- These amplitudes equal the linear trap encoding of the Hadamard pair, including both
logical basis labels and both sets of traps. -/
theorem trapHadamardAmplitudes_eq_encoded (v : ℕ) (x : Word (2 * HalfWidth v)) :
    trapHadamardAmplitudes v x =
      ∑ a : Bool, ∑ b : Bool, hadamardPair a b * framedTrapLogical v 1 a (pairBlock x 0) *
        framedTrapLogical v 1 b (pairBlock x 1) := by
  classical
  let l := trapBlock (pairBlock x 0) 0
  let r := trapBlock (pairBlock x 1) 0
  let a := trapBlock (pairBlock x 0) 1
  let b := trapBlock (pairBlock x 1) 1
  have hMem : (pairBlock x 0 ∈ halfLegal v ∧ pairBlock x 1 ∈ halfLegal v) ↔
      (l ∈ binDual (checks v) ∧ a = 0) ∧ (r ∈ binDual (checks v) ∧ b = 0) := Iff.rfl
  unfold trapHadamardAmplitudes
  rw [if_congr hMem rfl rfl]
  simp only [framedTrapLogical, logicalState_amplitude, Fintype.sum_bool, phase_eq_parity_bit]
  dsimp only [l, r, a, b]
  by_cases hl : l ∈ binDual (checks v) <;> by_cases hr : r ∈ binDual (checks v) <;>
    by_cases ha : a = 0 <;> by_cases hb : b = 0
  all_goals dsimp only [l, r, a, b] at hl hr ha hb
  all_goals simp [hl, hr, ha, hb]
  cases h₁ : logicalParity (trapBlock (pairBlock x 0) 0) <;>
    cases h₂ : logicalParity (trapBlock (pairBlock x 1) 0) <;> simp_all [hadamardPair] <;> ring

private theorem trapHadamard_four_formula (v : ℕ) (x : Fin 4 → Word (2 * HalfWidth v)) :
    (∏ j : Fin 4, trapHadamardAmplitudes v (x j)) =
      open Classical in
      if ∀ j : Fin 4, pairBlock (x j) 0 ∈ halfLegal v ∧ pairBlock (x j) 1 ∈ halfLegal v then
        ((1 / 2 : ℂ) * (logicalNormalization v * plusTrapAmplitude (7 ^ v)) ^ 2) ^ 4 *
          PauliBinary.sign (∑ j : Fin 4, dataParity (pairBlock (x j) 0) * dataParity (pairBlock (x j) 1))
      else 0 := by
  classical
  by_cases h : ∀ j : Fin 4, pairBlock (x j) 0 ∈ halfLegal v ∧ pairBlock (x j) 1 ∈ halfLegal v
  · rw [if_pos h]
    simp only [trapHadamardAmplitudes, if_pos (h _), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    simp only [Fin.prod_univ_four, Fin.sum_univ_four, PauliBinary.sign_add, mul_pow, mul_assoc]
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hj⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    unfold trapHadamardAmplitudes
    exact if_neg (fun hj' => hj hj'.1 hj'.2)

/-- Physical ideal correctness of the trap-encoded Hadamard-pair CNOT pattern. -/
theorem trapHadamard_ideal_transversal (v : ℕ) (x : Fin 4 → Word (2 * HalfWidth v)) :
    (∏ j : Fin 4, trapHadamardAmplitudes v (trapHadamardBackward x j)) =
      ∏ j : Fin 4, trapHadamardAmplitudes v (x j) := by
  classical
  let a : Fin 4 → Word (HalfWidth v) := fun j => pairBlock (x j) 0
  let b : Fin 4 → Word (HalfWidth v) := fun j => pairBlock (x j) 1
  have hl (j : Fin 4) : pairBlock (trapHadamardBackward x j) 0 = transversalBackward a j := by
    simp [trapHadamardBackward, a]
  have hr (j : Fin 4) : pairBlock (trapHadamardBackward x j) 1 = transversalBackwardReverse b j := by
    simp [trapHadamardBackward, b]
  have hLegal : (∀ j : Fin 4, transversalBackward a j ∈ halfLegal v ∧
      transversalBackwardReverse b j ∈ halfLegal v) ↔ ∀ j : Fin 4, a j ∈ halfLegal v ∧ b j ∈ halfLegal v := by
    rw [forall_and, forall_and, transversalBackward_iff, transversalBackwardReverse_iff]
  rw [trapHadamard_four_formula, trapHadamard_four_formula]
  simp only [hl, hr]
  by_cases hh : ∀ j : Fin 4, a j ∈ halfLegal v ∧ b j ∈ halfLegal v
  · rw [if_pos (hLegal.mpr hh), if_pos hh, mixed_parity_preserved]
  · rw [if_neg (fun h => hh (hLegal.mp h)), if_neg hh]

end QSampVerif.Distillation
