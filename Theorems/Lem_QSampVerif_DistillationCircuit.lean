import Definitions.Def_QSampVerif_tup
import Definitions.QSampVerif_PauliBinary

set_option autoImplicit false

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity

/-- Equation c-dist in execution order, with copies numbered from zero. -/
def word : List (Instr 4) :=
  [.cnot 2 3 (by decide), .cnot 0 1 (by decide), .cnot 2 0 (by decide)]

/-- Equation c-dist-bar, obtained by reversing the control and target of each CNOT. -/
def reverseControlsWord : List (Instr 4) :=
  [.cnot 3 2 (by decide), .cnot 1 0 (by decide), .cnot 0 2 (by decide)]

/-- Computational-basis substitution of the first distillation circuit. -/
def backward (x : Bits 4) : Bits 4 :=
  ![xor (x 0) (x 2), xor (x 1) (xor (x 0) (x 2)), x 2, xor (x 3) (x 2)]

/-- Computational-basis substitution of the reverse-control distillation circuit. -/
def backwardReverseControls (x : Bits 4) : Bits 4 :=
  ![xor (x 0) (x 1), x 1, xor (xor (x 2) (x 0)) (x 3), x 3]

theorem run_word_apply (ψ : QState 4) (x : Bits 4) :
    runLayer word ψ x = ψ (backward x) := by
  simp only [word, runLayer, List.foldl_cons, List.foldl_nil, Instr.apply, cnotState]
  congr 1
  funext j
  fin_cases j <;> simp [backward, Function.update, Fin.isValue]

theorem run_reverseControlsWord_apply (ψ : QState 4) (x : Bits 4) :
    runLayer reverseControlsWord ψ x = ψ (backwardReverseControls x) := by
  simp only [reverseControlsWord, runLayer, List.foldl_cons, List.foldl_nil, Instr.apply, cnotState]
  congr 1
  funext j
  fin_cases j <;> simp [backwardReverseControls, Function.update, Fin.isValue]

theorem backward_injective : Function.Injective backward := by
  intro x y h
  have h₂ : x 2 = y 2 := congrFun h 2
  have h₀ : x 0 = y 0 := by
    have he : xor (x 0) (x 2) = xor (y 0) (y 2) := congrFun h 0
    rw [h₂] at he
    cases y 2 <;> simpa using he
  have h₁ : x 1 = y 1 := by
    have he : xor (x 1) (xor (x 0) (x 2)) = xor (y 1) (xor (y 0) (y 2)) := congrFun h 1
    rw [h₀, h₂] at he
    cases xor (y 0) (y 2) <;> simpa using he
  have h₃ : x 3 = y 3 := by
    have he : xor (x 3) (x 2) = xor (y 3) (y 2) := congrFun h 3
    rw [h₂] at he
    cases y 2 <;> simpa using he
  funext j
  fin_cases j <;> assumption

/-- The honest all-zero input is fixed before the measurement step. -/
theorem run_word_zeroState : runLayer word (zeroState 4) = zeroState 4 := by
  funext x
  rw [run_word_apply]
  have hZero : backward (fun _ => false) = (fun _ => false) := by
    funext i
    fin_cases i <;> rfl
  have h : backward x = (fun _ => false) ↔ x = (fun _ => false) := by
    nth_rw 1 [← hZero]
    exact backward_injective.eq_iff
  simp only [zeroState, h]

/-- The register places the first wires of the four pairs before the second wires. -/
def firstHalf (x : Bits 8) : Bits 4 := fun j => x (j.castAdd 4)

def secondHalf (x : Bits 8) : Bits 4 := fun j => x (j.natAdd 4)

def pairBits (a b : Bits 4) : Bits 8 :=
  fun j => Fin.addCases (motive := fun _ : Fin (4 + 4) => Bool) a b j

@[simp] theorem firstHalf_pairBits (a b : Bits 4) : firstHalf (pairBits a b) = a := by
  funext j
  simp [firstHalf, pairBits]

@[simp] theorem secondHalf_pairBits (a b : Bits 4) : secondHalf (pairBits a b) = b := by
  funext j
  exact Fin.addCases_right (motive := fun _ : Fin (4 + 4) => Bool) j

/-- The EPR circuit applies the same CNOT instructions to both halves of the four pairs. -/
def eprWord : List (Instr 8) :=
  [.cnot 2 3 (by decide), .cnot 0 1 (by decide), .cnot 2 0 (by decide),
   .cnot 6 7 (by decide), .cnot 4 5 (by decide), .cnot 6 4 (by decide)]

/-- The Hadamard-pair circuit reverses the controls in its second half. -/
def hadamardWord : List (Instr 8) :=
  [.cnot 2 3 (by decide), .cnot 0 1 (by decide), .cnot 2 0 (by decide),
   .cnot 7 6 (by decide), .cnot 5 4 (by decide), .cnot 4 6 (by decide)]

theorem run_eprWord_apply (ψ : QState 8) (x : Bits 8) :
    runLayer eprWord ψ x = ψ (pairBits (backward (firstHalf x)) (backward (secondHalf x))) := by
  simp only [eprWord, runLayer, List.foldl_cons, List.foldl_nil, Instr.apply, cnotState]
  congr 1
  funext j
  fin_cases j <;> simp [pairBits, backward, firstHalf, secondHalf, Function.update, Fin.isValue] <;> rfl

theorem run_hadamardWord_apply (ψ : QState 8) (x : Bits 8) :
    runLayer hadamardWord ψ x =
      ψ (pairBits (backward (firstHalf x)) (backwardReverseControls (secondHalf x))) := by
  simp only [hadamardWord, runLayer, List.foldl_cons, List.foldl_nil, Instr.apply, cnotState]
  congr 1
  funext j
  fin_cases j <;> simp [pairBits, backward, backwardReverseControls, firstHalf, secondHalf, Function.update,
    Fin.isValue] <;> rfl

/-- An EPR pair in the computational basis. -/
noncomputable def epr (a b : Bool) : ℂ :=
  if a = b then (Real.sqrt 2)⁻¹ else 0

/-- A Hadamard pair in the computational basis. -/
noncomputable def hadamardPair (a b : Bool) : ℂ := if a && b then -(1 / 2) else 1 / 2

/-- The Hadamard-pair amplitudes are exactly the result of applying H to the second
qubit of an EPR pair. -/
theorem hadamardPair_eq_h_epr :
    (Instr.h (1 : Fin 2)).apply (fun x => epr (x 0) (x 1)) =
      fun x => hadamardPair (x 0) (x 1) := by
  funext x
  have hReal : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hSq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    simpa only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      congrArg (fun r : ℝ => (r : ℂ)) hReal
  have hMul : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    simpa only [Complex.ofReal_inv, pow_two] using hSq
  cases hx : x 0 <;> cases hy : x 1 <;>
    simp [Instr.apply, apply1, hMat, epr, hadamardPair, hx, hy, hMul]

/-- The tensor product over the four copies, with the two halves grouped as in the paper. -/
noncomputable def fourPairs (ψ : Bool → Bool → ℂ) : QState 8 :=
  fun x => ∏ j : Fin 4, ψ (firstHalf x j) (secondHalf x j)

private theorem fourPairs_epr (x : Bits 8) :
    fourPairs epr x = if firstHalf x = secondHalf x then ((Real.sqrt 2)⁻¹ : ℂ) ^ 4 else 0 := by
  by_cases h : firstHalf x = secondHalf x
  · simp [fourPairs, epr, h]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    rw [fourPairs, if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    exact if_neg hj

/-- The honest four-EPR input is fixed before measurement. -/
theorem run_eprWord_fourPairs : runLayer eprWord (fourPairs epr) = fourPairs epr := by
  funext x
  rw [run_eprWord_apply, fourPairs_epr, fourPairs_epr, firstHalf_pairBits, secondHalf_pairBits]
  simp only [backward_injective.eq_iff]

private def bitValue (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] private theorem bitValue_xor (a b : Bool) :
    bitValue (xor a b) = bitValue a + bitValue b := by
  cases a <;> cases b <;> decide

private theorem bitValue_and (a b : Bool) : bitValue (a && b) = bitValue a * bitValue b := by
  cases a <;> cases b <;> decide

private theorem parity_preserved (a b : Bits 4) :
    (∑ j : Fin 4, bitValue (backward a j) * bitValue (backwardReverseControls b j)) =
      ∑ j : Fin 4, bitValue (a j) * bitValue (b j) := by
  simp [Fin.sum_univ_four, backward, backwardReverseControls]
  ring_nf
  simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero]

private theorem sign_sum {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    PauliBinary.sign (∑ j ∈ s, f j) = ∏ j ∈ s, PauliBinary.sign (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, PauliBinary.sign_add, ih]

private theorem fourPairs_hadamardPair (x : Bits 8) :
    fourPairs hadamardPair x =
      (1 / 2 : ℂ) ^ 4 * PauliBinary.sign (∑ j : Fin 4, bitValue (firstHalf x j) * bitValue (secondHalf x j)) := by
  have hEntry (a b : Bool) :
      hadamardPair a b = (1 / 2 : ℂ) * PauliBinary.sign (bitValue a * bitValue b) := by
    rw [← bitValue_and]
    cases a <;> cases b <;> simp [hadamardPair, bitValue]
  simp only [fourPairs, hEntry, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, sign_sum]

/-- The honest four-Hadamard-pair input is fixed before measurement. -/
theorem run_hadamardWord_fourPairs : runLayer hadamardWord (fourPairs hadamardPair) = fourPairs hadamardPair := by
  funext x
  rw [run_hadamardWord_apply, fourPairs_hadamardPair, fourPairs_hadamardPair, firstHalf_pairBits,
    secondHalf_pairBits, parity_preserved]

/-- Forward propagation of the four bit-flip components in the paper's table. -/
def propagatedX (x : Bits 4) : Bits 4 :=
  ![xor (x 0) (x 2), xor (x 1) (x 0), x 2, xor (x 3) (x 2)]

/-- Forward propagation of the four phase-flip components in the paper's table. -/
def propagatedZ (z : Bits 4) : Bits 4 :=
  ![xor (z 0) (z 1), z 1, xor (xor (z 0) (z 1)) (xor (z 2) (z 3)), z 3]

private theorem bitValue_injective : Function.Injective bitValue := by
  intro a b
  cases a <;> cases b <;> decide

private theorem backward_propagatedX (x a : Bits 4) :
    backward (fun j => xor (x j) (propagatedX a j)) = fun j => xor (backward x j) (a j) := by
  funext j
  apply bitValue_injective
  fin_cases j <;> simp [backward, propagatedX] <;> ring_nf
  all_goals simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero]

private theorem backwardReverseControls_propagatedZ (x a : Bits 4) :
    backwardReverseControls (fun j => xor (x j) (propagatedZ a j)) =
      fun j => xor (backwardReverseControls x j) (a j) := by
  funext j
  apply bitValue_injective
  fin_cases j <;> simp [backwardReverseControls, propagatedZ] <;> ring_nf
  all_goals simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero, zero_add]

private theorem backward_phase (z x : Bits 4) :
    (∑ j : Fin 4, bitValue (z j) * bitValue (backward x j)) =
      ∑ j : Fin 4, bitValue (propagatedZ z j) * bitValue (x j) := by
  simp [Fin.sum_univ_four, backward, propagatedZ]
  ring

private theorem backwardReverseControls_phase (z x : Bits 4) :
    (∑ j : Fin 4, bitValue (z j) * bitValue (backwardReverseControls x j)) =
      ∑ j : Fin 4, bitValue (propagatedX z j) * bitValue (x j) := by
  simp [Fin.sum_univ_four, backwardReverseControls, propagatedX]
  ring

/-- Raw amplitude action of a binary Pauli label in X-then-Z matrix-product order. -/
def xzAction (a z : Bits 4) (ψ : QState 4) : QState 4 :=
  fun x =>
    let y : Bits 4 := fun j => xor (x j) (a j)
    PauliBinary.sign (∑ j : Fin 4, bitValue (z j) * bitValue (y j)) * ψ y

/-- Exact propagation of arbitrary binary Pauli labels through the three-CNOT circuit. -/
theorem run_word_xzAction (a z : Bits 4) (ψ : QState 4) :
    runLayer word (xzAction a z ψ) = xzAction (propagatedX a) (propagatedZ z) (runLayer word ψ) := by
  funext x
  rw [run_word_apply, xzAction, xzAction, run_word_apply]
  dsimp only
  simp_rw [← congrFun (backward_propagatedX x a)]
  rw [backward_phase]

/-- Reversing controls interchanges the two propagation patterns. -/
theorem run_reverseControlsWord_xzAction (a z : Bits 4) (ψ : QState 4) :
    runLayer reverseControlsWord (xzAction a z ψ) =
      xzAction (propagatedZ a) (propagatedX z) (runLayer reverseControlsWord ψ) := by
  funext x
  rw [run_reverseControlsWord_apply, xzAction, xzAction, run_reverseControlsWord_apply]
  dsimp only
  simp_rw [← congrFun (backwardReverseControls_propagatedZ x a)]
  rw [backwardReverseControls_phase]

section OneBadZero

open QAlgorithms.Stabilizer

/-- The other three inputs are zero. The faulty input is an arbitrary vector, so it can
include coherent terms from an arbitrary local operator applied to its input. -/
def faultyZeroInput (i : Fin 4) (bad : Bool → ℂ) : QState 4 :=
  fun x => if ∀ j : Fin 4, j ≠ i → x j = false then bad (x i) else 0

/-- The two logical Z checks for zero-state distillation. The X measurement on copy 3
has both outcomes accepted. -/
def acceptZero (ψ : QState 4) : QState 4 :=
  fun x => if x 1 = false ∧ x 3 = false then ψ x else 0

/-- Kept bit under the paper's output Pauli for a zero input, with zero-based copy indices.
The output Z component fixes the ideal zero vector. -/
def zeroOutputBit (i : Fin 4) (q : Bits 4) : Bool := ![q 1, false, q 3, false] i

private theorem xor_eq_false_iff (a b : Bool) : xor a b = false ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem check_survivor (i : Fin 4) (x q : Bits 4)
    (h₁ : x 1 = false) (h₃ : x 3 = false) (h₀ : q 0 = false)
    (hInput : ∀ j : Fin 4, j ≠ i → backward (fun j => xor (x j) (q j)) j = false) :
    x 0 = zeroOutputBit i q := by
  fin_cases i
  · have hA := hInput 1 (by decide)
    have hB := hInput 2 (by decide)
    simp [backward, h₁, h₀] at hA hB
    simpa [zeroOutputBit, hB, xor_eq_false_iff, eq_comm] using hA
  · have hA := hInput 0 (by decide)
    have hB := hInput 2 (by decide)
    simp [backward, h₀] at hA hB
    simpa [zeroOutputBit, hB] using hA
  · have hA := hInput 0 (by decide)
    have hB := hInput 3 (by decide)
    simp [backward, h₃, h₀] at hA hB
    simpa [zeroOutputBit] using hA.trans hB.symm
  · have hA := hInput 0 (by decide)
    have hB := hInput 2 (by decide)
    simp [backward, h₀] at hA hB
    simpa [zeroOutputBit, hB] using hA

/-- Every measured Pauli acts as its computational-basis translation with a scalar
coefficient. Keep the scalar explicit so the coherent one-bad input can be treated directly. -/
noncomputable def withMeasuredPauli (P : PauliString 4) (ψ : QState 4) : QState 4 :=
  (act P.toMatrix (WithLp.toLp 2 ψ)).ofLp

private theorem measuredPauli_pullback (P : PauliString 4) (ψ : QState 4) (x : Bits 4) :
    let y := (PauliBinary.bitsEquiv 4).symm x
    let q := bitsOfZMod (PauliBinary.xWord P)
    withMeasuredPauli P ψ x =
      PauliBinary.scalar P * PauliBinary.sign (PauliBinary.zWord P ⬝ᵥ (y + PauliBinary.xWord P)) *
        ψ (fun j => xor (x j) (q j)) := by
  let y := (PauliBinary.bitsEquiv 4).symm x
  let q := PauliBinary.xWord P
  have hy : bitsOfZMod y = x := (PauliBinary.bitsEquiv 4).apply_symm_apply x
  have hAdd : bitsOfZMod (y + q) = fun j => xor (x j) (bitsOfZMod q j) := by
    rw [← hy]
    funext j
    have hCoord : ∀ a b : ZMod 2, decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by decide
    exact hCoord (y j) (q j)
  have hAct := PauliBinary.act_apply P (WithLp.toLp 2 ψ) y
  change _ = PauliBinary.scalar P * PauliBinary.sign (PauliBinary.zWord P ⬝ᵥ (y + q)) *
    ψ (bitsOfZMod (y + q)) at hAct
  rw [hAdd, hy] at hAct
  exact hAct

private theorem accepted_zero_support (i : Fin 4) (bad : Bool → ℂ) (P : PauliString 4)
    (hP : P.ops 0 = .I) (x : Bits 4)
    (hx : x 0 ≠ zeroOutputBit i (bitsOfZMod (PauliBinary.xWord P))) :
    acceptZero (withMeasuredPauli P (runLayer word (faultyZeroInput i bad))) x = 0 := by
  unfold acceptZero
  split
  · rename_i h
    rw [measuredPauli_pullback, run_word_apply]
    let q := bitsOfZMod (PauliBinary.xWord P)
    have hq : q 0 = false := by simp [q, bitsOfZMod, PauliBinary.xWord, PauliBinary.xBit, hP]
    have hBad : ¬ ∀ j : Fin 4, j ≠ i → backward (fun j => xor (x j) (q j)) j = false :=
      fun hIn => hx (check_survivor i x q h.1 h.2 hq hIn)
    dsimp only [q] at hBad
    rw [faultyZeroInput, if_neg hBad, mul_zero]
  · rfl

/-- In the accepted branch with one arbitrary bad zero-state input, the survivor factors
as the prescribed replacement output. The measured factor may be zero. -/
theorem oneBadZero_accepted (i : Fin 4) (bad : Bool → ℂ) (P : PauliString 4) (hP : P.ops 0 = .I) :
    ∃ measured : (Fin 3 → Bool) → ℂ,
      ∀ x, acceptZero (withMeasuredPauli P (runLayer word (faultyZeroInput i bad))) x =
        (if x 0 = zeroOutputBit i (bitsOfZMod (PauliBinary.xWord P)) then 1 else 0) *
        measured (fun j => x j.succ) := by
  let b := zeroOutputBit i (bitsOfZMod (PauliBinary.xWord P))
  let out := acceptZero (withMeasuredPauli P (runLayer word (faultyZeroInput i bad)))
  refine ⟨fun y => out (Fin.cons b y), ?_⟩
  intro x
  change out x = (if x 0 = b then 1 else 0) * out (Fin.cons b fun j => x j.succ)
  by_cases hx : x 0 = b
  · have hRebuild : Fin.cons b (fun j => x j.succ) = x := by
      funext j
      refine Fin.cases ?_ (fun j' => ?_) j
      · simpa using hx.symm
      · simp
    rw [if_pos hx, one_mul, hRebuild]
  · rw [if_neg hx, zero_mul]
    exact accepted_zero_support i bad P hP x hx

end OneBadZero

end QSampVerif.Distillation
