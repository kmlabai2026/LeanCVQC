import Theorems.Lem_QSampVerif_RealGateCompilation

/-!
# Exact reversible gates from real Hadamard and CCZ gates

The phase gadget is the square of the quarter turn used in Takeuchi,
*Catalytic Transformation from Computationally Universal to Strictly
Universal Measurement-Based Quantum Computation*, Fig. 3(a) and Appendix B
(arXiv:2312.16433v2). Conjugating its target Toffoli with Hadamards gives CCZ,
so the quarter turn can be written as CCZ followed by Toffoli. The spectator
Hadamards in the displayed circuit cancel. The same figure gives the clean
bit flip via CNOT, controlled Z, and another CNOT between target Hadamards.
-/

set_option autoImplicit false

namespace QSampVerif.RealInstr

open QAlgorithms

/-- Evaluate a real word on an arbitrary amplitude vector. -/
noncomputable def evalWord {n : ℕ} (word : List (RealInstr n)) (ψ : Qubits n → ℝ) : Qubits n → ℝ :=
  word.foldl (fun v g => g.apply v) ψ

theorem evalWord_append {n : ℕ} (a b : List (RealInstr n)) (ψ : Qubits n → ℝ) :
    evalWord (a ++ b) ψ = evalWord b (evalWord a ψ) := List.foldl_append ..

@[simp] theorem evalWord_nil {n : ℕ} (ψ : Qubits n → ℝ) : evalWord [] ψ = ψ := rfl

@[simp] theorem evalWord_singleton {n : ℕ} (g : RealInstr n) (ψ : Qubits n → ℝ) :
    evalWord [g] ψ = g.apply ψ := rfl

theorem wordCLM_eq_evalWord {n : ℕ} (word : List (RealInstr n))
    (ψ : EuclideanSpace ℝ (Qubits n)) :
    wordCLM word ψ = WithLp.toLp 2 (evalWord word ψ.ofLp) := wordCLM_apply word ψ

/-- In a CCZ instruction the three wires are distinct. -/
def DistinctWires {n : ℕ} : RealInstr n → Prop
  | .h _ => True
  | .ccz i j k => i ≠ j ∧ i ≠ k ∧ j ≠ k

private noncomputable def phaseIf {n : ℕ} (f : Qubits n → Bool) (ψ : Qubits n → ℝ) : Qubits n → ℝ :=
  fun x => if f x then -ψ x else ψ x

private theorem h_phase_h {n : ℕ} (i : Fin n) (enabled : Qubits n → Bool)
    (hEnabled : ∀ x b, enabled (Function.update x i b) = enabled x) (ψ : Qubits n → ℝ) :
    (RealInstr.h i).apply (phaseIf (fun x => enabled x && x i) ((RealInstr.h i).apply ψ)) =
      fun x => ψ (Function.update x i (xor (x i) (enabled x))) := by
  funext x
  have hSq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  cases hE : enabled x <;> cases hi : x i <;>
    simp [RealInstr.apply, phaseIf, hEnabled, Function.update_idem, hE, hi]
  all_goals
    ring_nf
    rw [hSq]
    ring

private theorem update_of_value {n : ℕ} (x : Qubits n) (i : Fin n) (b : Bool) (h : x i = b) :
    Function.update x i b = x := by
  rw [← h, Function.update_eq_self]

private theorem h_involutive {n : ℕ} (i : Fin n) : Function.Involutive (RealInstr.h i).apply := by
  intro ψ
  have h := h_phase_h i (fun _ => false) (fun _ _ => rfl) ψ
  have hPhase : phaseIf (fun _ => false) ((RealInstr.h i).apply ψ) = (RealInstr.h i).apply ψ := by
    funext x
    simp [phaseIf]
  simp only [Bool.false_and, hPhase, Bool.xor_false, Function.update_eq_self] at h
  exact h

/-- Every elementary real instruction is its own inverse. -/
theorem apply_involutive {n : ℕ} (g : RealInstr n) : Function.Involutive g.apply := by
  cases g with
  | h i => exact h_involutive i
  | ccz i j k =>
    intro ψ
    funext x
    by_cases h : (x i && x j && x k) = true <;> simp [apply, h]

/-- The reverse gate list uncomputes any real word. -/
theorem evalWord_reverse_after {n : ℕ} (c : List (RealInstr n)) (ψ : Qubits n → ℝ) :
    evalWord c.reverse (evalWord c ψ) = ψ := by
  induction c generalizing ψ with
  | nil => rfl
  | cons g tail ih =>
    rw [List.reverse_cons, evalWord_append, evalWord_singleton]
    change g.apply (evalWord tail.reverse (evalWord tail (g.apply ψ))) = ψ
    rw [ih, apply_involutive g]

/-- A Hadamard and a distinct-wire CCZ implement Toffoli. -/
def ccxWord {n : ℕ} (i j k : Fin n) : List (RealInstr n) := [.h k, .ccz i j k, .h k]

theorem ccxWord_apply {n : ℕ} (i j k : Fin n) (hik : i ≠ k) (hjk : j ≠ k)
    (ψ : Qubits n → ℝ) :
    evalWord (ccxWord i j k) ψ = fun x => ψ (Function.update x k (xor (x k) (x i && x j))) :=
  h_ccz_h_apply i j k hik hjk ψ

private def quarterTurnWord {n : ℕ} (i j a : Fin n) : List (RealInstr n) :=
  .ccz i j a :: ccxWord i j a

private theorem quarterTurnWord_apply {n : ℕ} (i j a : Fin n) (hia : i ≠ a) (hja : j ≠ a)
    (ψ : Qubits n → ℝ) : evalWord (quarterTurnWord i j a) ψ =
      fun x => if x i && x j then
        (if x a then ψ (Function.update x a false) else -ψ (Function.update x a true))
      else ψ x := by
  change evalWord (ccxWord i j a) ((RealInstr.ccz i j a).apply ψ) = _
  rw [ccxWord_apply i j a hia hja]
  funext x
  cases hi : x i <;> cases hj : x j <;> cases ha : x a <;>
    simp [RealInstr.apply, Function.update_of_ne hia, Function.update_of_ne hja,
      hi, hj, update_of_value x a _ ha]

/-- Controlled Z from H and CCZ. The borrowed wire `a` can hold an arbitrary state. -/
def czWord {n : ℕ} (i j a : Fin n) : List (RealInstr n) :=
  quarterTurnWord i j a ++ quarterTurnWord i j a

theorem czWord_apply {n : ℕ} (i j a : Fin n) (hia : i ≠ a) (hja : j ≠ a)
    (ψ : Qubits n → ℝ) : evalWord (czWord i j a) ψ = fun x => if x i && x j then -ψ x else ψ x := by
  rw [czWord, evalWord_append, quarterTurnWord_apply i j a hia hja,
    quarterTurnWord_apply i j a hia hja]
  funext x
  cases hi : x i <;> cases hj : x j <;> cases ha : x a <;>
    simp [Function.update_of_ne hia, Function.update_of_ne hja, Function.update_idem,
      hi, hj, update_of_value x a _ ha]

/-- CNOT from H and CCZ. The borrowed wire is preserved for every input. -/
def cxWord {n : ℕ} (i j a : Fin n) : List (RealInstr n) := [.h j] ++ czWord i j a ++ [.h j]

theorem cxWord_apply {n : ℕ} (i j a : Fin n) (hij : i ≠ j) (hia : i ≠ a) (hja : j ≠ a)
    (ψ : Qubits n → ℝ) :
    evalWord (cxWord i j a) ψ = fun x => ψ (Function.update x j (xor (x j) (x i))) := by
  simp only [cxWord, evalWord_append, evalWord_singleton, czWord_apply i j a hia hja]
  exact h_phase_h j (fun x => x i) (fun x b => Function.update_of_ne hij b x) ψ

private theorem cx_cz_cx_apply {n : ℕ} (i j a : Fin n) (hij : i ≠ j) (hia : i ≠ a) (hja : j ≠ a)
    (ψ : Qubits n → ℝ) :
    evalWord (cxWord i j a ++ czWord i j a ++ cxWord i j a) ψ = phaseIf (fun x => !x j && x i) ψ := by
  simp only [evalWord_append, cxWord_apply i j a hij hia hja, czWord_apply i j a hia hja]
  funext x
  cases hi : x i <;> cases hj : x j <;>
    simp [phaseIf, Function.update_of_ne hij, Function.update_idem, hi, hj, update_of_value x j _ hj]

/-- An X gate on `i` when `z` is clean, with a borrowed wire `a` of arbitrary state. -/
def xWord {n : ℕ} (i z a : Fin n) : List (RealInstr n) :=
  [.h i] ++ (cxWord i z a ++ czWord i z a ++ cxWord i z a) ++ [.h i]

/-- On the full register, the circuit flips `i` exactly when wire `z` is zero. -/
theorem xWord_apply {n : ℕ} (i z a : Fin n) (hiz : i ≠ z) (hia : i ≠ a) (hza : z ≠ a)
    (ψ : Qubits n → ℝ) :
    evalWord (xWord i z a) ψ = fun x => ψ (Function.update x i (xor (x i) (!x z))) := by
  rw [xWord, evalWord_append, evalWord_append, evalWord_singleton, evalWord_singleton,
    cx_cz_cx_apply i z a hiz hia hza]
  exact h_phase_h i (fun x => !x z) (fun x b => by simp [Function.update_of_ne hiz.symm]) ψ

/-- When the amplitudes are supported on `z = 0`, this is exactly an unconditional X gate. -/
theorem xWord_apply_clean {n : ℕ} (i z a : Fin n) (hiz : i ≠ z) (hia : i ≠ a) (hza : z ≠ a)
    (ψ : Qubits n → ℝ) (hClean : ∀ x, x z = true → ψ x = 0) :
    evalWord (xWord i z a) ψ = fun x => ψ (Function.update x i (!x i)) := by
  rw [xWord_apply i z a hiz hia hza]
  funext x
  cases hz : x z
  · cases x i <;> rfl
  · have hx : (Function.update x i (!x i)) z = true := by
      rw [Function.update_of_ne hiz.symm, hz]
    simp [hClean _ hz, hClean _ hx, Function.update_eq_self]

/-- The clean Z phase is obtained by a Hadamard on either side of the clean X gate. -/
def zWord {n : ℕ} (i z a : Fin n) : List (RealInstr n) := [.h i] ++ xWord i z a ++ [.h i]

theorem zWord_apply {n : ℕ} (i z a : Fin n) (hiz : i ≠ z) (hia : i ≠ a) (hza : z ≠ a)
    (ψ : Qubits n → ℝ) :
    evalWord (zWord i z a) ψ = fun x => if !x z && x i then -ψ x else ψ x := by
  have hc := h_phase_h i (fun x => !x z) (fun x b => by simp [Function.update_of_ne hiz.symm])
    ((RealInstr.h i).apply ψ)
  rw [h_involutive i] at hc
  have h := congrArg (RealInstr.h i).apply hc
  rw [h_involutive i] at h
  rw [zWord, evalWord_append, evalWord_append, evalWord_singleton, evalWord_singleton,
    xWord_apply i z a hiz hia hza]
  exact h.symm

@[simp] theorem ccxWord_length {n : ℕ} (i j a : Fin n) : (ccxWord i j a).length = 3 := rfl
@[simp] theorem czWord_length {n : ℕ} (i j a : Fin n) : (czWord i j a).length = 8 := rfl
@[simp] theorem cxWord_length {n : ℕ} (i j a : Fin n) : (cxWord i j a).length = 10 := rfl
@[simp] theorem xWord_length {n : ℕ} (i z a : Fin n) : (xWord i z a).length = 30 := rfl
@[simp] theorem zWord_length {n : ℕ} (i z a : Fin n) : (zWord i z a).length = 32 := rfl

theorem ccxWord_distinct {n : ℕ} (i j a : Fin n) (hij : i ≠ j) (hia : i ≠ a) (hja : j ≠ a) :
    ∀ g ∈ ccxWord i j a, g.DistinctWires := by
  simp [ccxWord, DistinctWires, hij, hia, hja]

theorem czWord_distinct {n : ℕ} (i j a : Fin n) (hij : i ≠ j) (hia : i ≠ a) (hja : j ≠ a) :
    ∀ g ∈ czWord i j a, g.DistinctWires := by
  simp [czWord, quarterTurnWord, ccxWord, DistinctWires, hij, hia, hja]

theorem cxWord_distinct {n : ℕ} (i j a : Fin n) (hij : i ≠ j) (hia : i ≠ a) (hja : j ≠ a) :
    ∀ g ∈ cxWord i j a, g.DistinctWires := by
  simp [cxWord, czWord, quarterTurnWord, ccxWord, DistinctWires, hij, hia, hja]

theorem xWord_distinct {n : ℕ} (i z a : Fin n) (hiz : i ≠ z) (hia : i ≠ a) (hza : z ≠ a) :
    ∀ g ∈ xWord i z a, g.DistinctWires := by
  simp [xWord, cxWord, czWord, quarterTurnWord, ccxWord, DistinctWires, hiz, hia, hza]

theorem zWord_distinct {n : ℕ} (i z a : Fin n) (hiz : i ≠ z) (hia : i ≠ a) (hza : z ≠ a) :
    ∀ g ∈ zWord i z a, g.DistinctWires := by
  simp [zWord, xWord, cxWord, czWord, quarterTurnWord, ccxWord, DistinctWires, hiz, hia, hza]

open scoped Matrix

theorem mulVec_wordMatrix {n : ℕ} (word : List (RealInstr n)) (v : Qubits n → ℝ) :
    wordMatrix word *ᵥ v = evalWord word v := by
  induction word generalizing v with
  | nil => simp [wordMatrix]
  | cons g word ih =>
    change (wordMatrix word * g.matrix) *ᵥ v = evalWord word (g.apply v)
    rw [← Matrix.mulVec_mulVec, mulVec_matrix, ih]

theorem wordMatrix_append {n : ℕ} (a b : List (RealInstr n)) :
    wordMatrix (a ++ b) = wordMatrix b * wordMatrix a := by
  induction a with
  | nil => simp [wordMatrix]
  | cons g a ih =>
    simp only [List.cons_append, wordMatrix, ih, Matrix.mul_assoc]

@[simp] theorem matrix_conjTranspose {n : ℕ} (g : RealInstr n) : g.matrixᴴ = g.matrix := by
  ext x y
  cases g with
  | h i =>
    simp only [Matrix.conjTranspose_apply, star_trivial, matrix, hadamardMatrix, Matrix.submatrix_apply,
      Matrix.blockDiagonal_apply, Equiv.funSplitAt_apply]
    let a := fun z : {j : Fin n // j ≠ i} => x z.1
    let b := fun z : {j : Fin n // j ≠ i} => y z.1
    by_cases h : a = b
    · rw [if_pos h, if_pos h.symm]
      change (if y i && x i then -((Real.sqrt 2)⁻¹) else (Real.sqrt 2)⁻¹) =
        (if x i && y i then -((Real.sqrt 2)⁻¹) else (Real.sqrt 2)⁻¹)
      rw [Bool.and_comm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  | ccz i j k =>
    simp only [Matrix.conjTranspose_apply, star_trivial, matrix]
    by_cases h : x = y
    · subst y
      rfl
    · rw [cczMatrix, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]

theorem wordMatrix_reverse {n : ℕ} (word : List (RealInstr n)) :
    wordMatrix word.reverse = (wordMatrix word)ᴴ := by
  induction word with
  | nil => simp [wordMatrix]
  | cons g word ih =>
    rw [List.reverse_cons, wordMatrix_append, ih]
    change (1 * g.matrix) * (wordMatrix word)ᴴ = (wordMatrix word * g.matrix)ᴴ
    rw [Matrix.conjTranspose_mul, matrix_conjTranspose, one_mul]

theorem wordMatrix_reverse_mul {n : ℕ} (word : List (RealInstr n)) :
    wordMatrix word.reverse * wordMatrix word = 1 := by
  apply Matrix.mulVec_injective
  funext v
  rw [← Matrix.mulVec_mulVec, mulVec_wordMatrix, mulVec_wordMatrix, Matrix.one_mulVec,
    evalWord_reverse_after]

theorem wordMatrix_mul_reverse {n : ℕ} (word : List (RealInstr n)) :
    wordMatrix word * wordMatrix word.reverse = 1 := by
  simpa using wordMatrix_reverse_mul word.reverse

end QSampVerif.RealInstr
