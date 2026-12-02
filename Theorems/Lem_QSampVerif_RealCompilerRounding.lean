import Definitions.Def_QSampVerif_TargetCircuit
import Mathlib.NumberTheory.Real.Irrational

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- Gate set of the real target used by the verification protocol in Sections 11 and 14. -/
inductive RealInstr (n : ℕ) where
  | h (i : Fin n)
  | ccz (i j k : Fin n)

namespace RealInstr

/-- Hadamard evaluation and the sign applied by controlled-controlled Z. -/
noncomputable def apply {n : ℕ} (g : RealInstr n) (ψ : Qubits n → ℝ) : Qubits n → ℝ :=
  match g with
  | .h i => fun x => (Real.sqrt 2)⁻¹ *
      (ψ (Function.update x i false) + if x i then -ψ (Function.update x i true)
        else ψ (Function.update x i true))
  | .ccz i j k => fun x => if x i && x j && x k then -ψ x else ψ x

private def integerStep {n : ℕ} (g : RealInstr n) (ψ : Qubits n → ℤ) : Qubits n → ℤ :=
  match g with
  | .h i => fun x => ψ (Function.update x i false) +
      if x i then -ψ (Function.update x i true) else ψ (Function.update x i true)
  | .ccz i j k => fun x => if x i && x j && x k then -ψ x else ψ x

private def hadamardCount {n : ℕ} (g : RealInstr n) : ℕ :=
  match g with
  | .h _ => 1
  | .ccz _ _ _ => 0

private theorem apply_integer_scaled {n : ℕ} (g : RealInstr n) (h : ℕ) (ψ : Qubits n → ℤ) :
    g.apply (fun x => (Real.sqrt 2)⁻¹ ^ h * ψ x) =
      fun x => (Real.sqrt 2)⁻¹ ^ (h + g.hadamardCount) * (g.integerStep ψ x : ℝ) := by
  funext x
  cases g with
  | h i =>
    cases hx : x i <;>
      simp [apply, integerStep, hadamardCount, hx, pow_succ] <;> ring
  | ccz i j k =>
    simp only [apply, integerStep, hadamardCount, add_zero]
    split <;> push_cast <;> ring

/-- Evaluate a real gate sequence from a computational-basis input. -/
noncomputable def run {n : ℕ} (c : List (RealInstr n)) (input : Qubits n) : Qubits n → ℝ :=
  c.foldl (fun ψ g => g.apply ψ) (fun x => if x = input then 1 else 0)

private theorem run_integer_scaled {n : ℕ} (c : List (RealInstr n)) (input : Qubits n) :
    ∃ (h : ℕ) (num : Qubits n → ℤ), run c input = fun x => (Real.sqrt 2)⁻¹ ^ h * num x := by
  induction c using List.reverseRecOn with
  | nil =>
    refine ⟨0, fun x => if x = input then 1 else 0, ?_⟩
    funext x
    by_cases hx : x = input <;> simp [run, hx]
  | append_singleton c g ih =>
    obtain ⟨h, num, hNum⟩ := ih
    refine ⟨h + g.hadamardCount, g.integerStep num, ?_⟩
    rw [run, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change g.apply (run c input) = _
    rw [hNum, apply_integer_scaled]

/-- Any event that depends on computational-basis output bits of an H/CCZ circuit started
in a computational basis state has a dyadic probability. Extra wires may be discarded by
including their outcomes in the event sum. -/
theorem event_probability_dyadic {n : ℕ} (c : List (RealInstr n)) (input : Qubits n)
    (E : Finset (Qubits n)) :
    ∃ (a : ℤ) (h : ℕ), (∑ x ∈ E, (run c input x) ^ 2) = (a : ℝ) / 2 ^ h := by
  obtain ⟨h, num, hNum⟩ := run_integer_scaled c input
  refine ⟨∑ x ∈ E, (num x) ^ 2, h, ?_⟩
  have hScale : ((Real.sqrt 2)⁻¹ ^ h) ^ 2 = (2 : ℝ)⁻¹ ^ h := by
    rw [← pow_mul, mul_comm h, pow_mul, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp_rw [hNum, mul_pow, hScale, ← Finset.mul_sum, Int.cast_sum, Int.cast_pow]
  rw [inv_pow, div_eq_inv_mul]

end RealInstr

/-- The one-qubit, three-instruction target H–T–H, measured in the computational basis. -/
def hthTarget : TargetCircuit where
  n := 1
  circ := [[.h 0], [.t 0], [.h 0]]
  outW := [0]

theorem hthTarget_valid : hthTarget.Valid := by
  change ([0] : List (Fin 1)).Nodup ∧
    ∀ l ∈ ([[.h 0], [.t 0], [.h 0]] : Layered 1), LayerOk l
  simp [LayerOk]

private theorem hth_amplitude : runLayered hthTarget.circ (zeroState hthTarget.n) (fun _ => false) =
    (1 + Complex.exp (Complex.I * Real.pi / 4)) / 2 := by
  simp [hthTarget, runLayered, runLayer, Instr.apply, apply1, hMat, tMat, zeroState,
    Function.update]
  have hSq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hNe : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp
  ring_nf
  rw [hSq]
  ring

/-- The probability of zero for H–T–H is `(2 + √2) / 4`. -/
theorem hthTarget_output_zero : hthTarget.outputDist (fun _ => false) = (2 + Real.sqrt 2) / 4 := by
  let first : Fin hthTarget.outW.length := ⟨0, by decide⟩
  have hRead (w : Qubits hthTarget.n) : (∀ j, w (hthTarget.outW.get j) = false) ↔
      w = fun _ => false := by
    constructor
    · intro h
      funext i
      have hi : i = hthTarget.outW.get first := by
        apply Fin.ext
        have hiLt := i.isLt
        change i.val < 1 at hiLt
        change i.val = 0
        omega
      rw [hi]
      exact h first
    · rintro rfl
      exact fun _ => rfl
  change (∑ w : Qubits hthTarget.n, if (∀ j, w (hthTarget.outW.get j) = false) then
    ‖runLayered hthTarget.circ (zeroState hthTarget.n) w‖ ^ 2 else 0) = _
  simp_rw [hRead, Fintype.sum_ite_eq', hth_amplitude, Complex.sq_norm, Complex.normSq_apply]
  rw [show Complex.I * (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [Complex.mul_re, Complex.mul_im, Real.cos_pi_div_four, Real.sin_pi_div_four]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Exact compilation to H/CCZ cannot preserve even this single output event. The obstruction
also holds with extra wires and arbitrary deterministic processing of the measured bits. -/
theorem hthTarget_no_exact_real_output {n : ℕ} (c : List (RealInstr n)) (input : Qubits n)
    (E : Finset (Qubits n)) :
    (∑ x ∈ E, (RealInstr.run c input x) ^ 2) ≠ hthTarget.outputDist (fun _ => false) := by
  obtain ⟨a, h, hDyadic⟩ := RealInstr.event_probability_dyadic c input E
  have hIrrational : Irrational ((2 + Real.sqrt 2) / 4) := by
    simpa using ((irrational_sqrt_two.ratCast_add 2).div_ratCast (q := 4) (by decide))
  rw [hDyadic, hthTarget_output_zero]
  intro hEq
  apply hIrrational
  refine ⟨(a : ℚ) / 2 ^ h, ?_⟩
  simpa using hEq

end QSampVerif
