import Theorems.Lem_QSampVerif_RealGateCompilation

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix

theorem run_hadamards_basis {n : ℕ} (wires : List (Fin n)) (hNodup : wires.Nodup)
    (b x : Qubits n) (hBasis : ∀ i ∈ wires, b i = false) :
    RealInstr.run (wires.map RealInstr.h) b x =
      if ∀ i, i ∉ wires → x i = b i then (Real.sqrt 2)⁻¹ ^ wires.length else 0 := by
  induction wires using List.reverseRecOn generalizing x with
  | nil =>
    have hEq : (∀ i : Fin n, i ∉ ([] : List (Fin n)) → x i = b i) ↔ x = b := by
      simp [funext_iff]
    rw [if_congr hEq rfl rfl]
    simp [RealInstr.run]
  | append_singleton wires i ih =>
    have hParts := List.nodup_append.mp hNodup
    have hi : i ∉ wires := fun hm => hParts.2.2 i hm i List.mem_cons_self rfl
    have hFalse :
        (∀ j, j ∉ wires → (Function.update x i false) j = b j) ↔
          ∀ j, j ∉ wires ++ [i] → x j = b j := by
      constructor
      · intro h j hj
        have hNot : j ∉ wires ∧ j ≠ i := by
          simpa only [List.mem_append, List.mem_singleton, not_or] using hj
        simpa only [Function.update_of_ne hNot.2] using h j hNot.1
      · intro h j hj
        by_cases hji : j = i
        · simp [hji, hBasis i (by simp)]
        · rw [Function.update_of_ne hji]
          exact h j (by simp [List.mem_append, hj, hji])
    have hTrue : ¬ (∀ j, j ∉ wires → (Function.update x i true) j = b j) := by
      intro h
      simpa [hBasis i (by simp)] using h i hi
    simp only [List.map_append, List.map_cons, List.map_nil, RealInstr.run, List.foldl_append,
      List.foldl_cons, List.foldl_nil, List.length_append, List.length_cons, List.length_nil, pow_succ]
    change (RealInstr.h i).apply (RealInstr.run (wires.map RealInstr.h) b) x = _
    have hOld : ∀ j ∈ wires, b j = false := fun j hj => hBasis j (List.mem_append_left _ hj)
    simp only [RealInstr.apply, ih hParts.1 _ hOld, hFalse, hTrue, if_false, neg_zero, ite_self, add_zero]
    split <;> ring

private theorem run_hadamards_zero {n : ℕ} (wires : List (Fin n)) (hNodup : wires.Nodup)
    (x : Qubits n) :
    RealInstr.run (wires.map RealInstr.h) (fun _ => false) x =
      if ∀ i, i ∉ wires → x i = false then (Real.sqrt 2)⁻¹ ^ wires.length else 0 :=
  run_hadamards_basis wires hNodup _ x (by simp)

/-- The preparation word applies one Hadamard to each ticket wire. -/
def ticketHadamardWord (b : ℕ) : List (RealInstr b) :=
  (List.finRange b).map RealInstr.h

theorem length_ticketHadamardWord (b : ℕ) : (ticketHadamardWord b).length = b := by
  simp [ticketHadamardWord]

/-- From a zero ticket, the word prepares all bit strings at equal amplitude. -/
theorem run_ticketHadamardWord (b : ℕ) (x : Qubits b) :
    RealInstr.run (ticketHadamardWord b) (fun _ => false) x = (Real.sqrt 2)⁻¹ ^ b := by
  rw [ticketHadamardWord, run_hadamards_zero _ (List.nodup_finRange b)]
  simp

private theorem mulVec_wordMatrix {n : ℕ} (word : List (RealInstr n)) (v : Qubits n → ℝ) :
    RealInstr.wordMatrix word *ᵥ v = word.foldl (fun s g => g.apply s) v := by
  have h := congrArg (fun A : EuclideanSpace ℝ (Qubits n) →L[ℝ] EuclideanSpace ℝ (Qubits n) =>
    (A (WithLp.toLp 2 v)).ofLp) (RealInstr.toEuclideanCLM_wordMatrix word)
  simpa only [Matrix.ofLp_toEuclideanCLM, RealInstr.wordCLM_apply, WithLp.ofLp_toLp] using h

/-- Every entry of the all-zero column has the same amplitude. -/
theorem ticketHadamardWord_matrix_zero (b : ℕ) (x : Qubits b) :
    RealInstr.wordMatrix (ticketHadamardWord b) x (fun _ => false) = (Real.sqrt 2)⁻¹ ^ b := by
  let z : Qubits b := fun _ => false
  let M := RealInstr.wordMatrix (ticketHadamardWord b)
  have hV : (Pi.single z (1 : ℝ)) = fun y => if y = z then (1 : ℝ) else 0 := by
    funext y
    simp only [Pi.single_apply]
  have hAction : M *ᵥ Pi.single z 1 = RealInstr.run (ticketHadamardWord b) z := by
    change RealInstr.wordMatrix (ticketHadamardWord b) *ᵥ Pi.single z 1 = _
    rw [hV, mulVec_wordMatrix, RealInstr.run]
  change M x z = _
  calc
    _ = (M *ᵥ Pi.single z 1) x := by rw [Matrix.mulVec_single_one]; rfl
    _ = _ := by rw [hAction, run_ticketHadamardWord]

theorem ticketHadamardWord_amplitude_sq (b : ℕ) :
    (((Real.sqrt 2)⁻¹ : ℝ) ^ b) ^ 2 = 1 / (2 : ℝ) ^ b := by
  rw [← pow_mul, mul_comm b 2, pow_mul, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    inv_pow, one_div]

end QSampVerif
