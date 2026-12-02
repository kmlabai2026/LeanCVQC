import Theorems.Lem_QSampVerif_DistillationCircuit
import Theorems.Lem_QSampVerif_DistillationSyndromes

set_option autoImplicit false

namespace QSampVerif.Distillation

open QAlgorithms

/-- The binary-basis pullback when the three CNOTs are applied independently at each
aligned coordinate of the four copies. -/
def transversalBackward {n : ℕ} (x : Fin 4 → Fin n → ZMod 2) : Fin 4 → Fin n → ZMod 2 :=
  ![x 0 + x 2, x 1 + (x 0 + x 2), x 2, x 3 + x 2]

theorem transversalBackward_coordinate {n : ℕ} (x : Fin 4 → Fin n → ZMod 2) (copy : Fin 4) (j : Fin n) :
    decide (transversalBackward x copy j = 1) = backward (fun k => decide (x k j = 1)) copy := by
  have h : ∀ a b : ZMod 2, decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by decide
  fin_cases copy <;> simp [transversalBackward, backward, h]

private theorem transversalBackward_add {n : ℕ} (x y : Fin 4 → Fin n → ZMod 2) :
    transversalBackward (x + y) = transversalBackward x + transversalBackward y := by
  funext j k
  fin_cases j <;> simp [transversalBackward] <;> abel

private theorem transversalBackward_propagatedX {n : ℕ} (x : Fin 4 → Fin n → ZMod 2) :
    transversalBackward (propagateXLabels x) = x := by
  funext j k
  fin_cases j <;> simp [transversalBackward, propagateXLabels] <;> ring_nf
  all_goals simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero]

private theorem propagateX_transversalBackward {n : ℕ} (x : Fin 4 → Fin n → ZMod 2) :
    propagateXLabels (transversalBackward x) = x := by
  funext j k
  fin_cases j <;> simp [transversalBackward, propagateXLabels] <;> ring_nf
  all_goals simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero]

private theorem transversalBackward_all_mem {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2))
    (x : Fin 4 → Fin n → ZMod 2) : (∀ j, transversalBackward x j ∈ V) ↔ ∀ j, x j ∈ V := by
  constructor
  · intro h j
    rw [← propagateX_transversalBackward x]
    fin_cases j <;> simp [propagateXLabels, h, V.add_mem]
  · intro h j
    fin_cases j <;> simp [transversalBackward, h, V.add_mem]

private theorem transversalBackward_phase {n : ℕ} (z x : Fin 4 → Fin n → ZMod 2) :
    (∑ j : Fin 4, z j ⬝ᵥ transversalBackward x j) =
      ∑ j : Fin 4, propagateZLabels z j ⬝ᵥ x j := by
  simp [Fin.sum_univ_four, transversalBackward, propagateZLabels, dotProduct_add, add_dotProduct]
  ring

/-- The four-copy tensor product, allowing a separate Pauli on each copy. -/
noncomputable def fourCSSWithPauli {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2)) (s : ℂ)
    (a z : Fin 4 → Fin n → ZMod 2) (x : Fin 4 → Fin n → ZMod 2) : ℂ :=
  ∏ j : Fin 4, cssWithPauli V s (a j) (z j) (x j)

private theorem sign_sum {I : Type*} (s : Finset I) (f : I → ZMod 2) :
    PauliBinary.sign (∑ j ∈ s, f j) = ∏ j ∈ s, PauliBinary.sign (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, PauliBinary.sign_add, ih]

open scoped Classical in
private theorem fourCSSWithPauli_formula {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2)) (s : ℂ)
    (a z x : Fin 4 → Fin n → ZMod 2) :
    fourCSSWithPauli V s a z x =
      if ∀ j : Fin 4, (x + a) j ∈ V
      then PauliBinary.sign (∑ j : Fin 4, z j ⬝ᵥ (x + a) j) * s ^ 4 else 0 := by
  by_cases h : ∀ j : Fin 4, (x + a) j ∈ V
  · rw [if_pos h]
    have hMem (j : Fin 4) : x j + a j ∈ V := h j
    simp only [fourCSSWithPauli, cssWithPauli, cssAmplitudes, if_pos (hMem _), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, sign_sum, Pi.add_apply]
  · rw [if_neg h, fourCSSWithPauli]
    push Not at h
    obtain ⟨j, hj⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    have hNe : x j + a j ∉ V := hj
    simp [cssWithPauli, cssAmplitudes, hNe]

/-- Propagate labels for every physical coordinate at once in the common CSS basis. -/
theorem fourCSSWithPauli_transversalBackward {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2)) (s : ℂ)
    (a z x : Fin 4 → Fin n → ZMod 2) :
    fourCSSWithPauli V s a z (transversalBackward x) =
      fourCSSWithPauli V s (propagateXLabels a) (propagateZLabels z) x := by
  classical
  rw [fourCSSWithPauli_formula, fourCSSWithPauli_formula]
  have he : transversalBackward x + a = transversalBackward (x + propagateXLabels a) := by
    rw [transversalBackward_add, transversalBackward_propagatedX]
  rw [he]
  by_cases h : ∀ j : Fin 4, (x + propagateXLabels a) j ∈ V
  · rw [if_pos ((transversalBackward_all_mem V _).mpr h), if_pos h, transversalBackward_phase]
  · rw [if_neg (fun ht => h ((transversalBackward_all_mem V _).mp ht)), if_neg h]

/-- In the common CSS basis, four identical ideal inputs are unchanged before checks. -/
theorem fourCSS_ideal_transversalBackward {n : ℕ} (V : AddSubgroup (Fin n → ZMod 2)) (s : ℂ)
    (x : Fin 4 → Fin n → ZMod 2) :
    (∏ j : Fin 4, cssAmplitudes V s (transversalBackward x j)) =
      ∏ j : Fin 4, cssAmplitudes V s (x j) := by
  have hx : propagateXLabels (0 : Fin 4 → Fin n → ZMod 2) = 0 := by
    funext j
    fin_cases j <;> simp [propagateXLabels]
  have hz : propagateZLabels (0 : Fin 4 → Fin n → ZMod 2) = 0 := by
    funext j
    fin_cases j <;> simp [propagateZLabels]
  simpa only [hx, hz, fourCSSWithPauli, cssWithPauli, Pi.zero_apply, zero_dotProduct,
    PauliBinary.sign_zero, one_mul, add_zero] using fourCSSWithPauli_transversalBackward V s 0 0 x

end QSampVerif.Distillation
