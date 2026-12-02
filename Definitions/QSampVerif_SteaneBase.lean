import Definitions.Def_QSampVerif_cssGroup

set_option autoImplicit false

namespace QSampVerif.Steane

open QAlgorithms
open scoped Matrix

/-- The seven nonzero binary columns, ordered by their binary values. -/
def checkMatrix : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  !![1, 0, 1, 0, 1, 0, 1;
     0, 1, 1, 0, 0, 1, 1;
     0, 0, 0, 1, 1, 1, 1]

/-- The row space used for both types of check in the seven-qubit Steane code. -/
def checkSpace : Submodule (ZMod 2) (Fin 7 → ZMod 2) :=
  LinearMap.range checkMatrix.vecMulLinear

/-- The word representing the transversal logical Pauli. -/
def transversalWord : Fin 7 → ZMod 2 := fun _ => 1

/-- The Hamming weight of a binary word. -/
def binaryWeight {ι : Type*} [Fintype ι] (x : ι → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ 0).card

lemma mem_binDual_checkSpace_iff (x : Fin 7 → ZMod 2) :
    x ∈ binDual checkSpace ↔ checkMatrix *ᵥ x = 0 := by
  change (∀ w ∈ checkSpace, w ⬝ᵥ x = 0) ↔ _
  constructor
  · intro h
    ext i
    have hw : checkMatrix.row i ∈ checkSpace :=
      ⟨Pi.single i 1, Matrix.single_one_vecMul i checkMatrix⟩
    exact h _ hw
  · rintro hx _ ⟨a, rfl⟩
    change (a ᵥ* checkMatrix) ⬝ᵥ x = 0
    rw [← Matrix.dotProduct_mulVec, hx, dotProduct_zero]

private lemma coefficients_injective : Function.Injective checkMatrix.vecMulLinear := by
  decide

lemma finrank_checkSpace : Module.finrank (ZMod 2) checkSpace = 3 := by
  rw [checkSpace, LinearMap.finrank_range_of_inj coefficients_injective]
  simp

private lemma checkSpace_orthogonal_coefficients :
    ∀ a : Fin 3 → ZMod 2, checkMatrix *ᵥ (a ᵥ* checkMatrix) = 0 := by
  decide

lemma checkSpace_le_binDual : checkSpace ≤ binDual checkSpace := by
  intro x hx
  obtain ⟨a, rfl⟩ := hx
  exact (mem_binDual_checkSpace_iff _).2 (checkSpace_orthogonal_coefficients a)

lemma transversalWord_mem_binDual : transversalWord ∈ binDual checkSpace := by
  rw [mem_binDual_checkSpace_iff]
  decide

private lemma coefficients_even :
    ∀ a : Fin 3 → ZMod 2, transversalWord ⬝ᵥ (a ᵥ* checkMatrix) = 0 := by
  decide

lemma checkSpace_even {x : Fin 7 → ZMod 2} (hx : x ∈ checkSpace) : transversalWord ⬝ᵥ x = 0 := by
  obtain ⟨a, rfl⟩ := hx
  exact coefficients_even a

lemma transversalWord_odd : transversalWord ⬝ᵥ transversalWord = 1 := by decide

set_option maxRecDepth 8192 in
private lemma coordinate_decomposition : ∀ x : Fin 7 → ZMod 2, checkMatrix *ᵥ x = 0 →
    ∃ (a : Fin 3 → ZMod 2) (b : ZMod 2), x = a ᵥ* checkMatrix + b • transversalWord := by
  decide

/-- Each binary word orthogonal to the checks has a check-space part and one parity bit. -/
lemma mem_binDual_checkSpace_iff_parts (x : Fin 7 → ZMod 2) :
    x ∈ binDual checkSpace ↔ ∃ u ∈ checkSpace, ∃ b : ZMod 2, x = u + b • transversalWord := by
  constructor
  · intro hx
    obtain ⟨a, b, hab⟩ := coordinate_decomposition x ((mem_binDual_checkSpace_iff x).1 hx)
    exact ⟨a ᵥ* checkMatrix, ⟨a, rfl⟩, b, hab⟩
  · rintro ⟨u, hu, b, rfl⟩
    exact (binDual checkSpace).add_mem (checkSpace_le_binDual hu)
      ((binDual checkSpace).smul_mem b transversalWord_mem_binDual)

/-- Inside the dual, the check space is exactly the even-parity subspace. -/
lemma mem_checkSpace_iff (x : Fin 7 → ZMod 2) :
    x ∈ checkSpace ↔ x ∈ binDual checkSpace ∧ transversalWord ⬝ᵥ x = 0 := by
  constructor
  · intro hx
    exact ⟨checkSpace_le_binDual hx, checkSpace_even hx⟩
  · rintro ⟨hx, hxEven⟩
    obtain ⟨u, hu, b, rfl⟩ := (mem_binDual_checkSpace_iff_parts x).1 hx
    have hb : b = 0 := by simpa [dotProduct_add, dotProduct_smul, checkSpace_even hu,
      transversalWord_odd] using hxEven
    simpa [hb] using hu

private lemma odd_coset_weight :
    ∀ a : Fin 3 → ZMod 2, 3 ≤ binaryWeight (a ᵥ* checkMatrix + transversalWord) := by
  decide

private lemma bit_cases : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide

/-- A dual word outside the check space acts as a nontrivial binary logical operator. -/
lemma logical_weight_ge_three {x : Fin 7 → ZMod 2}
    (hx : x ∈ binDual checkSpace) (hNotCheck : x ∉ checkSpace) : 3 ≤ binaryWeight x := by
  obtain ⟨u, hu, b, rfl⟩ := (mem_binDual_checkSpace_iff_parts x).1 hx
  have hb : b = 1 := by
    rcases bit_cases b with hb | hb
    · exact (hNotCheck (by simpa [hb] using hu)).elim
    · exact hb
  obtain ⟨a, rfl⟩ := hu
  simpa [hb] using odd_coset_weight a

/-- A weight-three word that attains the minimum in the odd coset. -/
def minimalLogicalWord : Fin 7 → ZMod 2 := ![1, 1, 1, 0, 0, 0, 0]

lemma minimalLogicalWord_mem_binDual : minimalLogicalWord ∈ binDual checkSpace := by
  rw [mem_binDual_checkSpace_iff]
  decide

lemma minimalLogicalWord_not_mem_checkSpace : minimalLogicalWord ∉ checkSpace := by
  intro hw
  have h := checkSpace_even hw
  have hp : transversalWord ⬝ᵥ minimalLogicalWord = 1 := by decide
  rw [hp] at h
  contradiction

lemma binaryWeight_minimalLogicalWord : binaryWeight minimalLogicalWord = 3 := by decide

end QSampVerif.Steane
