import Theorems.Lem_QSampVerif_CCZUseTensorFactor
import Mathlib.Analysis.Matrix.Order

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open QAlgorithms
open scoped Matrix MatrixOrder ComplexOrder Classical

/-- Accepted local instrument families on disjoint coordinates give a joint
trace-nonincreasing instrument even when their inputs are entangled. -/
theorem tensorCopyKraus_accepted_budget {I K D : Type*}
    [Fintype I] [Fintype K] [Fintype D] [DecidableEq D]
    (family : I → K → Matrix D D ℂ)
    (hFamily : ∀ i, (∑ j, (family i j)ᴴ * family i j) ≤ 1) :
    (∑ j, (tensorCopyKraus family j)ᴴ * tensorCopyKraus family j) ≤ 1 := by
  classical
  have hExtra (i : I) : ∃ X : Matrix D D ℂ,
      1 - ∑ j, (family i j)ᴴ * family i j = Xᴴ * X := by
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.le_iff.mp (hFamily i)).nonneg
  choose X hX using hExtra
  let full (i : I) : Option K → Matrix D D ℂ := fun j => j.elim (X i) (family i)
  have hFull (i : I) : IsKrausFamily (full i) := by
    unfold IsKrausFamily
    rw [Fintype.sum_option]
    change (X i)ᴴ * X i + (∑ j, (family i j)ᴴ * family i j) = 1
    rw [← hX, sub_add_cancel]
  have hTotal := tensorCopyKraus_normalized full hFull
  unfold IsKrausFamily at hTotal
  let e : (I → K) ↪ (I → Option K) := ⟨fun j i => some (j i), by
    intro a b h
    funext i
    exact Option.some.inj (congrFun h i)⟩
  let S := (Finset.univ : Finset (I → K)).map e
  let G (j : I → Option K) := (tensorCopyKraus full j)ᴴ * tensorCopyKraus full j
  have hS : (∑ j ∈ S, G j) = ∑ j, (tensorCopyKraus family j)ᴴ * tensorCopyKraus family j := by
    rw [Finset.sum_map]
    rfl
  rw [← hS, Matrix.le_iff, ← hTotal,
    ← Finset.sum_sdiff_eq_sub (Finset.subset_univ S)]
  exact Matrix.posSemidef_sum _ (fun j _ => Matrix.posSemidef_conjTranspose_mul_self _)

/-- Moving an ideal unitary to the input of every accepted branch preserves
exactly the same joint trace-nonincreasing budget. -/
theorem postUnitary_accepted_budget {K D : Type*} [Fintype K] [Fintype D] [DecidableEq D]
    (family : K → Matrix D D ℂ) (U : Matrix D D ℂ) (hU : Uᴴ * U = 1)
    (hFamily : (∑ j, (family j)ᴴ * family j) ≤ 1) :
    (∑ j, (family j * U)ᴴ * (family j * U)) ≤ 1 := by
  have hPSD := (Matrix.le_iff.mp hFamily).conjTranspose_mul_mul_same U
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU] at hPSD
  apply Matrix.le_iff.mpr
  convert hPSD using 1
  rw [Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Prepare independent normalized auxiliary inputs, retain accepted local
instrument branches, and move each ideal inverse to its input. The resulting
coordinatewise post-injection faults still form a joint plaintext instrument. -/
theorem contractUseBranches_postUnitary_budget {I K M D : Type*} [Fintype I] [Fintype K]
    [Fintype M] [Fintype D] [DecidableEq D]
    (family : I → K → Matrix D (M × D) ℂ) (φ : I → M → ℂ)
    (U : I → Matrix D D ℂ)
    (hφ : ∀ i, (∑ m, star (φ i m) * φ i m) = 1)
    (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hFamily : ∀ i, (∑ j, (family i j)ᴴ * family i j) ≤ 1) :
    let post (i : I) (j : K) := contractUseBranch (family i j) (φ i) * U i
    (∑ j, (tensorCopyKraus post j)ᴴ * tensorCopyKraus post j) ≤ 1 := by
  dsimp only
  apply tensorCopyKraus_accepted_budget
  intro i
  apply postUnitary_accepted_budget _ (U i) (hU i)
  have h := contractUseBranch_budget (family i) (φ i) (hφ i) (by
    convert hFamily i using 1
    ext x y
    by_cases hxy : x = y <;> simp [Matrix.one_apply, hxy])
  convert h using 1
  ext x y
  by_cases hxy : x = y <;> simp [Matrix.one_apply, hxy]

/-- Refining each earlier plaintext instrument outcome by a conditional
accepted instrument preserves the full joint effect bound. -/
theorem acceptedInstrument_comp_budget {I A B C : Type*}
    [Fintype I] [Finite A] [Fintype B] [Fintype C] [DecidableEq B]
    {J : I → Type*} [∀ i, Fintype (J i)]
    (earlier : I → Matrix B A ℂ) (later : ∀ i, J i → Matrix C B ℂ)
    (hLater : ∀ i, (∑ j, (later i j)ᴴ * later i j) ≤ 1) :
    (∑ i, ∑ j, (later i j * earlier i)ᴴ * (later i j * earlier i)) ≤
      ∑ i, (earlier i)ᴴ * earlier i := by
  apply Matrix.le_iff.mpr
  rw [← Finset.sum_sub_distrib]
  apply Matrix.posSemidef_sum
  intro i _
  have h := (Matrix.le_iff.mp (hLater i)).conjTranspose_mul_mul_same (earlier i)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_sum, Matrix.sum_mul] at h
  convert h using 2
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end QSampVerif.CCZInjection
