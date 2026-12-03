import Theorems.Lem_QSampVerif_SourceBank
import Theorems.Lem_QSampVerif_HNProjectionIntersections

set_option autoImplicit false
set_option maxRecDepth 2000

namespace QSampVerif

open QAlgorithms HNTest
open scoped Matrix Kronecker

noncomputable def sourceTensor {k : ℕ} (U : Fin k → Matrix Bool Bool ℂ) : Matrix (Qubits k) (Qubits k) ℂ :=
  Matrix.of fun x y => ∏ i, U i (x i) (y i)

theorem sourceTensor_one (k : ℕ) : sourceTensor (fun _ : Fin k => 1) = 1 := by
  ext x y
  change (∏ i, (1 : Matrix Bool Bool ℂ) (x i) (y i)) = _
  by_cases h : x = y
  · subst y
    simp
  · rw [Matrix.one_apply_ne h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

theorem sourceTensor_mul {k : ℕ} (U V : Fin k → Matrix Bool Bool ℂ) :
    sourceTensor U * sourceTensor V = sourceTensor (fun i => U i * V i) := by
  classical
  ext x y
  simp only [Matrix.mul_apply, sourceTensor, Matrix.of_apply, ← Finset.prod_mul_distrib, Fintype.prod_sum]

theorem sourceTensor_star {k : ℕ} (U : Fin k → Matrix Bool Bool ℂ) :
    (sourceTensor U).map star = sourceTensor (fun i => (U i).map star) := by
  ext x y
  simp only [sourceTensor, Matrix.of_apply, Matrix.map_apply, star_prod]

/-- The tensor acting only at one coordinate, on a data word. -/
noncomputable def sourceSite {k : ℕ} (i : Fin k) (U : Matrix Bool Bool ℂ) :
    Matrix (Qubits k) (Qubits k) ℂ :=
  sourceTensor (fun j => if j = i then U else 1)

theorem sourceSite_apply {k : ℕ} (i : Fin k) (U : Matrix Bool Bool ℂ) (x y : Qubits k) :
    sourceSite i U x y = if ∀ j ≠ i, x j = y j then U (x i) (y i) else 0 := by
  classical
  unfold sourceSite sourceTensor
  simp only [Matrix.of_apply]
  by_cases he : ∀ j ≠ i, x j = y j
  · rw [if_pos he, Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      rw [if_neg hji, Matrix.one_apply, if_pos (he j hji)]
    · simp
  · rw [if_neg he]
    push Not at he
    obtain ⟨j, hji, hxy⟩ := he
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hji, Matrix.one_apply_ne hxy])

theorem sourceSite_one {k : ℕ} (i : Fin k) : sourceSite i 1 = 1 := by
  simpa only [sourceSite, ite_self] using sourceTensor_one k

theorem sourceSite_add {k : ℕ} (i : Fin k) (U V : Matrix Bool Bool ℂ) :
    sourceSite i (U + V) = sourceSite i U + sourceSite i V := by
  ext x y
  simp only [Matrix.add_apply, sourceSite_apply]
  split <;> simp_all

theorem sourceSite_smul {k : ℕ} (i : Fin k) (c : ℂ) (U : Matrix Bool Bool ℂ) :
    sourceSite i (c • U) = c • sourceSite i U := by
  ext x y
  simp only [Matrix.smul_apply, sourceSite_apply]
  split <;> simp_all

theorem sourceSite_mulVec {k : ℕ} (i : Fin k) (U : Matrix Bool Bool ℂ) (x : Qubits k) (ψ : Qubits k → ℂ) :
    (sourceSite i U).mulVec ψ x = ∑ b : Bool, U (x i) b * ψ (Function.update x i b) := by
  classical
  let el : Bool ↪ Qubits k := ⟨fun b => Function.update x i b, by
    intro a b h
    simpa only [Function.update_self] using congrFun h i⟩
  let f (y : Qubits k) := sourceSite i U x y * ψ y
  have hx (b : Bool) : f (el b) = U (x i) b * ψ (Function.update x i b) := by
    have h : ∀ j ≠ i, x j = el b j := fun j hji => (Function.update_of_ne hji b x).symm
    simp only [f, sourceSite_apply, if_pos h]
    change U (x i) (Function.update x i b i) * ψ (Function.update x i b) = _
    rw [Function.update_self]
  let s := Finset.univ.map el
  have hsum : (∑ y ∈ s, f y) = ∑ y, f y := by
    apply Finset.sum_subset (Finset.subset_univ s)
    intro y _ hy
    have he : ¬∀ j ≠ i, x j = y j := by
      intro h
      have hh : el (y i) = y := by
        funext j
        by_cases hj : j = i
        · subst j
          exact Function.update_self _ _ _
        · exact (Function.update_of_ne hj _ _).trans (h j hj)
      exact hy (Finset.mem_map.mpr ⟨y i, Finset.mem_univ _, hh⟩)
    simp [f, sourceSite_apply, he]
  change (∑ y, f y) = _
  rw [← hsum, Finset.sum_map]
  exact Finset.sum_congr rfl fun b _ => hx b

private theorem sourceTensorPartial_mul {k : ℕ} (U : Fin k → Matrix Bool Bool ℂ)
    (l : List (Fin k)) (h : l.Nodup) :
    projectorProduct (fun i => sourceSite i (U i)) l =
      sourceTensor (fun i => if i ∈ l then U i else 1) := by
  induction l with
  | nil => simpa only [projectorProduct, List.not_mem_nil, if_false] using (sourceTensor_one k).symm
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp h
    change sourceSite i (U i) * projectorProduct (fun j => sourceSite j (U j)) l = _
    rw [ih hl, sourceSite, sourceTensor_mul]
    apply congrArg sourceTensor
    funext j
    by_cases hji : j = i
    · subst j
      simp [hi]
    · simp [hji]

theorem sourceTensor_eq_siteProduct {k : ℕ} (U : Fin k → Matrix Bool Bool ℂ) :
    projectorProduct (fun i => sourceSite i (U i)) (List.finRange k) = sourceTensor U := by
  simpa using sourceTensorPartial_mul U (List.finRange k) (List.nodup_finRange k)

/-- Apply a data operator conditionally on the conjugation flag while
retaining the flag and residual register. -/
noncomputable def sourceFlaggedOperator {k : ℕ} (M : Type*) [DecidableEq M]
    (U : Bool → Matrix (Qubits k) (Qubits k) ℂ) :
    Matrix (Qubits k × (Bool × M)) (Qubits k × (Bool × M)) ℂ :=
  U false ⊗ₖ flagProjector M false + U true ⊗ₖ flagProjector M true

theorem sourceFlaggedOperator_one {k : ℕ} (M : Type*) [DecidableEq M] :
    sourceFlaggedOperator M (fun _ => (1 : Matrix (Qubits k) (Qubits k) ℂ)) = 1 := by
  ext ⟨x, b, i⟩ ⟨y, c, j⟩
  cases b <;> cases c <;>
    by_cases h : i = j <;> by_cases hxy : x = y <;>
      simp [sourceFlaggedOperator, flagProjector, Matrix.one_apply, h, hxy]

theorem sourceFlaggedOperator_mul {k : ℕ} (M : Type*) [Fintype M] [DecidableEq M]
    (U V : Bool → Matrix (Qubits k) (Qubits k) ℂ) :
    sourceFlaggedOperator M U * sourceFlaggedOperator M V = sourceFlaggedOperator M (fun b => U b * V b) := by
  simp only [sourceFlaggedOperator, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, flagProjector_mul,
    Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, Matrix.kronecker_zero, zero_add, add_zero]

theorem sourceFlaggedOperator_add {k : ℕ} (M : Type*) [DecidableEq M]
    (U V : Bool → Matrix (Qubits k) (Qubits k) ℂ) :
    sourceFlaggedOperator M (fun b => U b + V b) = sourceFlaggedOperator M U + sourceFlaggedOperator M V := by
  simp only [sourceFlaggedOperator, Matrix.add_kronecker]
  abel

theorem sourceFlaggedOperator_smul {k : ℕ} (M : Type*) [DecidableEq M] (c : ℂ)
    (U : Bool → Matrix (Qubits k) (Qubits k) ℂ) :
    sourceFlaggedOperator M (fun b => c • U b) = c • sourceFlaggedOperator M U := by
  simp only [sourceFlaggedOperator, Matrix.smul_kronecker, smul_add]

theorem sourceFlaggedOperator_mulVec {k : ℕ} {M : Type*} [Fintype M] [DecidableEq M]
    (U : Bool → Matrix (Qubits k) (Qubits k) ℂ) (ψ : Qubits k × (Bool × M) → ℂ)
    (x : Qubits k) (b : Bool) (j : M) :
    (sourceFlaggedOperator M U).mulVec ψ (x, b, j) = (U b).mulVec (fun y => ψ (y, b, j)) x := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, sourceFlaggedOperator, Matrix.add_apply,
    Matrix.kronecker_apply]
  apply Finset.sum_congr rfl
  intro y _
  cases b <;> simp [flagProjector, Matrix.diagonal_apply, Prod.mk.injEq]

theorem sourceExtractionProjector_eq_flaggedSites {k : ℕ} (W : Fin k → Fin 5) (v : Qubits k)
    (M : Type*) [Fintype M] [DecidableEq M] :
    sourceExtractionProjector W v M = projectorProduct (fun i =>
      sourceFlaggedOperator M (fun b =>
        sourceSite i (if b then (sourceTagState (W i, v i)).map star else sourceTagState (W i, v i)))) (List.finRange k) := by
  let A (b : Bool) (i : Fin k) := if b then (sourceTagState (W i, v i)).map star else sourceTagState (W i, v i)
  let U (b : Bool) := sourceTensor (A b)
  have hU : sourceExtractionProjector W v M = sourceFlaggedOperator M U := by
    unfold sourceExtractionProjector sourceFlaggedOperator
    have h₀ : U false = sourceBankState W v := rfl
    have h₁ : U true = (sourceBankState W v).map star := (sourceTensor_star _).symm
    rw [h₀, h₁]
  rw [hU]
  have hSite (l : List (Fin k)) :
      projectorProduct (fun i => sourceFlaggedOperator M (fun b => sourceSite i (A b i))) l =
        sourceFlaggedOperator M (fun b => projectorProduct (fun i => sourceSite i (A b i)) l) := by
    induction l with
    | nil => exact (sourceFlaggedOperator_one M).symm
    | cons i l ih =>
      simp only [projectorProduct, ih, sourceFlaggedOperator_mul]
  rw [hSite]
  apply congrArg (sourceFlaggedOperator M)
  funext b
  exact (sourceTensor_eq_siteProduct (A b)).symm

noncomputable def sourceExtractionComplement {k : ℕ} (W : Fin k → Fin 5) (v : Qubits k)
    (M : Type*) [DecidableEq M] : Matrix (Qubits k × (Bool × M)) (Qubits k × (Bool × M)) ℂ :=
  1 - sourceExtractionProjector W v M

/-- Rejection mass of the virtual source preparation check on one pure branch. -/
noncomputable def sourceExtractionBranchFailure {k : ℕ} (W : Fin k → Fin 5) (v : Qubits k)
    (M : Type*) [Fintype M] [DecidableEq M] (ψ : Qubits k × (Bool × M) → ℂ) : ℝ :=
  ((sourceExtractionComplement W v M * Matrix.vecMulVec ψ (star ψ)).trace).re

theorem sourceExtractionBranchFailure_bornWeight {k : ℕ} (W : Fin k → Fin 5) (v : Qubits k)
    (M : Type*) [Fintype M] [DecidableEq M] (ψ : Qubits k × (Bool × M) → ℂ) :
    sourceExtractionBranchFailure W v M ψ = bornWeight (sourceExtractionComplement W v M *ᵥ ψ) :=
  sourceExtraction_failure_eq_projectedBornWeight W v M ψ

end QSampVerif
