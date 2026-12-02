import Theorems.Lem_QSampVerif_CCZInjection
import Theorems.Lem_QSampVerif_UnusedTerminalOutputs

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open scoped Matrix Classical

/-- A fixed local measurement branch after feeding its magic state and fresh registers.
All consumed quantum inputs are in the finite register M, and the data remains in D. -/
noncomputable def contractUseBranch {M D : Type*} [Fintype M] [Fintype D]
    (K : Matrix D (M × D) ℂ) (φ : M → ℂ) : Matrix D D ℂ :=
  K * terminalWorkspaceInclusion φ

theorem contractUseBranch_apply {M D : Type*} [Fintype M] [Fintype D]
    (K : Matrix D (M × D) ℂ) (φ : M → ℂ) (y x : D) :
    contractUseBranch K φ y x = ∑ m, K y (m,x) * φ m := by
  change (∑ u : M × D, K y u * terminalWorkspaceInclusion φ u x) = _
  simp only [terminalWorkspaceInclusion,
    Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

private theorem preparedUse_isometry {M D : Type*} [Fintype M] [Fintype D]
    (φ : M → ℂ) (hφ : (∑ m, star (φ m) * φ m) = 1) :
    (terminalWorkspaceInclusion (R := D) φ)ᴴ * terminalWorkspaceInclusion (R := D) φ = (1 : Matrix D D ℂ) := by
  ext x y
  change (∑ u : M × D, star (terminalWorkspaceInclusion φ u x) *
    terminalWorkspaceInclusion φ u y) = _
  by_cases h : x = y
  · subst y
    simp only [terminalWorkspaceInclusion, Matrix.of_apply, Fintype.sum_prod_type,
      apply_ite (star : ℂ → ℂ), star_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hφ, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne h]
    apply Finset.sum_eq_zero
    rintro ⟨m,d⟩ _
    by_cases hx : d = x
    · have hy : d ≠ y := by simpa only [hx] using h
      simp [terminalWorkspaceInclusion, hy]
    · simp [terminalWorkspaceInclusion, hx]

open scoped MatrixOrder ComplexOrder in
/-- Preparing independent normalized magic and gadget resources preserves the local
accepted Kraus budget. Rejected physical records can be excluded from the family. -/
theorem contractUseBranch_budget {M D R : Type*} [Fintype M] [Fintype D] [Fintype R]
    (K : R → Matrix D (M × D) ℂ) (φ : M → ℂ)
    (hφ : (∑ m, star (φ m) * φ m) = 1)
    (hK : (∑ j, (K j)ᴴ * K j) ≤ 1) :
    (∑ j, (contractUseBranch (K j) φ)ᴴ * contractUseBranch (K j) φ) ≤ 1 := by
  let J : Matrix (M × D) D ℂ := terminalWorkspaceInclusion φ
  have h := (Matrix.le_iff.mp hK).conjTranspose_mul_mul_same J
  have hIso : Jᴴ * J = 1 := preparedUse_isometry φ hφ
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hIso] at h
  have hEff : (∑ j, (contractUseBranch (K j) φ)ᴴ * contractUseBranch (K j) φ) =
      Jᴴ * (∑ j, (K j)ᴴ * K j) * J := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    change ((K j * J)ᴴ * (K j * J) : Matrix D D ℂ) = _
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [← hEff] at h
  exact Matrix.le_iff.mpr h

/-- Contracting independent local resources against disjoint physical branches
produces the tensor of the local effective operators on the data, with arbitrary
entanglement across all input data and an external reference. -/
theorem contractUseBranches_tensor {I M D Ref R : Type*}
    [Fintype I] [Fintype M] [Fintype D]
    (K : I → R → Matrix D (M × D) ℂ) (j : I → R) (φ : I → M → ℂ)
    (ψ : (I → D) → Ref → ℂ) (y : I → D) (r : Ref) :
    (∑ x : I → D, ∑ m : I → M,
      tensorCopyKraus K j y (fun i => (m i,x i)) * (∏ i, φ i (m i)) * ψ x r) =
      (tensorCopyKraus (fun i a => contractUseBranch (K i a) (φ i)) j *ᵥ (ψ · r)) y := by
  simp only [Matrix.mulVec, dotProduct, tensorCopyKraus, Matrix.of_apply, contractUseBranch_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_mul]
  simp only [← Finset.prod_mul_distrib]
  exact congrArg (· * ψ x r)
    (Fintype.prod_sum (fun i m => K i (j i) (y i) (m, x i) * φ i m)).symm

/-- The product of independent accepted coordinate branches is a product
of post-CCZ plaintext faults, even on input data entangled across the use layer. -/
theorem tensorUse_afterHonestCCZ {I Ref R : Type*} [Fintype I]
    (K : I → R → Matrix Bits Bits ℂ) (j : I → R)
    (ψ : (I → Bits) → Ref → ℂ) (y : I → Bits) (r : Ref) :
    let s (b : Bits) : ℂ := sign (b.1 && b.2.1 && b.2.2)
    let post (i : I) (h : R) := Matrix.of fun a b => K i h a b * s b
    (tensorCopyKraus K j *ᵥ (ψ · r)) y =
      (tensorCopyKraus post j *ᵥ (fun x => (∏ i, s (x i)) * ψ x r)) y := by
  dsimp only
  simp only [Matrix.mulVec, dotProduct, tensorCopyKraus, Matrix.of_apply, Finset.prod_mul_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have h (b : Bits) : (sign (b.1 && b.2.1 && b.2.2) : ℂ) *
      (sign (b.1 && b.2.1 && b.2.2) : ℂ) = 1 := by
    unfold sign
    split <;> norm_num
  rw [show ∀ a b c : ℂ, (a * b) * (b * c) = a * (b * b) * c by intro a b c; ring,
    ← Finset.prod_mul_distrib]
  simp only [h, Finset.prod_const_one, mul_one]

/-- If a local branch agrees with its honest scalar times CCZ, then its post-CCZ
fault is precisely the same scalar times identity. -/
theorem postCCZ_of_honest (K : Matrix Bits Bits ℂ) (w : ℂ)
    (hK : ∀ a b, K a b = if a = b then w * (sign (b.1 && b.2.1 && b.2.2) : ℂ) else 0) :
    (Matrix.of fun a b => K a b * (sign (b.1 && b.2.1 && b.2.2) : ℂ)) = w • 1 := by
  ext a b
  rw [Matrix.of_apply, hK, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases h : a = b
  · simp only [h, if_true, mul_one, mul_assoc]
    unfold sign
    split <;> norm_num
  · simp [h]

/-- For a single faulty coordinate, every other coordinate of the retained branch
acts only by its honest report scalar. Off-diagonal entries outside that coordinate
are zero, including for states entangled across the entire use layer. -/
theorem tensorUse_oneBad {I D R : Type*} [Fintype I] [DecidableEq I] [DecidableEq D]
    (K : I → R → Matrix D D ℂ) (j : I → R) (bad : I) (w : I → ℂ)
    (hK : ∀ i, i ≠ bad → K i (j i) = w i • 1) (x y : I → D) :
    tensorCopyKraus K j y x =
      (∏ i ∈ (Finset.univ : Finset I).erase bad, w i) *
        (if ∀ i, i ≠ bad → y i = x i then K bad (j bad) (y bad) (x bad) else 0) := by
  rw [tensorCopyKraus, Matrix.of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ bad)]
  by_cases hy : ∀ i, i ≠ bad → y i = x i
  · rw [if_pos hy, mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have hb := (Finset.mem_erase.mp hi).1
    rw [hK i hb, Matrix.smul_apply, Matrix.one_apply, if_pos (hy i hb)]
    simp
  · push Not at hy
    obtain ⟨i, hb, hi⟩ := hy
    rw [if_neg (fun h => hi (h i hb)), mul_zero]
    have hz : K i (j i) (y i) (x i) = 0 := by
      rw [hK i hb, Matrix.smul_apply, Matrix.one_apply_ne hi, smul_zero]
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ i⟩) hz, mul_zero]

end QSampVerif.CCZInjection
