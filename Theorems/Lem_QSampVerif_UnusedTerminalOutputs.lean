import Theorems.Lem_QSampVerif_IdealSource
import Theorems.Lem_QSampVerif_PauliSecrecy

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker ComplexConjugate

/-- Append the fixed plaintext workspace ket. The unused workspace is indexed first. -/
def terminalWorkspaceInclusion {W R : Type*} [DecidableEq R]
    (χ : W → ℂ) : Matrix (W × R) R ℂ :=
  Matrix.of fun p r => if p.2 = r then χ p.1 else 0

private theorem selectData_adj_mul {W R : Type*} [DecidableEq W] [DecidableEq R] [Fintype R]
    (a : W) : (selectData (R := R) a)ᴴ * selectData (R := R) a =
      Matrix.diagonal (fun p : W × R => if p.1 = a then (1 : ℂ) else 0) := by
  ext ⟨x, r⟩ ⟨y, s⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single r]
  · by_cases hR : r = s
    · subst s
      by_cases hX : x = a
      · subst x
        by_cases hY : y = a <;>
          simp [selectData, Matrix.conjTranspose_apply, Prod.mk.injEq,
            hY, eq_comm (a := a) (b := y)]
      · simp [selectData, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Prod.mk.injEq, hX]
    · simp [selectData, Matrix.conjTranspose_apply, Prod.mk.injEq, hR, Ne.symm hR]
  · intro j _ hj
    simp [selectData, Matrix.conjTranspose_apply, Prod.mk.injEq, Ne.symm hj]
  · simp

private theorem selectData_normalized {W R : Type*} [DecidableEq W] [DecidableEq R]
    [Fintype W] [Fintype R] : IsKrausFamily (fun w : W => selectData (R := R) w) := by
  unfold IsKrausFamily
  ext x y
  simp only [Matrix.sum_apply, selectData_adj_mul, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : x = y <;> simp [h]

/-- Appending a normalized pure workspace preserves the input inner product. -/
theorem terminalWorkspaceInclusion_isometry {W R : Type*} [DecidableEq R]
    [Fintype W] [Fintype R] (χ : W → ℂ) (hχ : ∑ w, star (χ w) * χ w = 1) :
    (terminalWorkspaceInclusion (R := R) χ)ᴴ * terminalWorkspaceInclusion (R := R) χ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, terminalWorkspaceInclusion, Matrix.of_apply]
  by_cases hij : i = j
  · subst j
    simp only [apply_ite (star : ℂ → ℂ), star_zero, ite_mul, mul_ite, mul_zero, zero_mul,
      Fintype.sum_ite_eq', if_true, hχ, Matrix.one_apply_eq]
  · simp [hij, Ne.symm hij]

private theorem terminalWorkspaceInclusion_conjugate {W R : Type*} [DecidableEq R]
    [Fintype W] [Fintype R] (χ : W → ℂ) (ρ : Matrix R R ℂ) :
    terminalWorkspaceInclusion (R := R) χ * ρ * (terminalWorkspaceInclusion (R := R) χ)ᴴ =
      Matrix.vecMulVec χ (star χ) ⊗ₖ ρ := by
  ext ⟨x, i⟩ ⟨y, j⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp only [Matrix.conjTranspose_apply, terminalWorkspaceInclusion, Matrix.of_apply, if_true,
      Matrix.kronecker_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · simp only [if_true]
      ring
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  · intro k _ hk
    simp [terminalWorkspaceInclusion, Matrix.conjTranspose_apply, Ne.symm hk]
  · simp

/-- The Kraus branch obtained by retaining the used registers after a plaintext attack on
both the used registers and the fixed workspace. -/
def unusedTerminalKraus {W R : Type*} [DecidableEq W] [DecidableEq R] [Fintype W] [Fintype R]
    (U : Matrix (W × R) (W × R) ℂ) (χ : W → ℂ) (a : W) : Matrix R R ℂ :=
  selectData (R := R) a * U * terminalWorkspaceInclusion (R := R) χ

/-- Section 6's terminal-output reduction, including the normalized Kraus family and the
exact action of each branch on arbitrary inputs. Any retained reference can be kept in R. -/
theorem unusedTerminalKraus_correct {W R : Type*} [DecidableEq W] [DecidableEq R]
    [Fintype W] [Fintype R] (U : Matrix (W × R) (W × R) ℂ) (hU : Uᴴ * U = 1)
    (χ : W → ℂ) (hχ : ∑ w, star (χ w) * χ w = 1) :
    IsKrausFamily (unusedTerminalKraus U χ) ∧
      ∀ ρ : Matrix R R ℂ, traceExtracted (U * (Matrix.vecMulVec χ (star χ) ⊗ₖ ρ) * Uᴴ) =
        krausApply (unusedTerminalKraus U χ) ρ := by
  constructor
  · unfold IsKrausFamily unusedTerminalKraus
    let J := terminalWorkspaceInclusion (R := R) χ
    have hN : ∑ a : W, (selectData (R := R) a)ᴴ * selectData (R := R) a = 1 := selectData_normalized
    simp only [Matrix.conjTranspose_mul]
    calc
      _ = Jᴴ * (Uᴴ * (∑ a : W, (selectData (R := R) a)ᴴ * selectData (R := R) a) * U) * J := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc, J]
      _ = _ := by
        rw [hN, Matrix.mul_one, hU, Matrix.mul_one]
        exact terminalWorkspaceInclusion_isometry _ hχ
  · intro ρ
    rw [← terminalWorkspaceInclusion_conjugate, traceExtracted_kraus]
    simp only [krausApply, unusedTerminalKraus, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- If there is no attack and the fixed workspace is a chosen basis vector, its single
nonzero branch is the identity. This is the basis of Section 6 that includes that ket. -/
theorem unusedTerminalKraus_basis_identity {W R : Type*} [DecidableEq W] [DecidableEq R]
    [Fintype W] [Fintype R] (w₀ a : W) :
    unusedTerminalKraus (1 : Matrix (W × R) (W × R) ℂ)
      (fun w => if w = w₀ then 1 else 0) a =
      if a = w₀ then (1 : Matrix R R ℂ) else 0 := by
  ext i j
  rw [unusedTerminalKraus, Matrix.mul_one, Matrix.mul_apply, Finset.sum_eq_single (a, i)]
  · by_cases h : a = w₀
    · simp [selectData, terminalWorkspaceInclusion, h, Matrix.one_apply]
    · simp [selectData, terminalWorkspaceInclusion, h]
  · intro p _ hp
    simp [selectData, hp]
  · simp

/-- Erasing the uniform pad of an unused terminal register puts it in the fixed maximally
mixed state and leaves the reduced plaintext operation on the retained register. -/
theorem unusedTerminal_pad_erasure {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (X : Matrix ((Fin n → ZMod 2) × R) ((Fin n → ZMod 2) × R) ℂ) :
    let W := Fin n → ZMod 2
    (1 / (Fintype.card W : ℂ) ^ 2) • (∑ x : W, ∑ z : W,
      (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ)) * X * (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ))ᴴ) =
        ((1 / (Fintype.card W : ℂ)) • (1 : Matrix W W ℂ)) ⊗ₖ traceExtracted X := by
  dsimp only
  rw [pauli_one_time_pad_secrecy]
  ext ⟨u, i⟩ ⟨v, j⟩
  by_cases huv : u = v <;> simp [traceExtracted, huv]

/-- Tensor the Kraus operators associated with the independent local records of several copies. -/
def tensorCopyKraus {I K R S : Type*} [Fintype I]
    (family : I → K → Matrix S R ℂ) (j : I → K) : Matrix (I → S) (I → R) ℂ :=
  Matrix.of fun x y => ∏ i, family i (j i) (x i) (y i)

set_option backward.isDefEq.respectTransparency false in
/-- The copywise terminal-output reduction has a normalized joint Kraus family. In particular,
its tensor operation preserves trace even on inputs entangled across copies. -/
theorem tensorCopyKraus_normalized {I K R S : Type*} [Fintype I] [DecidableEq I] [Fintype K]
    [Fintype S] [DecidableEq R] (family : I → K → Matrix S R ℂ)
    (hNorm : ∀ i, IsKrausFamily (family i)) : IsKrausFamily (tensorCopyKraus family) := by
  classical
  unfold IsKrausFamily at hNorm ⊢
  have hProduct (j : I → K) (x y : I → R) :
      (((tensorCopyKraus family j)ᴴ * tensorCopyKraus family j : Matrix (I → R) (I → R) ℂ) x y) =
        ∏ i, (((family i (j i))ᴴ * family i (j i)) (x i) (y i)) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tensorCopyKraus, Matrix.of_apply,
      star_prod, ← Finset.prod_mul_distrib, Fintype.prod_sum]
  ext x y
  rw [Matrix.sum_apply]
  simp_rw [hProduct]
  let p (i : I) (j : K) := (((family i j)ᴴ * family i j : Matrix R R ℂ) (x i) (y i))
  change (∑ j : I → K, ∏ i, p i (j i)) = _
  rw [← Fintype.prod_sum p]
  have hOne (i : I) : (∑ j, p i j) = (1 : Matrix R R ℂ) (x i) (y i) := by
    simpa only [Matrix.sum_apply] using congrFun (congrFun (hNorm i) (x i)) (y i)
  simp_rw [hOne]
  by_cases h : x = y
  · subst y
    simp
  · rw [Matrix.one_apply_ne h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

end QSampVerif
