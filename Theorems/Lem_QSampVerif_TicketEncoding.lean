import Theorems.Lem_QSampVerif_LocalGateEmbedding

set_option autoImplicit false

namespace QSampVerif

open scoped Matrix

variable {α τ : Type*} [Fintype α] [Fintype τ] [DecidableEq α] [DecidableEq τ]

/-- Embed the data state with a specified ticket amplitude vector. -/
def ticketInclusion (f : τ → ℝ) : Matrix (α × τ) α ℝ :=
  Matrix.of fun p i => if p.1 = i then f p.2 else 0

private theorem blockDiagonal_mul_ticketInclusion (G : τ → Matrix α α ℝ) (f : τ → ℝ)
    (i j : α) (t : τ) :
    (Matrix.blockDiagonal G * ticketInclusion (α := α) f) (i, t) j = G t i j * f t := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.blockDiagonal_apply, ticketInclusion, Matrix.of_apply, ite_mul, zero_mul,
    mul_ite, mul_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- The initialized block of a ticket-indexed selection is the weighted matrix average. -/
theorem ticketInclusion_compress_blockDiagonal (G : τ → Matrix α α ℝ) (f : τ → ℝ) :
    (ticketInclusion (α := α) f)ᴴ * Matrix.blockDiagonal G * ticketInclusion (α := α) f =
      ∑ t, (f t) ^ 2 • G t := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  have hPoint (p : α × τ) :
      (Matrix.blockDiagonal G * ticketInclusion (α := α) f) p j = G p.2 p.1 j * f p.2 :=
    blockDiagonal_mul_ticketInclusion G f p.1 j p.2
  rw [Finset.sum_comm]
  simp only [hPoint]
  simp only [Matrix.conjTranspose_apply, ticketInclusion, Matrix.of_apply, star_trivial,
    ite_mul, zero_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- A normalized ticket vector gives an isometric inclusion of data amplitudes. -/
theorem ticketInclusion_conjTranspose_mul_self (f : τ → ℝ) (hf : (∑ t, (f t) ^ 2) = 1) :
    (ticketInclusion (α := α) f)ᴴ * ticketInclusion (α := α) f = 1 := by
  have h := ticketInclusion_compress_blockDiagonal (fun _ : τ => (1 : Matrix α α ℝ)) f
  change (ticketInclusion (α := α) f)ᴴ * Matrix.blockDiagonal (1 : τ → Matrix α α ℝ) *
    ticketInclusion (α := α) f = _ at h
  rwa [Matrix.blockDiagonal_one, Matrix.mul_one, ← Finset.sum_smul, hf, one_smul] at h

/-- Apply a preparation matrix to the ticket wires, keeping the data wires fixed. -/
def ticketRegisterMap (H : Matrix τ τ ℝ) : Matrix (α × τ) (α × τ) ℝ :=
  localMatrixWithSpectators (Equiv.prodComm α τ) H

omit [DecidableEq τ] in
theorem ticketRegisterMap_mul_ticketInclusion (H : Matrix τ τ ℝ) (f : τ → ℝ) :
    ticketRegisterMap (α := α) H * (ticketInclusion (α := α) f : Matrix (α × τ) α ℝ) =
      ticketInclusion (H *ᵥ f) := by
  ext ⟨i, t⟩ j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [ticketRegisterMap, localMatrixWithSpectators, Matrix.submatrix_apply,
    Matrix.blockDiagonal_apply, Equiv.prodComm_apply, ticketInclusion, Matrix.of_apply,
    ite_mul, zero_mul, Matrix.mulVec, dotProduct]
  split <;> simp_all

/-- Prepare the ticket, select the corresponding data gate, then undo the preparation. -/
def ticketSelectEncoding (H : Matrix τ τ ℝ) (G : τ → Matrix α α ℝ) :
    Matrix (α × τ) (α × τ) ℝ :=
  (ticketRegisterMap (α := α) H)ᴴ * Matrix.blockDiagonal G * ticketRegisterMap (α := α) H

theorem ticketRegisterMap_conjTranspose_mul_self (H : Matrix τ τ ℝ) (hH : Hᴴ * H = 1) :
    (ticketRegisterMap (α := α) H)ᴴ * ticketRegisterMap (α := α) H = 1 := by
  have hAdj : (ticketRegisterMap (α := α) H)ᴴ = ticketRegisterMap Hᴴ := by
    simp only [ticketRegisterMap, localMatrixWithSpectators, Matrix.conjTranspose_submatrix,
      Matrix.blockDiagonal_conjTranspose]
  rw [hAdj]
  change localMatrixWithSpectators (Equiv.prodComm α τ) Hᴴ *
    localMatrixWithSpectators (Equiv.prodComm α τ) H = _
  rw [← localMatrixWithSpectators_mul, hH, localMatrixWithSpectators_one]

/-- Preparation, selected orthogonal operators and unpreparation compose to an orthogonal
block encoding on the full register. -/
theorem ticketSelectEncoding_conjTranspose_mul_self
    (H : Matrix τ τ ℝ) (G : τ → Matrix α α ℝ)
    (hH : Hᴴ * H = 1) (hG : ∀ t, (G t)ᴴ * G t = 1) :
    (ticketSelectEncoding H G)ᴴ * ticketSelectEncoding H G = 1 := by
  let M : Matrix (α × τ) (α × τ) ℝ := ticketRegisterMap H
  let D := Matrix.blockDiagonal G
  have hM : Mᴴ * M = 1 := ticketRegisterMap_conjTranspose_mul_self H hH
  have hM' : M * Mᴴ = 1 := mul_eq_one_comm.mp hM
  have hD : Dᴴ * D = 1 := by
    simp only [D, Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul, hG]
    exact Matrix.blockDiagonal_one
  change (Mᴴ * D * M)ᴴ * (Mᴴ * D * M) = 1
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc M Mᴴ, hM', Matrix.one_mul, ← Matrix.mul_assoc Dᴴ D, hD,
    Matrix.one_mul, hM]

/-- When the prepared ticket amplitudes are uniform, the success block is the uniform
average of the selected operators. The selector can be implemented reversibly. -/
theorem ticketSelectEncoding_uniform_block (H : Matrix τ τ ℝ) (G : τ → Matrix α α ℝ)
    (t₀ : τ) (c : ℝ) (hUniform : ∀ t, H t t₀ = c) :
    (ticketInclusion (α := α) (fun t => if t = t₀ then 1 else 0))ᴴ *
        ticketSelectEncoding H G * ticketInclusion (α := α) (fun t => if t = t₀ then 1 else 0) =
      ∑ t, c ^ 2 • G t := by
  let f : τ → ℝ := fun t => if t = t₀ then 1 else 0
  have hVec : H *ᵥ f = fun _ => c := by
    funext t
    simp only [Matrix.mulVec, dotProduct, f, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, hUniform]
  change (ticketInclusion (α := α) f)ᴴ * ticketSelectEncoding H G * ticketInclusion (α := α) f = _
  have hRewrite :
      (ticketInclusion (α := α) f)ᴴ * ticketSelectEncoding H G * ticketInclusion (α := α) f =
        (ticketRegisterMap (α := α) H * ticketInclusion (α := α) f)ᴴ * Matrix.blockDiagonal G *
          (ticketRegisterMap (α := α) H * ticketInclusion (α := α) f) := by
    simp only [ticketSelectEncoding, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hRewrite, ticketRegisterMap_mul_ticketInclusion, hVec, ticketInclusion_compress_blockDiagonal]

end QSampVerif
