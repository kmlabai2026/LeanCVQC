import Theorems.Lem_QSampVerif_RealExactGadgets
import Theorems.Lem_QSampVerif_TicketEncoding
import Theorems.Lem_QSampVerif_TicketHadamard

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix

/-- The basis of the spectator wires outside the ticket register. -/
abbrev TicketSpectators {b n : ℕ} (wires : Fin b ↪ Fin n) :=
  {j : Fin n // j ∉ Set.range wires} → Bool

/-- Reorder the full register into spectator and ticket basis coordinates. -/
noncomputable def ticketWireBasisEquiv {b n : ℕ} (wires : Fin b ↪ Fin n) :
    Qubits n ≃ TicketSpectators wires × Qubits b :=
  (wireSubsetBasisEquiv wires).trans (Equiv.prodComm _ _)

@[simp] theorem ticketWireBasisEquiv_snd {b n : ℕ} (wires : Fin b ↪ Fin n) (x : Qubits n) (j : Fin b) :
    (ticketWireBasisEquiv wires x).2 j = x (wires j) := rfl

/-- Implement ticket preparation on the selected ambient wires. -/
def prepareTicketWord {b n : ℕ} (wires : Fin b ↪ Fin n) : List (RealInstr n) :=
  (ticketHadamardWord b).map (RealInstr.embed wires)

@[simp] theorem prepareTicketWord_length {b n : ℕ} (wires : Fin b ↪ Fin n) :
    (prepareTicketWord wires).length = b := by
  simp [prepareTicketWord, length_ticketHadamardWord]

theorem prepareTicketWord_distinct {b n : ℕ} (wires : Fin b ↪ Fin n) :
    ∀ g ∈ prepareTicketWord wires, g.DistinctWires := by
  simp [prepareTicketWord, ticketHadamardWord, List.mem_map, RealInstr.embed, RealInstr.DistinctWires]

theorem prepareTicketWord_wordMatrix {b n : ℕ} (wires : Fin b ↪ Fin n) :
    let e := ticketWireBasisEquiv wires
    RealInstr.wordMatrix (prepareTicketWord wires) =
      (ticketRegisterMap (RealInstr.wordMatrix (ticketHadamardWord b))).submatrix e e := by
  dsimp only
  rw [prepareTicketWord, RealInstr.wordMatrix_embed]
  rfl

theorem unprepareTicketWord_wordMatrix {b n : ℕ} (wires : Fin b ↪ Fin n) :
    let e := ticketWireBasisEquiv wires
    RealInstr.wordMatrix (prepareTicketWord wires).reverse =
      (ticketRegisterMap (RealInstr.wordMatrix (ticketHadamardWord b)))ᴴ.submatrix e e := by
  dsimp only
  rw [RealInstr.wordMatrix_reverse, prepareTicketWord_wordMatrix, Matrix.conjTranspose_submatrix]

/-- Initialize the ticket register in an arbitrary state on selected ambient wires.
All other wires remain in their given joint state. -/
noncomputable def ticketWireInclusion {b n : ℕ} (wires : Fin b ↪ Fin n) (f : Qubits b → ℝ) :
    Matrix (Qubits n) (TicketSpectators wires) ℝ :=
  (ticketInclusion f).submatrix (ticketWireBasisEquiv wires) id

theorem prepareTicketWord_mul_ticketWireInclusion {b n : ℕ} (wires : Fin b ↪ Fin n)
    (f : Qubits b → ℝ) :
    RealInstr.wordMatrix (prepareTicketWord wires) * ticketWireInclusion wires f =
      ticketWireInclusion wires (RealInstr.wordMatrix (ticketHadamardWord b) *ᵥ f) := by
  rw [prepareTicketWord_wordMatrix, ticketWireInclusion, Matrix.submatrix_mul_equiv,
    ticketRegisterMap_mul_ticketInclusion]
  rfl

/-- The preparation sends a zero ticket register to the uniform amplitudes independently
of the spectator state. -/
theorem prepareTicketWord_zero_to_uniform {b n : ℕ} (wires : Fin b ↪ Fin n) :
    RealInstr.wordMatrix (prepareTicketWord wires) *
        ticketWireInclusion wires (fun t => if t = (fun _ => false) then 1 else 0) =
      ticketWireInclusion wires (fun _ => ((Real.sqrt 2)⁻¹ : ℝ) ^ b) := by
  rw [prepareTicketWord_mul_ticketWireInclusion]
  congr 1
  funext t
  simp only [Matrix.mulVec, dotProduct, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, ticketHadamardWord_matrix_zero]

/-- Compress any ambient selector between preparation and unpreparation. The selector is
expressed in spectator and ticket coordinates, so its verified actions on ancillary subspaces
can be supplied directly. -/
theorem prepareSelectUnprepare_compress {b n : ℕ} (wires : Fin b ↪ Fin n)
    (select : List (RealInstr n)) :
    let e := ticketWireBasisEquiv wires
    let J₀ := ticketWireInclusion wires (fun t => if t = (fun _ => false) then 1 else 0)
    let Jflat := ticketInclusion (α := TicketSpectators wires) (fun _ : Qubits b => ((Real.sqrt 2)⁻¹ : ℝ) ^ b)
    J₀ᴴ * RealInstr.wordMatrix (prepareTicketWord wires ++ select ++ (prepareTicketWord wires).reverse) * J₀ =
      Jflatᴴ * (RealInstr.wordMatrix select).submatrix e.symm e.symm * Jflat := by
  let e := ticketWireBasisEquiv wires
  let J₀ := ticketWireInclusion wires (fun t => if t = (fun _ => false) then 1 else 0)
  let Jflat := ticketInclusion (α := TicketSpectators wires) (fun _ : Qubits b => ((Real.sqrt 2)⁻¹ : ℝ) ^ b)
  let H := RealInstr.wordMatrix (prepareTicketWord wires)
  let S := RealInstr.wordMatrix select
  change J₀ᴴ * RealInstr.wordMatrix (prepareTicketWord wires ++ select ++ (prepareTicketWord wires).reverse) *
    J₀ = Jflatᴴ * S.submatrix e.symm e.symm * Jflat
  simp only [RealInstr.wordMatrix_append, RealInstr.wordMatrix_reverse]
  change J₀ᴴ * (Hᴴ * (S * H)) * J₀ = _
  have hPrep : H * J₀ = Jflat.submatrix e id := prepareTicketWord_zero_to_uniform wires
  calc
    _ = (H * J₀)ᴴ * S * (H * J₀) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [hPrep, Matrix.conjTranspose_submatrix]
      have hS : S = (S.submatrix e.symm e.symm).submatrix e e := by
        simp only [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]
      nth_rw 1 [hS]
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

private theorem compress_submatrix_columns {α β γ : Type*}
    [Fintype β] (J : Matrix β γ ℝ) (U : Matrix β β ℝ) (k : α → γ) :
    (J.submatrix id k)ᴴ * U * J.submatrix id k = (Jᴴ * U * J).submatrix k k := by
  rw [Matrix.conjTranspose_submatrix]
  calc
    _ = Jᴴ.submatrix k (Equiv.refl _) * U.submatrix (Equiv.refl _) (Equiv.refl _) *
        J.submatrix (Equiv.refl _) k := rfl
    _ = _ := by rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

/-- A normalized ticket state initializes the ambient workspace isometrically. -/
theorem ticketWireInclusion_conjTranspose_mul_self {b n : ℕ} (wires : Fin b ↪ Fin n)
    (f : Qubits b → ℝ) (hf : (∑ t, (f t) ^ 2) = 1) :
    (ticketWireInclusion wires f)ᴴ * ticketWireInclusion wires f = 1 := by
  rw [ticketWireInclusion, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id, ticketInclusion_conjTranspose_mul_self f hf]

/-- The restricted data inclusion with zero ticket bits is an isometry. -/
theorem ticketWireInclusion_zero_clean_isometry {b n : ℕ} (wires : Fin b ↪ Fin n)
    {α : Type*} [DecidableEq α] (k : α ↪ TicketSpectators wires) :
    let J := (ticketWireInclusion wires (fun t => if t = (fun _ => false) then 1 else 0)).submatrix id k
    Jᴴ * J = 1 := by
  let f := fun t : Qubits b => if t = (fun _ => false) then (1 : ℝ) else 0
  let J := ticketWireInclusion wires f
  have hf : (∑ t, (f t) ^ 2) = 1 := by
    simp only [f, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0), Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  change (J.submatrix id k)ᴴ * J.submatrix id k = _
  rw [← Matrix.mul_one ((J.submatrix id k)ᴴ),
    compress_submatrix_columns, Matrix.mul_one, ticketWireInclusion_conjTranspose_mul_self wires f hf,
    Matrix.submatrix_one_embedding k]

private theorem ticketInclusion_compress_apply
    {α τ : Type*} [Fintype α] [DecidableEq α] [Fintype τ] [DecidableEq τ]
    (M : Matrix (α × τ) (α × τ) ℝ) (f : τ → ℝ) (i j : α) :
    ((ticketInclusion (α := α) f)ᴴ * M * ticketInclusion (α := α) f) i j =
      ∑ t, f t * ∑ u, M (i, t) (j, u) * f u := by
  have hEval (p : α × τ) : (M * ticketInclusion (α := α) f) p j = ∑ u, M p (j, u) * f u := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [ticketInclusion, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [hEval]
  simp only [Matrix.conjTranspose_apply, star_trivial, ticketInclusion, Matrix.of_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem ticketInclusion_compress_submatrix
    {α β τ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype τ] [DecidableEq τ]
    (M : Matrix (β × τ) (β × τ) ℝ) (f : τ → ℝ) (k : α → β) :
    ((ticketInclusion (α := β) f)ᴴ * M * ticketInclusion (α := β) f).submatrix k k =
      (ticketInclusion (α := α) f)ᴴ * M.submatrix (Prod.map k id) (Prod.map k id) * ticketInclusion (α := α) f := by
  ext i j
  simp only [Matrix.submatrix_apply, ticketInclusion_compress_apply, Prod.map_apply, id_eq]

/-- Compress the selector after also restricting the spectators to a specified set of basis
states. The selector's block diagonal condition is only needed on those states. -/
theorem prepareSelectUnprepare_clean_block_average {b n : ℕ} (wires : Fin b ↪ Fin n)
    (select : List (RealInstr n)) {α : Type*} [Fintype α] [DecidableEq α]
    (k : α → TicketSpectators wires) (G : Qubits b → Matrix α α ℝ)
    (hSelect :
      let basis := fun p : α × Qubits b => (ticketWireBasisEquiv wires).symm (k p.1, p.2)
      (RealInstr.wordMatrix select).submatrix basis basis = Matrix.blockDiagonal G) :
    let J₀ := (ticketWireInclusion wires (fun t => if t = (fun _ => false) then 1 else 0)).submatrix id k
    J₀ᴴ * RealInstr.wordMatrix (prepareTicketWord wires ++ select ++ (prepareTicketWord wires).reverse) * J₀ =
      ∑ t, (1 / (2 : ℝ) ^ b) • G t := by
  let J₀ := ticketWireInclusion wires (fun t => if t = (fun _ => false) then 1 else 0)
  let S := RealInstr.wordMatrix select
  let e := ticketWireBasisEquiv wires
  let f := fun _ : Qubits b => ((Real.sqrt 2)⁻¹ : ℝ) ^ b
  let U := RealInstr.wordMatrix (prepareTicketWord wires ++ select ++ (prepareTicketWord wires).reverse)
  change (J₀.submatrix id k)ᴴ * U * (J₀.submatrix id k) = _
  have hCompress : (J₀ᴴ * U * J₀).submatrix k k =
      ((ticketInclusion (α := TicketSpectators wires) f)ᴴ * S.submatrix e.symm e.symm *
        ticketInclusion (α := TicketSpectators wires) f).submatrix k k :=
    congrArg (fun M => M.submatrix k k) (prepareSelectUnprepare_compress wires select)
  have hBlock : (S.submatrix e.symm e.symm).submatrix (Prod.map k id) (Prod.map k id) =
      Matrix.blockDiagonal G :=
    hSelect
  rw [compress_submatrix_columns, hCompress, ticketInclusion_compress_submatrix, hBlock,
    ticketInclusion_compress_blockDiagonal]
  simp only [f, ticketHadamardWord_amplitude_sq]

end QSampVerif
