import Theorems.Lem_QSampVerif_NativeSourceTagCut
import Theorems.Lem_QSampVerif_NativeSourceTagTape

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms
open scoped Matrix Kronecker ComplexOrder MatrixOrder

/-- A copied orientation flag at a fixed reference record preserves an
explicit Kraus component for every discarded extracted basis value. -/
noncomputable def nativeSourceFixedSectorKraus {A Q M : Type*}
    [Fintype Q] [Fintype M] [DecidableEq Q] [DecidableEq M]
    (R : Matrix (Q × (Bool × M)) A ℂ) (b : Bool) (q : Q) : Matrix (Bool × M) A ℂ :=
  flagProjector M b * ((selectData q : Matrix (Bool × M) (Q × (Bool × M)) ℂ) * R)

theorem nativeSourceFixedSectorKraus_apply {A Q M : Type*}
    [Fintype A] [Fintype Q] [Fintype M] [DecidableEq Q] [DecidableEq M]
    (R : Matrix (Q × (Bool × M)) A ℂ) (b : Bool) (ρ : Matrix A A ℂ) :
    krausApply (nativeSourceFixedSectorKraus R b) ρ = sourceMemorySector (R * ρ * Rᴴ) b := by
  simp only [krausApply, nativeSourceFixedSectorKraus, sourceMemorySector,
    traceExtracted_kraus, Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul,
    flagProjector_conjTranspose, Matrix.mul_assoc]

/-- The original reference branch with the fresh ideal bank supplied as a
quantum input. The map is independent of every private label in that bank. -/
noncomputable def nativeSourceSupplyBankKraus {A Q M : Type*}
    [Fintype Q] [Fintype M] [DecidableEq Q] [DecidableEq M]
    (R : Matrix (Q × (Bool × M)) A ℂ) (b : Bool) (q : Q) : Matrix (Q × (Bool × M)) (A × Q) ℂ :=
  ((1 : Matrix Q Q ℂ) ⊗ₖ nativeSourceFixedSectorKraus R b q).submatrix id (Equiv.prodComm A Q)

private theorem suppliedBank_tensorKraus {A B T : Type*} [Fintype A] [Fintype T] [DecidableEq T]
    (K : Matrix B A ℂ) (ρ : Matrix A A ℂ) (τ : Matrix T T ℂ) :
    let L := ((1 : Matrix T T ℂ) ⊗ₖ K).submatrix id (Equiv.prodComm A T)
    L * (ρ ⊗ₖ τ) * Lᴴ = τ ⊗ₖ (K * ρ * Kᴴ) := by
  intro L
  let e := Equiv.prodComm A T
  have hOrder : ρ ⊗ₖ τ = (τ ⊗ₖ ρ).submatrix e e := by
    ext ⟨x,y⟩ ⟨u,v⟩
    exact mul_comm _ _
  change ((1 : Matrix T T ℂ) ⊗ₖ K).submatrix id e * (ρ ⊗ₖ τ) *
    (((1 : Matrix T T ℂ) ⊗ₖ K).submatrix id e)ᴴ = _
  rw [hOrder, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- On an independent fresh bank this exact Kraus branch gives the
flag sector multiplied by that bank. The same map operates on a joint
input, allowing future tags to stay quantum until their scheduled call. -/
theorem nativeSourceSupplyBankKraus_product {A Q M : Type*}
    [Fintype A] [Fintype Q] [Fintype M] [DecidableEq Q] [DecidableEq M]
    (R : Matrix (Q × (Bool × M)) A ℂ) (b : Bool) (ρ : Matrix A A ℂ) (τ : Matrix Q Q ℂ) :
    krausApply (nativeSourceSupplyBankKraus R b) (ρ ⊗ₖ τ) = τ ⊗ₖ sourceMemorySector (R * ρ * Rᴴ) b := by
  rw [← nativeSourceFixedSectorKraus_apply R b]
  simp only [krausApply, nativeSourceSupplyBankKraus, suppliedBank_tensorKraus]
  ext ⟨x,y⟩ ⟨u,v⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.mul_sum]

private theorem suppliedBank_sum_sectors {A Q M : Type*}
    [Fintype A] [Fintype Q] [Fintype M] [DecidableEq Q] [DecidableEq M]
    (R : Matrix (Q × (Bool × M)) A ℂ) (ρ : Matrix A A ℂ) (V : Matrix Q Q ℂ) :
    (1 / 512 : ℂ) • (V ⊗ₖ sourceMemorySector (R * ρ * Rᴴ) false +
      V.map star ⊗ₖ sourceMemorySector (R * ρ * Rᴴ) true) =
      (1 / 512 : ℂ) • ∑ b : Bool, krausApply (nativeSourceSupplyBankKraus R b)
        (ρ ⊗ₖ (if b then V.map star else V)) := by
  rw [Fintype.sum_bool, nativeSourceSupplyBankKraus_product, nativeSourceSupplyBankKraus_product]
  simp only [if_true, if_false, Bool.false_eq_true]
  rw [add_comm]

/-- The original ideal retained branch at this fixed first record equals the
sum of the two copied flag branches, each fed its fresh physical bank. -/
theorem nativeIdealSourceBranch_fixedRecord_supplied {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (v : Qubits 9) (r : SourceRecord S κ L first) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let R := retainedRecordOperator S κ L first next anchor reference r
    let V := sourceBankState axes v
    let branch (c : IdealTwirlCoins) := nativeIdealBranchOperator S κ L first next anchor axes reference v (c,r)
    (∑ c, branch c * ρ * (branch c)ᴴ) =
      (1 / 512 : ℂ) • ∑ b : Bool, krausApply (nativeSourceSupplyBankKraus R b)
        (ρ ⊗ₖ (if b then V.map star else V)) :=
  (nativeIdealSourceBranch_fixedRecord_memory S κ L first next anchor axes reference v r ρ).trans
    (suppliedBank_sum_sectors (retainedRecordOperator S κ L first next anchor reference r) ρ (sourceBankState axes v))

end QSampVerif.HNTest.NativeLabel
