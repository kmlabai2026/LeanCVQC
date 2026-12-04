import Theorems.Lem_QSampVerif_NativeSourcePublicGrouping
import Theorems.Lem_QSampVerif_RSPTagLiteralAverage

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 350000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker MatrixOrder ComplexOrder

/-- The original extracted bank, ordered with its eight fresh tags before
its computation qubit and the prover's complete residual memory. -/
def nativeSourceTagBasis (n : ℕ) :
    Qubits 8 × (Bool × (Bool × RetainedMemory n)) ≃ RetainedBasis n :=
  ((Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodComm _ _).prodCongr (Equiv.refl _))).trans
    ((Fin.consEquiv (fun _ : Fin 9 => Bool)).prodCongr (Equiv.refl _))

theorem nativeSourceTagBasis_apply (n : ℕ) (x : Qubits 8) (u : Bool)
    (p : Bool × RetainedMemory n) : nativeSourceTagBasis n (x,u,p) = (Fin.cons u x,p) := rfl

/-- Each fresh ideal tag is the original physical state with just the
copied orientation of its own retained source call. -/
noncomputable def nativeSourceTagBank (b : Bool) (axes : Fin 9 → Axis) (v : Qubits 9) :
    Matrix (Qubits 8) (Qubits 8) ℂ :=
  Matrix.of fun x y => ∏ j, orientedSourceTagState b (axes j.succ, v j.succ) (x j) (y j)

/-- The fresh tag bank carries one factor `1/10` for each independent
ideal basis and sign label. -/
noncomputable def nativeSourceUniformTagBank (b : Bool) (axes : Fin 9 → Axis) (v : Qubits 9) :
    Matrix (Qubits 8) (Qubits 8) ℂ :=
  Matrix.of fun x y => ∏ j, (1 / 10 : ℂ) * orientedSourceTagState b (axes j.succ, v j.succ) (x j) (y j)

private theorem nativeSourceUniformTagBank_eq (b : Bool) (axes : Fin 9 → Axis) (v : Qubits 9) :
    nativeSourceUniformTagBank b axes v = (1 / (10 : ℂ)^8) • nativeSourceTagBank b axes v := by
  ext x y
  simp only [nativeSourceUniformTagBank, nativeSourceTagBank, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

private theorem nativeSourceTagBank_split {n : ℕ} (axes : Fin 9 → Axis) (v : Qubits 9) (b : Bool)
    (D : Matrix (Bool × RetainedMemory n) (Bool × RetainedMemory n) ℂ) :
    ((if b then (sourceBankState axes v).map star else sourceBankState axes v) ⊗ₖ D).submatrix
      (nativeSourceTagBasis n) (nativeSourceTagBasis n) =
      nativeSourceTagBank b axes v ⊗ₖ (orientedSourceTagState b (axes 0, v 0) ⊗ₖ D) := by
  ext ⟨x,u,p⟩ ⟨y,w,q⟩
  simp only [Matrix.submatrix_apply, nativeSourceTagBasis_apply, Matrix.kronecker_apply]
  cases b <;>
    simp only [Bool.false_eq_true, if_true, if_false, Matrix.map_apply, sourceBankState,
      nativeSourceTagBank, orientedSourceTagState, Matrix.of_apply, star_prod] <;>
    rw [Fin.prod_univ_succ] <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> ring

/-- One literal retained call, at fixed original first packet and complete
raw reply. Averaging only its independent twirl coins gives separately
copiable orientation sectors, each factoring all eight fresh tags from
its computation qubit and full incoming-dependent residual memory. -/
theorem nativeIdealSourceBranch_fixedRecord_tagCut {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (v : Qubits 9) (r : SourceRecord S κ L first) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let e := nativeSourceTagBasis n
    let K := retainedRecordOperator S κ L first next anchor reference r
    let X := K * ρ * Kᴴ
    let branch (c : IdealTwirlCoins) := nativeIdealBranchOperator S κ L first next anchor axes reference v (c,r)
    (∑ c, branch c * ρ * (branch c)ᴴ).submatrix e e =
      (1 / 512 : ℂ) • ∑ b : Bool,
        nativeSourceTagBank b axes v ⊗ₖ
          (orientedSourceTagState b (axes 0, v 0) ⊗ₖ sourceMemorySector X b) := by
  intro e K X branch
  have h := nativeIdealSourceBranch_fixedRecord_memory S κ L first next anchor axes reference v r ρ
  change (∑ c, branch c * ρ * (branch c)ᴴ) = (1 / 512 : ℂ) •
    (sourceBankState axes v ⊗ₖ sourceMemorySector X false +
      (sourceBankState axes v).map star ⊗ₖ sourceMemorySector X true) at h
  rw [h]
  have hFalse := nativeSourceTagBank_split axes v false (sourceMemorySector X false)
  have hTrue := nativeSourceTagBank_split axes v true (sourceMemorySector X true)
  change (sourceBankState axes v ⊗ₖ sourceMemorySector X false).submatrix e e = _ at hFalse
  change ((sourceBankState axes v).map star ⊗ₖ sourceMemorySector X true).submatrix e e = _ at hTrue
  have hSplit (A B : Matrix (RetainedBasis n) (RetainedBasis n) ℂ) :
      ((1 / 512 : ℂ) • (A+B)).submatrix e e =
        (1 / 512 : ℂ) • (A.submatrix e e + B.submatrix e e) := rfl
  rw [hSplit, hFalse, hTrue, Fintype.sum_bool, add_comm]

private theorem taggedSourceOperator_reindex {A B C : Type*} [Fintype A]
    (K : Matrix B A ℂ) (ρ : Matrix A A ℂ) (e : C ≃ B) :
    K.submatrix e id * ρ * (K.submatrix e id)ᴴ = (K * ρ * Kᴴ).submatrix e e := by
  rw [Matrix.conjTranspose_submatrix]
  change K.submatrix e (Equiv.refl A) * ρ.submatrix (Equiv.refl A) (Equiv.refl A) *
    Kᴴ.submatrix (Equiv.refl A) e = _
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

theorem nativeCompleteSourceCall_ideal_op {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (choose : NativeSourceChoice) (hIdeal : choose.ideal = true)
    (v : Qubits 9) (r : SourceRecord S κ L first) (c : IdealTwirlCoins) :
    (nativeCompleteSourceCall S κ L first next choose).op (v,.inr (c,r)) =
      (nativeIdealBranchOperator S κ L first next choose.anchor choose.axes choose.reference v (c,r)).submatrix
        (retainedLayoutBasis n) id := by
  change (nativePreparationOperator S κ L first next choose.anchor choose.axes choose.reference
    choose.decode choose.ideal v (.inr (c,r))).submatrix (retainedLayoutBasis n) id = _
  simp only [nativePreparationOperator, hIdeal, if_true, Sum.elim_inr]

private theorem taggedSourceOperator_sum_reindex {A B C D I : Type*} [Fintype A] [Fintype I]
    (U : I → Matrix C A ℂ) (W : I → Matrix B A ℂ) (e : C ≃ B) (d : D ≃ B) (ρ : Matrix A A ℂ)
    (hU : ∀ i, U i = (W i).submatrix e id) :
    (∑ i, U i * ρ * (U i)ᴴ).submatrix (d.trans e.symm) (d.trans e.symm) =
      (∑ i, W i * ρ * (W i)ᴴ).submatrix d d := by
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, hU, taggedSourceOperator_reindex,
    Equiv.trans_apply, Equiv.apply_symm_apply]

/-- Reindex the actual retained ideal output along an arbitrary physical
chart while keeping its exact reference record and original raw reply. -/
theorem nativeCompleteSourceCall_fixedRecord_reindex {n : ℕ} {D : Type*} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (choose : NativeSourceChoice) (hIdeal : choose.ideal = true)
    (v : Qubits 9) (r : SourceRecord S κ L first) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (d : D ≃ RetainedBasis n) :
    let e := d.trans (retainedLayoutBasis n).symm
    let branch (c : IdealTwirlCoins) := (nativeCompleteSourceCall S κ L first next choose).op (v,.inr (c,r))
    let ideal c := nativeIdealBranchOperator S κ L first next choose.anchor choose.axes choose.reference v (c,r)
    (∑ c, branch c * ρ * (branch c)ᴴ).submatrix e e = (∑ c, ideal c * ρ * (ideal c)ᴴ).submatrix d d := by
  intro e branch ideal
  exact taggedSourceOperator_sum_reindex branch ideal (retainedLayoutBasis n) d ρ
    (nativeCompleteSourceCall_ideal_op S κ L first next choose hIdeal v r)

/-- The same factorization for the actual operator of the retained source
chronology, on its original prover workspace and unchanged raw record. -/
theorem nativeCompleteSourceCall_fixedRecord_tagCut {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (choose : NativeSourceChoice) (hIdeal : choose.ideal = true)
    (v : Qubits 9) (r : SourceRecord S κ L first) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let e := (nativeSourceTagBasis n).trans (retainedLayoutBasis n).symm
    let K := retainedRecordOperator S κ L first next choose.anchor choose.reference r
    let X := K * ρ * Kᴴ
    let branch (c : IdealTwirlCoins) := (nativeCompleteSourceCall S κ L first next choose).op (v,.inr (c,r))
    (∑ c, branch c * ρ * (branch c)ᴴ).submatrix e e =
      (1 / 512 : ℂ) • ∑ b : Bool,
        nativeSourceTagBank b choose.axes v ⊗ₖ
          (orientedSourceTagState b (choose.axes 0, v 0) ⊗ₖ sourceMemorySector X b) := by
  exact (nativeCompleteSourceCall_fixedRecord_reindex S κ L first next choose hIdeal v r ρ
    (nativeSourceTagBasis n)).trans
    (nativeIdealSourceBranch_fixedRecord_tagCut S κ L first next choose.anchor choose.axes choose.reference v r ρ)

/-- On the exact uniform tag-basis experiment, the original fixed-record
ideal branch has independent uniform private tag labels on all eight
ports. Only the uniform computation sign remains in the other factor. -/
theorem nativeCompleteSourceCall_fixedRecord_uniformTagCut {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (choose : NativeSourceChoice) (hIdeal : choose.ideal = true)
    (v : Qubits 9) (r : SourceRecord S κ L first) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let e := (nativeSourceTagBasis n).trans (retainedLayoutBasis n).symm
    let K := retainedRecordOperator S κ L first next choose.anchor choose.reference r
    let X := K * ρ * Kᴴ
    let branch (c : IdealTwirlCoins) := (nativeCompleteSourceCall S κ L first next choose).op (v,.inr (c,r))
    (1 / (5 : ℂ)^8) • (∑ c, branch c * ρ * (branch c)ᴴ).submatrix e e =
      ∑ b : Bool, nativeSourceUniformTagBank b choose.axes v ⊗ₖ
        ((1 / 2 : ℂ) • (orientedSourceTagState b (choose.axes 0, v 0) ⊗ₖ sourceMemorySector X b)) := by
  intro e K X branch
  have h := nativeCompleteSourceCall_fixedRecord_tagCut S κ L first next choose hIdeal v r ρ
  change (∑ c, branch c * ρ * (branch c)ᴴ).submatrix e e = (1 / 512 : ℂ) • ∑ b : Bool,
    nativeSourceTagBank b choose.axes v ⊗ₖ
      (orientedSourceTagState b (choose.axes 0, v 0) ⊗ₖ sourceMemorySector X b) at h
  rw [h, smul_smul, Finset.smul_sum]
  simp only [nativeSourceUniformTagBank_eq, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  norm_num

end QSampVerif.HNTest.NativeLabel
