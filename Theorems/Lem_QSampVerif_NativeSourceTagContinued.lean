import Theorems.Lem_QSampVerif_NativeSourceTagSupply

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker

private theorem continuedTagKraus {A B C I : Type*} [Fintype A] [Fintype B] [Fintype I]
    (F : Matrix C B ℂ) (L : I → Matrix B A ℂ) (ρ : Matrix A A ℂ) :
    F * krausApply L ρ * Fᴴ = krausApply (fun i => F * L i) ρ := by
  simp only [krausApply, Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem continuedTagOrientations {A A' B C I Q : Type*}
    [Fintype A] [Fintype A'] [Fintype B] [Fintype I] [Fintype Q]
    (F : Matrix C B ℂ) (L : I → Matrix B A ℂ) (K : Bool → Q → Matrix B A' ℂ)
    (ρ : Matrix A A ℂ) (τ : Bool → Matrix A' A' ℂ)
    (h : krausApply L ρ = (1 / 512 : ℂ) • ∑ b, krausApply (K b) (τ b)) :
    krausApply (fun i => F * L i) ρ =
      (1 / 512 : ℂ) • ∑ b, krausApply (fun q => F * K b q) (τ b) := by
  rw [← continuedTagKraus, h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  simp only [continuedTagKraus]

private theorem continuedTagOutputChart {A B C D : Type*} [Fintype B] [Fintype C]
    (F : Matrix D C ℂ) (e : C ≃ B) (L : Matrix B A ℂ) :
    F * L.submatrix e id = F.submatrix id e.symm * L := by
  have hf : (F.submatrix id e.symm).submatrix id e = F := by
    ext x y
    exact congrArg (F x) (e.symm_apply_apply y)
  calc
    _ = (F.submatrix id e.symm).submatrix id e * L.submatrix e id := by rw [hf]
    _ = _ := Matrix.submatrix_mul_equiv (F.submatrix id e.symm) L id e id

/-- Move the fresh physical bank to the input of the exact original ideal
call while keeping its first raw encrypted record and any original fixed
physical postprocessing. In particular the postprocessing may measure the
reserved second raw reply before passing the retained workspace onward. -/
theorem nativeCompleteSourceCall_fixedRecord_continued {n : ℕ} {D : Type*} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (choose : NativeSourceChoice) (hIdeal : choose.ideal = true)
    (v : Qubits 9) (r : SourceRecord S κ L first) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (F : Matrix D (Qubits (regularTagWidth n)) ℂ) :
    let R := retainedRecordOperator S κ L first next choose.anchor choose.reference r
    let prep := sourceBankState choose.axes v
    let after := F.submatrix id (retainedLayoutBasis n).symm
    let branch (c : IdealTwirlCoins) := (nativeCompleteSourceCall S κ L first next choose).op (v,.inr (c,r))
    krausApply (fun c => F * branch c) ρ = (1 / 512 : ℂ) • ∑ b : Bool,
      krausApply (fun q => after * nativeSourceSupplyBankKraus R b q) (ρ ⊗ₖ (if b then prep.map star else prep)) := by
  intro R prep after branch
  let ideal (c : IdealTwirlCoins) :=
    nativeIdealBranchOperator S κ L first next choose.anchor choose.axes choose.reference v (c,r)
  have hOp (c : IdealTwirlCoins) : F * branch c = after * ideal c :=
    (congrArg (fun K => F * K) (nativeCompleteSourceCall_ideal_op S κ L first next choose hIdeal v r c)).trans
      (continuedTagOutputChart F (retainedLayoutBasis n) (ideal c))
  have hFirst : krausApply ideal ρ = (1 / 512 : ℂ) • ∑ b : Bool,
      krausApply (nativeSourceSupplyBankKraus R b) (ρ ⊗ₖ (if b then prep.map star else prep)) :=
    nativeIdealSourceBranch_fixedRecord_supplied S κ L first next choose.anchor choose.axes choose.reference v r ρ
  rw [funext hOp]
  exact continuedTagOrientations after ideal (nativeSourceSupplyBankKraus R) ρ
    (fun b => ρ ⊗ₖ (if b then prep.map star else prep)) hFirst

end QSampVerif.HNTest.NativeLabel
