import Theorems.Lem_QSampVerif_NativeSourceCoherentTagTape
import Theorems.Lem_QSampVerif_HNSourcePreparationMarginal

set_option autoImplicit false
set_option maxHeartbeats 7600000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Matrix Kronecker Classical

noncomputable section

/-- A physical source operator keeps the entire unopened bank and reads
the designated fresh packet through its original split. -/
def nativeSourceTagTapeOperator {A B T R Q : Type*} [DecidableEq R]
    (e : T × R ≃ Q) (K : Matrix B (A × T) ℂ) : Matrix (B × R) (A × Q) ℂ :=
  let F := (Equiv.prodAssoc A T R).trans ((Equiv.refl A).prodCongr e)
  (K ⊗ₖ (1 : Matrix R R ℂ)).submatrix id F.symm

theorem nativeSourceTagTapeCrossStage_operators {A B T R Q I : Type*}
    [Fintype A] [Fintype T] [Fintype R] [Fintype Q] [Fintype I] [DecidableEq R]
    (e : T × R ≃ Q) (K L : I → Matrix B (A × T) ℂ) (ρ : Matrix (A × Q) (A × Q) ℂ) :
    nativeSourceTagTapeCrossStage e K L ρ =
      nativeSourceCrossLinear (fun i => nativeSourceTagTapeOperator e (K i))
        (fun i => nativeSourceTagTapeOperator e (L i)) ρ := by
  let F := (Equiv.prodAssoc A T R).trans ((Equiv.refl A).prodCongr e)
  change nativeSourceCrossLinear (fun i => K i ⊗ₖ (1 : Matrix R R ℂ))
    (fun i => L i ⊗ₖ (1 : Matrix R R ℂ)) (ρ.submatrix F F) = _
  simp only [nativeSourceCrossLinear_apply]
  apply Finset.sum_congr rfl
  intro i _
  let X := K i ⊗ₖ (1 : Matrix R R ℂ)
  let Y := L i ⊗ₖ (1 : Matrix R R ℂ)
  change X * ρ.submatrix F F * Yᴴ = X.submatrix id F.symm * ρ * (Y.submatrix id F.symm)ᴴ
  have hρ : ρ = (ρ.submatrix F F).submatrix F.symm F.symm := by
    ext a b
    simp only [Matrix.submatrix_apply,Equiv.apply_symm_apply]
  conv_rhs => rw [hρ]
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id]

/-- The matrix of the full recorded source path, with operators
multiplied in chronological order. -/
def nativeSourceCrossPathOperator {A : ℕ → Type*} [∀ i, Fintype (A i)] [DecidableEq (A 0)] :
    (k : ℕ) → (I : Fin k → Type*) →
      (∀ i : Fin k, I i → Matrix (A (i.val+1)) (A i.val) ℂ) →
      (∀ i, I i) → Matrix (A k) (A 0) ℂ
  | 0, _, _, _ => 1
  | k+1, I, K, p =>
    let final : Matrix (A (k+1)) (A k) ℂ := K (Fin.last k) (p (Fin.last k))
    final * nativeSourceCrossPathOperator k (fun i => I i.castSucc) (fun i => K i.castSucc) (Fin.init p)

/-- Exact paired chronological law with one shared full raw record.
The product operator is independent of the initial bank density. -/
theorem nativeSourceCrossChronological_operators {A : ℕ → Type*}
    [∀ i, Fintype (A i)] [DecidableEq (A 0)]
    (k : ℕ) (I : Fin k → Type*) [∀ i, Fintype (I i)]
    (K L : ∀ i : Fin k, I i → Matrix (A (i.val+1)) (A i.val) ℂ)
    (ρ : Matrix (A 0) (A 0) ℂ) :
    dependentChronologicalApply (fun j => Matrix (A j) (A j) ℂ) ρ k
      (fun i => nativeSourceCrossLinear (K i) (L i)) =
      nativeSourceCrossLinear (nativeSourceCrossPathOperator k I K) (nativeSourceCrossPathOperator k I L) ρ := by
  induction k with
  | zero =>
    change ρ = _
    simp only [nativeSourceCrossLinear_apply,nativeSourceCrossPathOperator,Matrix.one_mul,
      Matrix.conjTranspose_one,Matrix.mul_one]
    simp
  | succ k ih =>
    rw [dependentChronologicalApply_succ,ih]
    let D := Fin.snocEquiv I
    symm
    simp only [nativeSourceCrossLinear_apply]
    rw [← Fintype.sum_equiv D _ _ (fun _ => rfl),Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro q _
    rw [Matrix.mul_sum,Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    have hInit : Fin.init (D (q,p)) = p := by
      funext i
      change Fin.snoc p q i.castSucc = p i
      simp only [Fin.snoc_castSucc]
    simp only [nativeSourceCrossPathOperator,hInit,D,Fin.snocEquiv_apply,Fin.snoc_last,
      Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- A common final physical selection and response on the two arms
is incorporated into each paired path operator. -/
theorem nativeSourceCrossLinear_postcompose {A B C D I : Type*}
    [Fintype A] [Fintype C] [Fintype I]
    (pick : C → B) (F : Matrix D C ℂ) (K L : I → Matrix B A ℂ) (ρ : Matrix A A ℂ) :
    F * (nativeSourceCrossLinear K L ρ).submatrix pick pick * Fᴴ =
      nativeSourceCrossLinear (fun i => F * (K i).submatrix pick id)
        (fun i => F * (L i).submatrix pick id) ρ := by
  have hSelect (i : I) : (K i * ρ * (L i)ᴴ).submatrix pick pick =
      (K i).submatrix pick id * ρ * ((L i).submatrix pick id)ᴴ := by
    ext u v
    rfl
  have hSum : (∑ i, K i * ρ * (L i)ᴴ).submatrix pick pick =
      ∑ i, (K i * ρ * (L i)ᴴ).submatrix pick pick := by
    ext u v
    simp only [Matrix.submatrix_apply,Matrix.sum_apply]
  rw [nativeSourceCrossLinear_apply,nativeSourceCrossLinear_apply,hSum]
  simp only [hSelect]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- The original retained marginal of each signed path is obtained
by ending both operators at the same retired-wire value. -/
theorem nativeSourceReferenceMarginal_cross {A I : Type*} [Fintype A] [Fintype I] {n k : ℕ}
    (e : Fin k ↪ Fin n) (K L : I → Matrix (Qubits n) A ℂ) (ρ : Matrix A A ℂ) :
    referenceMarginal e (nativeSourceCrossLinear K L ρ) =
      nativeSourceCrossLinear
        (fun p : I × ({j : Fin n // j ∉ Set.range e} → Bool) => (K p.1).submatrix (fun u => (wireSubsetBasisEquiv e).symm (u,p.2)) id)
        (fun p : I × ({j : Fin n // j ∉ Set.range e} → Bool) => (L p.1).submatrix (fun u => (wireSubsetBasisEquiv e).symm (u,p.2)) id) ρ := by
  ext u v
  simp only [referenceMarginal,Matrix.of_apply,nativeSourceCrossLinear_apply,Matrix.sum_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro s _
  rfl

end

end QSampVerif.HNTest.NativeLabel
