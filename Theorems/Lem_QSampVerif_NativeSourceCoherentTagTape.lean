import Theorems.Lem_QSampVerif_NativeSourceSignedOrientation

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 9950

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Kronecker Classical

noncomputable section

/-- Open the actual fresh original tag bank in one paired source step.
The original left and right operators share a recorded outcome and
leave all unopened source banks untouched. -/
def nativeSourceTagTapeCrossStage {A B T R Q I : Type*}
    [Fintype A] [Fintype T] [Fintype R] [Fintype I] [DecidableEq R]
    (e : T × R ≃ Q) (K L : I → Matrix B (A × T) ℂ) :
    Matrix (A × Q) (A × Q) ℂ →ₗ[ℝ] Matrix (B × R) (B × R) ℂ :=
  let F := (Equiv.prodAssoc A T R).trans ((Equiv.refl A).prodCongr e)
  let X i := K i ⊗ₖ (1 : Matrix R R ℂ)
  let Y i := L i ⊗ₖ (1 : Matrix R R ℂ)
  (nativeSourceCrossLinear X Y).comp (Matrix.reindexLinearEquiv ℝ ℂ F.symm F.symm).toLinearMap

/-- Preloading a product of independent future source banks gives the
same original paired step as inserting the addressed physical bank. -/
theorem nativeSourceTagTapeCrossStage_product {A B T R Q I : Type*}
    [Fintype A] [Fintype T] [Fintype R] [Fintype I] [DecidableEq R]
    (e : T × R ≃ Q) (K L : I → Matrix B (A × T) ℂ) (ρ : Matrix A A ℂ)
    (t : Matrix T T ℂ) (r : Matrix R R ℂ) (rest : Matrix Q Q ℂ)
    (hRest : rest.submatrix e e = t ⊗ₖ r) :
    nativeSourceTagTapeCrossStage e K L (ρ ⊗ₖ rest) = nativeSourceCrossLinear K L (ρ ⊗ₖ t) ⊗ₖ r := by
  let F := (Equiv.prodAssoc A T R).trans ((Equiv.refl A).prodCongr e)
  have hAssoc : (ρ ⊗ₖ rest).submatrix F F = (ρ ⊗ₖ t) ⊗ₖ r := by
    ext ⟨⟨a,x⟩,h⟩ ⟨⟨b,y⟩,j⟩
    change ρ a b * (rest.submatrix e e) (x,h) (y,j) = (ρ a b * t x y) * r h j
    rw [hRest]
    exact (mul_assoc _ _ _).symm
  change (∑ i, (K i ⊗ₖ (1 : Matrix R R ℂ)) * (ρ ⊗ₖ rest).submatrix F F *
    (L i ⊗ₖ (1 : Matrix R R ℂ))ᴴ) = _
  simp only [hAssoc,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,nativeSourceCrossLinear_apply,rspTag_sum_kronecker]

private def tensorSourceBanks {A B : Type*} (ρ : Matrix B B ℂ) : Matrix A A ℂ →ₗ[ℝ] Matrix (A × B) (A × B) ℂ where
  toFun := fun ξ => ξ ⊗ₖ ρ
  map_add' a b := Matrix.add_kronecker a b ρ
  map_smul' c a := Matrix.smul_kronecker c a ρ

/-- The original physical source's complete paired chronology can open
its supplied tag states from one initial joint bank. Both original
operator families stay fixed while the private bank values vary. -/
theorem nativeSourceTagTapeCross_chronological {A Q : ℕ → Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (k : ℕ) (T I : Fin k → Type*) [∀ i, Fintype (T i)] [∀ i, Fintype (I i)]
    (e : ∀ i : Fin k, T i × Q (i.val+1) ≃ Q i.val)
    (K L : ∀ i : Fin k, I i → Matrix (A (i.val+1)) (A i.val × T i) ℂ)
    (X : ∀ i, Matrix (Q i) (Q i) ℂ) (t : ∀ i, Matrix (T i) (T i) ℂ) (ρ : Matrix (A 0) (A 0) ℂ)
    (step : ∀ i : Fin k, Matrix (A i.val) (A i.val) ℂ →ₗ[ℝ] Matrix (A (i.val+1)) (A (i.val+1)) ℂ)
    (hX : ∀ i, (X i.val).submatrix (e i) (e i) = t i ⊗ₖ X (i.val+1))
    (hStep : ∀ i x, step i x = nativeSourceCrossLinear (K i) (L i) (x ⊗ₖ t i)) :
    dependentChronologicalApply (fun i => Matrix (A i × Q i) (A i × Q i) ℂ) (ρ ⊗ₖ X 0) k
      (fun i => nativeSourceTagTapeCrossStage (e i) (K i) (L i)) =
        dependentChronologicalApply (fun i => Matrix (A i) (A i) ℂ) ρ k step ⊗ₖ X k := by
  symm
  exact dependentChronologicalApply_map (fun i => tensorSourceBanks (X i)) ρ k step
    (fun i => nativeSourceTagTapeCrossStage (e i) (K i) (L i)) (fun i x => by
      change step i x ⊗ₖ X (i.val+1) = nativeSourceTagTapeCrossStage (e i) (K i) (L i) (x ⊗ₖ X i.val)
      rw [hStep,nativeSourceTagTapeCrossStage_product _ _ _ _ _ _ _ (hX i)])

/-- At an original marked source call, dropping the inert fresh bank
keeps the exact cross operator and its common raw index. -/
theorem nativeTagTapeIgnoreBankKraus_cross {A B T I : Type*}
    [Fintype A] [Fintype T] [Fintype I] [DecidableEq A] [DecidableEq T]
    (K L : I → Matrix B A ℂ) (ρ : Matrix A A ℂ) (τ : Matrix T T ℂ) :
    nativeSourceCrossLinear (nativeTagTapeIgnoreBankKraus K) (nativeTagTapeIgnoreBankKraus L) (ρ ⊗ₖ τ) =
      τ.trace • nativeSourceCrossLinear K L ρ := by
  let e := Equiv.prodComm A T
  have hSwap : ρ ⊗ₖ τ = (τ ⊗ₖ ρ).submatrix e e := by
    ext ⟨a,b⟩ ⟨c,d⟩
    exact mul_comm _ _
  have hTrace : traceExtracted (τ ⊗ₖ ρ) = τ.trace • ρ := by
    ext x y
    simp only [traceExtracted,Matrix.of_apply,Matrix.kronecker_apply,Matrix.trace,Matrix.diag_apply,
      Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
  simp only [nativeSourceCrossLinear_apply,Fintype.sum_prod_type,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let select (j : T) : Matrix A (T × A) ℂ := selectData j
  have hOne (j : T) : nativeTagTapeIgnoreBankKraus K (i,j) * (ρ ⊗ₖ τ) * (nativeTagTapeIgnoreBankKraus L (i,j))ᴴ =
      K i * (select j * (τ ⊗ₖ ρ) * (select j)ᴴ) * (L i)ᴴ := by
    simp only [nativeTagTapeIgnoreBankKraus,select]
    rw [hSwap,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  simp only [hOne]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,← traceExtracted_kraus,hTrace,Matrix.mul_smul,Matrix.smul_mul]

end

end QSampVerif.HNTest.NativeLabel
