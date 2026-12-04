import Theorems.Lem_QSampVerif_NativeSourceSignedOrientation

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Kronecker Classical

/-- Supply the next physical fresh source bank to both sides of a
signed term, with all future banks and the raw outcome shared. -/
noncomputable def nativeSourceSignedTagTapeStage {A B T R Q I : Type*}
    [Fintype A] [Fintype T] [Fintype R] [Fintype I] [DecidableEq R]
    (e : T × R ≃ Q) (left right : I → Matrix B (A × T) ℂ) :
    Matrix (A × Q) (A × Q) ℂ →ₗ[ℝ] Matrix (B × R) (B × R) ℂ :=
  let basis := (Equiv.prodAssoc A T R).trans ((Equiv.refl A).prodCongr e)
  let one : Matrix R R ℂ := 1
  (nativeSourceCrossLinear (fun i => left i ⊗ₖ one) (fun i => right i ⊗ₖ one)).comp
    (Matrix.reindexLinearEquiv ℝ ℂ basis.symm basis.symm).toLinearMap

theorem nativeSourceSignedTagTapeStage_product {A B T R Q I : Type*}
    [Fintype A] [Fintype T] [Fintype R] [Fintype I] [DecidableEq R]
    (e : T × R ≃ Q) (left right : I → Matrix B (A × T) ℂ)
    (ρ : Matrix A A ℂ) (x : Matrix Q Q ℂ) (τ : Matrix T T ℂ) (ω : Matrix R R ℂ)
    (h : x.submatrix e e = τ ⊗ₖ ω) :
    nativeSourceSignedTagTapeStage e left right (ρ ⊗ₖ x) =
      nativeSourceCrossLinear left right (ρ ⊗ₖ τ) ⊗ₖ ω := by
  let basis := (Equiv.prodAssoc A T R).trans ((Equiv.refl A).prodCongr e)
  have hLoad : (ρ ⊗ₖ x).submatrix basis basis = (ρ ⊗ₖ τ) ⊗ₖ ω := by
    ext ⟨⟨a,t⟩,r⟩ ⟨⟨b,u⟩,s⟩
    have hEntry := congrFun (congrFun h (t,r)) (u,s)
    change x (e (t,r)) (e (u,s)) = τ t u * ω r s at hEntry
    change ρ a b * x (e (t,r)) (e (u,s)) = (ρ a b * τ t u) * ω r s
    rw [hEntry,mul_assoc]
  change nativeSourceCrossLinear (fun i => left i ⊗ₖ (1 : Matrix R R ℂ))
    (fun i => right i ⊗ₖ (1 : Matrix R R ℂ)) ((ρ ⊗ₖ x).submatrix basis basis) = _
  rw [hLoad]
  simp only [nativeSourceCrossLinear_apply,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,rspTag_sum_kronecker]

private noncomputable def sourceSignedLoadBank {A T : Type*} (τ : Matrix T T ℂ) :
    Matrix A A ℂ →ₗ[ℝ] Matrix (A × T) (A × T) ℂ where
  toFun x := x ⊗ₖ τ
  map_add' x y := Matrix.add_kronecker x y τ
  map_smul' a x := Matrix.smul_kronecker a x τ

/-- The common signed tape may supply every original fresh bank at
the beginning. Each physical response still receives its own bank
and the other original coordinates stay in the carried workspace. -/
theorem nativeSourceSignedTagTape_chronological {A : ℕ → Type*} {B : Type*}
    [∀ i, Fintype (A i)] [Fintype B] [DecidableEq B] (K : ℕ)
    (I : Fin K → Type*) [∀ i, Fintype (I i)]
    (left right : ∀ i : Fin K, I i → Matrix (A (i.val+1)) (A i.val × B) ℂ)
    (bank : Fin K → Matrix B B ℂ) (ρ : Matrix (A 0) (A 0) ℂ)
    (F : ∀ i : Fin K, Matrix (A i.val) (A i.val) ℂ →ₗ[ℝ] Matrix (A (i.val+1)) (A (i.val+1)) ℂ)
    (hF : ∀ i x, F i x = nativeSourceCrossLinear (left i) (right i) (x ⊗ₖ bank i)) :
    let Q (k : ℕ) := NativeSourceUnreadBank K k → B
    dependentChronologicalApply (fun i => Matrix (A i × Q i) (A i × Q i) ℂ)
      (ρ ⊗ₖ nativeSourceUnreadBankInput bank 0) K
      (fun i => nativeSourceSignedTagTapeStage (nativeSourceTagTapeSplit B i) (left i) (right i)) =
        dependentChronologicalApply (fun i => Matrix (A i) (A i) ℂ) ρ K F ⊗ₖ nativeSourceUnreadBankInput bank K := by
  intro Q
  symm
  refine dependentChronologicalApply_map (fun i => sourceSignedLoadBank (nativeSourceUnreadBankInput bank i))
    ρ K F (fun i => nativeSourceSignedTagTapeStage (nativeSourceTagTapeSplit B i) (left i) (right i)) ?_
  intro i x
  change F i x ⊗ₖ nativeSourceUnreadBankInput bank (i.val+1) =
    nativeSourceSignedTagTapeStage (nativeSourceTagTapeSplit B i) (left i) (right i) (x ⊗ₖ nativeSourceUnreadBankInput bank i.val)
  rw [hF,nativeSourceSignedTagTapeStage_product _ _ _ _ _ _ _ (nativeSourceUnreadBankInput_split bank i)]

private theorem sourceCrossIgnoreBank_reindex {A B T : Type*} [Fintype A] [Fintype T]
    (left right : Matrix B (T × A) ℂ) (ρ : Matrix A A ℂ) (τ : Matrix T T ℂ) :
    let e := Equiv.prodComm A T
    left.submatrix id e * (ρ ⊗ₖ τ) * (right.submatrix id e)ᴴ = left * (τ ⊗ₖ ρ) * rightᴴ := by
  intro e
  have hSwap : ρ ⊗ₖ τ = (τ ⊗ₖ ρ).submatrix e e := by
    ext ⟨a,b⟩ ⟨c,d⟩
    exact mul_comm _ _
  rw [hSwap,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]

/-- Tracing out a designated mark's unused input bank also preserves
the signed cross term, with the same physical bank result on both sides. -/
theorem nativeSourceCrossIgnoreBank_apply {A B T I : Type*}
    [Fintype A] [Fintype T] [Fintype I] [DecidableEq A] [DecidableEq T]
    (left right : I → Matrix B A ℂ) (ρ : Matrix A A ℂ) (τ : Matrix T T ℂ) :
    nativeSourceCrossLinear (nativeTagTapeIgnoreBankKraus left) (nativeTagTapeIgnoreBankKraus right) (ρ ⊗ₖ τ) =
      τ.trace • nativeSourceCrossLinear left right ρ := by
  have hTrace : traceExtracted (τ ⊗ₖ ρ) = τ.trace • ρ := by
    ext x y
    simp only [traceExtracted,Matrix.of_apply,Matrix.kronecker_apply,Matrix.trace,Matrix.diag_apply,
      Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
  rw [nativeSourceCrossLinear_apply,Fintype.sum_prod_type]
  simp only [nativeTagTapeIgnoreBankKraus,sourceCrossIgnoreBank_reindex]
  have h (i : I) : (∑ j : T, left i * (selectData j : Matrix A (T × A) ℂ) * (τ ⊗ₖ ρ) *
      (right i * (selectData j : Matrix A (T × A) ℂ))ᴴ) =
      left i * traceExtracted (τ ⊗ₖ ρ) * (right i)ᴴ := by
    rw [traceExtracted_kraus,Matrix.mul_sum,Matrix.sum_mul]
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  simp only [h,hTrace,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum,nativeSourceCrossLinear_apply]

end QSampVerif.HNTest.NativeLabel
