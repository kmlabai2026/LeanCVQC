import Theorems.Lem_QSampVerif_RSPTagLiteralAverage
import Theorems.Lem_QSampVerif_NativeSourceRealWindowPaths

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms
open scoped Matrix Kronecker ComplexOrder MatrixOrder

private theorem tapeSubmatrix_add {A B : Type*} (e : B ≃ A) (x y : Matrix A A ℂ) :
    (x+y).submatrix e e = x.submatrix e e + y.submatrix e e := rfl

private theorem tapeSubmatrix_smul {A B : Type*} (e : B ≃ A) (c : ℝ) (x : Matrix A A ℂ) :
    (c • x).submatrix e e = c • x.submatrix e e := rfl

/-- One fixed physical response with the next fresh tag bank loaded, leaving
all later tags as an untouched reference. The source response can include
fresh flag readout, the original raw replies, and arbitrary intervening tests. -/
noncomputable def nativeSourceTagTapeStep {A B T R I : Type*}
    [Fintype A] [Fintype T] [Fintype R] [Fintype I] [DecidableEq R]
    (K : I → Matrix B (A × T) ℂ) : Matrix (A × (T × R)) (A × (T × R)) ℂ →ₗ[ℝ]
      Matrix (B × R) (B × R) ℂ where
  toFun ξ := ∑ i, let W := K i ⊗ₖ (1 : Matrix R R ℂ)
    W * ξ.submatrix (Equiv.prodAssoc A T R) (Equiv.prodAssoc A T R) * Wᴴ
  map_add' x y := by simp only [tapeSubmatrix_add, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp only [tapeSubmatrix_smul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum,
    RingHom.id_apply]

theorem nativeSourceTagTapeStep_monotone {A B T R I : Type*}
    [Fintype A] [Fintype B] [Fintype T] [Fintype R] [Fintype I] [DecidableEq R]
    (K : I → Matrix B (A × T) ℂ) : Monotone (nativeSourceTagTapeStep (R := R) K) := by
  intro x y h
  apply Matrix.le_iff.mpr
  rw [← map_sub]
  apply Matrix.posSemidef_sum
  intro i _
  have hSub := (Matrix.le_iff.mp h).submatrix (Equiv.prodAssoc A T R)
  exact hSub.mul_mul_conjTranspose_same _

private theorem sourceTagTensor_assoc {A T R : Type*}
    (x : Matrix A A ℂ) (t : Matrix T T ℂ) (r : Matrix R R ℂ) :
    (x ⊗ₖ (t ⊗ₖ r)).submatrix (Equiv.prodAssoc A T R) (Equiv.prodAssoc A T R) = (x ⊗ₖ t) ⊗ₖ r := by
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨d,e⟩,f⟩
  simp only [Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.kronecker_apply, mul_assoc]

/-- Preloading independent later tags and leaving them untouched is exactly
original chronological insertion at this retained physical source call. -/
theorem nativeSourceTagTapeStep_product {A B T R I : Type*}
    [Fintype A] [Fintype T] [Fintype R] [Fintype I] [DecidableEq R]
    (K : I → Matrix B (A × T) ℂ) (x : Matrix A A ℂ) (t : Matrix T T ℂ) (r : Matrix R R ℂ) :
    nativeSourceTagTapeStep K (x ⊗ₖ (t ⊗ₖ r)) = krausApply K (x ⊗ₖ t) ⊗ₖ r := by
  change (∑ i, let W := K i ⊗ₖ (1 : Matrix R R ℂ)
    W * (x ⊗ₖ (t ⊗ₖ r)).submatrix (Equiv.prodAssoc A T R) (Equiv.prodAssoc A T R) * Wᴴ) = _
  simp only [sourceTagTensor_assoc, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, krausApply, rspTag_sum_kronecker]

private noncomputable def sourceTagTapeReindex {A B : Type*} (e : B ≃ A) :
    Matrix A A ℂ →ₗ[ℝ] Matrix B B ℂ :=
  (Matrix.reindexLinearEquiv ℝ ℂ e.symm e.symm).toLinearMap

private theorem sourceTagTapeReindex_monotone {A B : Type*} (e : B ≃ A) :
    Monotone (sourceTagTapeReindex e) := by
  intro x y h
  apply Matrix.le_iff.mpr
  rw [← map_sub]
  change ((y-x).submatrix e e).PosSemidef
  exact (Matrix.le_iff.mp h).submatrix _

/-- Select the physical fresh-tag coordinates of this call, in the
original output order, from a single joint tag input tape. -/
noncomputable def nativeSourceTagTapeStage {A B T R Q I : Type*}
    [Fintype A] [Fintype T] [Fintype R] [Fintype I] [DecidableEq R]
    (e : T × R ≃ Q) (K : I → Matrix B (A × T) ℂ) :
    Matrix (A × Q) (A × Q) ℂ →ₗ[ℝ] Matrix (B × R) (B × R) ℂ :=
  (nativeSourceTagTapeStep K).comp (sourceTagTapeReindex ((Equiv.refl A).prodCongr e))

theorem nativeSourceTagTapeStage_monotone {A B T R Q I : Type*}
    [Fintype A] [Fintype B] [Fintype T] [Fintype R] [Fintype I] [DecidableEq R]
    (e : T × R ≃ Q) (K : I → Matrix B (A × T) ℂ) :
    Monotone (nativeSourceTagTapeStage e K) :=
  (nativeSourceTagTapeStep_monotone K).comp (sourceTagTapeReindex_monotone _)

theorem nativeSourceTagTapeStage_product {A B T R Q I : Type*}
    [Fintype A] [Fintype T] [Fintype R] [Fintype I] [DecidableEq R]
    (e : T × R ≃ Q) (K : I → Matrix B (A × T) ℂ) (x : Matrix A A ℂ)
    (t : Matrix T T ℂ) (r : Matrix R R ℂ) (y : Matrix Q Q ℂ)
    (hY : y.submatrix e e = t ⊗ₖ r) :
    nativeSourceTagTapeStage e K (x ⊗ₖ y) = krausApply K (x ⊗ₖ t) ⊗ₖ r := by
  change nativeSourceTagTapeStep K (x ⊗ₖ y.submatrix e e) = _
  rw [hY, nativeSourceTagTapeStep_product]

private noncomputable def tensorTagTape {A T : Type*} (t : Matrix T T ℂ) :
    Matrix A A ℂ →ₗ[ℝ] Matrix (A × T) (A × T) ℂ where
  toFun x := x ⊗ₖ t
  map_add' x y := Matrix.add_kronecker x y t
  map_smul' c x := Matrix.smul_kronecker c x t

/-- Moving all fresh inputs to the beginning is exact through the complete
dependent chronology. Each step still has its original local response,
and the tape carries all other physical inputs through that step. -/
theorem nativeSourceTagTape_chronological {A Q : ℕ → Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (k : ℕ) (T I : Fin k → Type*) [∀ i, Fintype (T i)] [∀ i, Fintype (I i)]
    (e : ∀ i : Fin k, T i × Q (i.val+1) ≃ Q i.val)
    (K : ∀ i : Fin k, I i → Matrix (A (i.val+1)) (A i.val × T i) ℂ)
    (X : ∀ i, Matrix (Q i) (Q i) ℂ) (t : ∀ i, Matrix (T i) (T i) ℂ)
    (ρ : Matrix (A 0) (A 0) ℂ)
    (L : ∀ i : Fin k, Matrix (A i.val) (A i.val) ℂ →ₗ[ℝ] Matrix (A (i.val+1)) (A (i.val+1)) ℂ)
    (hX : ∀ i, (X i.val).submatrix (e i) (e i) = t i ⊗ₖ X (i.val+1))
    (hL : ∀ i x, L i x = krausApply (K i) (x ⊗ₖ t i)) :
    dependentChronologicalApply (fun i => Matrix (A i × Q i) (A i × Q i) ℂ) (ρ ⊗ₖ X 0) k
      (fun i => nativeSourceTagTapeStage (e i) (K i)) =
        dependentChronologicalApply (fun i => Matrix (A i) (A i) ℂ) ρ k L ⊗ₖ X k := by
  symm
  exact dependentChronologicalApply_map (fun i => tensorTagTape (X i)) ρ k L
    (fun i => nativeSourceTagTapeStage (e i) (K i)) (fun i x => by
      change L i x ⊗ₖ X (i.val+1) = nativeSourceTagTapeStage (e i) (K i) (x ⊗ₖ X i.val)
      rw [hL, nativeSourceTagTapeStage_product _ _ _ _ _ _ (hX i)])

private noncomputable def applySourceTagStages {V : ℕ → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)] (k : ℕ)
    (stage : ∀ i : Fin k, V i.val →ₗ[ℝ] V (i.val+1)) : V 0 →ₗ[ℝ] V k :=
  dependentChronologicalApply (fun i => V 0 →ₗ[ℝ] V i) LinearMap.id k
    (fun i => {
      toFun := (stage i).comp
      map_add' := fun f g => by ext x; simp
      map_smul' := fun c f => by ext x; simp })

private theorem applySourceTagStages_apply {V : ℕ → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)] (k : ℕ)
    (stage : ∀ i : Fin k, V i.val →ₗ[ℝ] V (i.val+1)) (x : V 0) :
    applySourceTagStages k stage x = dependentChronologicalApply V x k stage := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [applySourceTagStages, dependentChronologicalApply_succ, dependentChronologicalApply_succ]
    change stage (Fin.last k) (applySourceTagStages k (fun i => stage i.castSucc) x) = _
    rw [ih]

private theorem applySourceTagStages_monotone {V : ℕ → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)] [∀ i, Preorder (V i)] (k : ℕ)
    (stage : ∀ i : Fin k, V i.val →ₗ[ℝ] V (i.val+1)) (hStage : ∀ i, Monotone (stage i)) :
    Monotone (applySourceTagStages k stage) := by
  intro x y h
  simp only [applySourceTagStages_apply]
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [dependentChronologicalApply_succ, dependentChronologicalApply_succ]
    exact hStage (Fin.last k) (ih _ fun i => hStage i.castSucc)

/-- One positive linear test of all preloaded physical tag inputs and
the untouched reference. The reindexing only places the initial inputs. -/
noncomputable def nativeSourceTagTapeTest {A Q : ℕ → Type*} {Z : Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (k : ℕ) (T I : Fin k → Type*) [∀ i, Fintype (T i)] [∀ i, Fintype (I i)]
    (e : ∀ i : Fin k, T i × Q (i.val+1) ≃ Q i.val)
    (K : ∀ i : Fin k, I i → Matrix (A (i.val+1)) (A i.val × T i) ℂ)
    (chart : A 0 × Q 0 ≃ Z) (finish : Matrix (A k × Q k) (A k × Q k) ℂ →ₗ[ℝ] ℝ) :
    Matrix Z Z ℂ →ₗ[ℝ] ℝ :=
  finish.comp ((applySourceTagStages (V := fun i => Matrix (A i × Q i) (A i × Q i) ℂ)
    k (fun i => nativeSourceTagTapeStage (e i) (K i))).comp
    (sourceTagTapeReindex chart))

theorem nativeSourceTagTapeTest_monotone {A Q : ℕ → Type*} {Z : Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (k : ℕ) (T I : Fin k → Type*) [∀ i, Fintype (T i)] [∀ i, Fintype (I i)]
    (e : ∀ i : Fin k, T i × Q (i.val+1) ≃ Q i.val)
    (K : ∀ i : Fin k, I i → Matrix (A (i.val+1)) (A i.val × T i) ℂ)
    (chart : A 0 × Q 0 ≃ Z) (finish : Matrix (A k × Q k) (A k × Q k) ℂ →ₗ[ℝ] ℝ)
    (hFinish : Monotone finish) : Monotone (nativeSourceTagTapeTest k T I e K chart finish) := by
  let V (i : ℕ) := Matrix (A i × Q i) (A i × Q i) ℂ
  let step (i : Fin k) : V i.val →ₗ[ℝ] V (i.val+1) := nativeSourceTagTapeStage (e i) (K i)
  have hk := applySourceTagStages_monotone (V := V) k step (fun i => nativeSourceTagTapeStage_monotone (e i) (K i))
  exact hFinish.comp (hk.comp (sourceTagTapeReindex_monotone chart))

theorem nativeSourceTagTapeTest_apply {A Q : ℕ → Type*} {Z : Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (k : ℕ) (T I : Fin k → Type*) [∀ i, Fintype (T i)] [∀ i, Fintype (I i)]
    (e : ∀ i : Fin k, T i × Q (i.val+1) ≃ Q i.val)
    (K : ∀ i : Fin k, I i → Matrix (A (i.val+1)) (A i.val × T i) ℂ)
    (chart : A 0 × Q 0 ≃ Z) (finish : Matrix (A k × Q k) (A k × Q k) ℂ →ₗ[ℝ] ℝ)
    (ξ : Matrix Z Z ℂ) :
    nativeSourceTagTapeTest k T I e K chart finish ξ =
      finish (dependentChronologicalApply (fun i => Matrix (A i × Q i) (A i × Q i) ℂ)
        (ξ.submatrix chart chart) k (fun i => nativeSourceTagTapeStage (e i) (K i))) := by
  exact congrArg finish (applySourceTagStages_apply (V := fun i => Matrix (A i × Q i) (A i × Q i) ℂ)
    k (fun i => nativeSourceTagTapeStage (e i) (K i)) (ξ.submatrix chart chart))

/-- The same positive test on an independently supplied tag tape is the
original chronology evaluated with each fresh bank at its own call. -/
theorem nativeSourceTagTapeTest_independent {A Q : ℕ → Type*} {Z : Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (k : ℕ) (T I : Fin k → Type*) [∀ i, Fintype (T i)] [∀ i, Fintype (I i)]
    (e : ∀ i : Fin k, T i × Q (i.val+1) ≃ Q i.val)
    (K : ∀ i : Fin k, I i → Matrix (A (i.val+1)) (A i.val × T i) ℂ)
    (chart : A 0 × Q 0 ≃ Z) (finish : Matrix (A k × Q k) (A k × Q k) ℂ →ₗ[ℝ] ℝ)
    (ξ : Matrix Z Z ℂ) (X : ∀ i, Matrix (Q i) (Q i) ℂ) (t : ∀ i, Matrix (T i) (T i) ℂ)
    (ρ : Matrix (A 0) (A 0) ℂ)
    (L : ∀ i : Fin k, Matrix (A i.val) (A i.val) ℂ →ₗ[ℝ] Matrix (A (i.val+1)) (A (i.val+1)) ℂ)
    (hLoad : ξ.submatrix chart chart = ρ ⊗ₖ X 0)
    (hX : ∀ i, (X i.val).submatrix (e i) (e i) = t i ⊗ₖ X (i.val+1))
    (hL : ∀ i x, L i x = krausApply (K i) (x ⊗ₖ t i)) :
    nativeSourceTagTapeTest k T I e K chart finish ξ =
      finish (dependentChronologicalApply (fun i => Matrix (A i) (A i) ℂ) ρ k L ⊗ₖ X k) := by
  rw [nativeSourceTagTapeTest_apply, hLoad, nativeSourceTagTape_chronological k T I e K X t ρ L hX hL]

end QSampVerif.HNTest.NativeLabel
