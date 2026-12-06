import Theorems.Lem_QSampVerif_DistillationBranchMass
import Mathlib.LinearAlgebra.Matrix.Kronecker

set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix MatrixOrder ComplexOrder Kronecker

private def vecColumn {A : Type*} (ψ : A → ℂ) : Matrix A PUnit.{1} ℂ := Matrix.of fun a _ => ψ a

private def initializedColumn {A S : Type*} [DecidableEq S] (ψ : A → ℂ) : Matrix (A × S) S ℂ :=
  (vecColumn ψ ⊗ₖ (1 : Matrix S S ℂ)).submatrix id ((Equiv.punitProd S).symm : S ≃ PUnit.{1} × S)

private theorem initializedColumn_sandwich {A S : Type*} [Fintype A] [Fintype S] [DecidableEq S]
    (ψ : A → ℂ) (X : Matrix A A ℂ) (Y : Matrix S S ℂ) :
    (initializedColumn (S := S) ψ)ᴴ * (X ⊗ₖ Y) * initializedColumn (S := S) ψ =
      ((vecColumn ψ)ᴴ * X * vecColumn ψ) PUnit.unit PUnit.unit • Y := by
  let c := vecColumn ψ
  let E : S ≃ PUnit.{1} × S := (Equiv.punitProd S).symm
  let I : Matrix S S ℂ := 1
  change ((c ⊗ₖ I).submatrix id E)ᴴ * (X ⊗ₖ Y) * (c ⊗ₖ I).submatrix id E = _
  rw [Matrix.conjTranspose_submatrix]
  calc
    _ = ((c ⊗ₖ I)ᴴ * (X ⊗ₖ Y) * (c ⊗ₖ I)).submatrix E E := by
      let e : A × S ≃ A × S := Equiv.refl _
      change (c ⊗ₖ I)ᴴ.submatrix E e * (X ⊗ₖ Y).submatrix e e * (c ⊗ₖ I).submatrix e E = _
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    _ = _ := by
      dsimp only [I]
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      rfl

private theorem vecColumn_Born_weight {A B : Type*} [Fintype A] [Fintype B]
    (ψ : A → ℂ) (K : Matrix B A ℂ) :
    ((vecColumn ψ)ᴴ * (Kᴴ * K) * vecColumn ψ) PUnit.unit PUnit.unit =
      (∑ x : B, ‖(K *ᵥ ψ) x‖ ^ 2 : ℝ) := by
  have hCol (b : B) : (K * vecColumn ψ) b PUnit.unit = (K *ᵥ ψ) b := rfl
  calc
    _ = ((K * vecColumn ψ)ᴴ * (K * vecColumn ψ)) PUnit.unit PUnit.unit := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply, Complex.ofReal_sum, hCol]
      apply Finset.sum_congr rfl
      intro b _
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem initializedColumn_isometry {A S : Type*} [Fintype A] [Fintype S]
    [DecidableEq A] [DecidableEq S] (ψ : A → ℂ) (hn : (∑ x, ‖ψ x‖ ^ 2) = 1) :
    (initializedColumn (S := S) ψ)ᴴ * initializedColumn (S := S) ψ = 1 := by
  have h := initializedColumn_sandwich ψ (1 : Matrix A A ℂ) (1 : Matrix S S ℂ)
  simp only [Matrix.one_kronecker_one, Matrix.mul_one] at h
  have he := vecColumn_Born_weight ψ (1 : Matrix A A ℂ)
  simp only [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mulVec, hn, Complex.ofReal_one] at he
  rw [he, one_smul] at h
  exact h

/-- Taking the partial matrix element against a normalized ideal copy turns its Kraus
effect into the faulty vector's Born weight, without changing the joint spectator budget. -/
theorem jointKraus_partial_mass_bound {A B S R J : Type*} [Fintype A] [Fintype B] [Fintype S]
    [Fintype R] [Fintype J] [DecidableEq A] [DecidableEq S] (ψ : A → ℂ)
    (hNorm : (∑ a, ‖ψ a‖ ^ 2) = 1) (K : J → Matrix B A ℂ) (C : J → Matrix R S ℂ)
    (hJoint : (∑ j, ((K j)ᴴ * K j) ⊗ₖ ((C j)ᴴ * C j)) ≤ 1) :
    (∑ j, (∑ b, ‖(K j *ᵥ ψ) b‖ ^ 2) • ((C j)ᴴ * C j)) ≤ 1 := by
  let E := initializedColumn (S := S) ψ
  have hP := (Matrix.le_iff.mp hJoint).conjTranspose_mul_mul_same E
  have hSum : Eᴴ * (∑ j, ((K j)ᴴ * K j) ⊗ₖ ((C j)ᴴ * C j)) * E =
      ∑ j, (∑ b, ‖(K j *ᵥ ψ) b‖ ^ 2) • ((C j)ᴴ * C j) := by
    simp only [Matrix.mul_sum, Matrix.sum_mul, E, initializedColumn_sandwich, vecColumn_Born_weight]
    rfl
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, initializedColumn_isometry ψ hNorm, hSum] at hP
  exact Matrix.le_iff.mpr hP

/-- Section 7's one-bad inner normalization, including all correlations with untouched
copies and every accepted measured outcome. -/
theorem physicalCSS_oneBad_fromJointKraus {n : ℕ} {J S R : Type*} [Fintype J] [Fintype S]
    [Fintype R] [DecidableEq S] (V : AddSubgroup (Fin n → ZMod 2)) (s : ℂ) (hs : s ≠ 0)
    (hNorm : (∑ x, ‖cssAmplitudes V s x‖ ^ 2) = 1) (i : Fin 4)
    (K : J → Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) (C : J → Matrix R S ℂ)
    (qx qz : Fin 4 → Fin n → ZMod 2) (hx : qx 0 = 0) (hz : qz 0 = 0)
    (hJoint : (∑ j, ((K j)ᴴ * K j) ⊗ₖ ((C j)ᴴ * C j)) ≤ 1) :
    let r := replacementLabels i qx qz
    let bad := fun j => K j *ᵥ cssAmplitudes V s
    let branch := fun j =>
      acceptedPhysicalCSS V (pauliCopies qx qz (oneFaultInput V s i (bad j) ∘ transversalBackward))
    ∃ measured : J → (Fin 3 → Fin n → ZMod 2) → ℂ,
      (∀ j u v, branch j u v = cssWithPauli V s r.1 r.2 u * measured j v) ∧
      (∑ j, ∑ v, ‖measured j v‖ ^ 2 • ((C j)ᴴ * C j)) ≤ 1 :=
  physicalCSS_oneBad_spectators V s hs hNorm i (fun j => K j *ᵥ cssAmplitudes V s) C qx qz hx hz
    (jointKraus_partial_mass_bound (cssAmplitudes V s) hNorm K C hJoint)

/-- A joint Kraus family bounded by the identity is contractive on squared norms. -/
theorem kraus_Born_contract {A B Y : Type*} [Fintype A] [Fintype B] [Fintype Y] [DecidableEq A]
    (F : Y → Matrix B A ℂ) (hF : (∑ y, (F y)ᴴ * F y) ≤ 1) (φ : A → ℂ) :
    (∑ y, ∑ b, ‖(F y *ᵥ φ) b‖ ^ 2) ≤ ∑ a, ‖φ a‖ ^ 2 := by
  let c := vecColumn φ
  let E : Matrix PUnit.{1} PUnit.{1} ℂ := cᴴ * (1 - ∑ y, (F y)ᴴ * F y) * c
  have hPSD : E.PosSemidef := (Matrix.le_iff.mp hF).conjTranspose_mul_mul_same c
  have h : 0 ≤ E PUnit.unit PUnit.unit := hPSD.diag_nonneg
  have hOne := vecColumn_Born_weight φ (1 : Matrix A A ℂ)
  simp only [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mulVec] at hOne
  simp only [E, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.sum_apply, c, hOne, vecColumn_Born_weight, ← Complex.ofReal_sum, ← Complex.ofReal_sub] at h
  have hr := (RCLike.nonneg_iff.mp h).1
  change 0 ≤ Complex.re ((↑((∑ a, ‖φ a‖ ^ 2) - ∑ y, ∑ b, ‖(F y *ᵥ φ) b‖ ^ 2) : ℂ)) at hr
  rw [Complex.ofReal_re, sub_nonneg] at hr
  exact hr

private theorem unit_column_gram {A : Type*} [Fintype A] (ψ : A → ℂ) (h : (∑ x, ‖ψ x‖ ^ 2) = 1) :
    (vecColumn ψ)ᴴ * vecColumn ψ = 1 := by
  classical
  let c := vecColumn ψ
  have he := vecColumn_Born_weight ψ (1 : Matrix A A ℂ)
  simp only [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mulVec, h, Complex.ofReal_one] at he
  ext ⟨⟩ ⟨⟩
  exact he

/-- Recreate one unnormalized parent-copy branch by a rank-one operation on the known
ideal parent input. -/
def retainRankOne {A : Type*} (ideal branch : A → ℂ) : Matrix A A ℂ :=
  vecColumn branch * (vecColumn ideal)ᴴ

theorem retainRankOne_apply {A : Type*} [Fintype A] (ideal branch : A → ℂ)
    (h : (∑ x, ‖ideal x‖ ^ 2) = 1) : retainRankOne ideal branch *ᵥ ideal = branch := by
  rw [retainRankOne, ← Matrix.mulVec_mulVec]
  have he : (vecColumn ideal)ᴴ *ᵥ ideal = (fun _ : PUnit.{1} => 1) := by
    funext a
    cases a
    exact congrArg (fun M : Matrix PUnit.{1} PUnit.{1} ℂ => M PUnit.unit PUnit.unit) (unit_column_gram ideal h)
  rw [he]
  funext j
  simp [Matrix.mulVec, dotProduct, vecColumn]

private theorem retainRankOne_effect {A : Type*} [Fintype A] (ideal branch : A → ℂ) :
    (retainRankOne ideal branch)ᴴ * retainRankOne ideal branch =
      (∑ x, ‖branch x‖ ^ 2) • (vecColumn ideal * (vecColumn ideal)ᴴ) := by
  classical
  let c := vecColumn ideal
  let d := vecColumn branch
  let w : ℝ := ∑ x, ‖branch x‖ ^ 2
  have hGram : dᴴ * d = (w : ℂ) • (1 : Matrix PUnit.{1} PUnit.{1} ℂ) := by
    have he := vecColumn_Born_weight branch (1 : Matrix A A ℂ)
    simp only [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mulVec] at he
    ext ⟨⟩ ⟨⟩
    simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using he
  change (d * cᴴ)ᴴ * (d * cᴴ) = w • (c * cᴴ)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc]
  rw [Matrix.mul_assoc c, hGram, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rfl

private theorem rankOneProjection_le_one {A : Type*} [Fintype A] [DecidableEq A]
    (ψ : A → ℂ) (h : (∑ x, ‖ψ x‖ ^ 2) = 1) :
    vecColumn ψ * (vecColumn ψ)ᴴ ≤ 1 := by
  let c := vecColumn ψ
  let P : Matrix A A ℂ := c * cᴴ
  have hAdj : Pᴴ = P := by simp [P]
  have hSquare : P * P = P := by
    simp only [P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc cᴴ c, unit_column_gram ψ h, Matrix.one_mul]
  have he : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hAdj, Matrix.sub_mul, Matrix.mul_sub P,
      Matrix.one_mul, Matrix.mul_one, hSquare, sub_self, sub_zero]
  apply Matrix.le_iff.mpr
  rw [← he]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem kronecker_effect_le_one {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (P : Matrix A A ℂ) (E : Matrix B B ℂ)
    (hP : P ≤ 1) (hE : E ≤ 1) (hE₀ : E.PosSemidef) : P ⊗ₖ E ≤ (1 : Matrix (A × B) (A × B) ℂ) := by
  apply Matrix.le_iff.mpr
  have he : (1 : Matrix (A × B) (A × B) ℂ) - P ⊗ₖ E =
      ((1 : Matrix A A ℂ) - P) ⊗ₖ E + (1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix B B ℂ) - E) := by
    rw [← Matrix.one_kronecker_one]
    ext ⟨a,b⟩ ⟨a',b'⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]
    ring
  rw [he]
  exact ((Matrix.le_iff.mp hP).kronecker hE₀).add (Matrix.PosSemidef.one.kronecker (Matrix.le_iff.mp hE))

/-- A bound on refined branch weights is the joint Kraus bound for
their rank-one replacements on the live parent and the unchanged
operators on all other bad registers. -/
theorem retainRankOne_joint_budget {D S R J Y : Type*}
    [Fintype D] [Fintype S] [Fintype R] [Fintype J] [Fintype Y] [DecidableEq D] [DecidableEq S]
    (parent : D → ℂ) (hParent : (∑ d, ‖parent d‖ ^ 2) = 1)
    (branch : J → Y → D → ℂ) (C : J → Matrix R S ℂ)
    (hMass : (∑ j, (∑ y, ∑ d, ‖branch j y d‖ ^ 2) • ((C j)ᴴ * C j)) ≤ 1) :
    (∑ j, ∑ y, (((retainRankOne parent (branch j y))ᴴ * retainRankOne parent (branch j y)) ⊗ₖ
      ((C j)ᴴ * C j))) ≤ 1 := by
  let P := vecColumn parent * (vecColumn parent)ᴴ
  let w := fun j y => ∑ d, ‖branch j y d‖ ^ 2
  let E := ∑ j, (∑ y, w j y) • ((C j)ᴴ * C j)
  have hE₀ : E.PosSemidef := by
    apply Matrix.posSemidef_sum
    intro j _
    exact (Matrix.posSemidef_conjTranspose_mul_self (C j)).smul (by dsimp [w]; positivity)
  have hRewrite :
      (∑ j, ∑ y, (w j y • P) ⊗ₖ ((C j)ᴴ * C j)) = P ⊗ₖ E := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, E, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Complex.real_smul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    ring
  simp only [retainRankOne_effect]
  change (∑ j, ∑ y, (w j y • P) ⊗ₖ ((C j)ᴴ * C j)) ≤ _
  rw [hRewrite]
  exact kronecker_effect_le_one P E (rankOneProjection_le_one parent hParent) hMass hE₀

/-- The multi-bad local refinement preserves the full joint Kraus bound after all measured
outcomes are appended to the plaintext refinement index. -/
theorem multiBad_rankOne_joint_budget {A B D S R J Y : Type*} [Fintype A] [Fintype B] [Fintype D]
    [Fintype S] [Fintype R] [Fintype J] [Fintype Y] [DecidableEq A] [DecidableEq B]
    [DecidableEq D] [DecidableEq S] (input : A → ℂ) (parent : D → ℂ)
    (hInput : (∑ a, ‖input a‖ ^ 2) = 1) (hParent : (∑ d, ‖parent d‖ ^ 2) = 1)
    (K : J → Matrix B A ℂ) (C : J → Matrix R S ℂ) (F : Y → Matrix D B ℂ)
    (hJoint : (∑ j, ((K j)ᴴ * K j) ⊗ₖ ((C j)ᴴ * C j)) ≤ 1)
    (hF : (∑ y, (F y)ᴴ * F y) ≤ 1) :
    let refined := fun j y => retainRankOne parent (F y *ᵥ (K j *ᵥ input))
    (∀ j y, refined j y *ᵥ parent = F y *ᵥ (K j *ᵥ input)) ∧
      (∑ j, ∑ y, (((refined j y)ᴴ * refined j y) ⊗ₖ ((C j)ᴴ * C j))) ≤ 1 := by
  dsimp only
  constructor
  · intro j y
    exact retainRankOne_apply parent _ hParent
  · apply retainRankOne_joint_budget parent hParent
    have hPartial := jointKraus_partial_mass_bound input hInput K C hJoint
    refine (Finset.sum_le_sum fun j _ => ?_).trans hPartial
    apply Matrix.le_iff.mpr
    rw [← sub_smul]
    exact (Matrix.posSemidef_conjTranspose_mul_self (C j)).smul
      (sub_nonneg.mpr (kraus_Born_contract F hF (K j *ᵥ input)))

end QSampVerif.Distillation
