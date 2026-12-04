import Theorems.Lem_QSampVerif_DistillationOperatorReplay
import Theorems.Lem_QSampVerif_DistillationLiveReference
import Mathlib.LinearAlgebra.Matrix.Permutation

set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix Kronecker MatrixOrder ComplexOrder

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n

private theorem word_self_add {n : ℕ} (x : Word n) : x + x = 0 := by
  funext j
  exact (by decide : ∀ a : ZMod 2, a + a = 0) (x j)

private theorem sign_self_adjoint (x : ZMod 2) : star (PauliBinary.sign x) = PauliBinary.sign x := by
  obtain hx | hx := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x
  all_goals simp [hx]

private theorem sign_square (x : ZMod 2) : PauliBinary.sign x * PauliBinary.sign x = 1 := by
  rw [← PauliBinary.sign_add, (by decide : ∀ a : ZMod 2, a + a = 0), PauliBinary.sign_zero]

/-- Physical (XZ) matrix for a word pad, with the same order as the replay. -/
def wordPadMatrix {n : ℕ} (p : Key n) : Matrix (Word n) (Word n) ℂ :=
  (Equiv.addRight p.1).permMatrix ℂ * Matrix.diagonal (fun x => PauliBinary.sign (p.2 ⬝ᵥ x))

theorem wordPadMatrix_entry {n : ℕ} (p : Key n) (u x : Word n) :
    wordPadMatrix p u x = if x = u + p.1 then PauliBinary.sign (p.2 ⬝ᵥ x) else 0 := by
  unfold wordPadMatrix Equiv.Perm.permMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul]
  simp [Matrix.submatrix_apply, Matrix.diagonal_apply, eq_comm]
  split_ifs with h <;> simp [h]

/-- The carried byproduct is unitary on the distinguished surviving word. -/
theorem wordPadMatrix_unitary {n : ℕ} (p : Key n) :
    wordPadMatrix p * (wordPadMatrix p)ᴴ = 1 := by
  let E := Equiv.addRight p.1
  let P := E.permMatrix ℂ
  let D := Matrix.diagonal (fun x => PauliBinary.sign (p.2 ⬝ᵥ x))
  have hDAdj : Dᴴ = D := by
    unfold D
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    exact sign_self_adjoint _
  have hD : D * D = 1 := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    simp only [sign_square, Matrix.diagonal_one]
  have hP : P * Pᴴ = 1 := by
    unfold P
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  change (P * D) * (P * D)ᴴ = _
  rw [Matrix.conjTranspose_mul, hDAdj, Matrix.mul_assoc P D _, ← Matrix.mul_assoc D D, hD,
    Matrix.one_mul, hP]

private theorem residualWithRootPauli_mul {n : ℕ} {S B : Type*} [Fintype S] [DecidableEq S]
    (A : Matrix B (Word n × S) ℂ) (p : Key n) :
    residualWithRootPauli A p = A * (wordPadMatrix p ⊗ₖ (1 : Matrix S S ℂ)) := by
  ext b x
  rw [Matrix.mul_apply]
  symm
  rw [Finset.sum_eq_single (x.1 + p.1, x.2)]
  · have hx : x.1 = x.1 + p.1 + p.1 := by rw [add_assoc, word_self_add, add_zero]
    simp only [Matrix.kroneckerMap_apply, wordPadMatrix_entry, if_pos hx, Matrix.one_apply_eq, mul_one,
      residualWithRootPauli, Matrix.of_apply]
  · intro y _ hy
    have hAux : ¬ (x.1 = y.1 + p.1 ∧ y.2 = x.2) := by
      intro h
      apply hy
      apply Prod.ext
      · rw [h.1, add_assoc, word_self_add, add_zero]
      · exact h.2
    simp only [Matrix.kroneckerMap_apply, wordPadMatrix_entry, Matrix.one_apply]
    by_cases hShift : x.1 = y.1 + p.1
    · have hNe : y.2 ≠ x.2 := fun hn => hAux ⟨hShift, hn⟩
      simp [hNe]
    · simp [hShift]
  · simp

/-- Absorbing the fixed survivor Pauli does not change the outer
weight under the paper's maximally mixed live reference. -/
theorem residualWithRootPauli_refMass {n : ℕ} {S B : Type*} [Fintype S] [Fintype B] [DecidableEq S]
    (Ω : Matrix S S ℂ) (A : Matrix B (Word n × S) ℂ) (p : Key n) :
    refMass (liveReference (Word n) Ω) (residualWithRootPauli A p) =
      refMass (liveReference (Word n) Ω) A := by
  let P := wordPadMatrix p ⊗ₖ (1 : Matrix S S ℂ)
  rw [residualWithRootPauli_mul]
  change refMass (liveReference (Word n) Ω) (A * P) = _
  have h := liveReference_unitary (wordPadMatrix p) (wordPadMatrix_unitary p) Ω
  unfold refMass
  rw [Matrix.conjTranspose_mul]
  have ht : A * P * liveReference (Word n) Ω * (Pᴴ * Aᴴ) =
      A * (P * liveReference (Word n) Ω * Pᴴ) * Aᴴ := by simp only [Matrix.mul_assoc]
  rw [ht, show P * liveReference (Word n) Ω * Pᴴ = liveReference (Word n) Ω from h]

/-- Absorbing the fixed Pauli correction does not change the outer weight
of a decoded distillation branch. -/
theorem framedNodeResidual_refMass {n : ℕ} {R S B : Type*} [Fintype S] [Fintype B] [DecidableEq S]
    (Ω : Matrix S S ℂ) (bad : Fin 4 → Bool)
    (M : Matrix (Word (3 * n) × (R × B)) (Word (3 * n) × (Word n × S)) ℂ)
    (q : Key (3 * n)) (report : R) :
    refMass (extendMeasuredReference n Ω) (framedNodeResidual bad M q report) =
      refMass (extendMeasuredReference n Ω) (retainedPauliResidual M q report) := by
  unfold framedNodeResidual
  dsimp only
  split
  · rfl
  · exact residualWithRootPauli_refMass Ω _ _

private def appendHistory {I : Type*} (k : ℕ) : ((Fin k → I) × I) ≃ (Fin (k + 1) → I) where
  toFun r := Fin.snoc r.1 r.2
  invFun r := (Fin.init r, r (Fin.last k))
  left_inv r := Prod.ext (Fin.init_snoc (α := fun _ => I) r.2 r.1)
    (Fin.snoc_last (α := fun _ => I) r.2 r.1)
  right_inv := Fin.snoc_init_self

/-- The outer operators of the actual operator-aware replay obey the joint
reference bound after summing every retained raw report and twirled label.
The reference equation is the exact live-wire transport identity. -/
theorem replayOuterOperator_joint_budget {n rounds : ℕ} {R : Type*} [Fintype R]
    (S : ℕ → Type*) [∀ k, Fintype (S k)] [∀ k, DecidableEq (S k)]
    (initial : Matrix (Word n × S 0) (Word n × S 0) ℂ)
    (transport : ∀ k, Matrix (Word (3 * n) × (Word n × S (k + 1))) (Word n × S k) ℂ)
    (attack : ∀ k, (Fin k → R) →
      Matrix (Word (3 * n) × (R × (Word n × S (k + 1)))) (Word (3 * n) × (Word n × S (k + 1))) ℂ)
    (bad : ℕ → Fin 4 → Bool)
    (Ω : ∀ k, Matrix (S k) (S k) ℂ) (hΩ : ∀ k, (Ω k).PosSemidef)
    (hIso : ∀ k, k < rounds → (transport k)ᴴ * transport k = 1)
    (hAttack : ∀ k, k < rounds → ∀ reports, IsKrausContraction (attack k reports))
    (hReference : ∀ k, k < rounds →
      transport k * extendMeasuredReference n (Ω k) * (transport k)ᴴ =
        extendMeasuredReference (3 * n) (extendMeasuredReference n (Ω (k + 1)))) :
    (∑ path : Fin rounds → Key (3 * n) × R,
      refMass (extendMeasuredReference n (Ω rounds))
        (replayOuterOperator S initial transport attack bad rounds path)) ≤
      refMass (extendMeasuredReference n (Ω 0)) initial := by
  let w := fun k path => refMass (extendMeasuredReference n (Ω k))
    (replayOuterOperator S initial transport attack bad k path)
  have hRound (k : ℕ) (hk : k < rounds) (past : Fin k → Key (3 * n) × R) :
      (∑ next : Key (3 * n) × R, w (k + 1) (Fin.snoc past next)) ≤ w k past := by
    rw [Fintype.sum_prod_type]
    simp only [w, replayOuterOperator, Fin.init_snoc, Fin.snoc_last, framedNodeResidual_refMass]
    exact outerResidual_joint_reference_transport (transport k) (hIso k hk) _ _
      (hAttack k hk (fun j => (past j).2)) _ (extendMeasuredReference_pos (Ω (k + 1)) (hΩ (k + 1)))
      _ (hReference k hk)
  have hAll (k : ℕ) (hk : k ≤ rounds) : (∑ path : Fin k → Key (3 * n) × R, w k path) ≤ w 0 Fin.elim0 := by
    induction k with
    | zero =>
      simp only [Fintype.sum_unique]
      rw [Subsingleton.elim (default : Fin 0 → Key (3 * n) × R) Fin.elim0]
    | succ k ih =>
      rw [← Equiv.sum_comp (appendHistory k) (w (k + 1)), Fintype.sum_prod_type]
      exact (Finset.sum_le_sum fun p _ => hRound k hk p).trans (ih (Nat.le_of_succ_le hk))
  exact hAll rounds (Nat.le_refl rounds)

private theorem dotProduct_self_weight {A : Type*} [Fintype A] (x : A → ℂ) :
    star x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  change star (x i) * x i = _
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem isKraus_of_weight_le {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (K : Matrix B A ℂ) (hK : ∀ x, (∑ i, ‖(K *ᵥ x) i‖ ^ 2) ≤ ∑ j, ‖x j‖ ^ 2) :
    IsKrausContraction K := by
  apply Matrix.le_iff.mpr
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · change (1 - Kᴴ * K)ᴴ = _
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  · intro x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, dotProduct_self_weight, dotProduct_self_weight,
      ← Complex.ofReal_sub]
    exact (RCLike.ofReal_nonneg (K := ℂ)).mpr (sub_nonneg.mpr (hK x))

/-- Each fixed accepted report and byproduct yields a contraction on all inputs. -/
theorem framedNodeResidual_contract {n : ℕ} {R S B : Type*}
    [Fintype S] [Fintype R] [Fintype B] [DecidableEq S]
    (bad : Fin 4 → Bool) (M : Matrix (Word (3 * n) × (R × B)) (Word (3 * n) × (Word n × S)) ℂ)
    (hM : IsKrausContraction M) (q : Key (3 * n)) (report : R) :
    IsKrausContraction (framedNodeResidual bad M q report) := by
  have hR := isKraus_of_weight_le (retainedPauliResidual M q report)
    (retainedPauliResidual_contract M hM q report)
  unfold framedNodeResidual
  dsimp only
  split
  · exact hR
  · rw [residualWithRootPauli_mul]
    let P := measuredPaulisOfReport q
    let Q := replacementLabels (selectedBadChild bad) P.x P.z
    have hQ : IsKrausContraction (wordPadMatrix Q) :=
      (mul_eq_one_comm.mp (wordPadMatrix_unitary Q)).le
    exact IsKrausContraction.mul _ _ hR (IsKrausContraction.kronecker_one _ hQ)

private theorem isometry_adjoint_contract {A D : Type*} [Fintype A] [Fintype D]
    [DecidableEq A] [DecidableEq D] (W : Matrix D A ℂ) (hW : Wᴴ * W = 1) :
    IsKrausContraction Wᴴ := by
  apply Matrix.le_iff.mpr
  rw [Matrix.conjTranspose_conjTranspose]
  let P := W * Wᴴ
  change ((1 : Matrix D D ℂ) - P).PosSemidef
  have hp : Pᴴ = P := by
    simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hp2 : P * P = P := by
    dsimp only [P]
    calc
      _ = W * (Wᴴ * W) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW, Matrix.mul_one]
  have hSquare : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hp, Matrix.sub_mul, Matrix.mul_sub P,
      Matrix.one_mul, Matrix.mul_one, hp2, sub_self, sub_zero]
  rw [← hSquare]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Every outer-history operator remains contractive, even before the joint
reference budget is used to sum those histories. -/
theorem replayOuterOperator_contract {n rounds : ℕ} {R : Type*} [Fintype R]
    (S : ℕ → Type*) [∀ k, Fintype (S k)] [∀ k, DecidableEq (S k)]
    (initial : Matrix (Word n × S 0) (Word n × S 0) ℂ)
    (transport : ∀ k, Matrix (Word (3 * n) × (Word n × S (k + 1))) (Word n × S k) ℂ)
    (attack : ∀ k, (Fin k → R) →
      Matrix (Word (3 * n) × (R × (Word n × S (k + 1)))) (Word (3 * n) × (Word n × S (k + 1))) ℂ)
    (bad : ℕ → Fin 4 → Bool) (hInitial : IsKrausContraction initial)
    (hIso : ∀ k, k < rounds → (transport k)ᴴ * transport k = 1)
    (hAttack : ∀ k, k < rounds → ∀ reports, IsKrausContraction (attack k reports))
    (path : Fin rounds → Key (3 * n) × R) :
    IsKrausContraction (replayOuterOperator S initial transport attack bad rounds path) := by
  have hAll (k : ℕ) (hk : k ≤ rounds) (history : Fin k → Key (3 * n) × R) :
      IsKrausContraction (replayOuterOperator S initial transport attack bad k history) := by
    induction k with
    | zero => exact hInitial
    | succ k ih =>
      rw [replayOuterOperator]
      apply framedNodeResidual_contract
      apply IsKrausContraction.mul _ _ (hAttack k hk _)
      apply IsKrausContraction.mul _ _ _ (isometry_adjoint_contract _ (hIso k hk))
      apply IsKrausContraction.mul _ _ ((hIso k hk).le)
      exact ih (Nat.le_of_succ_le hk) (Fin.init history)
  exact hAll rounds (Nat.le_refl rounds) path

end QSampVerif.Distillation
