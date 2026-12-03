import Theorems.Lem_QSampVerif_HNConjugationAlgebra

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif.HNTest

open scoped Matrix

section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The two half-projection switches use the tested anticommutator of the
control reflections, with signs fixed by the actual projection labels. -/
theorem conjugation_control_switch_exact (X Z P₀ P₁ : Matrix I I ℂ)
    (hSum : P₀ + P₁ = 1) (hZ : Z = P₀ - P₁) :
    (2 : ℂ) • (X * P₀ - P₁ * X) = X * Z + Z * X ∧
      (2 : ℂ) • (X * P₁ - P₀ * X) = -(X * Z + Z * X) := by
  have h₁ : P₁ = 1 - P₀ := by rw [← hSum]; abel
  constructor <;> rw [two_smul,hZ,h₁] <;> noncomm_ring

/-- A side commutator with either control projection is one signed half of
its commutator with the tested Z reflection. -/
theorem conjugation_control_commutator_exact (Y Z P₀ P₁ : Matrix I I ℂ)
    (hSum : P₀ + P₁ = 1) (hZ : Z = P₀ - P₁) :
    (2 : ℂ) • (Y * P₀ - P₀ * Y) = Y * Z - Z * Y ∧
      (2 : ℂ) • (Y * P₁ - P₁ * Y) = -(Y * Z - Z * Y) := by
  have h₁ : P₁ = 1 - P₀ := by rw [← hSum]; abel
  constructor <;> rw [two_smul,hZ,h₁] <;> noncomm_ring

/-- The terms incurred by replacing the characterized observables by
`R X` and `A P₀ + B P₁`, then commuting the control through each block. Each
summand is positioned on the side of the matching switched clause. -/
def conjugation_expansion_terms (U C A B R X P₀ P₁ : Matrix I I ℂ) : Fin 14 → Matrix I I ℂ :=
  let C₀ := A * P₀ + B * P₁
  let U₀ := R * X
  ![(U - U₀) * C, U₀ * (C - C₀), -((C - C₀) * U), -(C₀ * (U - U₀)),
    R * (X * A - A * X) * P₀, R * (X * B - B * X) * P₁,
    R * A * (X * P₀ - P₁ * X), R * B * (X * P₁ - P₀ * X),
    R * (A * P₁ - P₁ * A) * X, (R * P₁ - P₁ * R) * A * X,
    R * (B * P₀ - P₀ * B) * X, (R * P₀ - P₀ * R) * B * X,
    -((A * P₀ - P₀ * A) * R * X), -((B * P₁ - P₁ * B) * R * X)]

def conjugation_expansion_error (U C A B R X P₀ P₁ : Matrix I I ℂ) : Matrix I I ℂ :=
  ∑ i, conjugation_expansion_terms U C A B R X P₀ P₁ i

omit [DecidableEq I] in
private theorem bornWeight_sum_le_card {J : Type*} [Fintype J] (f : J → I → ℂ) :
    bornWeight (∑ j, f j) ≤ (Fintype.card J : ℝ) * ∑ j, bornWeight (f j) := by
  unfold bornWeight
  simp only [Finset.sum_apply]
  calc
    _ ≤ ∑ i : I, (Fintype.card J : ℝ) * ∑ j : J, ‖f j i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : J => (1 : ℝ)) (fun j => ‖f j i‖)
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_comm]

omit [DecidableEq I] in
/-- A separate checked Born bound for each positioned test error controls
its contribution to the combined expansion. -/
theorem conjugation_expansion_error_weight (U C A B R X P₀ P₁ : Matrix I I ℂ) (ψ : I → ℂ) :
    bornWeight (conjugation_expansion_error U C A B R X P₀ P₁ *ᵥ ψ) ≤
      14 * ∑ j, bornWeight (conjugation_expansion_terms U C A B R X P₀ P₁ j *ᵥ ψ) := by
  rw [conjugation_expansion_error,Matrix.sum_mulVec]
  simpa only [Fintype.card_fin,Nat.cast_ofNat] using
    bornWeight_sum_le_card (fun j => conjugation_expansion_terms U C A B R X P₀ P₁ j *ᵥ ψ)

/-- The exact noncommutative identity underlying the last expansion in the
proof of HN Lemma 4.9. No relation among the matrices is assumed. -/
theorem conjugation_commutator_expansion (U C A B R X P₀ P₁ : Matrix I I ℂ) :
    U * C - C * U = (P₀ * (R * B - A * R) + P₁ * (R * A - B * R)) * X +
      conjugation_expansion_error U C A B R X P₀ P₁ := by
  simp only [conjugation_expansion_error,conjugation_expansion_terms,Fin.sum_univ_succ,
    Finset.sum_empty,Finset.univ_eq_empty,Matrix.cons_val_zero,Matrix.cons_val_succ]
  noncomm_ring

/-- The measured commutator, its exact positioned expansion error and the
right-control switching estimate give the projected error in (4.13). -/
theorem conjugation_projected_block_bound (U C A B R X P₀ P₁ : Matrix I I ℂ) (ψ : I → ℂ)
    (measured expansion switching : ℝ)
    (hComm : bornWeight ((U * C - C * U) *ᵥ ψ) ≤ measured)
    (hExpanded : bornWeight (conjugation_expansion_error U C A B R X P₀ P₁ *ᵥ ψ) ≤ expansion)
    (hSwitched :
      bornWeight ((P₀ * (R * B - A * R) + P₁ * (R * A - B * R)) *ᵥ ψ) ≤
        2 * bornWeight ((P₀ * (R * B - A * R) + P₁ * (R * A - B * R)) *ᵥ (X *ᵥ ψ)) + switching) :
    bornWeight ((P₀ * (R * B - A * R) + P₁ * (R * A - B * R)) *ᵥ ψ) ≤
      4 * measured + 4 * expansion + switching := by
  let D := P₀ * (R * B - A * R) + P₁ * (R * A - B * R)
  let E := conjugation_expansion_error U C A B R X P₀ P₁
  have hExact : D *ᵥ (X *ᵥ ψ) = (U * C - C * U) *ᵥ ψ - E *ᵥ ψ := by
    rw [Matrix.mulVec_mulVec,← Matrix.sub_mulVec,conjugation_commutator_expansion U C A B R X P₀ P₁]
    change (D * X) *ᵥ ψ = (D * X + E - E) *ᵥ ψ
    rw [add_sub_cancel_right]
  have hBound := bornWeight_sub_le ((U * C - C * U) *ᵥ ψ) (E *ᵥ ψ)
  rw [← hExact] at hBound
  change bornWeight (E *ᵥ ψ) ≤ expansion at hExpanded
  change bornWeight (D *ᵥ ψ) ≤ 2 * bornWeight (D *ᵥ (X *ᵥ ψ)) + switching at hSwitched
  change bornWeight (D *ᵥ ψ) ≤ _
  linarith

omit [DecidableEq I] in
/-- The same positioned decomposition on the full report-averaged state. -/
theorem conjugation_expansion_error_family_weight {J : Type*} [Fintype J]
    (U C A B R X P₀ P₁ : Matrix I I ℂ) (ψ : J → I → ℂ) :
    familyBornWeight (conjugation_expansion_error U C A B R X P₀ P₁) ψ ≤
      14 * ∑ i, familyBornWeight (conjugation_expansion_terms U C A B R X P₀ P₁ i) ψ := by
  unfold familyBornWeight
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => conjugation_expansion_error_weight U C A B R X P₀ P₁ (ψ j)

omit [DecidableEq I] in
private theorem familyBornWeight_sub_le {J : Type*} [Fintype J] (M N : Matrix I I ℂ) (ψ : J → I → ℂ) :
    familyBornWeight (M - N) ψ ≤ 2 * familyBornWeight M ψ + 2 * familyBornWeight N ψ := by
  unfold familyBornWeight
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [Matrix.sub_mulVec]
  exact bornWeight_sub_le _ _

/-- Equation (4.13) on the full raw report family. Its last premise is the
compiled comparison that removes the right-hand X control from the error. -/
theorem conjugation_projected_family_bound {J : Type*} [Fintype J]
    (U C A B R X P₀ P₁ : Matrix I I ℂ) (ψ : J → I → ℂ) (measured expansion switching : ℝ)
    (hComm : familyBornWeight (U * C - C * U) ψ ≤ measured)
    (hExpanded : familyBornWeight (conjugation_expansion_error U C A B R X P₀ P₁) ψ ≤ expansion)
    (hSwitched : familyBornWeight (P₀ * (R * B - A * R) + P₁ * (R * A - B * R)) ψ ≤
      2 * familyBornWeight ((P₀ * (R * B - A * R) + P₁ * (R * A - B * R)) * X) ψ + switching) :
    familyBornWeight (P₀ * (R * B - A * R) + P₁ * (R * A - B * R)) ψ ≤
      4 * measured + 4 * expansion + switching := by
  let D := P₀ * (R * B - A * R) + P₁ * (R * A - B * R)
  let E := conjugation_expansion_error U C A B R X P₀ P₁
  have hExact : D * X = U * C - C * U - E := by
    rw [conjugation_commutator_expansion U C A B R X P₀ P₁]
    change D * X = D * X + E - E
    rw [add_sub_cancel_right]
  have hBound := familyBornWeight_sub_le (U * C - C * U) E ψ
  rw [← hExact] at hBound
  change familyBornWeight E ψ ≤ expansion at hExpanded
  change familyBornWeight D ψ ≤ 2 * familyBornWeight (D * X) ψ + switching at hSwitched
  change familyBornWeight D ψ ≤ _
  linarith

end

end QSampVerif.HNTest
