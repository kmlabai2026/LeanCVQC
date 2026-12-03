import Theorems.Lem_QSampVerif_CompiledRSPExtraction
import Theorems.Lem_QSampVerif_InstrumentFourier

set_option autoImplicit false

namespace QSampVerif

open scoped Matrix

theorem bornWeight_add_le {A : Type*} [Fintype A] (x y : A → ℂ) :
    bornWeight (x + y) ≤ 2 * bornWeight x + 2 * bornWeight y := by
  simp only [bornWeight, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  change ‖x a + y a‖ ^ 2 ≤ 2 * ‖x a‖ ^ 2 + 2 * ‖y a‖ ^ 2
  calc
    _ ≤ (‖x a‖ + ‖y a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _
    _ ≤ _ := by nlinarith [sq_nonneg (‖x a‖ - ‖y a‖)]

theorem bornWeight_add_three_le {A : Type*} [Fintype A] (u v w : A → ℂ) :
    bornWeight (u + v + w) ≤ 4 * (bornWeight u + bornWeight v + bornWeight w) := by
  have h₁ := bornWeight_add_le u v
  have h₂ := bornWeight_add_le (u + v) w
  have hW : 0 ≤ bornWeight w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem bornWeight_isometry {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (E : Matrix B A ℂ) (hE : Eᴴ * E = 1) (ψ : A → ℂ) :
    bornWeight (E *ᵥ ψ) = bornWeight ψ := by
  let ρ := Matrix.vecMulVec ψ (star ψ)
  change (∑ b, ‖(E *ᵥ ψ) b‖ ^ 2) = _
  rw [← refMass_ket, refMass, Matrix.trace_mul_comm (E * ρ), ← Matrix.mul_assoc, hE,
    Matrix.one_mul]
  have h := refMass_ket ψ (1 : Matrix A A ℂ)
  simpa only [refMass, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
    Matrix.one_mulVec, bornWeight] using h

/-- An extracted answer branch fails its virtual check only to the extent that the
reported answer disagrees with the prover's measurement or that measurement fails to
intertwine with the extracted one. This is the branch inequality before (4.59). -/
theorem rspProjection_weight_le {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (E : Matrix B A ℂ) (hE : Eᴴ * E = 1)
    (U : Matrix A A ℂ) (P : Matrix B B ℂ) (ψ : A → ℂ) :
    bornWeight (((1 - P) * E) *ᵥ ψ) ≤
      2 * bornWeight ((1 - U) *ᵥ ψ) + 2 * bornWeight ((E * U - P * E) *ᵥ ψ) := by
  have hStep : ((1 - P) * E) *ᵥ ψ =
      E *ᵥ ((1 - U) *ᵥ ψ) + (E * U - P * E) *ᵥ ψ := by
    rw [Matrix.mulVec_mulVec, ← Matrix.add_mulVec]
    congr 1
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  rw [hStep, ← bornWeight_isometry E hE ((1 - U) *ᵥ ψ)]
  exact bornWeight_add_le _ _

/-- Intertwining errors for the unnormalized Fourier observables control the complete
answer projection error. Listed branches carry their physical masses through the
subnormalized response vectors. -/
theorem rspProjection_sum_le_fourier {G I A B : Type*} [AddCommGroup G] [Fintype G]
    [Fintype I] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (E : Matrix B A ℂ) (hE : Eᴴ * E = 1) (U : G → Matrix A A ℂ) (P : G → Matrix B B ℂ)
    (v : I → G) (ψ : I → A → ℂ) :
    let D (u : G) := E * U u - P u * E
    (∑ i, bornWeight (((1 - P (v i)) * E) *ᵥ ψ i)) ≤
      2 * (∑ i, bornWeight ((1 - U (v i)) *ᵥ ψ i)) +
      2 * ((Fintype.card G : ℝ) * ∑ χ : AddChar G ℂ, ∑ i,
        bornWeight (instrumentFourierCoeff D χ *ᵥ ψ i)) := by
  classical
  let D (u : G) := E * U u - P u * E
  have hFourier (i : I) :
      (∑ u, bornWeight (D u *ᵥ ψ i)) =
        (Fintype.card G : ℝ) * ∑ χ : AddChar G ℂ,
          bornWeight (instrumentFourierCoeff D χ *ᵥ ψ i) := by
    have h := instrumentFourier_parseval D (Matrix.vecMulVec (ψ i) (star (ψ i)))
    simp only [refMass_ket, bornWeight] at h ⊢
    rw [h, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
  change (∑ i, bornWeight (((1 - P (v i)) * E) *ᵥ ψ i)) ≤
    2 * (∑ i, bornWeight ((1 - U (v i)) *ᵥ ψ i)) +
      2 * ((Fintype.card G : ℝ) * ∑ χ : AddChar G ℂ, ∑ i,
        bornWeight (instrumentFourierCoeff D χ *ᵥ ψ i))
  calc
    _ ≤ ∑ i, (2 * bornWeight ((1 - U (v i)) *ᵥ ψ i) +
          2 * ∑ u, bornWeight (D u *ᵥ ψ i)) := by
      apply Finset.sum_le_sum
      intro i _
      apply (rspProjection_weight_le E hE (U (v i)) (P (v i)) (ψ i)).trans
      apply add_le_add (le_refl _)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.single_le_sum (f := fun u => bornWeight (D u *ᵥ ψ i))
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ (v i))
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hFourier]
      rw [Finset.sum_comm (s := Finset.univ (α := I))]

end QSampVerif
