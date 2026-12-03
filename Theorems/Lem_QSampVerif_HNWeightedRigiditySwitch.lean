import Theorems.Lem_QSampVerif_HNLinearRigidity
import Theorems.Lem_QSampVerif_HNRealWeightedInterference

set_option autoImplicit false
set_option maxRecDepth 1800

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

theorem sourceDensity_operator_neg {n : ℕ} {A : Type*} [Fintype A]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (prep : Layered n) (q : Question 9)
    (M : Matrix A (Qubits n) ℂ) :
    refMass (sourceQuestionDensity S κ L first prep q) (-M) = refMass (sourceQuestionDensity S κ L first prep q) M := by
  rw [sourceQuestionDensity_mass, sourceQuestionDensity_mass]
  simp only [Matrix.neg_mulVec, bornWeight, Pi.neg_apply, norm_neg]

theorem sourceDensity_operator_real_smul {n : ℕ} {A : Type*} [Fintype A]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (prep : Layered n) (q : Question 9)
    (r : ℝ) (M : Matrix A (Qubits n) ℂ) :
    refMass (sourceQuestionDensity S κ L first prep q) ((r : ℂ) • M) =
      r ^ 2 * refMass (sourceQuestionDensity S κ L first prep q) M := by
  rw [sourceQuestionDensity_mass, sourceQuestionDensity_mass, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro record _
  simp only [Matrix.smul_mulVec, bornWeight, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]

/-- An exact output operator can be switched between literal source
questions via a corresponding native real-weighted operator. -/
theorem sourceWeightedRigidity_switch_le {n : ℕ} {A J : Type*} [Fintype A] [Fintype J]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (prep : Layered n)
    (q : Bool → Question 9) (hFit : ∀ b, (q b).jointSize ≤ 3) (η : ℝ) (gates : ℕ)
    (hHide : SourceDifferenceHiding S κ L first prep gates η)
    (c : J → ℝ) (words : J → Layered n) (M : J → Matrix (Qubits n) (Qubits n) ℂ)
    (hRun : ∀ j z, runLayered (words j) z = M j *ᵥ z)
    (hCap : ∀ i j, numInstr (words i) + numInstr (words j) ≤ gates)
    (T : Matrix A A ℂ) (V : Matrix A (Qubits n) ℂ) (hV : Vᴴ *ₘ V = 1)
    (error : ℝ)
    (hTransfer : ∀ b, refMass (sourceQuestionDensity S κ L first prep (q b))
      (V *ₘ (∑ j, (c j : ℂ) • M j) - T *ₘ V) ≤ error) :
    refMass (sourceQuestionDensity S κ L first prep (q false)) (T *ₘ V) ≤
      4 * refMass (sourceQuestionDensity S κ L first prep (q true)) (T *ₘ V) +
      6 * error + 4 * η * ∑ i, ∑ j, |c i * c j| := by
  let D := ∑ j, (c j : ℂ) • M j
  let μ (b : Bool) (R : Matrix A (Qubits n) ℂ) :=
    refMass (sourceQuestionDensity S κ L first prep (q b)) R
  let A₀ := V *ₘ D
  let A₁ := T *ₘ V
  let P := A₀ - A₁
  have hEq (b : Bool) : μ b A₀ = sourceQuestionError S κ L first prep (q b) D := by
    change refMass (sourceQuestionDensity S κ L first prep (q b)) (V *ₘ D) = _
    rw [sourceDensity_operator_left_isometry S κ L first prep (q b) V D hV, sourceQuestionDensity_error]
  have hSwitch := sourceRealWeighted_hiding S κ L first prep q hFit η gates hHide c words M hRun hCap
  change |sourceQuestionError S κ L first prep (q false) D - sourceQuestionError S κ L first prep (q true) D| ≤ _ at hSwitch
  rw [← hEq false, ← hEq true] at hSwitch
  have hBack : μ false A₁ ≤ 2 * (μ false A₀ + error) := by
    have h := sourceDensity_operator_sub_le S κ L first prep (q false) A₀ P
    change μ false (A₀ - P) ≤ 2 * (μ false A₀ + μ false P) at h
    rw [show A₀ - P = A₁ by unfold P; abel] at h
    have ht : μ false P ≤ error := hTransfer false
    linarith only [h, ht]
  have hFwd : μ true A₀ ≤ 2 * (μ true A₁ + error) := by
    have h := sourceDensity_operator_sub_le S κ L first prep (q true) A₁ (-P)
    change μ true (A₁ - (-P)) ≤ 2 * (μ true A₁ + μ true (-P)) at h
    have hn : μ true (-P) = μ true P := sourceDensity_operator_neg S κ L first prep (q true) P
    rw [show A₁ - (-P) = A₀ by unfold P; abel, hn] at h
    have ht : μ true P ≤ error := hTransfer true
    linarith only [h, ht]
  change μ false A₁ ≤ 4 * μ true A₁ + 6 * error + 4 * η * ∑ i, ∑ j, |c i * c j|
  linarith only [hBack, hFwd, (abs_le.mp hSwitch).2]

end QSampVerif.HNTest
