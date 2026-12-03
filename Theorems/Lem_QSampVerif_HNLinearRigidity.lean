import Theorems.Lem_QSampVerif_HNParityWordStability

set_option autoImplicit false
set_option maxRecDepth 1800

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

theorem sourceDensity_operator_left_isometry {n : ℕ} {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (prep : Layered n) (q : Question 9)
    (U : Matrix B A ℂ) (M : Matrix A (Qubits n) ℂ) (hU : Uᴴ *ₘ U = 1) :
    refMass (sourceQuestionDensity S κ L first prep q) (U *ₘ M) = refMass (sourceQuestionDensity S κ L first prep q) M := by
  rw [sourceQuestionDensity_mass, sourceQuestionDensity_mass]
  simp only [← Matrix.mulVec_mulVec, bornWeight_isometry U hU]

theorem sourceDensity_operator_sub_le {n : ℕ} {A : Type*} [Fintype A]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (prep : Layered n) (q : Question 9)
    (M N : Matrix A (Qubits n) ℂ) :
    let ρ := sourceQuestionDensity S κ L first prep q
    refMass ρ (M - N) ≤ 2 * (refMass ρ M + refMass ρ N) := by
  dsimp only
  rw [sourceQuestionDensity_mass, sourceQuestionDensity_mass, sourceQuestionDensity_mass]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  rw [Matrix.sub_mulVec]
  exact bornWeight_sub_le _ _

private theorem bornWeight_realScale_le {A : Type*} [Fintype A] (c : ℝ) (h : |c| ≤ 1) (v : A → ℂ) :
    bornWeight ((c : ℂ) • v) ≤ bornWeight v := by
  have hExact : bornWeight ((c : ℂ) • v) = |c| ^ 2 * bornWeight v := by
    simp only [bornWeight, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, Finset.mul_sum]
  rw [hExact]
  have hm : |c| ^ 2 ≤ 1 := (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (one_pow _)
  exact (mul_le_mul_of_nonneg_right hm (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq (one_mul _)

/-- Uniform intertwining estimates for unit-coefficient terms extend to
real-weighted sums, keeping the literal compiled first-round ensemble. -/
theorem sourceDensity_linearCombination_rigidity_le {n : ℕ} {A J : Type*} [Fintype A] [Fintype J]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (prep : Layered n) (q : Question 9)
    (c : J → ℝ) (M : J → Matrix (Qubits n) (Qubits n) ℂ) (T : J → Matrix A A ℂ)
    (V : Matrix A (Qubits n) ℂ) (hc : ∀ j, |c j| ≤ 1) (loss : J → ℝ)
    (hTerm : ∀ j, refMass (sourceQuestionDensity S κ L first prep q) (V *ₘ M j - T j *ₘ V) ≤ loss j) :
    let D := ∑ j, (c j : ℂ) • M j
    let E := ∑ j, (c j : ℂ) • T j
    refMass (sourceQuestionDensity S κ L first prep q) (V *ₘ D - E *ₘ V) ≤ (Fintype.card J : ℝ) * ∑ j, loss j := by
  let ℓ := Question.frameWidth 9
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let φ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) (runLayered prep (zeroState n))
  let D := ∑ j, (c j : ℂ) • M j
  let E := ∑ j, (c j : ℂ) • T j
  let F (j : J) := V *ₘ M j - T j *ₘ V
  have hEq : V *ₘ D - E *ₘ V = ∑ j, (c j : ℂ) • F j := by
    unfold D E F
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.sum_sub_distrib, smul_sub]
  change refMass (sourceQuestionDensity S κ L first prep q) (V *ₘ D - E *ₘ V) ≤ _
  rw [hEq, sourceQuestionDensity_mass]
  have hLocal (r : R) : bornWeight ((∑ j, (c j : ℂ) • F j) *ᵥ φ r) ≤
      (Fintype.card J : ℝ) * ∑ j, bornWeight (F j *ᵥ φ r) := by
    rw [Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec]
    refine (bornWeight_sum_le_card (fun j => (c j : ℂ) • (F j *ᵥ φ r))).trans ?_
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => bornWeight_realScale_le (c j) (hc j) _)
      (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ r : R, (Fintype.card J : ℝ) * ∑ j, bornWeight (F j *ᵥ φ r) := Finset.sum_le_sum fun r _ => hLocal r
    _ = (Fintype.card J : ℝ) * ∑ j, refMass (sourceQuestionDensity S κ L first prep q) (F j) := by
      rw [← Finset.mul_sum, Finset.sum_comm (s := Finset.univ (α := R))]
      simp only [sourceQuestionDensity_mass]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hTerm j) (Nat.cast_nonneg _)

/-- The native product of up to five tested parities intertwines the exact
action of their group product without introducing another hiding premise. -/
theorem testedParityWord_rigidity_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (xs : List TestedParity) (hLen : xs.length ≤ 5) :
    let V := sourceSignedDilation B j
    let W := largeParityProduct B (xs.map TestedParity.factor)
    let R := ExtendedPauli.minusSectorAction (testedParityGroupProduct xs)
    refMass (sourceQuestionDensity S κ L first prep q) (V *ₘ W - R *ₘ V) ≤ 10 * parityWordLoss bits ε η xs.length := by
  have h := testedParityWord_bounds_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore hHide hComb
    wire hOut q hFit j xs hLen
  let l := parityWordLoss bits ε η xs.length
  have hR := sourceSignedDilation_measured_intertwining_le S κ L first B prep q j (testedParityGroupProduct xs)
    (largeParityProduct B (xs.map TestedParity.factor)) (4 * l) l h.2 h.1
  exact hR.trans (le_of_eq (by ring))

end QSampVerif.HNTest
