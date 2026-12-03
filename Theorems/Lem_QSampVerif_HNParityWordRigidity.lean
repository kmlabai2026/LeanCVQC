import Theorems.Lem_QSampVerif_HNNativePauliCore

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

def mixedRigidityGateBudget {n : ℕ} (B : RoundStep n) : ℕ :=
  rigidityGateBudget B + 24 * parityFactorBudget B + 12

noncomputable def pureRigidityLoss (bits : ℕ) (ε η : ℝ) : ℝ :=
  6010000000000 * sourceLocalLoss bits ε η + 1502200000000 * η

def testedParityWord (p : TestedParity) : ExtendedPauli 9 := pauliAxisWord p.factor.1 p.factor.2

def testedParityGroupProduct (xs : List TestedParity) : ExtendedPauli 9 :=
  (xs.map testedParityWord).prod

theorem axisWord_measured_multiplication_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (rigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (g : ExtendedPauli 9) (p : TestedParity) :
    let f := compiledPauliMatrix B j
    let W := pauliBasisMatrix B p.factor.1 p.factor.2
    sourceQuestionError S κ L first prep q (f g * W - f (g * testedParityWord p)) ≤ pureRigidityLoss bits ε η := by
  let f := compiledPauliMatrix B j
  let W := pauliBasisMatrix B p.factor.1 p.factor.2
  let w := testedParityWord p
  let E := sourceQuestionError S κ L first prep q
  let D := f g * f w - f (g * w)
  let A := f w - W
  have hD : E D ≤ 3000000000000 * sourceLocalLoss bits ε η + 750000000000 * η :=
    axisWord_multiplication_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      hHide hComb wire hOut q hFit j g p.factor.1 p.factor.2
  have hA : E A ≤ 5000000000 * sourceLocalLoss bits ε η + 1100000000 * η :=
    axisWord_approximation_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      hHide hComb wire hOut q hFit j p.factor.1 p.factor.2
  have hEq : f g * W - f (g * w) = D + -(f g * A) := by unfold D A; simp only [Matrix.mul_sub]; abel
  have h := sourceQuestionError_add_le S κ L first prep q D (-(f g * A))
  have hNeg (M : Matrix (Qubits n) (Qubits n) ℂ) : E (-M) = E M := by
    simpa only [answerSign, if_true, neg_one_smul] using sourceQuestionError_sign S κ L first prep q M true
  have hLeft : E (f g * A) = E A := sourceQuestionError_left_iso _ _ _ _ _ _ _ _ (compiledPauliMatrix_isometry B j g)
  change E (D + -(f g * A)) ≤ 2 * E D + 2 * E (-(f g * A)) at h
  rw [hNeg, hLeft] at h
  change E (f g * W - f (g * w)) ≤ pureRigidityLoss bits ε η
  rw [hEq]
  unfold pureRigidityLoss
  linarith only [h, hD, hA]

/-- A product of tested parity reflections approximates the compiled normal
form of the product of their group labels. Each suffix switch uses the
literal matching pure-basis marginal. -/
theorem testedParityProduct_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (g : ExtendedPauli 9) (xs : List TestedParity) (hLen : xs.length ≤ 5) :
    let f := compiledPauliMatrix B j
    let E := sourceQuestionError S κ L first prep q
    let rLoss := pureRigidityLoss bits ε η + (32 * sourceLocalLoss bits ε η + 12 * η)
    E (f g * largeParityProduct B (xs.map TestedParity.factor) - f (g * testedParityGroupProduct xs)) ≤
      (4 : ℝ)^xs.length * rLoss := by
  let f := compiledPauliMatrix B j
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let rLoss := pureRigidityLoss bits ε η
  let sLoss := 32 * δ + 12 * η
  have hδ : 0 ≤ δ := by dsimp [δ, sourceLocalLoss]; positivity
  have hr : 0 ≤ rLoss := by change 0 ≤ 6010000000000 * δ + 1502200000000 * η; positivity
  have hs : 0 ≤ sLoss := by unfold sLoss; positivity
  induction xs generalizing g with
  | nil =>
    change E (f g * 1 - f (g * 1)) ≤ (4 : ℝ)^0 * (rLoss + sLoss)
    rw [mul_one, mul_one, sub_self]
    have hZero : E 0 = 0 := by simp [E, sourceQuestionError, bornWeight]
    rw [hZero]
    positivity
  | cons p xs ih =>
    let W := pauliBasisMatrix B p.factor.1 p.factor.2
    let w := testedParityWord p
    let P := largeParityProduct B (xs.map TestedParity.factor)
    let u := pauliBasisWord B p.factor.1 p.factor.2 ++ compiledPauliCoreWord B j g wire
    let v := compiledPauliCoreWord B j (g * w) wire
    let D := f g * W - f (g * w)
    let H := f (g * w) * P - f ((g * w) * testedParityGroupProduct xs)
    let k := (2 : ℝ)^xs.length
    let m := (4 : ℝ)^xs.length
    have hTail : xs.length ≤ 4 := by rw [List.length_cons] at hLen; omega
    have hD : E D ≤ rLoss := axisWord_measured_multiplication_error_of_score S κ L bits first B prep decode ε η
      hε hη hChsh hScore (hHide.mono (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))) hComb
      wire hOut q hFit j g p
    have hRun (z : QState n) : runLayered u z - runLayered v z = D *ᵥ z := by
      have hAppend := show runLayered u z =
        runLayered (compiledPauliCoreWord B j g wire) (runLayered (pauliBasisWord B p.factor.1 p.factor.2) z) from List.foldl_append
      rw [hAppend, compiledPauliCoreWord_run, pauliBasisWord_run, show runLayered v z = f (g * w) *ᵥ z
        from compiledPauliCoreWord_run _ _ _ _ _, Matrix.mulVec_mulVec]
      exact (Matrix.sub_mulVec _ _ _).symm
    have hCap : numInstr u + numInstr v + 2 * xs.length * parityFactorBudget B ≤ mixedRigidityGateBudget B := by
      have hAppend (a b : Layered n) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
      have h₁ := pauliBasisWord_numInstr_le B p.factor.1 p.factor.2
      have h₂ := compiledPauliCoreWord_size_le B j g wire
      have h₃ : numInstr v ≤ 6 * parityFactorBudget B + 6 := compiledPauliCoreWord_size_le _ _ _ _
      have h₄ := Nat.mul_le_mul_right (parityFactorBudget B) (Nat.mul_le_mul_left 2 hTail)
      change numInstr (pauliBasisWord B p.factor.1 p.factor.2) ≤ parityFactorBudget B at h₁
      unfold u mixedRigidityGateBudget
      rw [hAppend]
      omega
    have ht := largeParity_suffix_insert_of_score S κ L bits first B prep decode ε η hChsh hScore
      (mixedRigidityGateBudget B) hHide hOut q hFit xs u v D hRun hCap
    change E (D * P) ≤ k * E D + (k - 1) * sLoss at ht
    have hk₀ : 0 ≤ k := by dsimp [k]; positivity
    have hFactor : E (D * P) ≤ k * (rLoss + sLoss) := by
      have hM := mul_le_mul_of_nonneg_left hD hk₀
      linarith only [ht, hM, hs]
    have hkm : k ≤ m := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hF : E (D * P) ≤ m * (rLoss + sLoss) :=
      hFactor.trans (mul_le_mul_of_nonneg_right hkm (add_nonneg hr hs))
    have hR : E H ≤ m * (rLoss + sLoss) := ih (g * w) (hTail.trans (by decide))
    have hEq : f g * (W * P) - f (g * (w * testedParityGroupProduct xs)) = D * P + H := by
      unfold D H
      simp only [Matrix.sub_mul, Matrix.mul_assoc, mul_assoc]
      abel
    have ht := sourceQuestionError_add_le S κ L first prep q (D * P) H
    change E (D * P + H) ≤ 2 * E (D * P) + 2 * E H at ht
    change E (f g * (W * P) - f (g * (w * testedParityGroupProduct xs))) ≤ (4 : ℝ)^(xs.length + 1) * (rLoss + sLoss)
    rw [hEq, pow_succ]
    change E (D * P + H) ≤ m * 4 * (rLoss + sLoss)
    linarith only [ht, hF, hR]

end QSampVerif.HNTest
