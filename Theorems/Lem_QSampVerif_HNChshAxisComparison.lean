import Theorems.Lem_QSampVerif_HNChshResidualSoundness
import Theorems.Lem_QSampVerif_HNRealWeightedInterference

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private theorem dotBits_coordinate_right {k : ℕ} (a : Qubits k) (i : Fin k) :
    dotBits a (coordinateMask i) = a i := by
  have he : dotBits a (coordinateMask i) = dotBits (coordinateMask i) a := by
    unfold dotBits
    exact Finset.sum_congr rfl fun _ _ => Bool.and_comm _ _
  rw [he, dotBits_coordinate_left]

theorem pauliCoordinateZero_responseSign {n : ℕ} (B : RoundStep n) (W : Axis) (hOut : 9 ≤ B.outW.length) :
    pauliBasisMatrix B W (coordinateMask (0 : Fin 9)) = B.responseSign (Question.basis (.pure W) : Question 9).code reportBit := by
  unfold pauliBasisMatrix
  congr 1
  funext r
  rw [reportMask_parity_eq_dot _ _ hOut, dotBits_coordinate_right]
  rfl

noncomputable def chshAxisComparison {n : ℕ} (B : RoundStep n) : Matrix (Qubits n) (Qubits n) ℂ :=
  let e := coordinateMask (0 : Fin 9)
  (Real.sqrt 2)⁻¹ • (pauliBasisMatrix B G e - pauliBasisMatrix B F e) - pauliBasisMatrix B X e

theorem chshAxisComparison_error_on_X {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hOut : 9 ≤ B.outW.length) :
    sourceQuestionError S κ L first prep (.basis (.pure X)) (chshAxisComparison B) ≤
      8 * sourceLocalLoss bits ε η + 4 * η + 96 * Real.sqrt 2 * (ε + ((2 : ℝ)^bits)⁻¹) := by
  let ℓ := Question.frameWidth 9
  let q : Question 9 := .basis (.pure X)
  let ψ := runLayered prep (zeroState n)
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let φ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) ψ
  let lab (r : R) := reportBit (decodedLabel S κ L ℓ r (q.fixedCode ℓ) decode)
  let e := coordinateMask (0 : Fin 9)
  let X' := pauliBasisMatrix B X e
  let F' := pauliBasisMatrix B F e
  let G' := pauliBasisMatrix B G e
  let δ := sourceLocalLoss bits ε η
  let U := (Real.sqrt 2)⁻¹ • (G' - F')
  let C := wrapConsistency (smallLarge (.pure X) e) true true
  have hLoss : bornWeight ψ - (C.questionSet ℓ decode).testScore S κ L first B ψ ≤ δ := by
    apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
    obtain ⟨coins, hi, ht⟩ := sourceTrial_smallLarge (sampleSourceCoins 0 (fun i => i.elim0)) false 0 e true true
    exact ⟨coins, by rw [hi]; decide, ht⟩
  have hMatch := (pureParity_marginal_loss S κ L first B prep decode X e hOut).trans hLoss
  have hRead (r : Str) : parityReport ((reportMask (w := B.outW.length) e).map Fin.val) r = reportBit r := by
    rw [reportMask_parity_eq_dot _ _ hOut, dotBits_coordinate_right]
    rfl
  have hLabel (r : Str) : dotBits (fun i : Fin 9 => r.getD i.val false) e = reportBit r := dotBits_coordinate_right _ _
  have hM : (∑ r : R, bornWeight ((1 - B.responseEffect q.code (fun s => decide (reportBit s = lab r))) *ᵥ φ r)) ≤ δ := by
    dsimp only at hMatch
    simp only [hRead, hLabel] at hMatch
    exact hMatch
  have hLocal (r : R) : bornWeight (X' *ᵥ φ r - answerSign (lab r) • φ r) =
      4 * bornWeight ((1 - B.responseEffect q.code (fun s => decide (reportBit s = lab r))) *ᵥ φ r) := by
    have hX : X' = B.responseSign q.code reportBit := pauliCoordinateZero_responseSign B X hOut
    rw [hX]
    exact B.responseSign_bit_branch_defect q.code (lab r) reportBit (φ r)
  have hX : (∑ r : R, bornWeight (X' *ᵥ φ r - answerSign (lab r) • φ r)) ≤ 4 * δ := by
    simp only [hLocal, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hM (by norm_num)
  have hR := compiledCliffordChshX_residual_of_score S κ L bits first B prep decode ε η hChsh hScore
  have hRF : B.responseSign (chshSecondQuestion false) reportBit = F' := (pauliCoordinateZero_responseSign B F hOut).symm
  have hRG : B.responseSign (chshSecondQuestion true) reportBit = G' := (pauliCoordinateZero_responseSign B G hOut).symm
  dsimp only at hR
  rw [hRF, hRG] at hR
  have hRes (r : R) : chshResidual F' G' (-1) (if lab r then -1 else 1) *ᵥ φ r =
      U *ᵥ φ r - answerSign (lab r) • φ r := by
    unfold chshResidual U
    simp only [neg_one_smul, ← sub_eq_add_neg, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    cases h : lab r <;> simp [h, answerSign]
  have hRR : (∑ r : R, bornWeight (U *ᵥ φ r - answerSign (lab r) • φ r)) ≤ 2 * η + 48 * Real.sqrt 2 * (ε + ((2 : ℝ)^bits)⁻¹) := by
    change (∑ r : R, bornWeight (chshResidual F' G' (-1) (if lab r then -1 else 1) *ᵥ φ r)) ≤ _ at hR
    simpa only [hRes] using hR
  have hEach (r : R) : bornWeight ((U - X') *ᵥ φ r) ≤
      2 * bornWeight (U *ᵥ φ r - answerSign (lab r) • φ r) + 2 * bornWeight (X' *ᵥ φ r - answerSign (lab r) • φ r) := by
    have h := bornWeight_sub_le (U *ᵥ φ r - answerSign (lab r) • φ r) (X' *ᵥ φ r - answerSign (lab r) • φ r)
    simpa only [sub_sub_sub_cancel_right, ← Matrix.sub_mulVec] using h
  have hSum := Finset.sum_le_sum (s := Finset.univ (α := R)) fun r _ => hEach r
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hSum
  change (∑ r : R, bornWeight ((U - X') *ᵥ φ r)) ≤ 8 * δ + 4 * η + 96 * Real.sqrt 2 * (ε + ((2 : ℝ)^bits)⁻¹)
  linarith only [hSum, hRR, hX]


noncomputable def chshAxisWeight : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, -1]

theorem chshAxisWeight_abs_le (i : Fin 3) : |chshAxisWeight i| ≤ 1 := by
  let t := (Real.sqrt 2)⁻¹
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ 1 := (inv_le_one₀ (Real.sqrt_pos.2 (by norm_num : 0 < (2:ℝ)))).2 (Real.one_le_sqrt.2 (by norm_num))
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · change |t| ≤ 1
    rwa [abs_of_nonneg ht]
  · change |-t| ≤ 1
    rwa [abs_neg, abs_of_nonneg ht]
  · change |(-1 : ℝ)| ≤ 1
    norm_num

theorem chshAxisCombination_eq {I : Type*} (M : Fin 3 → Matrix I I ℂ) :
    (∑ i, (chshAxisWeight i : ℂ) • M i) = (Real.sqrt 2)⁻¹ • (M 0 - M 1) - M 2 := by
  let t := (Real.sqrt 2)⁻¹
  have hScale (r : ℝ) (A : Matrix I I ℂ) : ((r : ℂ) • A) = r • A := by
    ext x y
    simp [Complex.real_smul, smul_eq_mul]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change ((t : ℝ) : ℂ) • M 0 + (((-t : ℝ) : ℂ) • M 1 + ((-1 : ℝ) : ℂ) • M 2) = _
  rw [hScale, hScale, hScale]
  change t • M 0 + ((-t) • M 1 + (-1 : ℝ) • M 2) = t • (M 0 - M 1) - M 2
  module

/-- Outcome-forgotten CPA comparisons move the measured X/CHSH relation
from the X question to every framed source question. -/
theorem chshAxisComparison_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3) :
    sourceQuestionError S κ L first prep q (chshAxisComparison B) ≤
      8 * sourceLocalLoss bits ε η + 22 * η + 96 * Real.sqrt 2 * (ε + ((2 : ℝ)^bits)⁻¹) := by
  let Q : Bool → Question 9 := fun b => if b then .basis (.pure X) else q
  let e := coordinateMask (0 : Fin 9)
  let W : Fin 3 → Axis := ![G, F, X]
  let c := chshAxisWeight
  let M (i : Fin 3) := pauliBasisMatrix B (W i) e
  let w (i : Fin 3) := pauliBasisWord B (W i) e
  have hD : (∑ i, (c i : ℂ) • M i) = chshAxisComparison B := chshAxisCombination_eq M
  have hCap (i j : Fin 3) : numInstr (w i) + numInstr (w j) ≤ mixedRigidityGateBudget B := by
    have h₁ : numInstr (w i) ≤ parityFactorBudget B := pauliBasisWord_numInstr_le _ _ _
    have h₂ : numInstr (w j) ≤ parityFactorBudget B := pauliBasisWord_numInstr_le _ _ _
    unfold mixedRigidityGateBudget
    omega
  have hCmp := sourceRealWeighted_hiding S κ L first prep Q (by intro b; cases b; exact hFit; exact Nat.zero_le _)
    η (mixedRigidityGateBudget B) hHide c w M (fun i z => pauliBasisWord_run B (W i) e z) hCap
  dsimp only at hCmp
  rw [hD] at hCmp
  have hc : ∀ i, |c i| ≤ 1 := chshAxisWeight_abs_le
  have hSum : (∑ i, ∑ j, |c i * c j|) ≤ 9 := by
    calc
      _ ≤ ∑ _ : Fin 3, ∑ _ : Fin 3, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact (mul_le_mul (hc i) (hc j) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = _ := by norm_num
  have h18 := mul_le_mul_of_nonneg_left hSum (by positivity : 0 ≤ 2 * η)
  have hB := chshAxisComparison_error_on_X S κ L bits first B prep decode ε η hChsh hScore hOut
  change |sourceQuestionError S κ L first prep q (chshAxisComparison B) -
    sourceQuestionError S κ L first prep (.basis (.pure X)) (chshAxisComparison B)| ≤ _ at hCmp
  linarith only [(abs_le.mp hCmp).2, h18, hB]

end QSampVerif.HNTest
