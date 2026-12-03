import Theorems.Lem_QSampVerif_HNLargeParitySoundness
import Theorems.Lem_QSampVerif_HNPauliPhaseAlgebra

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def phaseGateBudget {n : ℕ} (B : RoundStep n) : ℕ :=
  6 * (8 * (n + numInstr B.circ) + 2 * B.outW.length) + 6

theorem dotBits_coordinateMask {k : ℕ} (j : Fin k) :
    dotBits (coordinateMask j) (coordinateMask j) = true := by
  unfold dotBits
  rw [Finset.sum_eq_single j]
  · simp [coordinateMask]
  · intro i _ hi
    change (coordinateMask j i && coordinateMask j i) = false
    simp [coordinateMask, hi]
  · simp

/-- The checked source relations force the honest-sign square for the
prover's physical phase operator, including the one necessary right insertion. -/
theorem pauliPhase_square_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (phaseGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3) (j : Fin 9) :
    let D := pauliPhaseOperator B j
    sourceQuestionError S κ L first prep q (D * D + 1) ≤ 679040 * sourceLocalLoss bits ε η + 94768 * η := by
  let ℓ := Question.frameWidth 9
  let ψ := runLayered prep (zeroState n)
  let δ := sourceLocalLoss bits ε η
  let E := sourceQuestionError S κ L first prep q
  let a := coordinateMask j
  let x := pauliBasisMatrix B X a
  let y := pauliBasisMatrix B Y a
  let z := pauliBasisMatrix B Z a
  let D := pauliPhaseOperator B j
  let Q : Question 9 := .basis (.pure Z)
  have hBudget : largeParityGateBudget B ≤ phaseGateBudget B := by
    unfold largeParityGateBudget magicSquareGateBudget phaseGateBudget
    omega
  have hAnti (u v : Fin 3) (hne : v ≠ u) :
      let U := pauliBasisMatrix B (sourceAxes false u) a
      let V := pauliBasisMatrix B (sourceAxes false v) a
      E (U * V + V * U) ≤ 42432 * δ + 5920 * η := by
    have h := largeParity_relation_error S κ L bits first B prep decode ε η hη hChsh hScore (hHide.mono hBudget)
      wire hOut q hFit false u v hne a a
    have hp : dotBits a a = true := dotBits_coordinateMask j
    simpa only [hp, answerSign, if_true, neg_one_smul, sub_neg_eq_add] using h
  have hzX : E (z * x + x * z) ≤ 42432 * δ + 5920 * η := hAnti 2 0 (by decide)
  have hyX : E (y * x + x * y) ≤ 42432 * δ + 5920 * η := hAnti 1 0 (by decide)
  have hyZ : E (y * z + z * y) ≤ 42432 * δ + 5920 * η := hAnti 1 2 (by decide)
  let u := pauliBasisWord B X a ++ pauliBasisWord B Y a
  let v := pauliBasisWord B Y a ++ pauliBasisWord B X a ++ nativeNegation wire
  let w := pauliBasisWord B Z a
  have hApp (p r : Layered n) (f : QState n) : runLayered (p ++ r) f = runLayered r (runLayered p f) :=
    List.foldl_append
  have hDiff (f : QState n) : runLayered u f - runLayered v f = (y * x + x * y) *ᵥ f := by
    simp only [u, v, hApp, pauliBasisWord_run, nativeNegation_run, x, y, Matrix.mulVec_mulVec,
      sub_neg_eq_add, Matrix.add_mulVec]
  have hAppN (p r : Layered n) : numInstr (p ++ r) = numInstr p + numInstr r := by simp [numInstr]
  have hSizeX := pauliBasisWord_numInstr_le B X a
  have hSizeY := pauliBasisWord_numInstr_le B Y a
  have hSizeZ : numInstr w ≤ 8 * (n + numInstr B.circ) + 2 * B.outW.length :=
    pauliBasisWord_numInstr_le B Z a
  have hSize : numInstr u + numInstr v + 2 * numInstr w ≤ phaseGateBudget B := by
    have hn : numInstr (nativeNegation wire) = 6 := rfl
    simp only [u, v, hAppN, hn, phaseGateBudget]
    omega
  let T := wrapConsistency (smallLarge (.pure Z) a) true true
  have hLoss : bornWeight ψ - (T.questionSet ℓ decode).testScore S κ L first B ψ ≤ δ := by
    apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
    obtain ⟨c, hc, he⟩ := sourceTrial_smallLarge (sampleSourceCoins 0 (fun i => i.elim0)) false 2 a true true
    exact ⟨c, by rw [hc]; decide, he⟩
  let expected (r : CompiledCHSHRecord S κ L ℓ first.outW.length) :=
    dotBits (fun i => (decodedLabel S κ L ℓ r (Q.fixedCode ℓ) decode).getD i.val false) a
  have hm := (pureParity_marginal_loss S κ L first B prep decode Z a hOut).trans hLoss
  have hs := sourceQuestionError_native_switching S κ L first B prep u v (y * x + x * y) hDiff
    q Q hFit (by change 0 ≤ 3; decide) Q.code (reportMask a) (phaseGateBudget B) δ η expected hm hSize hHide
  change E ((y * x + x * y) * z) ≤ 2 * E (y * x + x * y) + 32 * δ + 12 * η at hs
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let φ : R → QState n := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) ψ
  have hSum := Finset.sum_le_sum (s := Finset.univ (α := R)) fun r _ =>
    pauliPhaseOperator_square_defect B j (φ r)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Matrix.mulVec_mulVec] at hSum
  change E (D * D + 1) ≤ 4 * (E (z * x + x * z) + E ((y * x + x * y) * z) + E (y * z + z * y)) at hSum
  change E (D * D + 1) ≤ 679040 * δ + 94768 * η
  linarith

end QSampVerif.HNTest
