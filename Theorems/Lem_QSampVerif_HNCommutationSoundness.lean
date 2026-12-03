import Theorems.Lem_QSampVerif_HNMagicSquareHiding

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- The two literal Protocol 2 comparisons bound the source commutator on
any framed first question through the same native IND-CPA experiments. -/
theorem commutation_error_of_hiding {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (a b : Small 9) (hOut : 0 < B.outW.length) (q : Question 9)
    (hFit : q.jointSize ≤ 3) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hLoss : ∀ j : Bool, let T := commutation a b j
      let ψ := runLayered prep (zeroState n)
      bornWeight ψ - (T.questionSet (Question.frameWidth 9) decode).testScore S κ L first B ψ ≤ ε)
    (hHide : SourceDifferenceHiding S κ L first prep (magicSquareGateBudget B) η) :
    let U := smallAnswerMatrix B (.small (.small a))
    let V := smallAnswerMatrix B (.small (.small b))
    sourceQuestionError S κ L first prep q (U * V - V * U) ≤ 128 * ε + 4 * η := by
  let ℓ := Question.frameWidth 9
  let T := commutation a b
  let c := (T false).first
  let ψ := runLayered prep (zeroState n)
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let φ : R → QState n := compiledCHSHFirstState S κ L ℓ first (c.fixedCode ℓ) ψ
  let d (r : R) (j : Bool) := (decodedLabel S κ L ℓ r (c.fixedCode ℓ) decode).getD j.toNat false
  let U (j : Bool) := smallAnswerMatrix B (T j).second
  let miss (j : Bool) (r : R) := bornWeight ((1 - B.responseEffect (T j).second.code
    (fun v => decide (reportBit v = d r j))) *ᵥ φ r)
  have hFitsC : c.jointSize ≤ 3 := by change 2 ≤ 3; decide
  have hLen : (c.fixedCode ℓ).length = ℓ := sourceQuestion_frame_length c hFitsC
  have hMiss (j : Bool) : (∑ r, miss j r) ≤ ε := by
    have h := fixedTrial_mismatch_defect_le (T j) S κ L ℓ first B ψ decode
      (fun u v => decide (reportBit v = u.getD j.toNat false))
      (fun u v h => decide_eq_true (commutation_report_check a b j u v h))
    change (∑ r : CompiledCHSHRecord S κ L (c.fixedCode ℓ).length first.outW.length,
      bornWeight ((1 - B.responseEffect (T j).second.code (fun v =>
        decide (reportBit v = (decodedLabel S κ L (c.fixedCode ℓ).length r (c.fixedCode ℓ) decode).getD j.toNat false))) *ᵥ
        compiledCHSHFirstState S κ L (c.fixedCode ℓ).length first (c.fixedCode ℓ) ψ r)) ≤ _ at h
    rw [hLen] at h
    exact h.trans (hLoss j)
  have hEigen (j : Bool) (r : R) :
      bornWeight (U j *ᵥ φ r - answerSign (d r j) • φ r) = 4 * miss j r :=
    B.responseSign_bit_branch_defect _ _ _ _
  have hIso (j : Bool) : (U j)ᴴ * U j = 1 := smallAnswerMatrix_isometry _ _
  have hLocal (r : R) : bornWeight ((U false * U true - U true * U false) *ᵥ φ r) ≤
      64 * (miss false r + miss true r) := by
    have h := commutation_branch (U false) (U true) (hIso false) (hIso true) (d r false) (d r true) (φ r)
    rw [hEigen, hEigen] at h
    linarith
  have hJoint : sourceQuestionError S κ L first prep c (U false * U true - U true * U false) ≤ 128 * ε := by
    have h := Finset.sum_le_sum (s := Finset.univ (α := R)) fun r _ => hLocal r
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
    change (∑ r, bornWeight ((U false * U true - U true * U false) *ᵥ φ r)) ≤ _
    linarith [hMiss false, hMiss true]
  let W (j : Bool) := smallAnswerWord B (T j).second hOut
  let u := W true ++ W false
  let v := W false ++ W true
  have hApp (x y : Layered n) (z : QState n) : runLayered (x ++ y) z = runLayered y (runLayered x z) :=
    List.foldl_append
  have hRun (j : Bool) (z : QState n) : runLayered (W j) z = U j *ᵥ z := smallAnswerWord_run _ _ _ _
  have hDiff (q' : Question 9) : encryptedDifferenceMass S κ L ℓ first prep u v (q'.fixedCode ℓ) =
      sourceQuestionError S κ L first prep q' (U false * U true - U true * U false) := by
    simp only [framedDifferenceMass_eq, u, v, hApp, hRun, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, sourceQuestionError]
    rfl
  have hSize (j : Bool) : numInstr (W j) ≤ 8 * (n + numInstr B.circ) + 2 :=
    smallAnswerWord_numInstr_le B (T j).second hOut
  have hSizeBoth : numInstr u + numInstr v ≤ magicSquareGateBudget B := by
    have hAdd (x y : Layered n) : numInstr (x ++ y) = numInstr x + numInstr y := by simp [numInstr]
    have h₀ := hSize false
    have h₁ := hSize true
    simp only [u, v, hAdd, magicSquareGateBudget]
    omega
  let pair : Bool → Question 9 := fun j => if j then c else q
  have hPair (j : Bool) : (pair j).jointSize ≤ 3 := by
    cases j
    · exact hFit
    · exact hFitsC
  have h := hHide pair hPair u v hSizeBoth
  change |encryptedDifferenceMass S κ L ℓ first prep u v (q.fixedCode ℓ) -
    encryptedDifferenceMass S κ L ℓ first prep u v (c.fixedCode ℓ)| ≤ 4 * η at h
  rw [hDiff, hDiff] at h
  change sourceQuestionError S κ L first prep q (U false * U true - U true * U false) ≤ _
  linarith [(abs_le.mp h).2]

end QSampVerif.HNTest
