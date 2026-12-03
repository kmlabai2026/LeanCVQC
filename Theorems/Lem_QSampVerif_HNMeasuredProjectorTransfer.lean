import Theorems.Lem_QSampVerif_HNGroupRigidity

set_option autoImplicit false
set_option maxRecDepth 1400

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

theorem controlProjection_missing_weight {I : Type*} [Fintype I] [DecidableEq I]
    (T : Matrix I I ℂ) (b : Bool) (z : I → ℂ) :
    4 * bornWeight ((1 - controlProjection T b) *ᵥ z) = bornWeight (T *ᵥ z - answerSign b • z) := by
  have h₂ (u : I → ℂ) : bornWeight ((2 : ℂ) • u) = 4 * bornWeight u := by
    have hReal : Complex.ofReal (Real.sqrt 4) = 2 := by norm_num
    rw [← hReal, bornWeight_scaleSqrt 4 (by norm_num)]
  have he : (2 : ℂ) • ((1 - controlProjection T b) *ᵥ z) =
      answerSign (!b) • (T *ᵥ z - answerSign b • z) := by
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, controlProjection, Matrix.smul_mulVec, Matrix.add_mulVec]
    cases b <;> simp only [answerSign, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true,
      one_smul, neg_one_smul] <;> module
  rw [← h₂, he, bornWeight_answerSign]

/-- Transfer a recorded bit of any verifier check through a rectangular
intertwiner on the actual encrypted question. -/
theorem sourceMeasuredProjection_missing_le {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n) (prep : Layered n) (q : Question 9)
    (msg : Str) (read : Str → Bool) (T : Matrix I I ℂ) (V : Matrix I (Qubits n) ℂ) (hV : Vᴴ *ₘ V = 1)
    (label : CompiledCHSHRecord S κ L (Question.frameWidth 9) first.outW.length → Bool)
    (rigidity disagreement : ℝ)
    (hRigid : refMass (sourceQuestionDensity S κ L first prep q) (V *ₘ B.responseSign msg read - T *ₘ V) ≤ rigidity)
    (hDisagree :
      let ℓ := Question.frameWidth 9
      let φ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) (runLayered prep (zeroState n))
      (∑ r, bornWeight ((1 - B.responseEffect msg (fun z => decide (read z = label r))) *ᵥ φ r)) ≤ disagreement) :
    let ℓ := Question.frameWidth 9
    let φ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) (runLayered prep (zeroState n))
    (∑ r, bornWeight (((1 - controlProjection T (label r)) *ₘ V) *ᵥ φ r)) ≤ rigidity / 2 + 2 * disagreement := by
  let ℓ := Question.frameWidth 9
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let φ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) (runLayered prep (zeroState n))
  let U := B.responseSign msg read
  let D := V *ₘ U - T *ₘ V
  let e (r : R) := bornWeight ((1 - B.responseEffect msg (fun z => decide (read z = label r))) *ᵥ φ r)
  let z (r : R) := V *ᵥ φ r
  let w (r : R) := bornWeight (((1 - controlProjection T (label r)) *ₘ V) *ᵥ φ r)
  have hLocal (r : R) : 4 * w r ≤ 2 * bornWeight (D *ᵥ φ r) + 8 * e r := by
    have hEq : T *ᵥ z r - answerSign (label r) • z r =
        V *ᵥ (U *ᵥ φ r - answerSign (label r) • φ r) - D *ᵥ φ r := by
      simp only [z, D, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]
      abel
    change 4 * bornWeight (((1 - controlProjection T (label r)) *ₘ V) *ᵥ φ r) ≤ _
    rw [← Matrix.mulVec_mulVec, controlProjection_missing_weight, hEq]
    have ht := bornWeight_sub_le (V *ᵥ (U *ᵥ φ r - answerSign (label r) • φ r)) (D *ᵥ φ r)
    rw [bornWeight_isometry V hV] at ht
    have hd : bornWeight (U *ᵥ φ r - answerSign (label r) • φ r) = 4 * e r :=
      B.responseSign_bit_branch_defect msg (label r) read (φ r)
    linarith only [ht, hd]
  have hSum := Finset.sum_le_sum (s := Finset.univ (α := R)) fun r _ => hLocal r
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hSum
  have hD : (∑ r : R, bornWeight (D *ᵥ φ r)) ≤ rigidity := by
    change refMass (sourceQuestionDensity S κ L first prep q) D ≤ rigidity at hRigid
    exact (le_of_eq (sourceQuestionDensity_mass S κ L first prep q D).symm).trans hRigid
  have he : (∑ r : R, e r) ≤ disagreement := hDisagree
  change (∑ r : R, w r) ≤ _
  linarith only [hSum, hD, he]

end QSampVerif.HNTest
