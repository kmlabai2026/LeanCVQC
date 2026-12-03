import Theorems.Lem_QSampVerif_HNConjugationPureProducts
import Theorems.Lem_QSampVerif_HNOddFSoundness
import Theorems.Lem_QSampVerif_HNPhaseCommutation
import Theorems.Lem_QSampVerif_HNParitySuffix
import Theorems.Lem_QSampVerif_HNPhasePowerMultiply

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

theorem measuredFWord_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (gates : ℕ) (hConj : conjugationGateBudget B ≤ gates) (hPhase : phaseTransferGateBudget B ≤ gates)
    (hHide : SourceDifferenceHiding S κ L first prep gates η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (a : Qubits 9) :
    sourceQuestionError S κ L first prep q (compiledPauliMatrix B j (ExtendedPauli.fWord a) - pauliBasisMatrix B F a) ≤
      4413346816 * sourceLocalLoss bits ε η + 1065685768 * η := by
  have hMixed := conjugationYX_FG_error_of_score S κ L bits first B prep decode ε η hChsh hScore
    (hHide.mono hConj) hComb wire hOut q hFit (coordinateMask j)
  have h := compiledPauliMatrix_fWord_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
    (hHide.mono hPhase) wire hOut q hFit j a
  dsimp only at h
  linarith only [h, hMixed]

/-- The actual native phase operator commutes with each parity in the two
tested triples up to a defect controlled by the full source score. -/
theorem measuredPhase_commutator_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (gates : ℕ) (hConj : conjugationGateBudget B ≤ gates) (hPhase : phaseTransferGateBudget B ≤ gates)
    (hHide : SourceDifferenceHiding S κ L first prep gates η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (p : TestedParity) :
    let W := pauliBasisMatrix B p.factor.1 p.factor.2
    let Δ := pauliPhaseOperator B j
    sourceQuestionError S κ L first prep q (W * Δ - Δ * W) ≤ 6624264832 * sourceLocalLoss bits ε η + 1599121264 * η := by
  rcases p with ⟨group, i, b⟩
  let e := coordinateMask j
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let Δ := pauliPhaseOperator B j
  have hδ : 0 ≤ δ := by dsimp [δ, sourceLocalLoss]; positivity
  have hMixed : E (pauliBasisMatrix B Y e * pauliBasisMatrix B X e - pauliBasisMatrix B F e * pauliBasisMatrix B G e) ≤
      68910784 * δ + 16644672 * η := conjugationYX_FG_error_of_score S κ L bits first B prep decode ε η hChsh hScore
    (hHide.mono hConj) hComb wire hOut q hFit e
  have hIdx : ∃ pos, phaseAxisIndex group pos = i := by cases group <;> revert i <;> decide
  obtain ⟨pos, hIdx⟩ := hIdx
  have hΔ : phaseMaskMatrix B e = Δ := phaseMaskMatrix_coordinate B j
  change E (pauliBasisMatrix B (sourceAxes group i) b * Δ - Δ * pauliBasisMatrix B (sourceAxes group i) b) ≤
    6624264832 * δ + 1599121264 * η
  rw [← hIdx, ← hΔ]
  cases group with
  | false =>
    have h := phaseTriple_commutation_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      (hHide.mono hPhase) wire hOut q hFit false e b pos
    dsimp only at h
    change E (pauliBasisMatrix B (sourceAxes false (phaseAxisIndex false pos)) b * phaseMaskMatrix B e -
      phaseMaskMatrix B e * pauliBasisMatrix B (sourceAxes false (phaseAxisIndex false pos)) b) ≤
      1188608 * δ + 165952 * η at h
    linarith only [h, hδ, hη]
  | true =>
    have h := phaseMask_commutation_other_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      (hHide.mono hPhase) wire hOut q hFit e b pos
    dsimp only at h
    change E (pauliBasisMatrix B (sourceAxes true (phaseAxisIndex true pos)) b * phaseMaskMatrix B e -
      phaseMaskMatrix B e * pauliBasisMatrix B (sourceAxes true (phaseAxisIndex true pos)) b) ≤
      96 * E (pauliBasisMatrix B Y e * pauliBasisMatrix B X e - pauliBasisMatrix B F e * pauliBasisMatrix B G e) +
      8829568 * δ + 1232752 * η at h
    linarith only [h, hMixed]

theorem measuredPhasePower_commutator_suffix_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (gates : ℕ) (hConj : conjugationGateBudget B ≤ gates) (hPhase : phaseTransferGateBudget B ≤ gates)
    (hHide : SourceDifferenceHiding S κ L first prep gates η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (t : ZMod 4) (p : TestedParity) (xs : List TestedParity)
    (hSize : (8 + 2 * xs.length) * parityFactorBudget B + 6 ≤ gates) :
    let W := pauliBasisMatrix B p.factor.1 p.factor.2
    let Q := pauliPhasePower B j t
    let tail := largeParityProduct B (xs.map TestedParity.factor)
    let E := sourceQuestionError S κ L first prep q
    let δ := sourceLocalLoss bits ε η
    let k := (2 : ℝ)^xs.length
    E ((W * Q - Q * W) * tail) ≤ k * (6624264832 * δ + 1599121264 * η) + (k - 1) * (32 * δ + 12 * η) := by
  let W := pauliBasisMatrix B p.factor.1 p.factor.2
  let Q := pauliPhasePower B j t
  let Δ := pauliPhaseOperator B j
  let tail := largeParityProduct B (xs.map TestedParity.factor)
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let k := (2 : ℝ)^xs.length
  let sign := answerSign (t.val.testBit 1)
  have hδ : 0 ≤ δ := by dsimp [δ, sourceLocalLoss]; positivity
  have hk : 1 ≤ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  change E ((W * Q - Q * W) * tail) ≤ k * (6624264832 * δ + 1599121264 * η) + (k - 1) * (32 * δ + 12 * η)
  cases hLow : t.val.testBit 0
  · have hQ : Q = sign • (1 : Matrix (Qubits n) (Qubits n) ℂ) := by simp only [Q, pauliPhasePower, hLow, Bool.false_eq_true, if_false, sign]
    rw [hQ, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, sub_self, Matrix.zero_mul]
    have he : E 0 = 0 := by simp [E, sourceQuestionError, bornWeight]
    rw [he]
    have hk₀ : 0 ≤ k := zero_le_one.trans hk
    have hk' : 0 ≤ k - 1 := sub_nonneg.mpr hk
    positivity
  · have hQ : Q = sign • Δ := by simp only [Q, pauliPhasePower, hLow, if_true, sign, Δ]
    rw [hQ, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.smul_mul]
    have hSign : E (sign • ((W * Δ - Δ * W) * tail)) = E ((W * Δ - Δ * W) * tail) :=
      sourceQuestionError_sign _ _ _ _ _ _ _ _
    rw [hSign]
    let u := p.factor :: anchorFactors j
    let v := anchorFactors j ++ [p.factor]
    have hLen : (u.length + v.length + 2 * xs.length) * parityFactorBudget B + 6 ≤ gates := hSize
    have h := largeParity_product_suffix_of_score S κ L bits first B prep decode ε η hChsh hScore
      gates hHide wire hOut q hFit u v false xs hLen
    have hMatrix₁ : largeParityProduct B u = W * Δ := by
      change W * largeParityProduct B (anchorFactors j) = _
      rw [product_anchorFactors]
    have hMatrix₂ : largeParityProduct B v = Δ * W := by
      unfold v
      rw [largeParityProduct_append, product_anchorFactors]
      simp only [largeParityProduct, mul_one, W, Δ]
    dsimp only at h
    rw [hMatrix₁, hMatrix₂, show answerSign false = (1 : ℂ) from rfl, one_smul] at h
    have hLocal : E (W * Δ - Δ * W) ≤ 6624264832 * δ + 1599121264 * η :=
      measuredPhase_commutator_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore gates hConj hPhase
        hHide hComb wire hOut q hFit j p
    change E ((W * Δ - Δ * W) * tail) ≤ k * E (W * Δ - Δ * W) + (k - 1) * (32 * δ + 12 * η) at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hLocal (zero_le_one.trans hk)) le_rfl)

end QSampVerif.HNTest
