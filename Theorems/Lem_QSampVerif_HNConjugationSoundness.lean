import Theorems.Lem_QSampVerif_HNConjugationProjectedSwitching
import Theorems.Lem_QSampVerif_HNConjugationJointSoundness
import Theorems.Lem_QSampVerif_HNConjugationBudget
import Theorems.Lem_QSampVerif_HNControlledSoundness

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- Lemma 4.9 for each literal conjugation instance in the source sampler.
Both errors are averaged over the original encrypted first report. -/
theorem conjugationRelations_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hDiff : SourceDifferenceHiding S κ L first prep (conjugationGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (relation : Fin 3) (a b : Qubits 9) :
    let p := sourceConjugationLabels relation a b
    let A := smallAnswerMatrix B (ConjugationObservable.a.question p)
    let D := smallAnswerMatrix B (ConjugationObservable.b.question p)
    let R := smallAnswerMatrix B (ConjugationObservable.r.question p)
    let E := sourceQuestionError S κ L first prep q
    let loss := 2871232 * sourceLocalLoss bits ε η + 693512 * η
    E (R * A - D * R) ≤ loss ∧ E (A * R - R * D) ≤ loss := by
  let p := sourceConjugationLabels relation a b
  let W (o : ConjugationObservable) := smallAnswerMatrix B (o.question p)
  let A := W .a
  let B' := W .b
  let R := W .r
  let U := W .productX
  let C := W .controlled
  let X := W .controlX
  let Z := W .controlZ
  let P₀ := controlProjection Z false
  let P₁ := controlProjection Z true
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let prod := U - R * X
  let ctrl := C - (A * P₀ + B' * P₁)
  let F (x y : ConjugationObservable) := W x * W y - W y * W x
  let φ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9))
    (runLayered prep (zeroState n))
  have hPos : 0 < B.outW.length := by omega
  have hLarge : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η :=
    hDiff.mono (by unfold conjugationGateBudget; omega)
  have hMagic : SourceDifferenceHiding S κ L first prep (magicSquareGateBudget B) η :=
    hLarge.mono (by unfold largeParityGateBudget; omega)
  have hControl : SourceCombinationHiding S κ L first prep 3 (controlledCombinationGateCap B) η :=
    hComb.mono (by unfold controlledCombinationGateCap conjugationGateBudget; omega)
  have hIso (o : ConjugationObservable) : (W o)ᴴ * W o = 1 := smallAnswerMatrix_isometry _ _
  have hAdj (o : ConjugationObservable) : (W o)ᴴ = W o := B.responseSign_hermitian _ _
  have hSq (o : ConjugationObservable) : W o * W o = 1 := B.responseSign_square _ _
  have hp₀ : P₀ = (1 / 2 : ℂ) • (1 + Z) := by simp [P₀, controlProjection, answerSign]
  have hp₁ : P₁ = (1 / 2 : ℂ) • (1 - Z) := by simp [P₁, controlProjection, answerSign, sub_eq_add_neg]
  have hP := conjugation_control_half_projections Z (hAdj .controlZ) (hSq .controlZ)
  dsimp only at hP
  rw [← hp₀, ← hp₁] at hP
  obtain ⟨hP₀, hP₁, hP₀₂, hP₁₂, hPSum, hPSub⟩ := hP
  have hCommClause := conjugationCommutator_error_of_score S κ L bits first B prep decode ε η hChsh hScore hMagic hPos q hFit relation a b
  have hUC : E (U * C - C * U) ≤ 128 * δ + 4 * η := hCommClause 0
  have hAX : E (F .a .controlX) ≤ 128 * δ + 4 * η := hCommClause 1
  have hBX : E (F .b .controlX) ≤ 128 * δ + 4 * η := hCommClause 2
  have hRZ : E (F .r .controlZ) ≤ 128 * δ + 4 * η := hCommClause 3
  have hXZ : E (X * Z + Z * X) ≤ 5184 * δ + 704 * η :=
    conjugationControl_anticommutator_of_score S κ L bits first B prep decode ε η hChsh hScore hMagic wire hPos q hFit relation a b
  have hJoint := conjugationJointCommutator_error_of_score S κ L bits first B prep decode ε η hChsh hScore hLarge hOut q hFit relation a b
  have hAZ : E (F .a .controlZ) ≤ 640 * δ + 192 * η := hJoint false
  have hBZ : E (F .b .controlZ) ≤ 640 * δ + 192 * η := hJoint true
  have hProd : E prod ≤ 384 * δ + 112 * η :=
    productX_error_of_score S κ L bits first B prep decode ε η hChsh hScore hLarge hOut q hFit relation a b
  have hCtrl : E ctrl ≤ 1936 * δ + 528 * η :=
    controlledComparison_error_of_hiding S κ L first B prep decode δ η p.1 p.2.1 wire hOut q hFit
      (conjugateTrialLoss_of_score S κ L bits first B prep decode ε η hChsh hScore relation a b) hLarge hControl
  have hIns := conjugation_product_insert_of_score S κ L bits first B prep decode ε η hChsh hScore hDiff hPos q hFit relation a b
  have hProdC : E (prod * C) ≤ 800 * δ + 236 * η := by
    have hs : E (prod * C) ≤ 2 * E prod + 32 * δ + 12 * η := by
      simpa only [conjugationWordMatrix, mul_one] using hIns [.productX] [.r, .controlX] (by decide) .controlled
    linarith only [hs, hProd]
  have hCtrlU : E (ctrl * U) ≤ 4000 * δ + 1104 * η := by
    have hs : E (ctrl * U) ≤ 2 * E ctrl + 128 * δ + 48 * η :=
      controlledComparison_insert_productX_of_score S κ L bits first B prep decode ε η hChsh hScore hComb wire hPos q hFit relation a b
    linarith only [hs, hCtrl]
  have hCommInsert (x y o : ConjugationObservable) :
      E (F x y * W o) ≤ 2 * E (F x y) + 32 * δ + 12 * η := by
    simpa only [conjugationWordMatrix, mul_one] using hIns [x, y] [y, x] (by change 4 ≤ 6; decide) o
  have hCommInsert₂ (x y o t : ConjugationObservable) :
      E (F x y * (W o * W t)) ≤ 4 * E (F x y) + 96 * δ + 36 * η := by
    have hs : E (F x y * (W o * W t)) ≤ 2 * E (F x y * W o) + 32 * δ + 12 * η := by
      simpa only [E, F, W, p, δ, conjugationWordMatrix, mul_one, Matrix.sub_mul, Matrix.mul_assoc] using
        hIns [x, y, o] [y, x, o] (by change 6 ≤ 6; decide) t
    linarith only [hs, hCommInsert x y o]
  have hNeg (M : Matrix (Qubits n) (Qubits n) ℂ) : E (-M) = E M := by
    simpa only [answerSign, if_true, neg_one_smul] using sourceQuestionError_sign S κ L first prep q M true
  have hAXP : E ((X * A - A * X) * P₀) ≤ 208 * δ + 12 * η := by
    have hs := conjugation_right_projection_switch (F .a .controlX) P₀ P₁ hPSum false φ
    change E (F .a .controlX * P₀) ≤ (E (F .a .controlX) + E (F .a .controlX * (P₀-P₁))) / 2 at hs
    rw [hPSub] at hs
    change E ((X * A - A * X) * P₀) ≤ _
    rw [show X * A - A * X = -(F .a .controlX) by change _ = -(A * X - X * A); abel, Matrix.neg_mul, hNeg]
    linarith only [hs, hAX, hCommInsert .a .controlX .controlZ]
  have hBXP : E ((X * B' - B' * X) * P₁) ≤ 208 * δ + 12 * η := by
    have hs := conjugation_right_projection_switch (F .b .controlX) P₀ P₁ hPSum true φ
    change E (F .b .controlX * P₁) ≤ (E (F .b .controlX) + E (F .b .controlX * (P₀-P₁))) / 2 at hs
    rw [hPSub] at hs
    change E ((X * B' - B' * X) * P₁) ≤ _
    rw [show X * B' - B' * X = -(F .b .controlX) by change _ = -(B' * X - X * B'); abel, Matrix.neg_mul, hNeg]
    linarith only [hs, hBX, hCommInsert .b .controlX .controlZ]
  have hExpanded : E (conjugation_expansion_error U C A B' R X P₀ P₁) ≤ 179200 * δ + 43316 * η := by
    have hs := conjugation_expansion_weight_by_clauses U C A B' R X P₀ P₁ (hIso .a) (hIso .b) (hIso .r) (hIso .controlX)
      hP₀ hP₁ hP₀₂ hP₁₂ hPSum φ
    dsimp only at hs
    rw [hPSub] at hs
    change E (conjugation_expansion_error U C A B' R X P₀ P₁) ≤ 14 * (E (prod * C) + E ctrl + E (ctrl * U) +
      2 * E prod + E ((X * A - A * X) * P₀) + E ((X * B' - B' * X) * P₁) + E (X * Z + Z * X) / 2 +
      (E (F .a .controlZ * X) + E (F .r .controlZ * (A * X)) + E (F .b .controlZ * X) +
        E (F .r .controlZ * (B' * X)) + E (F .a .controlZ * (R * X)) + E (F .b .controlZ * (R * X))) / 4) at hs
    linarith only [hs, hProdC, hCtrl, hCtrlU, hProd, hAXP, hBXP, hXZ, hAZ, hBZ, hRZ,
      hCommInsert .a .controlZ .controlX, hCommInsert .b .controlZ .controlX,
      hCommInsert₂ .r .controlZ .a .controlX, hCommInsert₂ .r .controlZ .b .controlX,
      hCommInsert₂ .a .controlZ .r .controlX, hCommInsert₂ .b .controlZ .r .controlX]
  have hSwitched := projectedConjugation_switch_of_score S κ L bits first B prep decode ε η hChsh hScore hComb
    wire hPos q hFit relation a b
  have hProj := conjugation_projected_family_bound U C A B' R X P₀ P₁ φ (128 * δ + 4 * η)
    (179200 * δ + 43316 * η) (128 * δ + 48 * η) hUC hExpanded (hSwitched none .controlX).2
  have hComm₀ : E ((R * P₀ - P₀ * R) * (R * A - B' * R)) ≤ 608 * δ + 52 * η := by
    have hs := conjugation_missing_block_commutation_bound R (R * A) (B' * R) P₀ P₁ hPSum false φ
    dsimp only at hs
    rw [hPSub] at hs
    change E ((R * P₀ - P₀ * R) * (R * A - B' * R)) ≤
      (E (F .r .controlZ * (R * A)) + E (F .r .controlZ * (B' * R))) / 2 at hs
    linarith only [hs, hRZ, hCommInsert₂ .r .controlZ .r .a, hCommInsert₂ .r .controlZ .b .r]
  have hComm₁ : E ((R * P₁ - P₁ * R) * (A * R - R * B')) ≤ 608 * δ + 52 * η := by
    have hs := conjugation_missing_block_commutation_bound R (A * R) (R * B') P₀ P₁ hPSum true φ
    dsimp only at hs
    rw [hPSub] at hs
    change E ((R * P₁ - P₁ * R) * (A * R - R * B')) ≤
      (E (F .r .controlZ * (A * R)) + E (F .r .controlZ * (R * B'))) / 2 at hs
    linarith only [hs, hRZ, hCommInsert₂ .r .controlZ .a .r, hCommInsert₂ .r .controlZ .r .b]
  have hResult := conjugation_relations_from_projected_family A B' R P₀ P₁ (hAdj .r) (hSq .r) hP₀ hP₁ hP₀₂ hP₁₂ hPSum φ
    (4 * (128 * δ + 4 * η) + 4 * (179200 * δ + 43316 * η) + (128 * δ + 48 * η))
    (128 * δ + 48 * η) (128 * δ + 48 * η) (608 * δ + 52 * η) (608 * δ + 52 * η)
    hProj (hSwitched (some false) .r).1 (hSwitched (some true) .r).1 hComm₀ hComm₁
  constructor
  · change E (R * A - B' * R) ≤ _
    have h := hResult.1
    change E (R * A - B' * R) ≤ _ at h
    linarith only [h]
  · change E (A * R - R * B') ≤ _
    have h := hResult.2
    change E (A * R - R * B') ≤ _ at h
    linarith only [h]

end QSampVerif.HNTest
