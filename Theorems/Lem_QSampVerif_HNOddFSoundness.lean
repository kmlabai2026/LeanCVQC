import Theorems.Lem_QSampVerif_HNOddYSoundness
import Theorems.Lem_QSampVerif_HNPhaseTransfer

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- The product of F generators on the selected coordinates has normal
form `ω^|a| G(a) Z(a)` in the extended Pauli group. -/
def _root_.QSampVerif.ExtendedPauli.fWord {k : ℕ} (a : Qubits k) : ExtendedPauli k :=
  ⟨(hammingWeight a : ZMod 4), fun i => ⟨false, a i, a i⟩⟩

theorem compiledPauliMatrix_fWord {n : ℕ} (B : RoundStep n) (j : Fin 9) (a : Qubits 9) :
    compiledPauliMatrix B j (ExtendedPauli.fWord a) =
      answerSign (productSign a) • ((if dotBits a a then pauliPhaseOperator B j else 1) *
        pauliBasisMatrix B G a * pauliBasisMatrix B Z a) := by
  obtain ⟨hLow, hHigh⟩ := weight_phase_bits a
  simp only [compiledPauliMatrix, pauliPhasePower, pauliNormalMatrix, ExtendedPauli.fWord, hLow, hHigh,
    pauliBasisMatrix_zero, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]

/-- With the alternate phase, the exact two-term odd F identity uses the
signed Z/G interchange and the even GZ/F relation. -/
theorem alternateOddF_normalForm_expansion {n : ℕ} (B : RoundStep n) (j : Fin 9) (a : Qubits 9)
    (hOdd : dotBits a a = true) :
    let e := coordinateMask j
    let b := flipCoordinate a j
    let g := pauliBasisMatrix B G
    let f := pauliBasisMatrix B F
    let z := pauliBasisMatrix B Z
    let s := answerSign (productSign a)
    let t := answerSign (productSign b)
    let c := answerSign (dotBits e b)
    s • (alternatePhaseMaskMatrix B e * g a * z a) - f a =
      f e * (s • ((z e * g b - c • (g b * z e)) * z a) + t • (g b * z b - t • f b)) := by
  dsimp only
  change answerSign (productSign a) •
    (pauliBasisMatrix B F (coordinateMask j) * pauliBasisMatrix B Z (coordinateMask j) *
      pauliBasisMatrix B G (coordinateMask j) * pauliBasisMatrix B G a * pauliBasisMatrix B Z a) -
        pauliBasisMatrix B F a = _
  have hs : answerSign (productSign (flipCoordinate a j)) =
      answerSign (productSign a) * answerSign (dotBits (coordinateMask j) (flipCoordinate a j)) := by
    rw [productSign_flipCoordinate_of_odd a j hOdd, answerSign_xor]
  have ht : answerSign (productSign (flipCoordinate a j)) *
      answerSign (productSign (flipCoordinate a j)) = 1 := by
    cases productSign (flipCoordinate a j) <;> simp [answerSign]
  have hf : pauliBasisMatrix B F a =
      pauliBasisMatrix B F (coordinateMask j) * pauliBasisMatrix B F (flipCoordinate a j) := by
    rw [pauliBasisMatrix_anchor_flip]
    congr 1
    funext i
    unfold flipCoordinate
    cases a i <;> cases coordinateMask j i <;> rfl
  conv_lhs => rw [hf]
  simp only [Matrix.mul_assoc, pauliBasisMatrix_anchor_flip, Matrix.sub_mul, Matrix.mul_add,
    Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, ← hs, ht, one_smul]
  abel

theorem alternateOddF_normalForm_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (phaseTransferGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (a : Qubits 9) (hOdd : dotBits a a = true) :
    sourceQuestionError S κ L first prep q
      (answerSign (productSign a) • (alternatePhaseMaskMatrix B (coordinateMask j) *
        pauliBasisMatrix B G a * pauliBasisMatrix B Z a) - pauliBasisMatrix B F a) ≤
      169888 * sourceLocalLoss bits ε η + 23712 * η := by
  let e := coordinateMask j
  let b := flipCoordinate a j
  let g := pauliBasisMatrix (k := 9) B G
  let f := pauliBasisMatrix (k := 9) B F
  let z := pauliBasisMatrix (k := 9) B Z
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let D := z e * g b - answerSign (dotBits e b) • (g b * z e)
  let V := g b * z b - answerSign (productSign b) • f b
  have hD : E D ≤ 42432 * δ + 5920 * η :=
    largeParity_relation_error S κ L bits first B prep decode ε η hη hChsh hScore
      (hHide.mono (largeParityGateBudget_le_transfer B hOut)) wire hOut q hFit true 0 2 (by decide) e b
  have hV : E V ≤ 48 * δ + 4 * η :=
    evenProduct_error_of_score S κ L bits first B prep decode ε η hChsh hScore
      (hHide.mono (largeParityGateBudget_le_transfer B hOut)) wire hOut q hFit true b (flipCoordinate_even_of_odd a j hOdd)
  have hIns : E (D * z a) ≤ 2 * E D + 32 * δ + 12 * η :=
    largeParity_product_insert_of_score S κ L bits first B prep decode ε η hChsh hScore
      (hHide.mono (phaseGateBudget_le_transfer B)) wire hOut q hFit Z G e b a (dotBits e b) true 0
  have hAdd := sourceQuestionError_add_le S κ L first prep q
    (answerSign (productSign a) • (D * z a)) (answerSign (productSign b) • V)
  dsimp only at hAdd
  rw [sourceQuestionError_sign, sourceQuestionError_sign] at hAdd
  rw [alternateOddF_normalForm_expansion B j a hOdd,
    sourceQuestionError_left_iso S κ L first prep q _ _ (pauliBasisMatrix_isometry B F e)]
  change E (answerSign (productSign a) • (D * z a) + answerSign (productSign b) • V) ≤ _
  change E (answerSign (productSign a) • (D * z a) + answerSign (productSign b) • V) ≤
    2 * E (D * z a) + 2 * E V at hAdd
  linarith

/-- Lemma 4.18 for the actual compiled F word. The only additional source
defect is the mixed YX/FG comparison at the fixed anchor mask. -/
theorem compiledPauliMatrix_fWord_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (phaseTransferGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (a : Qubits 9) :
    let e := coordinateMask j
    let E := sourceQuestionError S κ L first prep q
    let D := pauliBasisMatrix B Y e * pauliBasisMatrix B X e - pauliBasisMatrix B F e * pauliBasisMatrix B G e
    E (compiledPauliMatrix B j (ExtendedPauli.fWord a) - pauliBasisMatrix B F a) ≤
      64 * E D + 3056640 * sourceLocalLoss bits ε η + 426760 * η := by
  let e := coordinateMask j
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let D := pauliBasisMatrix B Y e * pauliBasisMatrix B X e - pauliBasisMatrix B F e * pauliBasisMatrix B G e
  let T := phaseMaskMatrix B e - alternatePhaseMaskMatrix B e
  let g := pauliBasisMatrix B G a
  let z := pauliBasisMatrix B Z a
  let f := pauliBasisMatrix B F a
  let s := answerSign (productSign a)
  change E (compiledPauliMatrix B j (ExtendedPauli.fWord a) - f) ≤ 64 * E D + 3056640 * δ + 426760 * η
  rw [compiledPauliMatrix_fWord]
  cases h : dotBits a a
  · let M := g * z - s • f
    have hM : E M ≤ 48 * δ + 4 * η :=
      evenProduct_error_of_score S κ L bits first B prep decode ε η hChsh hScore
        (hHide.mono (largeParityGateBudget_le_transfer B hOut)) wire hOut q hFit true a h
    have hEq : s • (g * z) - f = s • M := by
      dsimp only [s, M]
      rw [smul_sub, smul_smul]
      cases productSign a <;> simp [answerSign]
    simp only [Bool.false_eq_true, if_false, Matrix.one_mul]
    change E (s • (g * z) - f) ≤ _
    rw [hEq, show E (s • M) = E M from sourceQuestionError_sign S κ L first prep q M (productSign a)]
    have hδ : 0 ≤ δ := by dsimp [δ, sourceLocalLoss]; positivity
    have hD : 0 ≤ E D := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · simp only [if_true]
    let A := s • (alternatePhaseMaskMatrix B e * g * z) - f
    have hEq : s • (pauliPhaseOperator B j * g * z) - f = s • (T * g * z) + A := by
      rw [← phaseMaskMatrix_coordinate]
      simp only [T, A, Matrix.sub_mul, smul_sub]
      abel
    have hT : E T ≤ 8 * E D + 339584 * δ + 47408 * η :=
      phaseTransfer_error_of_score S κ L bits first B prep decode ε η hη hChsh hScore hHide wire hOut q hFit e
    have hIns : E (T * g * z) ≤ 4 * E T + 96 * δ + 36 * η :=
      (phaseTransfer_insert_of_score S κ L bits first B prep decode ε η hChsh hScore hHide wire hOut q hFit
        e a a true true 2 0).2
    have hA : E A ≤ 169888 * δ + 23712 * η :=
      alternateOddF_normalForm_error_of_score S κ L bits first B prep decode ε η hη hChsh hScore
        hHide wire hOut q hFit j a h
    have hSum := sourceQuestionError_add_le S κ L first prep q (s • (T * g * z)) A
    dsimp only [s] at hSum
    rw [sourceQuestionError_sign] at hSum
    change E (s • (pauliPhaseOperator B j * g * z) - f) ≤ _
    rw [hEq]
    change E (s • (T * g * z) + A) ≤ 2 * E (T * g * z) + 2 * E A at hSum
    linarith

/-- The F estimate is uniform over all probability weights on masks. -/
theorem compiledPauliMatrix_fWord_average_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (phaseTransferGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (μ : Qubits 9 → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hNorm : ∑ a, μ a = 1) :
    let e := coordinateMask j
    let E := sourceQuestionError S κ L first prep q
    let D := pauliBasisMatrix B Y e * pauliBasisMatrix B X e - pauliBasisMatrix B F e * pauliBasisMatrix B G e
    (∑ a, μ a * E (compiledPauliMatrix B j (ExtendedPauli.fWord a) - pauliBasisMatrix B F a)) ≤
      64 * E D + 3056640 * sourceLocalLoss bits ε η + 426760 * η := by
  dsimp only
  let e := coordinateMask j
  let E := sourceQuestionError S κ L first prep q
  let D := pauliBasisMatrix B Y e * pauliBasisMatrix B X e - pauliBasisMatrix B F e * pauliBasisMatrix B G e
  let C := 64 * E D + 3056640 * sourceLocalLoss bits ε η + 426760 * η
  calc
    _ ≤ ∑ a, μ a * C := by
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left (compiledPauliMatrix_fWord_error_of_score
        S κ L bits first B prep decode ε η hε hη hChsh hScore hHide wire hOut q hFit j a) (hμ a)
    _ = _ := by rw [← Finset.sum_mul, hNorm, one_mul]

end QSampVerif.HNTest
