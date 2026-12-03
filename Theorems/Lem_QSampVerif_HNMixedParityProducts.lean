import Theorems.Lem_QSampVerif_HNMixedParitySoundness
import Theorems.Lem_QSampVerif_HNLargeParityProducts
import Theorems.Lem_QSampVerif_HNControlXSoundness

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

theorem mixedSmallLarge_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3) (a b : Qubits 9) :
    let axes := mixedFromBits X Y a
    let U := smallAnswerMatrix B (.small (.small (.parity (.mixed axes, b))))
    sourceQuestionError S κ L first prep q (U - mixedParityMatrix B axes b) ≤ 16 * sourceLocalLoss bits ε η + 4 * η := by
  let axes := mixedFromBits X Y a
  let T := smallLarge (.mixed axes) b
  let ℓ := Question.frameWidth 9
  let ψ := runLayered prep (zeroState n)
  let δ := sourceLocalLoss bits ε η
  have hPos : 0 < B.outW.length := by omega
  let m : List (Fin B.outW.length) := [⟨0, hPos⟩]
  let mask := reportMask (w := B.outW.length) b
  have hLoss (mode : Bool) : bornWeight ψ -
      ((wrapConsistency T mode false).questionSet ℓ decode).testScore S κ L first B ψ ≤ δ := by
    apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
    obtain ⟨coins, hi, ht⟩ := sourceTrial_conjugation_smallLarge_mixed (sampleSourceCoins 0 (fun i => i.elim0)) a b mode
    exact ⟨coins, by rw [hi]; decide, ht⟩
  have hSize : numInstr (B.nativeParityReflection T.first.code m) + numInstr (B.nativeParityReflection T.second.code mask) ≤
      largeParityGateBudget B := by
    have h₁ := smallAnswerWord_numInstr_le B T.first hPos
    have h₂ := mixedParityWord_numInstr_le B axes b
    change numInstr (B.nativeParityReflection T.first.code m) ≤ _ at h₁
    change numInstr (B.nativeParityReflection T.second.code mask) ≤ _ at h₂
    unfold largeParityGateBudget magicSquareGateBudget
    omega
  have h := sourceCrossConsistency_of_hiding S κ L first B prep decode T δ η (largeParityGateBudget B) q hFit
    (Nat.zero_le _) m mask
    (by rw [parityReport_head]; exact firstMarginal_reportBit_check T rfl)
    (fun u v h => by
      rw [parityReport_head, reportMask_parity_eq_dot b v hOut]
      exact smallLarge_report_check (.mixed axes) b u v h)
    (hLoss true) (hLoss false) hSize hHide
  rw [parityReport_head] at h
  exact h

def mixedParityIntersection (a b : Qubits 9) : Qubits 9 := fun i => b i && a i

def mixedParityDifference (a b : Qubits 9) : Qubits 9 := fun i => b i && !a i

/-- Splitting the literal mixed X/Y report on the selected X and Y
coordinates gives the two corresponding pure-basis parity operators. -/
theorem mixedXYParity_product_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (gates : ℕ) (hGates : largeParityGateBudget B + 4 * parityFactorBudget B ≤ gates)
    (hHide : SourceDifferenceHiding S κ L first prep gates η)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3) (a b : Qubits 9) :
    let axes := mixedFromBits X Y a
    let u := mixedParityDifference a b
    let v := mixedParityIntersection a b
    sourceQuestionError S κ L first prep q (mixedParityMatrix B axes b - pauliBasisMatrix B X u * pauliBasisMatrix B Y v) ≤
      160 * sourceLocalLoss bits ε η + 48 * η := by
  let axes := mixedFromBits X Y a
  let u := mixedParityDifference a b
  let v := mixedParityIntersection a b
  let M := mixedParityMatrix B axes
  let U := pauliBasisMatrix B X u
  let V := pauliBasisMatrix B Y v
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  have hu (i : Fin 9) (hi : u i = true) : axes i = X := by
    change (b i && !a i) = true at hi
    cases ha : a i <;> simp_all [axes, mixedFromBits]
  have hv (i : Fin 9) (hi : v i = true) : axes i = Y := by
    change (b i && a i) = true at hi
    cases ha : a i <;> simp_all [axes, mixedFromBits]
  have hMask : (fun i => xor (u i) (v i)) = b := by
    funext i
    change xor (b i && !a i) (b i && a i) = b i
    cases a i <;> cases b i <;> rfl
  have hLarge : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η := hHide.mono (by omega)
  have hX : E (U - M u) ≤ 16 * δ + 4 * η :=
    mixedParity_error_of_score S κ L bits first B prep decode ε η hChsh hScore hLarge hOut q hFit X axes u hu
  have hY : E (V - M v) ≤ 16 * δ + 4 * η :=
    mixedParity_error_of_score S κ L bits first B prep decode ε η hChsh hScore hLarge hOut q hFit Y axes v hv
  have hInsert : E ((U - M u) * V) ≤ 2 * E (U - M u) + 32 * δ + 12 * η := by
    have hSize : numInstr (pauliBasisWord B X u) + numInstr (mixedParityWord B axes u) +
        2 * numInstr (pauliBasisWord B Y v) ≤ gates := by
      have h₁ : numInstr (pauliBasisWord B X u) ≤ parityFactorBudget B := pauliBasisWord_numInstr_le _ _ _
      have h₂ : numInstr (mixedParityWord B axes u) ≤ parityFactorBudget B := mixedParityWord_numInstr_le _ _ _
      have h₃ : numInstr (pauliBasisWord B Y v) ≤ parityFactorBudget B := pauliBasisWord_numInstr_le _ _ _
      omega
    exact largeParity_insert_of_score S κ L bits first B prep decode ε η hChsh hScore gates hHide hOut q hFit false 1 v
      (pauliBasisWord B X u) (mixedParityWord B axes u) (U - M u)
      (fun z => by rw [pauliBasisWord_run, mixedParityWord_run, Matrix.sub_mulVec]) hSize
  have hIso : (M u)ᴴ * M u = 1 := mixedParityMatrix_isometry _ _ _
  have hMul : M u * M v = M b := (mixedParityMatrix_xor B axes u v).trans (congrArg M hMask)
  have he : M b - U * V = -(((U - M u) * V) + M u * (V - M v)) := by rw [← hMul]; noncomm_ring
  have h : E (((U - M u) * V) + M u * (V - M v)) ≤ 2 * E ((U - M u) * V) + 2 * E (M u * (V - M v)) :=
    sourceQuestionError_add_le S κ L first prep q ((U - M u) * V) (M u * (V - M v))
  have hLeft : E (M u * (V - M v)) = E (V - M v) := sourceQuestionError_left_iso _ _ _ _ _ _ _ _ hIso
  rw [hLeft] at h
  have hNeg (D : Matrix (Qubits n) (Qubits n) ℂ) : E (-D) = E D := by
    simpa only [answerSign, if_true, neg_one_smul] using sourceQuestionError_sign S κ L first prep q D true
  change E (M b - U * V) ≤ _
  rw [he, hNeg]
  linarith only [h, hInsert, hX, hY]

end QSampVerif.HNTest
