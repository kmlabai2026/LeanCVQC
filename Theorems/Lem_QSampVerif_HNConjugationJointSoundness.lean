import Theorems.Lem_QSampVerif_HNConjugationSwitching
import Theorems.Lem_QSampVerif_HNConjugationJointEffects

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- The two native marginals of each joint control-Z question certify the
commutator of its separately measured observables on every source question. -/
theorem conjugationJointCommutator_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (relation : Fin 3) (a b : Qubits 9) (flag : Bool) :
    let p := sourceConjugationLabels relation a b
    let o : ConjugationObservable := if flag then .b else .a
    let A := smallAnswerMatrix B (o.question p)
    let Z := smallAnswerMatrix B (ConjugationObservable.controlZ.question p)
    sourceQuestionError S κ L first prep q (A * Z - Z * A) ≤ 640 * sourceLocalLoss bits ε η + 192 * η := by
  let p := sourceConjugationLabels relation a b
  let o : ConjugationObservable := if flag then .b else .a
  let obs (j : Bool) : ConjugationObservable := if j then .controlZ else o
  let U (j : Bool) := smallAnswerMatrix B ((obs j).question p)
  let msg := (conjugateCharacterization p.1 p.2.1 2 flag).second.code
  let read (j : Bool) (s : Str) := s.getD j.toNat false
  let V (j : Bool) := B.responseSign msg (read j)
  let δ := sourceLocalLoss bits ε η
  let E := sourceQuestionError S κ L first prep q
  have hOut' : 0 < B.outW.length := by omega
  let mask (j : Bool) : List (Fin B.outW.length) := [⟨j.toNat, by cases j <;> simp_all <;> omega⟩]
  have hRead (j : Bool) : parityReport ((mask j).map Fin.val) = read j := parityReport_single _
  let u (j : Bool) := smallAnswerWord B ((obs j).question p) hOut'
  let v (j : Bool) := B.nativeParityReflection msg (mask j)
  have hBare (j : Bool) : E (U j - V j) ≤ 16 * δ + 4 * η := by
    have h := conjugateMarginal_error_of_hiding S κ L first B prep decode δ η p.1 p.2.1 flag j hOut q hFit
      (fun mode => conjugateTrialLoss_of_score S κ L bits first B prep decode ε η hChsh hScore relation a b
        (conjugateMarginalSlot flag j) flag mode) hHide
    cases flag <;> cases j <;> exact h
  have hInserted (j : Bool) : E ((U j - V j) * U (!j)) ≤ 64 * δ + 20 * η := by
    have hRun (z : QState n) : runLayered (u j) z - runLayered (v j) z = (U j - V j) *ᵥ z := by
      have hU : runLayered (u j) z = U j *ᵥ z := smallAnswerWord_run _ _ _ _
      have hV : runLayered (v j) z = V j *ᵥ z := by
        change runLayered (B.nativeParityReflection msg (mask j)) z = _
        rw [B.nativeParityReflection_run, hRead]
      rw [hU, hV, Matrix.sub_mulVec]
    have hCap : numInstr (u j) + numInstr (v j) + 2 * numInstr (u (!j)) ≤ largeParityGateBudget B := by
      have hu (i : Bool) : numInstr (u i) ≤ 8 * (n + numInstr B.circ) + 2 := smallAnswerWord_numInstr_le _ _ _
      have ha := hu j
      have hz := hu (!j)
      have hv := B.nativeParityReflection_numInstr_le msg (mask j)
      rw [show (mask j).length = 1 from rfl] at hv
      change numInstr (v j) ≤ _ at hv
      unfold largeParityGateBudget magicSquareGateBudget
      omega
    have hs := conjugationDifference_insert_of_score S κ L bits first B prep decode ε η hChsh hScore hOut' q hFit
      relation a b (obs (!j)) (largeParityGateBudget B) (u j) (v j) (U j - V j) hRun hCap hHide
    change E ((U j - V j) * U (!j)) ≤ 2 * E (U j - V j) + 32 * δ + 12 * η at hs
    linarith only [hs, hBare j]
  have hVIso (j : Bool) : (V j)ᴴ * V j = 1 := by
    unfold V
    rw [B.responseSign_hermitian, B.responseSign_square]
  have hComm : V false * V true = V true * V false := by
    simp only [V, B.responseSign_mul_xor]
    congr 1
    funext raw
    exact Bool.xor_comm _ _
  let φ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9))
    (runLayered prep (zeroState n))
  have hb := conjugation_joint_marginals_commute (U false) (U true) (V false) (V true)
    (hVIso false) (hVIso true) hComm φ
  change E (U false * U true - U true * U false) ≤ 4 * (E ((U false - V false) * U true) +
    E (U true - V true) + E ((V true - U true) * U false) + E (V false - U false)) at hb
  have hNeg (M : Matrix (Qubits n) (Qubits n) ℂ) : E (-M) = E M := by
    simpa only [answerSign, if_true, neg_one_smul] using sourceQuestionError_sign S κ L first prep q M true
  rw [← neg_sub (U true) (V true), Matrix.neg_mul, hNeg, ← neg_sub (U false) (V false), hNeg] at hb
  have hXZ : E ((U false - V false) * U true) ≤ 64 * δ + 20 * η := hInserted false
  have hZX : E ((U true - V true) * U false) ≤ 64 * δ + 20 * η := hInserted true
  change E (U false * U true - U true * U false) ≤ _
  linarith only [hb, hXZ, hZX, hBare false, hBare true]

end QSampVerif.HNTest
