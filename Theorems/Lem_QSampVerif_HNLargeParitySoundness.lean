import Theorems.Lem_QSampVerif_HNSourceSwitching

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def largeParityGateBudget {n : ℕ} (B : RoundStep n) : ℕ :=
  magicSquareGateBudget B + 6 * B.outW.length

theorem smallLarge_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (sourceParityGateBudget B) η)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (group : Bool) (i : Fin 3) (a : Qubits 9) :
    let W := sourceAxes group i
    let U := smallAnswerMatrix B (.small (.small (.parity (.pure W, a))))
    sourceQuestionError S κ L first prep q (U - pauliBasisMatrix B W a) ≤ 16 * sourceLocalLoss bits ε η + 4 * η := by
  apply smallLarge_error_of_hiding S κ L first B prep decode (sourceLocalLoss bits ε η) η hOut q hFit (sourceAxes group i) a _ hHide
  intro mode
  apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
  obtain ⟨c, hc, he⟩ := sourceTrial_smallLarge (sampleSourceCoins 0 (fun x => x.elim0)) group i a mode false
  exact ⟨c, by rw [hc]; decide, he⟩

theorem smallLarge_error_insert_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (group : Bool) (i j : Fin 3) (a b : Qubits 9) :
    let W := sourceAxes group i
    let V := sourceAxes group j
    let U := smallAnswerMatrix B (.small (.small (.parity (.pure W, a))))
    sourceQuestionError S κ L first prep q ((U - pauliBasisMatrix B W a) * pauliBasisMatrix B V b) ≤
      64 * sourceLocalLoss bits ε η + 20 * η := by
  let W := sourceAxes group i
  let V := sourceAxes group j
  let δ := sourceLocalLoss bits ε η
  let P : Question 9 := .small (.small (.parity (.pure W, a)))
  let Q : Question 9 := .basis (.pure V)
  let T := wrapConsistency (smallLarge (.pure V) b) true true
  let ℓ := Question.frameWidth 9
  let ψ := runLayered prep (zeroState n)
  let matchBit (r : CompiledCHSHRecord S κ L ℓ first.outW.length) :=
    dotBits (fun k => (decodedLabel S κ L ℓ r (Q.fixedCode ℓ) decode).getD k.val false) b
  have hp : 0 < B.outW.length := by omega
  let u := smallAnswerWord B P hp
  let v := pauliBasisWord B W a
  let w := pauliBasisWord B V b
  let d := smallAnswerMatrix B P - pauliBasisMatrix B W a
  have hd (z : QState n) : runLayered u z - runLayered v z = d *ᵥ z := by
    rw [show runLayered u z = smallAnswerMatrix B P *ᵥ z from smallAnswerWord_run _ _ _ _,
      show runLayered v z = pauliBasisMatrix B W a *ᵥ z from pauliBasisWord_run _ _ _ _, Matrix.sub_mulVec]
  have hu : numInstr u ≤ 8 * (n + numInstr B.circ) + 2 := smallAnswerWord_numInstr_le _ _ _
  have hv : numInstr v ≤ 8 * (n + numInstr B.circ) + 2 * B.outW.length := pauliBasisWord_numInstr_le _ _ _
  have hw : numInstr w ≤ 8 * (n + numInstr B.circ) + 2 * B.outW.length := pauliBasisWord_numInstr_le _ _ _
  have hSize : numInstr u + numInstr v + 2 * numInstr w ≤ largeParityGateBudget B := by
    unfold largeParityGateBudget magicSquareGateBudget
    omega
  have hLoss : bornWeight ψ - (T.questionSet ℓ decode).testScore S κ L first B ψ ≤ δ := by
    apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
    obtain ⟨c, hc, he⟩ := sourceTrial_smallLarge (sampleSourceCoins 0 (fun x => x.elim0)) group j b true true
    exact ⟨c, by rw [hc]; decide, he⟩
  have hm := (pureParity_marginal_loss S κ L first B prep decode V b hOut).trans hLoss
  have h := sourceQuestionError_native_switching S κ L first B prep u v d hd q Q hFit (by change 0 ≤ 3; decide)
    Q.code (reportMask b) (largeParityGateBudget B) δ η matchBit hm hSize hHide
  have hBudget : sourceParityGateBudget B ≤ largeParityGateBudget B := by
    unfold sourceParityGateBudget largeParityGateBudget
    omega
  have hPlain := smallLarge_error_of_score S κ L bits first B prep decode ε η hChsh hScore (hHide.mono hBudget)
    hOut q hFit group i a
  change sourceQuestionError S κ L first prep q d ≤ _ at hPlain
  change sourceQuestionError S κ L first prep q (d * pauliBasisMatrix B V b) ≤
    2 * sourceQuestionError S κ L first prep q d + 32 * δ + 12 * η at h
  change sourceQuestionError S κ L first prep q (d * pauliBasisMatrix B V b) ≤ _
  linarith

private theorem sourceQuestionError_add_le {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (prep : Layered n) (q : Question 9) (U V : Matrix (Qubits n) (Qubits n) ℂ) :
    let E := sourceQuestionError S κ L first prep q
    E (U + V) ≤ 2 * E U + 2 * E V := by
  dsimp only
  unfold sourceQuestionError
  simp only [Matrix.add_mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => bornWeight_add_le _ _

private theorem sourceQuestionError_left_iso {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (prep : Layered n) (q : Question 9) (U V : Matrix (Qubits n) (Qubits n) ℂ) (hU : Uᴴ * U = 1) :
    sourceQuestionError S κ L first prep q (U * V) = sourceQuestionError S κ L first prep q V := by
  simp only [sourceQuestionError, ← Matrix.mulVec_mulVec, bornWeight_isometry U hU]

private theorem sourceQuestionError_sign {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (prep : Layered n) (q : Question 9) (U : Matrix (Qubits n) (Qubits n) ℂ) (b : Bool) :
    sourceQuestionError S κ L first prep q (answerSign b • U) = sourceQuestionError S κ L first prep q U := by
  simp only [sourceQuestionError, Matrix.smul_mulVec, bornWeight_answerSign]

/-- For either of the source triples, every pair of actual full-report parity
observables satisfies the signed commutation relation on every source question. -/
theorem largeParity_relation_error {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (group : Bool) (i j : Fin 3) (h : j ≠ i) (a b : Qubits 9) :
    let U := pauliBasisMatrix B (sourceAxes group i) a
    let V := pauliBasisMatrix B (sourceAxes group j) b
    sourceQuestionError S κ L first prep q (U * V - answerSign (dotBits a b) • (V * U)) ≤
      42432 * sourceLocalLoss bits ε η + 5920 * η := by
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let p := dotBits a b
  let W := sourceAxes group i
  let W' := sourceAxes group j
  let U := pauliBasisMatrix B W a
  let V := pauliBasisMatrix B W' b
  let A := smallAnswerMatrix B (.small (.small (.parity (.pure W, a))))
  let D := smallAnswerMatrix B (.small (.small (.parity (.pure W', b))))
  let e₁ := (U - A) * V
  let e₂ := A * (V - D)
  let e₃ := A * D - answerSign p • (D * A)
  let e₄ := answerSign p • (D * (A - U))
  let e₅ := answerSign p • ((D - V) * U)
  have hPos : 0 < B.outW.length := by omega
  have hBudget : sourceParityGateBudget B ≤ largeParityGateBudget B := by
    unfold sourceParityGateBudget largeParityGateBudget
    omega
  have hBudget' : magicSquareGateBudget B ≤ largeParityGateBudget B := by unfold largeParityGateBudget; omega
  have hAU := smallLarge_error_of_score S κ L bits first B prep decode ε η hChsh hScore (hHide.mono hBudget)
    hOut q hFit group i a
  have hDV := smallLarge_error_of_score S κ L bits first B prep decode ε η hChsh hScore (hHide.mono hBudget)
    hOut q hFit group j b
  have hAUV := smallLarge_error_insert_of_score S κ L bits first B prep decode ε η hChsh hScore hHide
    hOut q hFit group i j a b
  have hDVU := smallLarge_error_insert_of_score S κ L bits first B prep decode ε η hChsh hScore hHide
    hOut q hFit group j i b a
  have hSmall := smallParity_relation_error S κ L bits first B prep decode ε η hη hChsh hScore (hHide.mono hBudget')
    wire hPos q hFit group i j h a b
  have hNeg (T : Matrix (Qubits n) (Qubits n) ℂ) : E (-T) = E T := by
    simpa only [answerSign, if_true, neg_one_smul] using (sourceQuestionError_sign S κ L first prep q T true)
  have hSign (T : Matrix (Qubits n) (Qubits n) ℂ) : E (answerSign p • T) = E T :=
    sourceQuestionError_sign S κ L first prep q T p
  have hLeft (J K : Matrix (Qubits n) (Qubits n) ℂ) (hJ : Jᴴ * J = 1) : E (J * K) = E K :=
    sourceQuestionError_left_iso S κ L first prep q J K hJ
  have hIsoA : Aᴴ * A = 1 := smallAnswerMatrix_isometry _ _
  have hIsoD : Dᴴ * D = 1 := smallAnswerMatrix_isometry _ _
  have h₁ : E e₁ ≤ 64 * δ + 20 * η := by
    change E ((U - A) * V) ≤ _
    rw [← neg_sub A U, Matrix.neg_mul, hNeg]
    exact hAUV
  have h₂ : E e₂ ≤ 16 * δ + 4 * η := by
    change E (A * (V - D)) ≤ _
    rw [hLeft A _ hIsoA, ← neg_sub D V, hNeg]
    exact hDV
  have h₃ : E e₃ ≤ 5184 * δ + 704 * η := hSmall
  have h₄ : E e₄ ≤ 16 * δ + 4 * η := by
    change E (answerSign p • (D * (A - U))) ≤ _
    rw [hSign, hLeft D _ hIsoD]
    exact hAU
  have h₅ : E e₅ ≤ 64 * δ + 20 * η := by
    change E (answerSign p • ((D - V) * U)) ≤ _
    rw [hSign]
    exact hDVU
  have hEq : U * V - answerSign p • (V * U) = e₁ + e₂ + e₃ + (e₄ + e₅) := by
    simp only [e₁, e₂, e₃, e₄, e₅, Matrix.sub_mul, Matrix.mul_sub, smul_sub]
    abel
  have hAdd (J K : Matrix (Qubits n) (Qubits n) ℂ) : E (J + K) ≤ 2 * E J + 2 * E K :=
    sourceQuestionError_add_le S κ L first prep q J K
  have h₁₂ := hAdd e₁ e₂
  have h₁₂₃ := hAdd (e₁ + e₂) e₃
  have h₄₅ := hAdd e₄ e₅
  have hAll := hAdd (e₁ + e₂ + e₃) (e₄ + e₅)
  have hNonneg : 0 ≤ E e₃ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  change E (U * V - answerSign p • (V * U)) ≤ 42432 * δ + 5920 * η
  rw [hEq]
  linarith

end QSampVerif.HNTest
