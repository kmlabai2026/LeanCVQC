import Theorems.Lem_QSampVerif_HNLargeParitySoundness
import Theorems.Lem_QSampVerif_CompiledRSPRigidity

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

abbrev ParityFactor := Axis × Qubits 9

/-- Multiply the actual large-response matrices in the specified order. -/
noncomputable def largeParityProduct {n : ℕ} (B : RoundStep n) :
    List ParityFactor → Matrix (Qubits n) (Qubits n) ℂ
  | [] => 1
  | (W, a) :: xs => pauliBasisMatrix B W a * largeParityProduct B xs

/-- Chronological native word for a product of large-response matrices. -/
def largeParityProductWord {n : ℕ} (B : RoundStep n) : List ParityFactor → Layered n
  | [] => []
  | (W, a) :: xs => largeParityProductWord B xs ++ pauliBasisWord B W a

theorem largeParityProductWord_run {n : ℕ} (B : RoundStep n) (xs : List ParityFactor) (ψ : QState n) :
    runLayered (largeParityProductWord B xs) ψ = largeParityProduct B xs *ᵥ ψ := by
  induction xs with
  | nil => simp [largeParityProductWord, runLayered, largeParityProduct]
  | cons x xs ih =>
    rcases x with ⟨W, a⟩
    simp only [largeParityProductWord, show ∀ u v : Layered n, runLayered (u ++ v) ψ = runLayered v (runLayered u ψ)
      from fun _ _ => List.foldl_append, ih, pauliBasisWord_run, Matrix.mulVec_mulVec, largeParityProduct]

def parityFactorBudget {n : ℕ} (B : RoundStep n) : ℕ :=
  8 * (n + numInstr B.circ) + 2 * B.outW.length

theorem largeParityProductWord_numInstr_le {n : ℕ} (B : RoundStep n) (xs : List ParityFactor) :
    numInstr (largeParityProductWord B xs) ≤ xs.length * parityFactorBudget B := by
  induction xs with
  | nil => simp [largeParityProductWord, numInstr]
  | cons x xs ih =>
    rcases x with ⟨W, a⟩
    have h : numInstr (pauliBasisWord B W a) ≤ parityFactorBudget B := pauliBasisWord_numInstr_le _ _ _
    simp only [largeParityProductWord, List.length_cons, Nat.succ_mul,
      show ∀ u v : Layered n, numInstr (u ++ v) = numInstr u + numInstr v from by simp [numInstr]]
    omega

/-- Right insertion of the actual large-report reflection uses the matching
pure-basis marginal of the original sampled test. -/
theorem largeParity_insert_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (gates : ℕ) (hHide : SourceDifferenceHiding S κ L first prep gates η)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (group : Bool) (i : Fin 3) (a : Qubits 9)
    (u v : Layered n) (D : Matrix (Qubits n) (Qubits n) ℂ)
    (hD : ∀ ψ, runLayered u ψ - runLayered v ψ = D *ᵥ ψ)
    (hSize : numInstr u + numInstr v + 2 * numInstr (pauliBasisWord B (sourceAxes group i) a) ≤ gates) :
    let E := sourceQuestionError S κ L first prep q
    E (D * pauliBasisMatrix B (sourceAxes group i) a) ≤ 2 * E D + 32 * sourceLocalLoss bits ε η + 12 * η := by
  let W := sourceAxes group i
  let Q : Question 9 := .basis (.pure W)
  let T := wrapConsistency (smallLarge (.pure W) a) true true
  let ℓ := Question.frameWidth 9
  let ψ := runLayered prep (zeroState n)
  let δ := sourceLocalLoss bits ε η
  have hLoss : bornWeight ψ - (T.questionSet ℓ decode).testScore S κ L first B ψ ≤ δ := by
    apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
    obtain ⟨coins, hItem, hTrial⟩ :=
      sourceTrial_smallLarge (sampleSourceCoins 0 (fun j => j.elim0)) group i a true true
    exact ⟨coins, by rw [hItem]; decide, hTrial⟩
  let expected (record : CompiledCHSHRecord S κ L ℓ first.outW.length) :=
    dotBits (fun j => (decodedLabel S κ L ℓ record (Q.fixedCode ℓ) decode).getD j.val false) a
  have hm := (pureParity_marginal_loss S κ L first B prep decode W a hOut).trans hLoss
  exact sourceQuestionError_native_switching S κ L first B prep u v D hD
    q Q hFit (by change 0 ≤ 3; decide) Q.code (reportMask a) gates δ η expected hm hSize hHide

private theorem signedProductWord_run {n : ℕ} (B : RoundStep n) (wire : Fin n)
    (xs : List ParityFactor) (sign : Bool) (ψ : QState n) :
    runLayered (largeParityProductWord B xs ++ if sign then nativeNegation wire else []) ψ =
      (answerSign sign • largeParityProduct B xs) *ᵥ ψ := by
  rw [show ∀ u v : Layered n, runLayered (u ++ v) ψ = runLayered v (runLayered u ψ)
      from fun _ _ => List.foldl_append, largeParityProductWord_run, Matrix.smul_mulVec]
  cases sign
  · simp [answerSign, runLayered]
  · simp [answerSign, nativeNegation_run]

/-- A signed difference of native parity products admits two successive
right insertions without changing the underlying comparison circuit. -/
theorem largeParity_products_insert_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (gates : ℕ) (hHide : SourceDifferenceHiding S κ L first prep gates η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (xs ys : List ParityFactor) (sign : Bool) (group₁ group₂ : Bool) (i₁ i₂ : Fin 3)
    (a₁ a₂ : Qubits 9) (hSize : (xs.length + ys.length + 4) * parityFactorBudget B + 6 ≤ gates) :
    let E := sourceQuestionError S κ L first prep q
    let D := largeParityProduct B xs - answerSign sign • largeParityProduct B ys
    let A := pauliBasisMatrix B (sourceAxes group₁ i₁) a₁
    let C := pauliBasisMatrix B (sourceAxes group₂ i₂) a₂
    let δ := sourceLocalLoss bits ε η
    E (D * A) ≤ 2 * E D + 32 * δ + 12 * η ∧
      E (D * A * C) ≤ 4 * E D + 96 * δ + 36 * η := by
  let E := sourceQuestionError S κ L first prep q
  let D := largeParityProduct B xs - answerSign sign • largeParityProduct B ys
  let A := pauliBasisMatrix B (sourceAxes group₁ i₁) a₁
  let C := pauliBasisMatrix B (sourceAxes group₂ i₂) a₂
  let δ := sourceLocalLoss bits ε η
  let u := largeParityProductWord B xs
  let v := largeParityProductWord B ys ++ if sign then nativeNegation wire else []
  let w := pauliBasisWord B (sourceAxes group₁ i₁) a₁
  let w' := pauliBasisWord B (sourceAxes group₂ i₂) a₂
  have hD (ψ : QState n) : runLayered u ψ - runLayered v ψ = D *ᵥ ψ := by
    simp only [u, v, D, largeParityProductWord_run, signedProductWord_run, Matrix.sub_mulVec]
  have hApp (p r : Layered n) (ψ : QState n) :
      runLayered (p ++ r) ψ = runLayered r (runLayered p ψ) := List.foldl_append
  have hDA (ψ : QState n) : runLayered (w ++ u) ψ - runLayered (w ++ v) ψ = (D * A) *ᵥ ψ := by
    simp only [hApp, w, pauliBasisWord_run, hD, Matrix.mulVec_mulVec, A]
  have hu : numInstr u ≤ xs.length * parityFactorBudget B := largeParityProductWord_numInstr_le _ _
  have hv : numInstr v ≤ ys.length * parityFactorBudget B + 6 := by
    have hn : numInstr (if sign then nativeNegation wire else []) ≤ 6 := by
      cases sign <;> simp [numInstr, nativeNegation]
    have hy := largeParityProductWord_numInstr_le B ys
    simp only [v, show ∀ a b : Layered n, numInstr (a ++ b) = numInstr a + numInstr b from by simp [numInstr]]
    omega
  have hw : numInstr w ≤ parityFactorBudget B := pauliBasisWord_numInstr_le _ _ _
  have hw' : numInstr w' ≤ parityFactorBudget B := pauliBasisWord_numInstr_le _ _ _
  have hSize₁ : numInstr u + numInstr v + 2 * numInstr w ≤ gates := by
    simp only [Nat.add_mul] at hSize
    omega
  have hSize₂ : numInstr (w ++ u) + numInstr (w ++ v) + 2 * numInstr w' ≤ gates := by
    simp only [Nat.add_mul] at hSize
    simp only [show ∀ a b : Layered n, numInstr (a ++ b) = numInstr a + numInstr b from by simp [numInstr]]
    omega
  have h₁ : E (D * A) ≤ 2 * E D + 32 * δ + 12 * η :=
    largeParity_insert_of_score S κ L bits first B prep decode ε η hChsh hScore gates hHide hOut q hFit
      group₁ i₁ a₁ u v D hD hSize₁
  have h₂ : E (D * A * C) ≤ 2 * E (D * A) + 32 * δ + 12 * η :=
    largeParity_insert_of_score S κ L bits first B prep decode ε η hChsh hScore gates hHide hOut q hFit
      group₂ i₂ a₂ (w ++ u) (w ++ v) (D * A) hDA hSize₂
  exact ⟨h₁, by linarith⟩

theorem sourceQuestionError_add_three_le {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (prep : Layered n) (q : Question 9) (U V W : Matrix (Qubits n) (Qubits n) ℂ) :
    let E := sourceQuestionError S κ L first prep q
    E (U + V + W) ≤ 4 * (E U + E V + E W) := by
  dsimp only
  unfold sourceQuestionError
  simp only [Matrix.add_mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => bornWeight_add_three_le _ _ _

end QSampVerif.HNTest
