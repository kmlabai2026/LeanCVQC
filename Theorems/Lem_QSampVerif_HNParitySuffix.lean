import Theorems.Lem_QSampVerif_HNLargeParityProducts

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- A source triple, an axis index in that triple, and its parity mask. -/
abbrev TestedParity := Bool × Fin 3 × Qubits 9

def TestedParity.factor (p : TestedParity) : ParityFactor :=
  (sourceAxes p.1 p.2.1, p.2.2)

/-- Switching a native comparison through a finite sequence of tested
reflections. Each right multiplication uses the corresponding pure-basis
marginal of the sampled test. -/
theorem largeParity_suffix_insert_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (gates : ℕ) (hHide : SourceDifferenceHiding S κ L first prep gates η)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (xs : List TestedParity) (u v : Layered n) (D : Matrix (Qubits n) (Qubits n) ℂ)
    (hD : ∀ ψ, runLayered u ψ - runLayered v ψ = D *ᵥ ψ)
    (hSize : numInstr u + numInstr v + 2 * xs.length * parityFactorBudget B ≤ gates) :
    let E := sourceQuestionError S κ L first prep q
    let k : ℝ := (2 : ℝ)^xs.length
    let loss := 32 * sourceLocalLoss bits ε η + 12 * η
    E (D * largeParityProduct B (xs.map TestedParity.factor)) ≤ k * E D + (k - 1) * loss := by
  let E := sourceQuestionError S κ L first prep q
  let loss := 32 * sourceLocalLoss bits ε η + 12 * η
  induction xs generalizing u v D with
  | nil => simp [largeParityProduct]
  | cons p xs ih =>
    obtain ⟨group, i, a⟩ := p
    let w := pauliBasisWord B (sourceAxes group i) a
    let A := pauliBasisMatrix B (sourceAxes group i) a
    have hw : numInstr w ≤ parityFactorBudget B := pauliBasisWord_numInstr_le _ _ _
    have hc : numInstr u + numInstr v + 2 * xs.length * parityFactorBudget B +
        2 * parityFactorBudget B ≤ gates := by
      simpa only [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_assoc] using hSize
    have hFirst : E (D * A) ≤ 2 * E D + loss := by
      have h := largeParity_insert_of_score S κ L bits first B prep decode ε η hChsh hScore gates hHide hOut q hFit
        group i a u v D hD (by change numInstr u + numInstr v + 2 * numInstr w ≤ gates; omega)
      simpa only [A, E, loss, add_assoc] using h
    have hApp (p r : Layered n) (ψ : QState n) :
        runLayered (p ++ r) ψ = runLayered r (runLayered p ψ) := List.foldl_append
    have hFirstRun (ψ : QState n) : runLayered (w ++ u) ψ - runLayered (w ++ v) ψ = (D * A) *ᵥ ψ := by
      simp only [hApp, w, pauliBasisWord_run, hD, Matrix.mulVec_mulVec, A]
    have hRestSize : numInstr (w ++ u) + numInstr (w ++ v) + 2 * xs.length * parityFactorBudget B ≤ gates := by
      simp only [show ∀ a b : Layered n, numInstr (a ++ b) = numInstr a + numInstr b from by simp [numInstr]]
      omega
    have hRest := ih (w ++ u) (w ++ v) (D * A) hFirstRun hRestSize
    let k : ℝ := (2 : ℝ)^xs.length
    let V := largeParityProduct B (xs.map TestedParity.factor)
    change E ((D * A) * V) ≤ k * E (D * A) + (k - 1) * loss at hRest
    change E (D * (A * V)) ≤ _ * E D + (_ - 1) * loss
    rw [← Matrix.mul_assoc]
    calc
      _ ≤ k * E (D * A) + (k - 1) * loss := hRest
      _ ≤ k * (2 * E D + loss) + (k - 1) * loss :=
        add_le_add (mul_le_mul_of_nonneg_left hFirst (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)) le_rfl
      _ = _ := by simp only [List.length_cons, pow_succ, k]; ring

/-- The finite suffix estimate for a difference of two signed parity products
implemented by their actual native parity words and optional sign gate. -/
theorem largeParity_product_suffix_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (gates : ℕ) (hHide : SourceDifferenceHiding S κ L first prep gates η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (us vs : List ParityFactor) (sign : Bool) (xs : List TestedParity)
    (hSize : (us.length + vs.length + 2 * xs.length) * parityFactorBudget B + 6 ≤ gates) :
    let E := sourceQuestionError S κ L first prep q
    let D := largeParityProduct B us - answerSign sign • largeParityProduct B vs
    let k : ℝ := (2 : ℝ)^xs.length
    let loss := 32 * sourceLocalLoss bits ε η + 12 * η
    E (D * largeParityProduct B (xs.map TestedParity.factor)) ≤ k * E D + (k - 1) * loss := by
  let D := largeParityProduct B us - answerSign sign • largeParityProduct B vs
  let u := largeParityProductWord B us
  let v := largeParityProductWord B vs ++ if sign then nativeNegation wire else []
  have hApp (a b : Layered n) (ψ : QState n) :
      runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append
  have hD (ψ : QState n) : runLayered u ψ - runLayered v ψ = D *ᵥ ψ := by
    simp only [D, u, v, hApp, largeParityProductWord_run, Matrix.smul_mulVec, Matrix.sub_mulVec]
    cases sign
    · simp [answerSign, runLayered]
    · simp [answerSign, nativeNegation_run]
  have hu : numInstr u ≤ us.length * parityFactorBudget B := largeParityProductWord_numInstr_le _ _
  have hv : numInstr v ≤ vs.length * parityFactorBudget B + 6 := by
    have hn : numInstr (if sign then nativeNegation wire else []) ≤ 6 := by
      cases sign <;> simp [numInstr, nativeNegation]
    have hy := largeParityProductWord_numInstr_le B vs
    simp only [v, show ∀ a b : Layered n, numInstr (a ++ b) = numInstr a + numInstr b from by simp [numInstr]]
    omega
  apply largeParity_suffix_insert_of_score S κ L bits first B prep decode ε η hChsh hScore gates hHide hOut q hFit
    xs u v D hD
  simp only [Nat.add_mul] at hSize
  omega

end QSampVerif.HNTest
