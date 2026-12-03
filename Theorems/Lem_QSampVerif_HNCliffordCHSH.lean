import Theorems.Lem_QSampVerif_HNCompiledTrial
import Theorems.Lem_QSampVerif_CompiledCHSHKeyExperiment
import Definitions.QSampVerif_SteaneEncoderCorrectness

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- The CHSH questions use the same encodings and first-message frame as the
complete Clifford test. -/
def chshFirstQuestion (x : Bool) : Str :=
  (chsh 9 x false).first.fixedCode (Question.frameWidth 9)

def chshSecondQuestion (y : Bool) : Str := (chsh 9 false y).second.code

def reportBit (s : Str) : Bool := s.getD 0 false

private theorem chshQuestion_first (x y : Bool) :
    (chsh 9 x y).first.fixedCode (Question.frameWidth 9) = chshFirstQuestion x := rfl

private theorem chshQuestion_second (x y : Bool) :
    (chsh 9 x y).second.code = chshSecondQuestion y := rfl

private theorem chshQuestion_first_length (x y : Bool) :
    ((chsh 9 x y).first.fixedCode (Question.frameWidth 9)).length = Question.frameWidth 9 :=
  (chsh 9 x y).first.fixedCode_length _ ((chsh 9 x y).first.code_fits_of_jointSize (by change 0 ≤ 3; decide))

private theorem emptyCoins_card : (Fintype.card (Qubits 0) : ℝ) = 1 := by
  simp

private theorem emptyCoins_sum (c : ℝ) : (∑ _ : Qubits 0, c) = c := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, emptyCoins_card, one_mul]

noncomputable def fixedTrialBranchScore {n : ℕ} (T : Trial 9) (S : QFHEScheme)
    (κ L width inputSize : ℕ) (first second : RoundStep n) (ψ : QState n)
    (decode : RSPFirstDecoder := rspDefaultDecoder) : ℝ :=
  ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
    let (sk, ek) := S.gen κ L (List.ofFn g)
    ((2 : ℝ) ^ S.encCoins κ inputSize)⁻¹ * ∑ e : Qubits (S.encCoins κ inputSize),
      let ct := S.enc κ sk (T.first.fixedCode width) (List.ofFn e)
      ∑ α : Qubits first.outW.length,
        let φ := project first.outW α
          (runLayered first.circ (loadX first.inW (padEnc (tup [ek, ct])) ψ))
        ∑ β : Qubits second.outW.length,
          if T.acceptsReport (decode S sk (T.first.fixedCode width) (tup [ek, ct]) (List.ofFn α)) (List.ofFn β) then
            bornWeight (project second.outW β
              (runLayered second.circ (loadX second.inW (padEnc T.second.code) φ)))
            else 0

/-- A selected fixed subtest's exact two-round Born experiment, before
absorbing the key and encryption coin weights into the first-response states. -/
theorem fixedTrial_score_expand {n : ℕ} (T : Trial 9) (S : QFHEScheme)
    (κ L width : ℕ) (first second : RoundStep n) (ψ : QState n)
    (decode : RSPFirstDecoder := rspDefaultDecoder) :
    (T.questionSet width decode).testScore S κ L first second ψ =
      fixedTrialBranchScore T S κ L width (T.first.fixedCode width).length first second ψ decode := by
  unfold fixedTrialBranchScore
  change ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * (∑ g : Qubits (S.genCoins κ L),
    let (sk, ek) := S.gen κ L (List.ofFn g)
    ((2 : ℝ) ^ 0)⁻¹ * ∑ _ : Qubits 0,
      runFrom (T.compiledTestParty S κ width sk ek decode) ⟨n, [first, second]⟩ (some [true]) 0 2 [] ψ) = _
  simp only [emptyCoins_sum, pow_zero, inv_one, one_mul]
  simp [Trial.compiledTestParty, Trial.questionSet, RSPQuestionSet.testParty, runFrom,
    bornWeight, mul_ite, Finset.sum_const, nsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro g _
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro α _
  change (Fintype.card (Qubits 0) : ℝ) * _ = _
  rw [emptyCoins_card, one_mul]

/-- Any accepted well-formed pair of outputs in the literal CHSH test satisfies
the parity criterion used by the compiled Tsirelson inequality. -/
theorem chsh_accept_implies_correct_parity (x y : Bool) (a b : Str)
    (h : (chsh 9 x y).accepts a b = true) :
    reportBit b = xor (reportBit a) (x && !y) := by
  simp only [Trial.accepts, Bool.and_eq_true] at h
  have hParity := h.2
  change ((xor (reportBit a) (reportBit b) == (x && !y)) = true) at hParity
  generalize ha : reportBit a = u at hParity ⊢
  generalize hb : reportBit b = v at hParity ⊢
  cases x <;> cases y <;> cases u <;> cases v <;> simp_all

theorem chsh_acceptReport_implies_correct_parity (x y : Bool) (a raw : Str)
    (h : (chsh 9 x y).acceptsReport a raw = true) :
    reportBit raw = xor (reportBit a) (x && !y) := by
  have hBit := chsh_accept_implies_correct_parity x y (a.take 9) (raw.take 9) h
  unfold reportBit at hBit ⊢
  rwa [reportPrefix_getD raw 0 9 (by decide), reportPrefix_getD a 0 9 (by decide)] at hBit

theorem secondReport_smulSqrt {n : ℕ} (second : RoundStep n) (m : Str)
    (ψ : QState n) (β : Qubits second.outW.length) (c : ℝ) (hc : 0 ≤ c) :
    bornWeight (project second.outW β (runLayered second.circ
      (loadX second.inW (padEnc m) (Complex.ofReal (Real.sqrt c) • ψ)))) =
      c * bornWeight (project second.outW β (runLayered second.circ
        (loadX second.inW (padEnc m) ψ))) := by
  let a := Complex.ofReal (Real.sqrt c)
  have hLoad : loadX second.inW (padEnc m) (a • ψ) = a • loadX second.inW (padEnc m) ψ := rfl
  have hProject (φ : QState n) : project second.outW β (a • φ) = a • project second.outW β φ := by
    funext i
    unfold project
    by_cases hi : ∀ j : Fin second.outW.length, i (second.outW.get j) = β j
    · simp only [if_pos hi, Pi.smul_apply]
    · simp only [if_neg hi, Pi.smul_apply, smul_zero]
  rw [hLoad, Steane.runLayered_smul, hProject]
  exact bornWeight_scaleSqrt c hc _

/-- A literal CHSH test can only lose mass when the response length checks are
added to the parity experiment with the same first and second circuits. -/
theorem compiledChshTrial_le_parity {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (x y : Bool) (decode : RSPFirstDecoder := rspDefaultDecoder) :
    ((chsh 9 x y).questionSet (Question.frameWidth 9) decode).testScore S κ L first second ψ ≤
      ∑ r : CompiledCHSHRecord S κ L (Question.frameWidth 9) first.outW.length,
        selectedReportWeight second (chshSecondQuestion y)
          (fun output => decide (reportBit output =
            xor (compiledCHSHFirstBit S κ L (Question.frameWidth 9) reportBit r (chshFirstQuestion x) decode) (x && !y)))
          (compiledCHSHFirstState S κ L (Question.frameWidth 9) first (chshFirstQuestion x) ψ r) := by
  let C := ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ (Question.frameWidth 9))⁻¹
  have hC : 0 ≤ C := by positivity
  rw [fixedTrial_score_expand (decode := decode), chshQuestion_first_length]
  unfold fixedTrialBranchScore
  simp only [compiledCHSHFirstState, compiledCHSHFirstBit, compiledCHSHFirstLabel, Fintype.sum_prod_type, selectedReportWeight,
    chshQuestion_first, chshQuestion_second, Finset.mul_sum,
    ← mul_assoc]
  apply Finset.sum_le_sum
  intro g _
  apply Finset.sum_le_sum
  intro e _
  apply Finset.sum_le_sum
  intro α _
  apply Finset.sum_le_sum
  intro β _
  let keys := S.gen κ L (List.ofFn g)
  let ct := S.enc κ keys.1 (chshFirstQuestion x) (List.ofFn e)
  let reply := decode S keys.1 (chshFirstQuestion x) (tup [keys.2, ct]) (List.ofFn α)
  let raw := List.ofFn β
  let φ := project first.outW α (runLayered first.circ (loadX first.inW (padEnc (tup [keys.2, ct])) ψ))
  let mass (v : QState n) := bornWeight (project second.outW β
    (runLayered second.circ (loadX second.inW (padEnc (chshSecondQuestion y)) v)))
  change C * (if (chsh 9 x y).acceptsReport reply raw then mass φ else 0) ≤
    if decide (reportBit raw = xor (reportBit reply) (x && !y)) then mass (Complex.ofReal (Real.sqrt C) • φ) else 0
  by_cases hAccept : (chsh 9 x y).acceptsReport reply raw = true
  · have hBit := chsh_acceptReport_implies_correct_parity x y reply raw hAccept
    simp only [hAccept, hBit, decide_true, if_true]
    exact le_of_eq (secondReport_smulSqrt second (chshSecondQuestion y) φ β C hC).symm
  · rw [if_neg hAccept, mul_zero]
    exact ite_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) le_rfl

/-- The CHSH subtest as a uniform average of the four actual compiled
transcripts. The response lengths are checked in each transcript. -/
noncomputable def compiledCliffordChshScore {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder := rspDefaultDecoder) : ℝ :=
  (1 / 4 : ℝ) * ∑ x : Bool, ∑ y : Bool,
    ((chsh 9 x y).questionSet (Question.frameWidth 9) decode).testScore S κ L first second ψ

/-- Outcome-forgotten indistinguishability for the specific compiled CHSH
effect that compares the two fixed-width first questions. -/
def CliffordChshHiding {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (η : ℝ) : Prop :=
  let F := second.responseSign (chshSecondQuestion false) reportBit
  let G := second.responseSign (chshSecondQuestion true) reportBit
  let E := (1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) + (G * F + F * G))
  let ρ (x : Bool) := ∑ r : CompiledCHSHRecord S κ L (Question.frameWidth 9) first.outW.length,
    let φ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (chshFirstQuestion x) ψ r
    Matrix.vecMulVec φ (star φ)
  |chshExpect E (ρ false) - chshExpect E (ρ true)| ≤ η

/-- The literal CHSH item of the source inherits the compiled Tsirelson bound
under the same outcome-forgotten anticommutator indistinguishability premise. -/
theorem compiledCliffordChshScore_le {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (hψ : bornWeight ψ = 1) (η : ℝ)
    (hHide : CliffordChshHiding S κ L first second ψ η) (decode : RSPFirstDecoder := rspDefaultDecoder) :
    compiledCliffordChshScore S κ L first second ψ decode ≤
      1 / 2 + Real.sqrt 2 / 4 + η / (4 * Real.sqrt 2) := by
  refine le_trans ?_ (compiledCHSH_keyExperiment_le S κ L (Question.frameWidth 9) first second
    chshFirstQuestion chshSecondQuestion reportBit reportBit ψ hψ η hHide decode)
  unfold compiledCliffordChshScore compiledCHSHReportWin
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    compiledChshTrial_le_parity S κ L first second ψ x y decode

end QSampVerif.HNTest
