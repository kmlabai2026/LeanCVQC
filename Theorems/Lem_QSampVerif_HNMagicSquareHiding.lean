import Theorems.Lem_QSampVerif_HNMagicSquareTrials
import Theorems.Lem_QSampVerif_HNQuestionInterference

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- Sum a matrix defect over the actual key, ciphertext, and first raw
report of a fixed source question. -/
noncomputable def sourceQuestionError {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (prep : Layered n) (q : Question 9) (D : Matrix (Qubits n) (Qubits n) ℂ) : ℝ :=
  let ℓ := Question.frameWidth 9
  ∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length, bornWeight
    (D *ᵥ compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) (runLayered prep (zeroState n)) r)

def magicSquareGateBudget {n : ℕ} (B : RoundStep n) : ℕ :=
  5 * (8 * (n + numInstr B.circ) + 2) + 6

noncomputable def magicLineMatrix {n : ℕ} (B : RoundStep n) (a b : Small 9)
    (column : Bool) (line : Fin 3) (e : Equiv.Perm (Fin 3)) : Matrix (Qubits n) (Qubits n) ℂ :=
  let u (j : Fin 3) := smallAnswerMatrix B (magicLineTrial a b column line j).second
  u (e 0) * u (e 1) - answerSign (column && (line == 2)) • u (e 2)

private def lineWords {n : ℕ} (B : RoundStep n) (a b : Small 9)
    (column : Bool) (line : Fin 3) (e : Equiv.Perm (Fin 3)) (i : Fin n)
    (hOut : 0 < B.outW.length) : Layered n × Layered n :=
  magicConstraintWords B (fun j => (magicLineTrial a b column line j).second)
    e (column && (line == 2)) i hOut

private theorem run_append {n : ℕ} (u v : Layered n) (ψ : QState n) :
    runLayered (u ++ v) ψ = runLayered v (runLayered u ψ) := List.foldl_append

private theorem lineWords_run {n : ℕ} (B : RoundStep n) (a b : Small 9)
    (column : Bool) (line : Fin 3) (e : Equiv.Perm (Fin 3)) (i : Fin n) (hOut : 0 < B.outW.length)
    (ψ : QState n) :
    let w := lineWords B a b column line e i hOut
    runLayered w.1 ψ - runLayered w.2 ψ = magicLineMatrix B a b column line e *ᵥ ψ :=
  magicConstraintWords_run B _ e _ i hOut ψ

private theorem lineWords_numInstr_le {n : ℕ} (B : RoundStep n) (a b : Small 9)
    (column : Bool) (line : Fin 3) (e : Equiv.Perm (Fin 3)) (i : Fin n) (hOut : 0 < B.outW.length) :
    let w := lineWords B a b column line e i hOut
    numInstr w.1 + numInstr w.2 ≤ 3 * (8 * (n + numInstr B.circ) + 2) + 6 :=
  magicConstraintWords_numInstr_le B _ e _ i hOut

noncomputable abbrev magicTrialLoss {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first second : RoundStep n)
    (prep : Layered n) (a b : Small 9) (column : Bool) (line slot : Fin 3) (decode : RSPFirstDecoder) : ℝ :=
  let ψ := runLayered prep (zeroState n)
  bornWeight ψ - ((magicLineTrial a b column line slot).questionSet (Question.frameWidth 9) decode).testScore
    S κ L first second ψ

/-- A literal row or column constrains its signed product on every framed
first question, using the native interference adversary. -/
theorem magicLine_error_le {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (a b : Small 9) (column : Bool) (line : Fin 3)
    (e : Equiv.Perm (Fin 3)) (i : Fin n) (hOut : 0 < B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (decode : RSPFirstDecoder) (ε η : ℝ) (hLoss : ∀ j, magicTrialLoss S κ L first B prep a b column line j decode ≤ ε)
    (hHide : SourceDifferenceHiding S κ L first prep (magicSquareGateBudget B) η) :
    sourceQuestionError S κ L first prep q (magicLineMatrix B a b column line e) ≤ 52 * ε + 4 * η := by
  let ℓ := Question.frameWidth 9
  let w := lineWords B a b column line e i hOut
  let eqn := (magicLineTrial a b column line 0).first
  let pair : Bool → Question 9 := fun j => if j then eqn else q
  have hFits (j : Bool) : (pair j).jointSize ≤ 3 := by
    cases j
    · exact hFit
    · exact le_of_eq (magicLineTrial_first_jointSize a b column line 0)
  have hWord : numInstr w.1 + numInstr w.2 ≤ magicSquareGateBudget B := by
    have h := lineWords_numInstr_le B a b column line e i hOut
    change numInstr w.1 + numInstr w.2 ≤ _ at h
    unfold magicSquareGateBudget
    omega
  have hSwitch := hHide pair hFits w.1 w.2 hWord
  have hNative := magicLine_native_constraint_le S κ L ℓ first B prep a b column line e i hOut decode
  change encryptedDifferenceMass S κ L (eqn.fixedCode ℓ).length first prep w.1 w.2 (eqn.fixedCode ℓ) ≤
    16 * (∑ j, magicTrialLoss S κ L first B prep a b column line j decode) +
    4 * magicTrialLoss S κ L first B prep a b column line 0 decode at hNative
  rw [sourceQuestion_frame_length eqn (hFits true)] at hNative
  have hTotal : (∑ j, magicTrialLoss S κ L first B prep a b column line j decode) ≤ 3 * ε := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ (α := Fin 3)) fun j _ => hLoss j)
  have hTarget : encryptedDifferenceMass S κ L ℓ first prep w.1 w.2 (q.fixedCode ℓ) =
      sourceQuestionError S κ L first prep q (magicLineMatrix B a b column line e) := by
    have h (ψ : QState n) : runLayered w.1 ψ - runLayered w.2 ψ =
        magicLineMatrix B a b column line e *ᵥ ψ := lineWords_run B a b column line e i hOut ψ
    simp only [framedDifferenceMass_eq, sourceQuestionError, h]
    rfl
  rw [← hTarget]
  change |encryptedDifferenceMass S κ L ℓ first prep w.1 w.2 (q.fixedCode ℓ) -
    encryptedDifferenceMass S κ L ℓ first prep w.1 w.2 (eqn.fixedCode ℓ)| ≤ 4 * η at hSwitch
  linarith [(abs_le.mp hSwitch).2, hLoss 0]

/-- Insert the measured cell on the right of any signed row or column
constraint, using the recorded agreement from a line containing that cell. -/
theorem magicLine_error_insert_le {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (a b : Small 9) (column otherColumn : Bool) (line otherLine slot : Fin 3)
    (e : Equiv.Perm (Fin 3)) (i : Fin n) (hOut : 0 < B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (decode : RSPFirstDecoder) (ε η : ℝ) (hLoss : ∀ j, magicTrialLoss S κ L first B prep a b column line j decode ≤ ε)
    (hCell : magicTrialLoss S κ L first B prep a b otherColumn otherLine slot decode ≤ ε)
    (hHide : SourceDifferenceHiding S κ L first prep (magicSquareGateBudget B) η) :
    sourceQuestionError S κ L first prep q (magicLineMatrix B a b column line e *
      smallAnswerMatrix B (magicLineTrial a b otherColumn otherLine slot).second) ≤ 136 * ε + 20 * η := by
  let ℓ := Question.frameWidth 9
  let w := lineWords B a b column line e i hOut
  let t := magicLineTrial a b otherColumn otherLine
  let msg := (t slot).second
  let pair : Bool → Question 9 := fun b => if b then (t 0).first else q
  let u := smallAnswerWord B msg hOut
  let expected (r : CompiledCHSHRecord S κ L ℓ first.outW.length) :=
    (decodedLabel S κ L ℓ r ((t 0).first.fixedCode ℓ) decode).getD slot.val false
  have hFits (j : Bool) : (pair j).jointSize ≤ 3 := by
    cases j
    · exact hFit
    · exact le_of_eq (magicLineTrial_first_jointSize a b otherColumn otherLine 0)
  have hWord := lineWords_numInstr_le B a b column line e i hOut
  have hU := smallAnswerWord_numInstr_le B msg hOut
  change numInstr w.1 + numInstr w.2 ≤ _ at hWord
  change numInstr u ≤ _ at hU
  have hApp (x y : Layered n) : numInstr (x ++ y) = numInstr x + numInstr y := by simp [numInstr]
  have hSized : numInstr (u ++ w.1) + numInstr (u ++ w.2) ≤ magicSquareGateBudget B := by
    rw [hApp, hApp]
    unfold magicSquareGateBudget
    omega
  have hSized₀ : numInstr w.1 + numInstr w.2 ≤ magicSquareGateBudget B := by
    unfold magicSquareGateBudget
    omega
  have hMatch := magicLine_cell_mismatch_le S κ L ℓ first B (runLayered prep (zeroState n))
    a b otherColumn otherLine slot decode
  dsimp only [fixedFirstState] at hMatch
  rw [sourceQuestion_frame_length (t 0).first (hFits true)] at hMatch
  have hSwitch := encryptedDifferenceMass_switching_of_hiding S κ L ℓ first B prep w.1 w.2
    (q.fixedCode ℓ) ((t 0).first.fixedCode ℓ) msg.code [⟨0, hOut⟩] expected ε η
    (by rw [parityReport_head]; exact hMatch.trans hCell)
    (hHide pair hFits w.1 w.2 hSized₀) (hHide pair hFits (u ++ w.1) (u ++ w.2) hSized)
  have hBare := magicLine_error_le S κ L first B prep a b column line e i hOut q hFit decode ε η hLoss hHide
  change encryptedDifferenceMass S κ L ℓ first prep (u ++ w.1) (u ++ w.2) (q.fixedCode ℓ) ≤
    2 * encryptedDifferenceMass S κ L ℓ first prep w.1 w.2 (q.fixedCode ℓ) + 32 * ε + 12 * η at hSwitch
  have hRunU (ψ : QState n) : runLayered u ψ = smallAnswerMatrix B msg *ᵥ ψ := smallAnswerWord_run _ _ _ _
  have hRunW (ψ : QState n) : runLayered w.1 ψ - runLayered w.2 ψ =
      magicLineMatrix B a b column line e *ᵥ ψ := lineWords_run B a b column line e i hOut ψ
  simp only [framedDifferenceMass_eq, run_append, hRunU, hRunW, Matrix.mulVec_mulVec] at hSwitch
  change sourceQuestionError S κ L first prep q (magicLineMatrix B a b column line e *
      smallAnswerMatrix B msg) ≤ 2 * sourceQuestionError S κ L first prep q
        (magicLineMatrix B a b column line e) + 32 * ε + 12 * η at hSwitch
  linarith

end QSampVerif.HNTest
