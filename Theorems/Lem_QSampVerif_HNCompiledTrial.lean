import Theorems.Lem_QSampVerif_HNTestSampler
import Theorems.Lem_QSampVerif_CompiledRSP
import Theorems.Lem_QSampVerif_QFHEEncodingBounds

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

/-- The first question has a self-delimiting header followed by zero padding.
A common width conceals whether the verifier chose a short or a long question. -/
def Question.fixedCode {n : ℕ} (width : ℕ) (q : Question n) : Str :=
  let body := selfDelim q.code
  body ++ List.replicate (width - body.length) false

theorem Question.fixedCode_length {n : ℕ} (q : Question n) (width : ℕ)
    (h : 2 * q.code.length + 1 ≤ width) :
    (q.fixedCode width).length = width := by
  simp only [Question.fixedCode, List.length_append, List.length_replicate, selfDelim_length]
  omega

/-- The sampling record and score rule stay with the verifier. The compiled
messages carry the measurement questions alone. -/
def Trial.questionSet (t : Trial 9) (width : ℕ) (decode : RSPFirstDecoder := rspDefaultDecoder) : RSPQuestionSet where
  testCoins := 0
  sampleTest := fun _ => (t.first.fixedCode width, t.second.code)
  preparationQuestion := fun w => (preparationQuestion 9 w).fixedCode width
  accepts := fun _ _ a b => t.acceptsReport a b
  decodeFirst := decode

def Trial.compiledTestParty (t : Trial 9) (S : QFHEScheme) (κ width : ℕ) (sk ek : Str)
    (decode : RSPFirstDecoder := rspDefaultDecoder) :
    ClassicalParty :=
  (t.questionSet width decode).testParty S κ sk ek (t.first.fixedCode width) t.second.code

/-- For every chosen HN subtest the encrypted first question has the shared
length. Key generation and encryption therefore use the same public input sizes
as any other first question within the frame. -/
theorem Trial.compiledTestParty_first_coins (t : Trial 9) (S : QFHEScheme) (κ width : ℕ) (sk ek : Str)
    (h : 2 * t.first.code.length + 1 ≤ width) :
    (t.compiledTestParty S κ width sk ek).coins [] = S.encCoins κ width := by
  simp [Trial.compiledTestParty, RSPQuestionSet.testParty, t.first.fixedCode_length width h]

theorem Trial.compiledTestParty_second_msg (t : Trial 9) (S : QFHEScheme) (κ width : ℕ) (sk ek a b : Str)
    (coins : Qubits ((t.compiledTestParty S κ width sk ek).coins [(a, b)])) :
    (t.compiledTestParty S κ width sk ek).msg [(a, b)] coins = t.second.code := rfl

theorem Trial.compiledTestParty_score (t : Trial 9) (S : QFHEScheme) (κ width : ℕ)
    (sk ek m a m' b : Str) (decode : RSPFirstDecoder := rspDefaultDecoder) :
    (t.compiledTestParty S κ width sk ek decode).out [(m, a), (m', b)] =
      some [t.acceptsReport (decode S sk (t.first.fixedCode width) m a) b] := rfl

theorem Trial.compiledTestParty_prepare_first_coins (t : Trial 9) (S : QFHEScheme) (κ width : ℕ)
    (sk ek : Str) (w : Fin 9 → Axis) (h : t.first = preparationQuestion 9 w) :
    (t.compiledTestParty S κ width sk ek).coins [] =
      ((t.questionSet width).preparationParty S κ sk ek w).coins [] := by
  simp [Trial.compiledTestParty, Trial.questionSet, RSPQuestionSet.testParty,
    RSPQuestionSet.preparationParty, h]

theorem Trial.compiledTestParty_prepare_first_msg (t : Trial 9) (S : QFHEScheme) (κ width : ℕ)
    (sk ek : Str) (w : Fin 9 → Axis) (h : t.first = preparationQuestion 9 w)
    (coins : Qubits ((t.compiledTestParty S κ width sk ek).coins [])) :
    (t.compiledTestParty S κ width sk ek).msg [] coins =
      ((t.questionSet width).preparationParty S κ sk ek w).msg []
        (fun i => coins (Fin.cast (t.compiledTestParty_prepare_first_coins S κ width sk ek w h).symm i)) := by
  cases t with
  | mk first second check =>
    dsimp at h
    subst first
    rfl

theorem sourceTest_first_code_length (c : SourceTestCoins) :
    ((sourceTrial c).first.fixedCode (Question.frameWidth 9)).length = Question.frameWidth 9 :=
  (sourceTrial c).first.fixedCode_length _ <|
    (sourceTrial c).first.code_fits_of_jointSize (cliffordTrial_withinFrame c).1

theorem sourcePrepare_code_length (w : Fin 9 → Axis) :
    ((preparationQuestion 9 w).fixedCode (Question.frameWidth 9)).length = Question.frameWidth 9 :=
  (preparationQuestion 9 w).fixedCode_length _ <|
    (preparationQuestion 9 w).code_fits_of_jointSize (by change 0 ≤ 3; decide)

/-- The ideal question distribution is the exact uniform product of the
protocol choices. Every trial averages over its fresh keys and ciphertext coins. -/
noncomputable def idealCliffordScore {n : ℕ} (S : QFHEScheme) (κ L width : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder := rspDefaultDecoder) : ℝ :=
  (Fintype.card SourceTestCoins : ℝ)⁻¹ * ∑ c : SourceTestCoins,
    ((sourceTrial c).questionSet width decode).testScore S κ L first second ψ

end QSampVerif.HNTest
