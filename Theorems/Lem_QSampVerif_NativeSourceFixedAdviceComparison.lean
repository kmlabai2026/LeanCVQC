import Theorems.Lem_QSampVerif_NativeSourceTapeGuardedComparison
import Theorems.Lem_QSampVerif_NativeSourcePhysicalPhasePaths

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical Matrix

/-- A whole fixed-advice comparison contains the original encrypted
reply, the preceding native circuit and one guarded continuation per
public signed word. -/
structure NativeSourceGuardedExperiment where
  before : ℕ
  ambient : ℕ
  first : RoundStep before
  prepare : Layered before
  core : Fin before ↪ Fin ambient
  afterReply : PublicSourceResidualWord → Layered ambient
  tests : List (Fin ambient × Bool)

namespace NativeSourceGuardedExperiment

noncomputable def value (T : NativeSourceGuardedExperiment) (S : QFHEScheme) (κ L : ℕ) :
    PublicSourceResidualWord → Question 9 → ℝ :=
  nativeSourceGuardedWordValue S κ L T.first T.prepare T.core T.afterReply T.tests

def cost (T : NativeSourceGuardedExperiment) (K C : ℕ) (word : PublicSourceResidualWord) : ℕ :=
  let e := coreWire T.ambient (3+(T.tests.length+2))
  let sink := (nativeSourceAcceptanceLayout T.tests).target
  let base := nativePublicSourceBase T.first T.prepare (T.core.trans e) sink
  2*base.dataSize K C+2*(K+C)+3*(1+2*Question.frameWidth 9)+numInstr T.prepare+
    numInstr (T.afterReply word)+(2+35*(126*(T.tests.length+1)+92))+T.first.outW.length+numInstr (responseAny base.first K C)+1

theorem score_abs_le (T : NativeSourceGuardedExperiment) (S : QFHEScheme) (κ L K C : ℕ)
    (axes : SourceAxisRequest) (reference : Question 9) (hRef : reference.jointSize ≤ 3) (σ η : ℝ)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (q : Str),
      q.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 q (List.ofFn e)).length ≤ C)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η)
    (hSize : ∀ word, (T.cost K C word : ℝ) ≤ σ) :
    |publicSourceResidualScore (T.value S κ L) axes reference| ≤ 20*η :=
  nativePlacedSourceGuardedResidual_abs_le S κ L K C T.first T.prepare T.core T.afterReply T.tests axes reference hRef σ η hCap hSecure hSize

end NativeSourceGuardedExperiment

/-- Averaging the fixed private advice keeps the same local physical
IND-CPA bound. The required replay identity is for the full guarded
word probability, with all raw histories still summed together. -/
theorem nativeSourceWindowWordScore_abs_le_of_fixedAdvice {Advice : Type*} [Fintype Advice]
    (P : Prover) (S : QFHEScheme) (κ L K C : ℕ) (ψ : QState P.n)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (reference : Question 9) (axes : ℕ → SourceAxisRequest) (hRef : reference.jointSize ≤ 3)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (i : Fin windows.before.length) (mode : Fin windows.before.length → SourcePhysicalPhaseMode)
    (weight : Advice → ℝ) (T : Advice → NativeSourceGuardedExperiment) (σ η : ℝ)
    (hWeight : ∀ a, 0 ≤ weight a) (hTotal : ∑ a, weight a = 1)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (q : Str),
      q.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 q (List.ofFn e)).length ≤ C)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η)
    (hSize : ∀ a word, ((T a).cost K C word : ℝ) ≤ σ) :
    let value := nativeSourceWindowPhysicalWordValue P S κ L ψ windows anchor decode request reference axes effect i mode
    (∀ word q, q = reference ∨ (∃ W, q = preparationQuestion 9 W) →
      value word q = ∑ a, weight a * (T a).value S κ L word q) →
    |publicSourceResidualScore value (axes i.val) reference| ≤ 20*η := by
  intro value hReplay
  rw [publicSourceResidualScore_congr (axes i.val) reference _ _ hReplay]
  exact publicSourceResidualScore_weighted_abs_le (axes i.val) reference weight (fun a => (T a).value S κ L)
    (20*η) hWeight hTotal (fun a => (T a).score_abs_le S κ L K C (axes i.val) reference hRef σ η hCap hSecure (hSize a))

/-- Substitute the exact fixed-advice physical replay into the
selected source operator tested by the original stopped switch. -/
theorem nativeSourceWindows_physicalResidual_le_of_fixedAdvice {Advice : Type*} [Fintype Advice]
    (P : Prover) (S : QFHEScheme) (κ L K C : ℕ) (ψ : QState P.n)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (reference : Question 9) (axes : ℕ → SourceAxisRequest) (hRef : reference.jointSize ≤ 3)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ) (hEffect : ∀ log, (effect log).IsHermitian)
    (A : Finset (Fin windows.before.length)) (i : Fin windows.before.length)
    (realOutside : Fin windows.before.length → Bool) (mode : ↥(A.erase i) → SourcePhysicalPhaseMode)
    (weight : Advice → ℝ) (T : Advice → NativeSourceGuardedExperiment) (σ η : ℝ)
    (hWeight : ∀ a, 0 ≤ weight a) (hTotal : ∑ a, weight a = 1)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (q : Str),
      q.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 q (List.ofFn e)).length ≤ C)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η)
    (hSize : ∀ a word, ((T a).cost K C word : ℝ) ≤ σ) :
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let choose := nativeWindowChoice reference decode anchor (fun k _ => axes k)
    let R (j : Fin windows.before.length) :=
      nativeSourcePublicTransformComplex S κ L first next (fun k h => {choose k h with ideal := false}) j.val
    let I (j : Fin windows.before.length) :=
      nativeSourcePublicTransformComplex S κ L first next (fun k h => {choose k h with ideal := true}) j.val
    let phase (j : Fin windows.before.length) := nativeSourcePolarizedTransformComplex S κ L first next choose j.val
    let outside (j : Fin windows.before.length) := if realOutside j then R j else I j
    let residual := nativeSourceResidualTransformComplex S κ L first next choose i.val
    let fixedMode (j : Fin windows.before.length) : SourcePhysicalPhaseMode :=
      if h : j ∈ A.erase i then mode ⟨j,h⟩ else .inl (realOutside j)
    let value := nativeSourceWindowPhysicalWordValue P S κ L ψ windows anchor decode request reference axes effect i fixedMode
    (∀ word q, q = reference ∨ (∃ W, q = preparationQuestion 9 W) →
      value word q = ∑ a, weight a * (T a).value S κ L word q) →
    ‖nativeSourceHistoryObservableComplex P.n windows.before.length effect
      (nativeSourceOriginalWindowsComplex P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode request
        (fun j => if h : j ∈ A.erase i then sourceHybridPhaseTerm (R j) (I j) (phase j) (mode ⟨j,h⟩) else
          Function.update outside i residual j))‖ ≤ 20*η := by
  intro first next choose R I phase outside residual fixedMode value hReplay
  have hNorm := nativeSourceWindows_physicalResidual_norm_eq_ketScore P S κ L ψ windows anchor decode request reference axes
    effect hEffect A i realOutside mode
  rw [hNorm]
  exact nativeSourceWindowWordScore_abs_le_of_fixedAdvice P S κ L K C ψ windows anchor decode request reference axes hRef
    effect i fixedMode weight T σ η hWeight hTotal hCap hSecure hSize hReplay

end QSampVerif.HNTest.NativeLabel
