import Theorems.Lem_QSampVerif_NativeSourceFixedAdviceComparison
import Theorems.Lem_QSampVerif_NativeSourceWindowClockPositions
import Theorems.Lem_QSampVerif_NativeSourceOriginalAdviceSchedule

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical Matrix

/-- Use the actual attempt index of a retained phase and average its
unselected private advice before applying IND-CPA. -/
theorem nativeSourceRetainedPhaseCPA (P : Prover) (S : QFHEScheme) (κ L key cipher : ℕ)
    (ψ : QState P.n) (keep : ℕ → Bool) (K N : ℕ)
    (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (reference : Question 9) (axes : ℕ → SourceAxisRequest) (hRef : reference.jointSize ≤ 3)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hEffect : ∀ log, (effect log).IsHermitian) (σ η : ℝ)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (q : Str),
      q.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ key ∧ (S.enc κ keys.1 q (List.ofFn e)).length ≤ cipher)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    let W := rspSourceKeepWindows keep K N
    (∀ (cut : Fin W.tagged.length) (hTag : (W.tagged.get cut).2 = true)
      (mode : Fin W.before.length → SourcePhysicalPhaseMode),
      let index : Fin W.before.length := ⟨nativeSourceAttemptRank W cut.val,nativeSourceAttemptRank_lt_of_kept W cut hTag⟩
      let amode := nativeSourceAttemptMode W mode
      let Advice := NativeSourceUnchallengedAdvice S κ L cut amode
      ∃ T : Advice → NativeSourceGuardedExperiment,
        (∀ (a : Advice) word, ((T a).cost key cipher word : ℝ) ≤ σ) ∧
        ∀ word q, nativeSourceWindowPhysicalWordValue P S κ L ψ W anchor decode request reference axes effect index mode word q =
          ∑ a : Advice, nativeSourceUnchallengedAdviceWeight S κ L cut amode * (T a).value S κ L word q) →
    ∀ (A : Finset (Fin W.before.length)) (i : Fin W.before.length)
      (realOutside : Fin W.before.length → Bool) (mode : ↥(A.erase i) → SourcePhysicalPhaseMode),
    let first := nativeOriginalRetainedStep P W false
    let next := nativeOriginalRetainedStep P W true
    let choose := nativeWindowChoice reference decode anchor (fun k _ => axes k)
    let R (j : Fin W.before.length) :=
      nativeSourcePublicTransformComplex S κ L first next (fun k h => {choose k h with ideal := false}) j.val
    let I (j : Fin W.before.length) :=
      nativeSourcePublicTransformComplex S κ L first next (fun k h => {choose k h with ideal := true}) j.val
    let phase (j : Fin W.before.length) := nativeSourcePolarizedTransformComplex S κ L first next choose j.val
    let outside (j : Fin W.before.length) := if realOutside j then R j else I j
    let residual := nativeSourceResidualTransformComplex S κ L first next choose i.val
    ‖nativeSourceHistoryObservableComplex P.n W.before.length effect
      (nativeSourceOriginalWindowsComplex P S κ L (Matrix.vecMulVec ψ (star ψ)) W anchor decode request
        (fun j => if h : j ∈ A.erase i then sourceHybridPhaseTerm (R j) (I j) (phase j) (mode ⟨j,h⟩) else
          Function.update outside i residual j))‖ ≤ 20*η := by
  intro W hWord A i realOutside mode first next choose R I phase outside residual
  obtain ⟨j,hFlag,hRank,_⟩ := nativeSourceClockPosition_retained keep K N i
  let cut : Fin W.tagged.length := ⟨(W.before.get i).2,j⟩
  let index : Fin W.before.length := ⟨nativeSourceAttemptRank W cut.val,nativeSourceAttemptRank_lt_of_kept W cut hFlag⟩
  let fixedMode (j : Fin W.before.length) : SourcePhysicalPhaseMode :=
    if h : j ∈ A.erase i then mode ⟨j,h⟩ else .inl (realOutside j)
  let amode := nativeSourceAttemptMode W fixedMode
  let Advice := NativeSourceUnchallengedAdvice S κ L cut amode
  obtain ⟨T,hSize,hReplay⟩ := hWord cut hFlag fixedMode
  have hIndex : index = i := Fin.ext hRank
  refine nativeSourceWindows_physicalResidual_le_of_fixedAdvice P S κ L key cipher ψ W anchor decode request reference axes hRef
    effect hEffect A i realOutside mode (fun _ : Advice => nativeSourceUnchallengedAdviceWeight S κ L cut amode) T σ η
    (fun _ => nativeSourceUnchallengedAdviceWeight_nonneg S κ L cut amode)
    (nativeSourceUnchallengedAdviceWeight_sum S κ L cut amode) hCap hSecure hSize ?_
  intro word q _
  let value (j : Fin W.before.length) := nativeSourceWindowPhysicalWordValue P S κ L ψ W anchor decode request
    reference axes effect j fixedMode word q
  exact (congrArg value hIndex.symm).trans (hReplay word q)

end QSampVerif.HNTest.NativeLabel
