import Theorems.Lem_QSampVerif_NativeSourceClockStagePlacement
import Theorems.Lem_QSampVerif_NativeSourcePolarizedClockCall

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 8600

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock HonestSourceEval
open scoped Classical Matrix
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin
attribute [local irreducible] nativeSourcePreparationKetStep nativeSourceSecondKetStep
  nativeSourceLabelKetDensity NativeSourceLoggedCall.labelStep NativeFiniteChoice.prepareUniform

private theorem sourceRetainedStage_castAverage {n a b : ℕ} {A : Type*} [Fintype A]
    (h : a = b) (w : ℝ) (F : A → NativeSourceLabelState n a) :
    cast (congrArg (NativeSourceLabelState n) h) (∑ x, w • F x) =
      ∑ x, w • cast (congrArg (NativeSourceLabelState n) h) (F x) := by
  subst b
  rfl

theorem nativeSourceRetainedStage_width {n tape : ℕ} {A : Type*}
    (W : RSPKeepWindows) (i : Fin W.tagged.length) (hFlag : (W.tagged.get i).2 = true)
    (bound : ℕ) (T : A → NativeSourceLoggedCall (nativeSourceWidth n (nativeSourceAttemptRank W i.val))
      (nativeSourceWidth n (nativeSourceAttemptRank W i.val+1)) tape)
    (hInput : ∀ a, (T a).call.input = regularTagInputWire _)
    (hGate : ∀ a, numInstr (T a).call.circuit ≤ bound) (hTest : ∀ a, (T a).tests.length ≤ 2) :
    (NativeSourceClockStageFamily.growing (n := n) W i hFlag bound T hInput hGate hTest).width = tape := rfl

theorem nativeSourceRetainedStage_average {n tape : ℕ} {A : Type*} [Fintype A]
    (W : RSPKeepWindows) (i : Fin W.tagged.length) (hFlag : (W.tagged.get i).2 = true)
    (bound : ℕ) (T : A → NativeSourceLoggedCall (nativeSourceWidth n (nativeSourceAttemptRank W i.val))
      (nativeSourceWidth n (nativeSourceAttemptRank W i.val+1)) tape)
    (hInput : ∀ a, (T a).call.input = regularTagInputWire _)
    (hGate : ∀ a, numInstr (T a).call.circuit ≤ bound) (hTest : ∀ a, (T a).tests.length ≤ 2)
    (w : ℝ) (ρ : NativeSourceLabelState n (nativeSourceAttemptRank W i.val)) :
    let hOut : nativeSourceAttemptRank W i.val+1 = nativeSourceAttemptRank W (i.val+1) := by
      rw [nativeSourceAttemptRank_succ,hFlag]
      rfl
    let stage := NativeSourceClockStageFamily.growing W i hFlag bound T hInput hGate hTest
    cast (congrArg (NativeSourceLabelState n) hOut) (∑ a : A, w • (T a).labelStep ρ) =
      ∑ a : A, w • (stage.run a).labelStep ρ := by
  intro hOut stage
  let hSize := congrArg (nativeSourceWidth n) hOut
  have hRun (a : A) : stage.run a = (T a).withOutputWidth hSize := rfl
  refine (sourceRetainedStage_castAverage hOut w (fun a : A => (T a).labelStep ρ)).trans ?_
  exact Finset.sum_congr rfl (fun a _ => congrArg (w • ·)
    (((T a).withOutputWidth_labelStep hSize ρ).symm.trans
      (congrArg (fun L => L.labelStep ρ) (hRun a).symm)))

/-- Place a growing stage with an exact recorded-density certificate. -/
theorem nativeSourceRetainedStage_place {n tape : ℕ} {A : Type*} [Fintype A]
    (W : RSPKeepWindows) (i : Fin W.tagged.length) (hFlag : (W.tagged.get i).2 = true) (bound : ℕ)
    (F : List NativeSourcePublicRecord → QState (nativeSourceWidth n (nativeSourceAttemptRank W i.val)) →
      NativeSourceLabelState n (nativeSourceAttemptRank W i.val+1))
    (w : ℝ)
    (T : A → NativeSourceLoggedCall (nativeSourceWidth n (nativeSourceAttemptRank W i.val))
      (nativeSourceWidth n (nativeSourceAttemptRank W i.val+1)) tape)
    (hInput : ∀ a, (T a).call.input = regularTagInputWire _)
    (hGate : ∀ a, numInstr (T a).call.circuit ≤ bound) (hTest : ∀ a, (T a).tests.length ≤ 2)
    (hReplay : ∀ (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n (nativeSourceAttemptRank W i.val))),
      F history ψ = ∑ a : A, w • (T a).labelStep
        (Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ)))) :
    let hOut : nativeSourceAttemptRank W i.val+1 = nativeSourceAttemptRank W (i.val+1) := by
      rw [nativeSourceAttemptRank_succ,hFlag]
      rfl
    ∃ stage : NativeSourceClockStageFamily n W i A bound, stage.width = tape ∧
      ∀ (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n (nativeSourceAttemptRank W i.val))),
        cast (congrArg (NativeSourceLabelState n) hOut) (F history ψ) =
          ∑ a : A, w • (stage.run a).labelStep
            (Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))) := by
  intro hOut
  let stage := NativeSourceClockStageFamily.growing W i hFlag bound T hInput hGate hTest
  refine ⟨stage,nativeSourceRetainedStage_width (n := n) W i hFlag bound T hInput hGate hTest,?_⟩
  intro history ψ
  have hCast := congrArg (cast (congrArg (NativeSourceLabelState n) hOut)) (hReplay history ψ)
  exact hCast.trans (nativeSourceRetainedStage_average (n := n) W i hFlag bound T hInput hGate hTest w _)

/-- Place the actual guarded polarized retained call on the same
original growing chart and transport its exact phase density. -/
theorem nativeSourcePhasePlacedClockStage_compile {κ L bits : ℕ} {S : QFHEScheme}
    (P : Prover) (W : RSPKeepWindows) (i : Fin W.tagged.length) (hFlag : (W.tagged.get i).2 = true)
    (anchor : Fin 9) (axes : SourceAxisRequest) (reference : Question 9) (code : Str)
    (setup : RSPAttemptSetupCoins bits) (family : SourceDefectFamily) (z : Fin 4)
    {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (hDecode : ∀ (Z : SourceAxisRequest) {tape : ℕ} (coins : RSPAttemptCoins S κ L bits)
      (u : Template tape) (a : Qubits tape),
      let secret := (S.gen κ L (List.ofFn coins.keygen)).1
      let message := rspAttemptFirstPacket (.prepare Z) coins
      f (instantiate a (nativeSourceFixedDiagnosisTemplate Z secret code message u)) =
        markedDefectPayload (Z,markedDefectLabels (rspAttemptDecode (sourceFirstDecoder code) (.prepare Z) coins
          (instantiate a u)))) (budget : ℕ) :
    let k := nativeSourceAttemptRank W i.val
    let m := nativeSourceWidth P.n k
    let first := nativeOriginalSourceStep P k i.val false
    let next := nativeOriginalSourceStep P k i.val true
    let r := first.outW.length
    let s := (reentryResponseStep next anchor []).outW.length
    let cap := nativeSourceFormatterCapacity M budget
    let time := M.time.eval budget
    let work := Padded.width M.toTM2ComputableAux cap time
    let width := nativeSourceAttemptTapeWidth r s work+2
    let cost := nativeSourceLoggedPhaseCostForGates M cap time first next anchor 48904
    let hOut : k+1 = nativeSourceAttemptRank W (i.val+1) := by
      rw [nativeSourceAttemptRank_succ,hFlag]
      rfl
    let choose (_ : List NativeSourcePublicRecord) : NativeSourceChoice := ⟨false,anchor,axes,reference,sourceFirstDecoder code⟩
    let mode : SourcePhysicalPhaseMode := .inr (family,z)
    let A := NativeSourceRetainedAdvice S κ L mode
    (∀ (Z : SourceAxisRequest) (a : RSPAttemptCipherCoins S κ L), (nativeSourceCanonicalDiagnosisTemplate r s Z
      (rspAttemptCoinsFromSections setup a) code).length ≤ budget) →
    ∃ T : NativeSourceClockStageFamily P.n W i A cost, T.width = width ∧
      ∀ (history : List NativeSourcePublicRecord) (ψ : QState m),
        let K := (nativeSourceSecondKetStep k next anchor).comp (nativeSourcePhaseKetStep k S κ L first next choose family z)
        let ρ := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
        cast (congrArg (NativeSourceLabelState P.n) hOut)
          (nativeSourceLabelKetDensity P.n (k+1) (K (Finsupp.single (history,ψ) 1))) =
          ∑ a : A, nativeSourceRetainedAdviceWeight S κ L mode • (T.run a).labelStep ρ := by
  intro k m first next r s cap time work width cost hOut choose mode A hTemplate
  obtain ⟨T,hPlace,hSize,hGuard,hReplay⟩ :=
    nativeSourcePolarizedClockCall_compile (n := P.n) k first next anchor axes reference code setup family z M hDecode budget hTemplate
  let w := nativeSourceRetainedAdviceWeight S κ L mode
  let hTest (a : A) : (T a).tests.length ≤ 2 := (hGuard a).le
  let stage := NativeSourceClockStageFamily.growing (n := P.n) W i hFlag cost T hPlace hSize hTest
  refine ⟨stage,rfl,?_⟩
  intro history ψ K ρ
  have hCast := congrArg (cast (congrArg (NativeSourceLabelState P.n) hOut)) (hReplay history ψ)
  exact hCast.trans (nativeSourceRetainedStage_average (n := P.n) W i hFlag cost T hPlace hSize hTest w ρ)

end QSampVerif.HNTest.NativeLabel
