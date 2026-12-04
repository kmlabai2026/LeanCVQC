import Theorems.Lem_QSampVerif_NativeSourceUnretainedClockDensity
import Theorems.Lem_QSampVerif_NativeSourceClockStagePlacement

set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open Turing NativeTapeTemplate BoundedStackExecution E261Clock HonestSourceEval
open scoped Classical Matrix
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private theorem sourceClockStationary_average {n m m' tape : ℕ} {A : Type*} [Fintype A]
    (T : A → NativeSourceLoggedCall n m tape) (h : m = m') (weight : ℝ)
    (ρ : List (Qubits 9) →₀ Matrix (Qubits n) (Qubits n) ℂ) :
    (∑ a, weight • ((T a).withOutputWidth h).labelStep ρ) =
      cast (congrArg (fun w => List (Qubits 9) →₀ Matrix (Qubits w) (Qubits w) ℂ) h)
        (∑ a, weight • (T a).labelStep ρ) := by
  subst m'
  rfl

/-- Compile the actual test or surplus preparation at its original
stationary clock position, including the label read by the terminal. -/
theorem nativeSourceStationaryClockStage_compile {κ L bits : ℕ} {S : QFHEScheme}
    (P : Prover) (W : RSPKeepWindows) (i : Fin W.tagged.length) (hFlag : (W.tagged.get i).2 = false)
    (code : Str) (setup : RSPAttemptSetupCoins bits) (request : RSPAttemptRequest)
    (hTrial : ∀ trial, request = .test trial → trial = sourceTrial (sampleSourceCoins (bits+120) setup.1.1.2))
    {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (hDecode : ∀ {tape : ℕ} (coins : RSPAttemptCoins S κ L bits) (u v : Template tape) (a : Qubits tape),
      let trial := sourceTrial (sampleSourceCoins (bits+120) coins.test)
      let secret := (S.gen κ L (List.ofFn coins.keygen)).1
      let message := rspAttemptFirstPacket (.test trial) coins
      f (instantiate a (nativeSourceFixedVoteTemplate (List.ofFn coins.test) secret code message u v)) =
        [trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder code) (.test trial) coins (instantiate a u))
          (instantiate a v)]) (budget : ℕ) :
    let k := nativeSourceAttemptRank W i.val
    let n := nativeSourceWidth P.n k
    let first := nativeOriginalSourceStep P k i.val false
    let next := nativeOriginalSourceStep P k i.val true
    let hOut : k = nativeSourceAttemptRank W (i.val+1) := by
      rw [nativeSourceAttemptRank_succ,hFlag]
      rfl
    let template (a : RSPAttemptCipherCoins S κ L) := nativeSourceCanonicalVoteTemplate first.outW.length next.outW.length
      (rspAttemptCoinsFromSections setup a) code
    let time := M.time.eval budget
    let cap := nativeSourceFormatterCapacity M budget
    let work := Padded.width M.toTM2ComputableAux cap time
    let localTape := nativeSourceAttemptTapeWidth first.outW.length next.outW.length work
    let cost := 2*n+numInstr first.circ+first.outW.length+numInstr next.circ+next.outW.length+
      (4*cap+numInstr (Padded.circuit M.toTM2ComputableAux cap time))
    let A := RSPAttemptCipherCoins S κ L
    (∀ a, (template a).length ≤ budget) →
    ∃ stage : NativeSourceClockStageFamily P.n W i A cost,
      stage.width = localTape ∧
      (∀ a, (stage.run a).tests = []) ∧
      (∀ (a : A) (trial : Trial 9), request = .test trial →
        ∃ e : (Qubits first.outW.length × Qubits next.outW.length) ≃ (stage.run a).call.Report,
          ∀ u v, (stage.run a).label ((stage.run a).call.record (e (u,v))) 0 =
            trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder code) (.test trial)
              (rspAttemptCoinsFromSections setup a) (List.ofFn u)) (List.ofFn v)) ∧
      ∀ (history : List NativeSourcePublicRecord) (ψ : QState n),
        let U := nativeUnretainedKetStep k S κ L first next (sourceFirstDecoder code) (fun _ => request)
        let ρ := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
        cast (congrArg (NativeSourceLabelState P.n) hOut) (nativeSourceLabelKetDensity P.n k (U (Finsupp.single (history,ψ) 1))) =
          ∑ a, nativeSourceCipherWeight S κ L • (stage.run a).labelStep ρ := by
  intro k n first next hOut template time cap work localTape cost A hTemplate
  obtain ⟨T,hInput,hSize,hGuard,e,hVote,hDensity⟩ :=
    nativeSourceUnretainedClockCall_density P k i.val code setup request hTrial M hDecode budget hTemplate
  let stage := NativeSourceClockStageFamily.stationary W i hFlag cost T hInput hSize
    (fun a => (congrArg List.length (hGuard a)).le.trans (Nat.zero_le 2))
  let hWidth := congrArg (nativeSourceWidth P.n) hOut
  have hStage (a : A) : stage.run a = (T a).withOutputWidth hWidth := rfl
  refine ⟨stage,rfl,?_,?_,?_⟩
  · intro a
    rw [hStage a,NativeSourceLoggedCall.withOutputWidth_tests,hGuard a]
    rfl
  · intro a trial hReq
    let e' := (e a).trans ((T a).withOutputWidth_report hWidth)
    refine ⟨e',fun u v => ?_⟩
    have hKeep := (T a).withOutputWidth_report_label hWidth (e a (u,v))
    exact (congrFun hKeep (0 : Fin 9)).trans (hVote a u v trial hReq)
  · intro history ψ U ρ
    have h := congrArg (cast (congrArg (NativeSourceLabelState P.n) hOut)) (hDensity history ψ)
    exact h.trans ((sourceClockStationary_average T hWidth (nativeSourceCipherWeight S κ L) ρ).symm.trans
      (Finset.sum_congr rfl fun a _ => congrArg (fun F => nativeSourceCipherWeight S κ L • F.labelStep ρ) (hStage a).symm))

end QSampVerif.HNTest.NativeLabel
