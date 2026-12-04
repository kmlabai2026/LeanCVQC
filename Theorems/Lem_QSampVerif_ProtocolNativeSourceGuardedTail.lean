import Theorems.Lem_QSampVerif_ProtocolGroupedBellGuard

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HonestSourceEval
open scoped Classical Matrix
attribute [local irreducible] protocolScale protocolPreparationFrontSetup

/-- The original grouped effect reads the actual score and clipped
Bell guard before the terminal circuit. It has the exact original
reserved Bell response on every guarded raw report. -/
theorem ProtocolNativeSourceSuffixCallbacks.groupedEffect_guarded_bell
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hCap : V.msgBound = front.msgBound)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (D : QDistinguisher) (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape later : Str) (history : Transcript)
    (log : RSPAttemptLog) (width : ℕ) (ψ : QState P.n)
    (hRounds : front.rounds (commonInput lam C) ≤ V.rounds (commonInput lam C))
    (hWidth : ∀ tr : Transcript, tr.length = V.rounds (commonInput lam C) → ∀ s,
      V.output (V.view (commonInput lam C) tape tr) = some s → s.length = width) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let stop := 2*N
    let remain := V.rounds x-(stop+1)
    let msg := (rspFixedBellRequest p.calibration p.modes.length p.defect p.side N
      (fun i => rspAttemptCoinsAt S p.security p.depth p.bits i tape)).take (V.msgBound x)
    let side : NeZero p.side := ⟨(hFront lam C tape).2.2.2.1.2.2.2.1.ne'⟩
    ProtocolSourceLogRealized S p (V.msgBound x) later log (tape,history) →
    (protocolGroupedSourceEffect S p V x P (fun s => nativeOutputWord width (some s))
      (fun o => D.accept (some (nativeOutputBits width o))) later log * Matrix.vecMulVec ψ (star ψ)).trace.re =
      ∑ raw : Outcome P.steps[stop]?,
        let report := reply P.steps[stop]? raw
        if rspAttemptChecks p.calibration p.defect p.modes.length log &&
          @rspTagReplyAccepted p.side side log (report.take (V.msgBound x)) then
          let φ := response P.steps[stop]? msg ψ raw
          let before := history++[(msg,report)]
          acceptedExpectation D (fun z => (verifierAcceptedSuffix V P x tape (stop+1) remain before
            (Matrix.vecMulVec φ (star φ)) z).re)
        else 0 := by
  intro x plans p N stop remain msg side hReal
  let score := rspAttemptChecks p.calibration p.defect p.modes.length log
  let test (raw : Outcome P.steps[stop]?) :=
    @rspTagReplyAccepted p.side side log ((reply P.steps[stop]? raw).take (V.msgBound x))
  let value (raw : Outcome P.steps[stop]?) :=
    let φ := response P.steps[stop]? msg ψ raw
    let before := history++[(msg,reply P.steps[stop]? raw)]
    acceptedExpectation D (fun z => (verifierAcceptedSuffix V P x tape (stop+1) remain before
      (Matrix.vecMulVec φ (star φ)) z).re)
  have hGrouped := hSuffix.groupedEffect_fixed_bell hFront hCap hPrior hNext D P lam C tape later history log width ψ
    hRounds hWidth hReal
  change _ = (if score then ∑ raw, value raw else 0) at hGrouped
  change _ = ∑ raw, if score && test raw then value raw else 0
  rw [hGrouped]
  by_cases hScore : score = true
  · rw [if_pos hScore]
    apply Finset.sum_congr rfl
    intro raw _
    by_cases hBell : test raw = true
    · simp only [hScore,hBell,Bool.true_and,if_true]
    · have hFalse : test raw = false := Bool.eq_false_of_not_eq_true hBell
      simp only [hScore,hFalse,Bool.true_and,Bool.false_eq_true,if_false]
      exact protocolGroupedPostBell_reject_zero hFront hCap hPrior D P lam C tape later history
        log msg (reply P.steps[stop]? raw) (response P.steps[stop]? msg ψ raw) hRounds hReal (fun _ => hFalse)
  · have hFalse := Bool.eq_false_of_not_eq_true hScore
    simp only [hFalse,Bool.false_and,Bool.false_eq_true,if_false,Finset.sum_const_zero]

end QSampVerif.HNTest.NativeMeasurement
