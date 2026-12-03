import Theorems.Lem_QSampVerif_ProtocolGroupedBellSuffix

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HonestSourceEval
open scoped Classical Matrix
attribute [local irreducible] protocolScale protocolPreparationFrontSetup

/-- For any realizing source history, the original program's accepted
source cutoff is the grouped score and the exact clipped Bell decision. -/
theorem ProtocolSourceLogRealized.accepted_appendBell {S : QFHEScheme} {p : RSPPublicSetup}
    [NeZero p.side] {cap : ℕ} {later : Str} {log : RSPAttemptLog} {tape : Str} {history : Transcript}
    (h : ProtocolSourceLogRealized S p cap later log (tape,history)) (msg raw : Str) :
    rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes (sourceFirstDecoder p.evalCode)
      tape ((history++[(msg,raw)]).map (fun row => row.2.take cap)) =
      (rspAttemptChecks p.calibration p.defect p.modes.length log && rspTagReplyAccepted p.side log (raw.take cap)) := by
  let source := history.map (fun row => row.2.take cap)
  have hLen : source.length = 2*rspAttemptCount p.calibration p.modes.length p.defect := by
    rw [show source.length = history.length from List.length_map _]
    exact h.1
  have hLaw := rspVerifierAccepted_append_completedBell S p.security p.depth p.bits p.calibration p.defect p.side
    p.modes (sourceFirstDecoder p.evalCode) tape source (raw.take cap) hLen
  have hLog : rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
    (sourceFirstDecoder p.evalCode) tape source = log := h.2.2
  simp only [List.map_append,List.map_cons,List.map_nil]
  change rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes (sourceFirstDecoder p.evalCode)
    tape (source++[raw.take cap]) = _
  exact hLaw.trans (congrArg (fun v => rspAttemptChecks p.calibration p.defect p.modes.length v &&
    rspTagReplyAccepted p.side v (raw.take cap)) hLog)

private theorem suffix_reject_zero (D : QDistinguisher) (V : ClassicalVerifier) (P : Prover)
    (x tape : Str) (i k : ℕ) (history : Transcript) (ψ : QState P.n)
    (hNone : ∀ tail : Transcript, tail.length = k → V.output (V.view x tape (history++tail)) = none) :
    acceptedExpectation D (fun s => (verifierAcceptedSuffix V P x tape i k history (Matrix.vecMulVec ψ (star ψ)) s).re) = 0 := by
  have hAt (s : Str) : (verifierAcceptedSuffix V P x tape i k history (Matrix.vecMulVec ψ (star ψ)) s).re = 0 := by
    unfold verifierAcceptedSuffix
    rw [nativeAcceptedOutput_dyad]
    change runFrom (adaptiveParty (fun tr => (V.next (V.view x tape tr)).take (V.msgBound x))
      (fun tr => some [decide (V.output (V.view x tape tr) = some s)])) P (some [true]) i k history ψ = 0
    rw [runFrom_eq_adaptivePaths]
    have hZero : (∑ a : Path P i k, let leaf := adaptivePath P (fun tr => (V.next (V.view x tape tr)).take (V.msgBound x)) i k a history ψ
        if some [decide (V.output (V.view x tape leaf.1) = some s)] = some [true] then bornWeight leaf.2 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      obtain ⟨tail,hLen,hTail⟩ := adaptivePath_extends_history P (fun tr => (V.next (V.view x tape tr)).take (V.msgBound x)) i k history a ψ
      simp only [hTail,hNone tail hLen,reduceCtorEq,decide_false]
      exact if_neg (by decide)
    exact hZero
  simp only [acceptedExpectation,hAt,zero_mul,tsum_zero]

/-- Rejecting the protected Bell event gives zero original accepted
weight, including for arbitrary incoming states entangled with the
retained labels. -/
theorem protocolGroupedPostBell_reject_zero
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hCap : V.msgBound = front.msgBound)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (D : QDistinguisher) (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape later : Str) (history : Transcript)
    (log : RSPAttemptLog) (msg report : Str) (ψ : QState P.n)
    (hRounds : front.rounds (commonInput lam C) ≤ V.rounds (commonInput lam C)) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let stop := 2*N+1
    ProtocolSourceLogRealized S p (V.msgBound x) later log (tape,history) →
    (∀ _ : NeZero p.side, rspTagReplyAccepted p.side log (report.take (V.msgBound x)) = false) →
    acceptedExpectation D (fun z => (verifierAcceptedSuffix V P x tape stop (V.rounds x-stop)
      (history++[(msg,report)]) (Matrix.vecMulVec ψ (star ψ)) z).re) = 0 := by
  intro x plans p N stop hReal hTag
  let _side : NeZero p.side := ⟨(hFront lam C tape).2.2.2.1.2.2.2.1.ne'⟩
  let cut := history++[(msg,report)]
  have hCut : cut.length = stop := by
    have hHist : history.length = 2*N := hReal.1
    simp only [cut,List.length_append,List.length_singleton,hHist,stop]
  have hClock : front.rounds x = stop+mbqcPlanEdgeRounds plans+
      ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum := (hFront lam C tape).2.2.2.2.2.2.1
  have hOrdered : front.rounds x ≤ V.rounds x := hRounds
  have hLe : stop ≤ V.rounds x := by omega
  apply suffix_reject_zero D V P x tape stop (V.rounds x-stop) cut ψ
  intro tail hLen
  cases hOutput : V.output (V.view x tape (cut++tail)) with
  | none => rfl
  | some s =>
    have hFinished : front.rounds x ≤ (cut++tail).length := by rw [List.length_append,hCut,hLen]; omega
    have hSome : (V.output (V.view x tape (cut++tail))).isSome = true := by rw [hOutput]; rfl
    have hPass := protocolFinalAccept_implies_sourceGuard hFront hPrior hCap lam C tape (cut++tail) hFinished hSome _side
    have hTake : (cut++tail).take stop = cut := by rw [← hCut,List.take_append_length]
    let accepted (tr : Transcript) := @rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side _side p.modes
      (sourceFirstDecoder p.evalCode) tape (tr.map (fun row => row.2.take (V.msgBound x)))
    have hAcc : accepted ((cut++tail).take stop) = true := hPass
    have hReject : accepted cut = false := by
      have hExact := hReal.accepted_appendBell msg report
      change accepted cut = _ at hExact
      exact hExact.trans (by rw [hTag _side,Bool.and_false])
    exact Bool.noConfusion (hReject.symm.trans ((congrArg accepted hTake).symm.trans hAcc))

end QSampVerif.HNTest.NativeMeasurement
