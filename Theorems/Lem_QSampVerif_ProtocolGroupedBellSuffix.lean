import Theorems.Lem_QSampVerif_ProtocolSourceAcceptGuard
import Theorems.Lem_QSampVerif_RSPRealizedReplacementLabels
import Theorems.Lem_QSampVerif_NativeSourceBellSuffixSplit

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 9900

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HonestSourceEval
open scoped Classical Matrix
attribute [local irreducible] protocolScale protocolPreparationFrontSetup

/-- The grouped observable has the literal fixed Bell reply instrument
and original accepted adaptive suffix. The prefix reconstruction tape
is only a witness for the grouped log, not an input to the physical
Bell command. -/
theorem ProtocolNativeSourceSuffixCallbacks.groupedEffect_fixed_bell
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
    ProtocolSourceLogRealized S p (V.msgBound x) later log (tape,history) →
    (protocolGroupedSourceEffect S p V x P (fun s => nativeOutputWord width (some s))
      (fun o => D.accept (some (nativeOutputBits width o))) later log * Matrix.vecMulVec ψ (star ψ)).trace.re =
      if rspAttemptChecks p.calibration p.defect p.modes.length log then ∑ raw : Outcome P.steps[stop]?,
        let φ := response P.steps[stop]? msg ψ raw
        let before := history++[(msg,reply P.steps[stop]? raw)]
        acceptedExpectation D (fun z => (verifierAcceptedSuffix V P x tape (stop+1) remain before
          (Matrix.vecMulVec φ (star φ)) z).re)
      else 0 := by
  intro x plans p N stop remain msg hReal
  let side : NeZero p.side := ⟨(hFront lam C tape).2.2.2.1.2.2.2.1.ne'⟩
  have hClock : front.rounds x = stop+1+mbqcPlanEdgeRounds plans+
      ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum := (hFront lam C tape).2.2.2.2.2.2.1
  have hStop : stop+1 ≤ V.rounds x := by change front.rounds x ≤ V.rounds x at hRounds; omega
  have hAfter : V.rounds x-stop = remain+1 := by unfold remain; omega
  have hHistory : history.length = stop := hReal.1
  let raw := fun (tr : Transcript) => tr.map (fun row => row.2.take (V.msgBound x))
  have hLog : rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
    (sourceFirstDecoder p.evalCode) tape (raw history) = log := hReal.2.2
  have hFull (tr : Transcript) (h : tr.length = remain+1) : (history++tr).length = V.rounds x := by
    rw [List.length_append,hHistory,h]
    omega
  have hScore (tr : Transcript) (hLen : tr.length = remain+1)
      (hPass : (V.output (V.view x tape (history++tr))).isSome = true) :
      rspAttemptChecks p.calibration p.defect p.modes.length log = true := by
    have hFullLen := hFull tr hLen
    have hFA := protocolFinalAccept_implies_sourceGuard hFront hPrior hCap lam C tape (history++tr)
      (by rw [hFullLen]; exact hRounds) hPass side
    change @rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side side p.modes
      (sourceFirstDecoder p.evalCode) tape (raw ((history++tr).take (stop+1))) = true at hFA
    have hCheck := @rspAcceptedPrefix_score S p.security p.depth p.bits p.calibration p.defect p.side side
      p.modes (sourceFirstDecoder p.evalCode) tape (raw ((history++tr).take (stop+1))) hFA
    let score (r : List Str) := rspAttemptChecks p.calibration p.defect p.modes.length
      (rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes (sourceFirstDecoder p.evalCode) tape r)
    let reports := (raw ((history++tr).take (stop+1))).take stop
    have hActual : score reports = true := hCheck
    have hPrefix : (raw ((history++tr).take (stop+1))).take stop = raw history := by
      simp only [raw,← List.map_take,List.take_take,Nat.min_eq_left (Nat.le_succ _),← hHistory,List.take_append_length]
    have hRestore : score (raw history) = rspAttemptChecks p.calibration p.defect p.modes.length log :=
      congrArg (rspAttemptChecks p.calibration p.defect p.modes.length) hLog
    exact (hRestore.symm.trans (congrArg score hPrefix.symm)).trans hActual
  have hMessage (h : rspAttemptChecks p.calibration p.defect p.modes.length log = true) :
      (V.next (V.view x tape history)).take (V.msgBound x) = msg := by
    have hs : rspAttemptChecks p.calibration p.defect p.modes.length (rspVerifierPrefixLog S p.security p.depth p.bits
      p.calibration p.defect p.modes (sourceFirstDecoder p.evalCode) tape (raw history)) = true :=
      (congrArg (rspAttemptChecks p.calibration p.defect p.modes.length) hLog).trans h
    exact protocolOriginalBell_eq_fixed hFront hCap hNext lam C tape history hHistory hs
  have hFixedWidth (tr : Transcript) (hLen : tr.length = remain+1) (s : Str)
      (hs : V.output (V.view x tape (history++tr)) = some s) : s.length = width := hWidth (history++tr) (hFull tr hLen) s hs
  rw [hSuffix.groupedEffect_eq_literal P (fun s => nativeOutputWord width (some s))
    (fun o => D.accept (some (nativeOutputBits width o))) lam C p later log tape history rfl hReal]
  change (nativeAcceptedWeightedEffect P (fun tr => (V.next (V.view x tape tr)).take (V.msgBound x))
    (fun tr => nativeOutputWord width (V.output (V.view x tape tr))) stop (V.rounds x-stop) history
      (fun o => D.accept (some (nativeOutputBits width o))) * Matrix.vecMulVec ψ (star ψ)).trace.re = _
  rw [hAfter,← acceptedExpectation_verifierAcceptedSuffix D V P x tape stop (remain+1) width history
    (Matrix.vecMulVec ψ (star ψ)) hFixedWidth]
  exact acceptedExpectation_split_guarded_first D V P x tape stop remain width history ψ _ msg hScore hMessage hFixedWidth

end QSampVerif.HNTest.NativeMeasurement
