import Theorems.Lem_QSampVerif_RSPRetainedTagHandoff
import Theorems.Lem_QSampVerif_NativeQPIPAcceptedOutput
import Theorems.Lem_QSampVerif_NativeAdaptiveTerminalEffect

set_option autoImplicit false

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMeasurement HonestSourceEval MBQCPadWord

noncomputable section

private theorem retainedNext_length_le (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (tail : Transcript) :
    (retainedNext plans keys mask V x tail).length ≤ 3 := by
  have hEdge (B : MBQCCopyReplay) (e : BrickworkEdge) : (B.edgeMessage e).length ≤ 3 := by
    cases e <;> simp only [MBQCCopyReplay.edgeMessage,List.length_nil,List.length_ofFn] <;> omega
  unfold retainedNext
  dsimp only
  split
  · exact hEdge _ _
  · simpa only [List.length_ofFn] using (by decide : 2 ≤ 3)

/-- After the original Bell reply, the clipped verifier message is the
same command as the compact retained controller on the same raw suffix. -/
theorem frontNext_afterBell_clipped (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) [NeZero p.side] (plans : List MBQCCopyPlan)
    (prior tail : Transcript) (log : RSPAttemptLog)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hCap : 3 ≤ V.msgBound x) (hSetup : setup (V.view x tape prior) = p.encode) (hValid : p.Valid)
    (hPlans : ∀ q ∈ plans, q.Valid)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hLog : log = rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (prior.map fun row => row.2.take (V.msgBound x)))
    (hKept : p.modes.length ≤ log.retained.length)
    (hTime : tail.length < mbqcPlanEdgeRounds plans+((dimensions plans).map Prod.fst).sum)
    (hNext : RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape (prior ++ tail) prior.length p plans
      (V.next (V.view x tape (prior ++ tail)))) :
    (V.next (V.view x tape (prior ++ tail))).take (V.msgBound x) =
      retainedNext plans (rspMBQCKeyList log (mbqcPlanVertices plans) keyTape) maskTape V x tail := by
  have hMessage := frontNext_afterSource S setup V x tape keyTape maskTape p plans
    (fun tr => V.next (V.view x tape tr)) prior tail hCols hSetup hValid hPlans hModes hNext (hLog ▸ hKept) hTime
  dsimp only at hMessage
  rw [← hLog] at hMessage
  rw [hMessage,List.take_of_length_le]
  exact (retainedNext_length_le plans _ maskTape V x tail).trans hCap

/-- The clipped callback of the actual verifier induces the canonical
post-Bell effect on every compact incoming quantum state. The source
counter has passed, while the literal Bell comparison is part of this
conditional effect. -/
theorem frontEffect_afterBell_clipped (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) [NeZero p.side] (plans : List MBQCCopyPlan)
    (prior : Transcript) (raw : Str) (log : RSPAttemptLog)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hCap : 3 ≤ V.msgBound x) (hSetup : setup (V.view x tape prior) = p.encode) (hValid : p.Valid)
    (hPlans : ∀ q ∈ plans, q.Valid)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hLog : log = rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (prior.map fun row => row.2.take (V.msgBound x)))
    (hKept : p.modes.length ≤ log.retained.length) (hKeep : p.side*p.side ≤ log.retained.length)
    (hM : mbqcPlanVertices plans ≤ p.side*p.side)
    (k : ℕ) (hTime : k ≤ mbqcPlanEdgeRounds plans+((dimensions plans).map Prod.fst).sum)
    (hNext : ∀ tail, RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape (prior ++ tail) prior.length p plans
      (V.next (V.view x tape (prior ++ tail)))) :
    let keys := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    let P := compactMBQCProver (dimensions plans)
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let next := fun tr => (V.next (V.view x tape tr)).take (V.msgBound x)
    let accept := fun tr => decide (V.output (V.view x tape tr) = some [])
    (∀ tail : Transcript, tail.length = k → accept (prior ++ tail) =
      (rspTagReplyAccepted p.side log raw && validateCopies plans prior.length keys maskTape V x (prior ++ tail))) →
    adaptiveEffect P next accept 0 k prior = adaptiveEffect P (T.next axes labels) (T.accept axes labels) 0 k [([],raw)] := by
  intro keys T P axes labels next accept hOut
  have hCanonical := retainedController_effect_afterBell plans hM V x keyTape maskTape log hKeep raw k
  change adaptiveEffect P (T.next axes labels) (T.accept axes labels) 0 k [([],raw)] = _ at hCanonical
  rw [hCanonical]
  by_cases hPass : rspTagReplyAccepted p.side log raw = true
  · rw [if_pos hPass]
    apply adaptiveEffect_congr_prefix
    · intro tail hLen
      exact frontNext_afterBell_clipped S setup V x tape keyTape maskTape p plans prior tail log
        hCols hCap hSetup hValid hPlans hModes hLog hKept (hLen.trans_le hTime) (hNext tail)
    · intro tail hLen
      rw [hOut tail hLen,hPass,Bool.true_and,validateCopies_append]
      rfl
  · rw [if_neg hPass]
    apply adaptiveEffect_zero_of_terminal_rejection
    intro tail hLen
    rw [hOut tail hLen,Bool.eq_false_iff.mpr hPass,Bool.false_and]

/-- The real post-Bell copy commands and a retained terminal effect
can be evaluated entirely on the compact original reply paths. -/
theorem frontTerminalEffect_afterBell_clipped (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) [NeZero p.side] (plans : List MBQCCopyPlan)
    (prior : Transcript) (raw : Str) (log : RSPAttemptLog)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hCap : 3 ≤ V.msgBound x) (hSetup : setup (V.view x tape prior) = p.encode) (hValid : p.Valid)
    (hPlans : ∀ q ∈ plans, q.Valid)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hLog : log = rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (prior.map fun row => row.2.take (V.msgBound x)))
    (hKept : p.modes.length ≤ log.retained.length) (hKeep : p.side*p.side ≤ log.retained.length)
    (hM : mbqcPlanVertices plans ≤ p.side*p.side)
    (k : ℕ) (hTime : k ≤ mbqcPlanEdgeRounds plans+((dimensions plans).map Prod.fst).sum)
    (hNext : ∀ tail, RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape (prior ++ tail) prior.length p plans
      (V.next (V.view x tape (prior ++ tail)))) :
    let keys := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    let P := compactMBQCProver (dimensions plans)
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let next := fun tr => (V.next (V.view x tape tr)).take (V.msgBound x)
    ∀ finish : Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ,
      let physical (tr : Transcript) := if rspTagReplyAccepted p.side log raw &&
          validateCopies plans prior.length keys maskTape V x tr then finish (([],raw)::tr.drop prior.length) else 0
      let canonical (tr : Transcript) := if T.accept axes labels tr then finish tr else 0
      adaptiveTerminalEffect P next physical 0 k prior =
        adaptiveTerminalEffect P (T.next axes labels) canonical 0 k [([],raw)] := by
  intro keys T P axes labels next finish physical canonical
  apply adaptiveTerminalEffect_congr_prefix
  · intro tail hLen
    have hPhysical := frontNext_afterBell_clipped S setup V x tape keyTape maskTape p plans prior tail log
      hCols hCap hSetup hValid hPlans hModes hLog hKept (hLen.trans_le hTime) (hNext tail)
    have hCanonical := retainedNext_afterBell plans hM V x keyTape maskTape log hKeep raw tail
    exact hPhysical.trans hCanonical.symm
  · intro tail _
    change (if rspTagReplyAccepted p.side log raw && validateCopies plans prior.length keys maskTape V x
        (prior++tail) then finish (([],raw)::(prior++tail).drop prior.length) else 0) =
      if T.accept axes labels (([],raw)::tail) then finish (([],raw)::tail) else 0
    rw [List.drop_append_length,validateCopies_append,retainedAccept_afterBell]

/-- Relabeling the fixed successful verifier string as the Boolean true
outcome preserves exactly its mass, with literal capped transport. -/
theorem runFrom_front_accept (V : ClassicalVerifier) (P : Prover) (x tape : Str)
    (i k : ℕ) (tr : Transcript) (ψ : QState P.n) :
    runFrom (V.party x tape) P (some []) i k tr ψ =
      runFrom (party (fun h => (V.next (V.view x tape h)).take (V.msgBound x))
        (fun h => decide (V.output (V.view x tape h) = some []))) P (some [true]) i k tr ψ :=
  (verifierAcceptedSuffix_dyad V P x tape [] i k tr ψ).symm.trans
    (nativeAcceptedOutput_dyad P _ _ i k tr ψ [])

/-- The literal Bell report carries the source decision without changing the
completed attempt log or its ordered retained key replay. -/
theorem frontLog_appendBell (S : QFHEScheme) (p : RSPPublicSetup) [NeZero p.side] (tape : Str)
    (pre : List Str) (raw : Str) (hLen : pre.length = 2*rspAttemptCount p.calibration p.modes.length p.defect) :
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape pre
    rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (pre ++ [raw]) = log ∧
    rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
      (sourceFirstDecoder p.evalCode) tape (pre ++ [raw]) =
      (rspAttemptChecks p.calibration p.defect p.modes.length log && rspTagReplyAccepted p.side log raw) := by
  intro log
  constructor
  · let word := pre ++ [raw]
    have hTake : word.take (2*(word.length/2)) = pre := by
      have h : 2*(word.length/2) = pre.length := by
        dsimp only [word]
        rw [List.length_append,List.length_singleton,hLen]
        omega
      rw [h,List.take_append_length]
    have hLog := rspVerifierPrefixLog_take_even S p.security p.depth p.bits p.calibration p.defect
      p.modes (sourceFirstDecoder p.evalCode) tape word
    rw [hTake] at hLog
    exact hLog.symm
  · exact rspVerifierAccepted_appendBell S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape pre raw hLen

/-- Once a full prefix and its Bell report have been recorded, the actual
success flag checks the source counter, the original Bell word and the native
copy replay. Reports shorter than the cap pass to this check verbatim. -/
theorem frontAccept_appendBell (S : QFHEScheme) (V : ClassicalVerifier) (x tape keyTape maskTape : Str)
    (p : RSPPublicSetup) [NeZero p.side] (plans : List MBQCCopyPlan) (attemptTrace : Transcript)
    (message raw : Str) (tail : Transcript)
    (hLen : attemptTrace.length = 2*rspAttemptCount p.calibration p.modes.length p.defect) (hRaw : raw.length ≤ V.msgBound x) :
    let prior := attemptTrace ++ [(message,raw)]
    let tr := prior ++ tail
    let source := (tr.take prior.length).map fun row => row.2.take (V.msgBound x)
    let decode := sourceFirstDecoder p.evalCode
    let actual := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape source
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape
      (attemptTrace.map fun row => row.2.take (V.msgBound x))
    let accepted := rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes decode tape source
    (V.output (V.view x tape tr) =
      if accepted && validateCopies plans prior.length (rspMBQCKeyList actual (mbqcPlanVertices plans) keyTape) maskTape V x tr
      then some [] else none) →
    decide (V.output (V.view x tape tr) = some []) =
      (rspAttemptChecks p.calibration p.defect p.modes.length log && rspTagReplyAccepted p.side log raw &&
        validateCopies plans prior.length (rspMBQCKeyList log (mbqcPlanVertices plans) keyTape) maskTape V x tr) := by
  intro prior tr source decode actual log accepted hOut
  let pre := attemptTrace.map fun row => row.2.take (V.msgBound x)
  have hSource : source = pre ++ [raw] := by
    dsimp only [source,tr,prior,pre]
    simp only [List.take_append_length,List.map_append,List.map_cons,List.map_nil,List.take_of_length_le hRaw]
  have h := frontLog_appendBell S p tape pre raw (by simpa only [pre,List.length_map] using hLen)
  have hActual : actual = log := by
    unfold actual
    rw [hSource]
    exact h.1
  have hAccepted : accepted = (rspAttemptChecks p.calibration p.defect p.modes.length log && rspTagReplyAccepted p.side log raw) := by
    unfold accepted
    rw [hSource]
    exact h.2
  rw [hOut,hActual,hAccepted]
  split
  · rename_i h
    rw [h]
    decide
  · rename_i h
    rw [Bool.eq_false_iff.mpr h]
    decide

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
