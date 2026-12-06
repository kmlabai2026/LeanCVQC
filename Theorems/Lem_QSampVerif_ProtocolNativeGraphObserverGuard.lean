import Theorems.Lem_QSampVerif_ProtocolNativeOriginalGraphCut

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RSPMBQCSharedReplay
open scoped Classical Matrix

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup

/-- At the common graph geometry, the original source and Bell guards
make the local strict copy predicate precisely the original preparation
front's acceptance decision on the same complete raw path. -/
theorem protocolNativeOriginalGraphGuard_onPlans
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hCap : V.msgBound = front.msgBound)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape later : Str) (sourceHistory : Transcript)
    (log : RSPAttemptLog) (bell : Str × Str) (plans : List MBQCCopyPlan)
    (hPlans : plans = protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length tape) :
    let x := commonInput lam C
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let start := 2*N+1
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let count := mbqcPlanEdgeRounds plans+(mbqcOriginalTerminalSizes plans).sum
    let before := sourceHistory++[bell]
    let keys := rspMBQCKeyList log m (mbqcKeyTape tape bits m)
    let mask := mbqcMaskTape tape bits m
    let retained := retainedNext plans keys mask front x
    let _ : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    ProtocolSourceLogRealized S p (V.msgBound x) later log (tape,sourceHistory) →
    p.modes.length ≤ log.retained.length →
    rspAttemptChecks p.calibration p.defect p.modes.length log = true →
    rspTagReplyAccepted p.side log (bell.2.take (V.msgBound x)) = true →
    front.rounds x = start+count ∧ ∀ a : Path P start count,
      let tail := adaptiveResourceHistory P retained start count a []
      (front.output (front.view x tape (before++tail))).isSome = true ↔ validateCopies plans 0 keys mask front x tail = true := by
  subst plans
  rcases bell with ⟨q,raw⟩
  intro x p N start bits m count before keys mask retained inst hReal hKeep hScore hBell
  obtain ⟨hClock,hPath⟩ := protocolNativeOriginalGraphCut_of_bell hFront hCap hNext P lam C tape later
    sourceHistory log q raw hReal hKeep
  refine ⟨hClock,fun a => ?_⟩
  intro tail
  have h := (hPath a).2.2
  change (front.output (front.view x tape (before++tail))).isSome = true ↔
    ((rspAttemptChecks p.calibration p.defect p.modes.length log &&
      @rspTagReplyAccepted p.side inst log (raw.take (V.msgBound x))) && validateCopies _ 0 keys mask front x tail) = true at h
  rw [hScore,hBell,Bool.true_and,Bool.true_and] at h
  exact h

end QSampVerif.HNTest.NativeMeasurement
