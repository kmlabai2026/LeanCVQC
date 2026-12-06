import Theorems.Lem_QSampVerif_ProtocolNativeGraphSeedObserver
import Theorems.Lem_QSampVerif_ProtocolNativeGraphObserverGuard

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 12500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RSPMBQCSharedReplay MBQCPadWord
open scoped Classical

noncomputable section

attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape NativeFixedTranscript.Path

/-- A genuine source witness implementing a passing seed also passes the
actual original preparation front on the fixed edge and terminal replies. -/
theorem protocolNativeOriginalGraphGuard_seedPass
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
    let _ : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let start := 2*N+1
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let e := mbqcPlanEdgeRounds plans
    let t := (mbqcOriginalTerminalSizes plans).sum
    let s := originalRSPGraphSeed plans log tape bits
    ProtocolSourceLogRealized S p (V.msgBound x) later log (tape,sourceHistory) →
    rspAttemptChecks p.calibration p.defect p.modes.length log = true →
    rspTagReplyAccepted p.side log (bell.2.take (V.msgBound x)) = true →
    ∀ (edge : Path P start e) (terminal : Path P (start+e) t),
    let graph (keys : List Key) (mask : Str) := originalGraphSeedHistory P plans front x start edge terminal keys mask
    validateCopies plans 0 (List.ofFn s.1) (List.ofFn s.2) front x (graph (List.ofFn s.1) (List.ofFn s.2)) = true →
    (front.output (front.view x tape (sourceHistory++[bell]++graph (List.ofFn s.1) (List.ofFn s.2)))).isSome = true := by
  intro x p inst N start bits e t s hReal hScore hBell edge terminal graph hPass
  let _ : NeZero p.side := inst
  have hKeep : p.modes.length ≤ log.retained.length := by
    have h := hScore
    simp only [rspAttemptChecks,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1
  let keys := rspMBQCKeyList log (mbqcPlanVertices plans) (mbqcKeyTape tape bits (mbqcPlanVertices plans))
  let mask := mbqcMaskTape tape bits (mbqcPlanVertices plans)
  have hKeys : List.ofFn s.1 = keys := originalRSPGraphSeed_keyList plans log tape bits
  have hMask : List.ofFn s.2 = mask := rfl
  let path : Path P start (e+t) := appendPath P start e t edge terminal
  have hGuard := protocolNativeOriginalGraphGuard_onPlans hFront hCap hNext P lam C tape later sourceHistory
    log bell plans hPlans hReal hKeep hScore hBell
  have hResult := (hGuard.2 path).mpr
  change validateCopies plans 0 keys mask front x (graph keys mask) = true →
    (front.output (front.view x tape (sourceHistory++[bell]++graph keys mask))).isSome = true at hResult
  rw [hKeys,hMask] at hPass ⊢
  exact hResult hPass

end

end QSampVerif.HNTest.NativeMeasurement
