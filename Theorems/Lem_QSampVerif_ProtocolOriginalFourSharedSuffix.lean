import Theorems.Lem_QSampVerif_ProtocolOriginalFourAuthenticatedRoster
import Theorems.Lem_QSampVerif_ProtocolOriginalFourPublicGeometry

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript TriorthogonalCCZ
open scoped Classical

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup protocolCCZRecordedKeys

/-- The authenticated original Four roster can share one typed
preparation suffix while retaining the recorded private pads of each
actual preparation history. -/
theorem of_accepted_front_at_sharedSuffix
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank context : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCap : V.msgBound = beforeCCZ.msgBound) (hFrontCap : beforeCCZ.msgBound = front.msgBound)
    (hContext : ProtocolFourRosterContextSpec beforeCCZ offset bank context)
    (lam : ℕ) (C : TargetCircuit) (tape reference : Str) (history : Transcript) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let bits := protocolCoinPrecision μ
    let boundary := (offset x).length
    let base := (physicalBase x).length
    let ambient := (Pprep lam C).n
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C boundary reference)
    let sourceRounds := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
    let jobs := protocolPreparationJobs lam C
    let π := protocolPrivatePermutation lam C boundary reference
    let tapes := protocolPreparationRunTapes lam C boundary reference
    let keys := protocolCCZRecordedKeys S V lam C boundary tape history p
    let cut := front.rounds x
    tape.drop boundary = reference.drop boundary →
    history.length = cut → (front.output (front.view x tape history)).isSome = true →
    Nonempty (FourRosterReplay v depth bits base ambient sourceRounds
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π jobs tapes keys) ∧
    ∀ q : Transcript, q.take cut = history →
      protocolCCZRecordedKeys S V lam C boundary tape q p = keys ∧
      context (beforeCCZ.view x tape q) = contextWord v depth bits base sourceRounds π jobs tapes keys := by
  intro x μ v depth bits boundary base ambient p sourceRounds jobs π tapes keys cut hSuffix hLength hAccept
  let plan (t : Str) := protocolRosterPlansFromTape lam C boundary t
  let setupAt (t : Str) := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length (plan t)
  let permAt (t : Str) := protocolPrivatePermutation lam C boundary t
  let runsAt (t : Str) := protocolPreparationRunTapes lam C boundary t
  have hPlan : plan tape = plan reference :=
    protocolRosterPlansFromTape_eq_of_drop lam C boundary boundary tape reference le_rfl hSuffix
  have hSetup : setupAt tape = p := congrArg (protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length) hPlan
  have hPerm : permAt tape = π := (protocolPreparationPrivateData_eq_of_drop lam C boundary boundary tape reference le_rfl hSuffix).1
  have hRuns : runsAt tape = tapes := (protocolPreparationTapes_eq_of_drop lam C boundary boundary tape reference le_rfl hSuffix).2
  let ready (setup : RSPPublicSetup) (perm : Equiv.Perm (Fin (3*7^v))) (runs : List Str) : Prop :=
    let sourceRounds := 2*rspAttemptCount setup.calibration setup.modes.length setup.defect+1
    let recorded := protocolCCZRecordedKeys S V lam C boundary tape history setup
    Nonempty (FourRosterReplay v depth bits base ambient sourceRounds
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) perm jobs runs recorded) ∧
    ∀ q : Transcript, q.take cut = history →
      protocolCCZRecordedKeys S V lam C boundary tape q setup = recorded ∧
      context (beforeCCZ.view x tape q) = contextWord v depth bits base sourceRounds perm jobs runs recorded
  have hReady : ready (setupAt tape) (permAt tape) (runsAt tape) :=
    of_accepted_front_with_original_keys hFront hAuth hLayout hCap hFrontCap hContext lam C tape history hLength hAccept
  have hData : (setupAt tape,permAt tape,runsAt tape) = (p,π,tapes) := Prod.ext hSetup (Prod.ext hPerm hRuns)
  exact (congrArg (fun s => ready s.1 s.2.1 s.2.2) hData).mp hReady

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
