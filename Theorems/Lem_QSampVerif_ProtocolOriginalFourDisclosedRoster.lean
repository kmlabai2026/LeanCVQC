import Theorems.Lem_QSampVerif_ProtocolOriginalFourSharedSuffix
import Theorems.Lem_QSampVerif_ProtocolFourOriginalKeptReadoutFiber

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 10500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript TriorthogonalCCZ
open scoped Classical

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup protocolCCZRecordedKeys

/-- The original book at a completed disclosure extends the authentic
front book. Its verifier view and graph coordinates have the same
terminal pads as the roster expressed at the common private suffix. -/
theorem of_disclosed_at_sharedSuffix
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank context : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCap : V.msgBound = beforeCCZ.msgBound) (hFrontCap : beforeCCZ.msgBound = front.msgBound)
    (hContext : ProtocolFourRosterContextSpec beforeCCZ offset bank context)
    (lam : ℕ) (C : TargetCircuit) (tape reference : Str) (history disclosed : Transcript) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let bits := protocolCoinPrecision μ
    let boundary := (offset x).length
    let base := (physicalBase x).length
    let ambient := (Pprep lam C).n
    let jobs := protocolPreparationJobs lam C
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let p (s : Str) := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C boundary s)
    let sourceRounds (s : Str) := 2*rspAttemptCount (p s).calibration (p s).modes.length (p s).defect+1
    let π (s : Str) := protocolPrivatePermutation lam C boundary s
    let tapes (s : Str) := protocolPreparationRunTapes lam C boundary s
    let recorded (q : Transcript) (s : Str) := protocolCCZRecordedKeys S V lam C boundary tape q (p s)
    let cut := front.rounds x
    tape.drop boundary = reference.drop boundary →
    history.length = cut → (front.output (front.view x tape history)).isSome = true → history <+: disclosed →
    ∀ F : FourRosterReplay v depth bits base ambient (sourceRounds reference) gates reports
      (π reference) jobs (tapes reference) (recorded history reference),
    ∃ R : FourRosterReplay v depth bits base ambient (sourceRounds tape) gates reports
        (π tape) jobs (tapes tape) (recorded disclosed tape),
      (front.output (front.view x tape (disclosed.take cut))).isSome = true ∧ π tape = π reference ∧
      R.originalWirePlacement = F.originalWirePlacement ∧ R.originalLeafPads = F.originalLeafPads ∧
      R.originalJobSecret = F.originalJobSecret ∧ R.originalRosterKeyTape = F.originalRosterKeyTape ∧
      ∀ q : Transcript, disclosed <+: q →
        context (beforeCCZ.view x tape q) = contextWord v depth bits base (sourceRounds tape) (π tape) jobs
          (tapes tape) (recorded disclosed tape) := by
  intro x μ v depth bits boundary base ambient jobs gates reports p sourceRounds π tapes recorded cut hSuffix
    hLength hPass hDisclosed F
  obtain ⟨⟨A⟩,hStable⟩ := of_accepted_front_with_original_keys hFront hAuth hLayout hCap hFrontCap hContext
    lam C tape history hLength hPass
  have hTake (q : Transcript) (hq : history <+: q) : q.take cut = history := by
    obtain ⟨tail,rfl⟩ := hq
    rw [← hLength,List.take_append_length]
  have hBook : recorded disclosed tape = recorded history tape := (hStable disclosed (hTake disclosed hDisclosed)).1
  let R : FourRosterReplay v depth bits base ambient (sourceRounds tape) gates reports
      (π tape) jobs (tapes tape) (recorded disclosed tape) := hBook.symm ▸ A
  have hSetup : p tape = p reference := congrArg
    (protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length)
    (protocolRosterPlansFromTape_eq_of_drop lam C boundary boundary tape reference le_rfl hSuffix)
  have hTime : sourceRounds tape = sourceRounds reference :=
    congrArg (fun s : RSPPublicSetup => 2*rspAttemptCount s.calibration s.modes.length s.defect+1) hSetup
  have hPerm : π tape = π reference :=
    (protocolPreparationPrivateData_eq_of_drop lam C boundary boundary tape reference le_rfl hSuffix).1
  have hTapes : tapes tape = tapes reference :=
    (protocolPreparationTapes_eq_of_drop lam C boundary boundary tape reference le_rfl hSuffix).2
  have hRecords : recorded disclosed tape = recorded history reference :=
    hBook.trans (congrArg (protocolCCZRecordedKeys S V lam C boundary tape history) hSetup)
  obtain ⟨hPlace,hLeaf,hSecret,hTape⟩ := R.originalRoster_eq_of_recordedData F hTime hPerm hTapes hRecords
  refine ⟨R,?_,hPerm,hPlace,hLeaf,hSecret,hTape,?_⟩
  · rw [hTake _ hDisclosed]
    exact hPass
  · intro q hq
    have hContextAt := (hStable q (hTake q (hDisclosed.trans hq))).2
    exact hContextAt.trans (congrArg (contextWord v depth bits base (sourceRounds tape) (π tape) jobs (tapes tape)) hBook.symm)

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
