import Theorems.Lem_QSampVerif_ProtocolNativeGraphFourRepresentatives
import Theorems.Lem_QSampVerif_ProtocolNativeGraphPauliRecordedOutput

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 11500
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open RSPMBQCSharedReplay MBQCPadWord TriorthogonalCCZ RealCompilerLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationFrontSetup
  protocolPreparationRunTapes FourRosterReplay.originalRosterTerminalByLeaf

private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × Qubits (mbqcPlanVertices plans)

private abbrev Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)

private theorem originalGraphSeedAccepted
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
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
    let cap := V.msgBound x
    let _ : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    ∀ (e : Path P start (mbqcPlanEdgeRounds plans))
      (t : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum) (s : Seed plans),
    let tail := originalGraphSeedHistory P plans front x start e t (List.ofFn s.1) (List.ofFn s.2)
    ProtocolSourceLogRealized S p cap later log (tape,sourceHistory) →
    p.modes.length ≤ log.retained.length →
    originalRSPGraphSeed plans log tape bits = s →
    (front.output (front.view x tape ((sourceHistory++[bell])++tail))).isSome = true →
    rspTagReplyAccepted p.side log (bell.2.take cap) = true ∧
      validateCopies plans 0 (List.ofFn s.1) (List.ofFn s.2) front x tail = true := by
  subst plans
  rcases bell with ⟨msg,raw⟩
  intro x p N start bits cap inst e t s tail hReal hKeep hSeed hSome
  let plans := protocolRosterPlansFromTape lam C (offset x).length tape
  let keys := rspMBQCKeyList log (mbqcPlanVertices plans) (mbqcKeyTape tape bits (mbqcPlanVertices plans))
  let mask := mbqcMaskTape tape bits (mbqcPlanVertices plans)
  have hKeys : List.ofFn s.1 = keys :=
    (congrArg (fun z : Seed plans => List.ofFn z.1) hSeed).symm.trans (originalRSPGraphSeed_keyList plans log tape bits)
  have hMask : List.ofFn s.2 = mask := (congrArg (fun z : Seed plans => List.ofFn z.2) hSeed).symm
  let physical := originalGraphSeedHistory P plans front x start e t keys mask
  have hTail : tail = physical := by
    change originalGraphSeedHistory P plans front x start e t (List.ofFn s.1) (List.ofFn s.2) = physical
    rw [hKeys,hMask]
  have hAccept := (protocolNativeOriginalGraphCut_of_bell hFront hCap hNext P lam C tape later sourceHistory log msg raw hReal hKeep).2
    (appendPath P start (mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum e t)
  have hPhysical : (front.output (front.view x tape ((sourceHistory++[(msg,raw)])++physical))).isSome = true := by
    rw [← hTail]
    exact hSome
  have h := hAccept.2.2.mp hPhysical
  change ((rspAttemptChecks p.calibration p.defect p.modes.length log && @rspTagReplyAccepted p.side inst log (raw.take cap)) &&
    validateCopies plans 0 keys mask front x physical) = true at h
  simp only [Bool.and_eq_true] at h
  have hBell := h.1.2
  have hValid := h.2
  refine ⟨hBell,?_⟩
  rw [hKeys,hMask,hTail]
  exact hValid

/-- A literal recorded graph reader with no accepted seed is zero.
When a seed passes, the same accepted continuation represents the
entire original selected-pad fiber needed by the Four and CCZ folds. -/
theorem protocolNativeOriginalGraph_fourPadFamily_onRecord
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank context : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCap : V.msgBound = beforeCCZ.msgBound) (hFrontCap : beforeCCZ.msgBound = front.msgBound)
    (hContext : ProtocolFourRosterContextSpec beforeCCZ offset bank context)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (reference : Str) (priorLog : RSPAttemptLog)
    {referenceKeys : List Str} :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let coinBits := protocolCoinPrecision μ
    let boundary := (offset x).length
    let π := protocolPrivatePermutation lam C boundary reference
    let jobs := protocolPreparationJobs lam C
    let tapes := protocolPreparationRunTapes lam C boundary reference
    let plans := protocolRosterPlansFromTape lam C boundary reference
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let _ : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let stop := 2*N
    let start := stop+1
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let cap := V.msgBound x
    let edge := mbqcPlanEdgeRounds plans
    let terminal := (mbqcOriginalTerminalSizes plans).sum
    let decode s := nativeOutputWord (compiledTargetCircuit lam C).outW.length (some s)
    let Bell := Outcome P.steps[stop]?
    let Read := (Rows v d jobs → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ]
      (Qubits (compiledTargetCircuit lam C).outW.length → ℂ)
    ∀ (R : FourRosterReplay v d coinBits (physicalBase x).length (Pprep lam C).n start
        (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π jobs tapes referenceKeys)
      (w : Seed plans → Str × Transcript) (log : Seed plans → RSPAttemptLog)
      (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
      (a : Bell) (e : Path P start edge) (t : Path P (start+edge) terminal)
      (observe : Bell → Path P start edge → Path P (start+edge) terminal → Read),
    (∀ s, ProtocolSourceLogRealized S p cap ((w s).1.drop bits) (log s) (w s) ∧
      (w s).1.drop boundary = reference.drop boundary ∧
      originalRSPGraphSeed plans (log s) (w s).1 bits = s ∧ p.modes.length ≤ (log s).retained.length ∧
      rspAttemptChecks p.calibration p.defect p.modes.length (log s) = true ∧
      ∀ raw, rspTagReplyAccepted p.side (log s) raw = rspTagReplyAccepted p.side priorLog raw) →
    protocolNativeGraphOriginalRecordedObserverSupported (Ref := Ref) front prior V P lam C stop p.side decode
      plans hCols w priorLog R.originalRosterTerminalByLeaf observe →
    protocolNativeGraphOriginalRecordedObserverRepresents (Ref := Ref) front prior V P lam C stop p.side decode
      plans hCols w priorLog R.originalRosterTerminalByLeaf observe →
    (∀ table, observe a e t table = 0) ∨
      ProtocolNativeOriginalGraphPadFamily S b front prior V Pprep suffix offset physicalBase family lam C P reference
        (observe a e t) := by
  intro x μ v d coinBits boundary π jobs tapes plans p inst N stop start bits cap edge terminal decode Bell Read
    R w log hCols a e t observe hSource hObserve hRepresents
  let _ : NeZero p.side := inst
  let bell := ((rspVerifierTagMessage p.side priorLog).take cap,reply P.steps[stop]? a)
  let tail (s : Seed plans) := originalGraphSeedHistory P plans front x start e t (List.ofFn s.1) (List.ofFn s.2)
  let pass (s : Seed plans) := validateCopies plans 0 (List.ofFn s.1) (List.ofFn s.2) front x (tail s) = true
  let bellPass := rspTagReplyAccepted p.side priorLog (bell.2.take cap) = true
  by_cases hAny : bellPass ∧ ∃ s, pass s
  · right
    have hEveryBell (s : Seed plans) : rspTagReplyAccepted p.side (log s) (bell.2.take cap) = true :=
      ((hSource s).2.2.2.2.2 _).trans hAny.1
    exact protocolNativeOriginalGraph_fourRepresentatives hFront hAuth hLayout hCap hFrontCap hContext hNext
      (Ref := Ref) P lam C reference bell R w (fun s => (w s).1.drop bits) log hCols e t
      (fun s => (hSource s).2.2.1) (fun s => (hSource s).2.1) (fun s => (hSource s).1)
      (fun s => (hSource s).2.2.2.1) (fun s => (hSource s).2.2.2.2.1)
      hEveryBell hAny.2 (observe a e t) (hRepresents a e t hAny.1)
  · left
    intro table
    rcases hObserve a e t table with hZero | ⟨s,hSome,_,_⟩
    · exact hZero
    let tape := (w s).1
    have hPlan : plans = protocolRosterPlansFromTape lam C boundary tape :=
      (protocolRosterPlansFromTape_eq_of_drop lam C boundary boundary tape reference le_rfl (hSource s).2.1).symm
    have hAccepted := originalGraphSeedAccepted hFront (hCap.trans hFrontCap) hNext P lam C tape (tape.drop bits)
      (w s).2 (log s) bell plans hPlan e t s (hSource s).1 (hSource s).2.2.2.1 (hSource s).2.2.1 hSome
    have hBell : bellPass := ((hSource s).2.2.2.2.2 _).symm.trans hAccepted.1
    exact (hAny ⟨hBell,s,hAccepted.2⟩).elim

end

end QSampVerif.HNTest.NativeMeasurement
