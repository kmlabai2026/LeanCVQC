import Theorems.Lem_QSampVerif_ProtocolNativeGraphBellObserver
import Theorems.Lem_QSampVerif_ProtocolNativeGraphPauliRecordedOutput

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open RSPMBQCSharedReplay Distillation MBQCPadWord
open scoped Classical Matrix

attribute [local irreducible] protocolPreparationFrontSetup protocolScale commonInput
  protocolNativeTargetCutOutput NativeFixedTranscript.Path

private abbrev Seed (p : List MBQCCopyPlan) := (Fin (mbqcPlanVertices p) → Key) × Qubits (mbqcPlanVertices p)

set_option linter.defProp false in
/-- Build the common physical selected-row chart from the original
roster alone. The zero key table supplies the typed geometry for
every rank tuple, including tuples with no accepted raw graph path. -/
noncomputable def protocolNativeOriginalGraph_geometryRoster
    {Pprep : ℕ → TargetCircuit → Prover} {offset geometry physicalBase : Str → Str}
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (family : ℕ → TargetCircuit → PublicSource) (b : ℕ) (suffix : Str → Str)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) :=
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let c := protocolCoinPrecision μ
    let boundary := (offset x).length
    let π := protocolPrivatePermutation lam C boundary tape
    let jobs := protocolPreparationJobs lam C
    let tapes := protocolPreparationRunTapes lam C boundary tape
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let start := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
    let count := ((mbqcVerifierCopies 0 0 start plans).map MBQCVerifierCopy.terminalRounds).sum
    (show FourRosterReplay v d c (physicalBase x).length (Pprep lam C).n start
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π jobs tapes (List.replicate count []) from by
      have hPlans : preparationRosterPlans v d c π jobs tapes = plans := by
        unfold plans π tapes protocolRosterPlansFromTape protocolPrivatePermutation
        rfl
      refine ⟨(protocolPreparationRunTapes_length lam C boundary tape).symm,?_,?_,?_,protocolFourSlots_fit lam C⟩
      · rw [hPlans]
        exact (hLayout lam C).2.2 tape
      · rw [hPlans,List.length_replicate]
      · intro u hu
        rw [List.eq_of_mem_replicate hu]
        exact Nat.zero_le 2)

set_option linter.defProp false in
/-- Use the actual original cut at every selected pad table of a fixed
ranked source witness family. The same cut supplies the complete
normalized Pauli and graph Fourier output. -/
noncomputable def protocolNativeGraphSourcePauliSeedReadout_originalRecords_onRoster {O Ref : Type*}
    [Fintype O] [DecidableEq O] [Fintype Ref] [DecidableEq Ref]
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config source geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    (hCCZ : ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained)
    (hTarget : ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained)
    (hMsg : V.msgBound = prior.msgBound) (hCap : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextFront : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (referenceTape : Str) (priorLog : RSPAttemptLog) (decode : Str → Option O)
    {base ambient gates reports : ℕ} {recorded : List Str} :=
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let c := protocolCoinPrecision μ
    let boundary := (offset x).length
    let π := protocolPrivatePermutation lam C boundary referenceTape
    let jobs := protocolPreparationJobs lam C
    let tapes := protocolPreparationRunTapes lam C boundary referenceTape
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    letI : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let stop := 2*N
    let start := stop+1
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let cap := V.msgBound x
    let bell := P.steps[stop]?
    let msg := (rspVerifierTagMessage p.side priorLog).take cap
    fun (R : FourRosterReplay v d c base ambient start gates reports π jobs tapes recorded)
      (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
      (w : Seed plans → Str × Transcript) (log : Seed plans → RSPAttemptLog)
      (hFamily : ∀ s, ProtocolSourceLogRealized S p cap ((w s).1.drop bits) (log s) (w s) ∧
        (w s).1.drop boundary = referenceTape.drop boundary ∧
        protocolRosterPlansFromTape lam C boundary (w s).1 = plans ∧
        originalRSPGraphSeed plans (log s) (w s).1 bits = s ∧ p.modes.length ≤ (log s).retained.length ∧
        rspAttemptChecks p.calibration p.defect p.modes.length (log s) = true ∧
        rspVerifierTagMessage p.side (log s) = rspVerifierTagMessage p.side priorLog ∧
        ∀ raw, rspTagReplyAccepted p.side (log s) raw = rspTagReplyAccepted p.side priorLog raw) =>
      have hSeed (s : Seed plans) : originalRSPGraphSeed plans (log s) (w s).1 bits = s := (hFamily s).2.2.2.1
      have hMessage (s : Seed plans) : rspVerifierTagMessage p.side (log s) = rspVerifierTagMessage p.side priorLog :=
        (hFamily s).2.2.2.2.2.2.1
      have hBell (s : Seed plans) (raw : Str) : rspTagReplyAccepted p.side (log s) raw = rspTagReplyAccepted p.side priorLog raw :=
        (hFamily s).2.2.2.2.2.2.2 raw
      let hRead := protocolNativeGraphSourcePauliSeedReadout_originalRecords (Ref := Ref) front prior V P lam C stop bits p.side
        decode plans hCols w log priorLog R.originalRosterTerminalByLeaf hSeed hMessage hBell
      hRead fun a edge terminal hAccepted =>
        protocolNativeGraphSourceBellReadout_rawObserver (Ref := Ref) hFront hAuth hLayout hRun hFour hCCZ hTarget
          hMsg hCap hClocks hNextFront hNextPrior hAcceptPrior P lam C referenceTape priorLog decode
          R hCols edge terminal w log (msg,reply bell a) hFamily hAccepted

end QSampVerif.HNTest.NativeMeasurement
