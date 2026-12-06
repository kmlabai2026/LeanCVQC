import Theorems.Lem_QSampVerif_ProtocolNativeOriginalGraphObserver
import Theorems.Lem_QSampVerif_ProtocolNativeGraphSeedObserverCoordinates

set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 14600

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RSPMBQCSharedReplay MBQCPadWord TriorthogonalCCZ
open Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationFrontSetup
  protocolNativeTargetCutOutput NativeFixedTranscript.Path

private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)

set_option linter.defProp false in
/-- At one accepted original Bell reply and fixed raw graph and terminal
paths, the actual seed witnesses read through one selected-pad observer.
The result type is inferred from the original readout on the analytic seed. -/
def protocolNativeGraphSourceBellReadout_rawObserver {O Ref : Type*}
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
    let π : Equiv.Perm (Fin (3*7^v)) := protocolPrivatePermutation lam C boundary referenceTape
    let jobs := protocolPreparationJobs lam C
    let tapes := protocolPreparationRunTapes lam C boundary referenceTape
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    letI : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let start := 2*N+1
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    fun (R : FourRosterReplay v d c base ambient start gates reports π jobs tapes recorded)
      (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
      (edge : Path P start (mbqcPlanEdgeRounds plans))
      (terminal : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
      (w : Seed plans → Str × Transcript) (log : Seed plans → RSPAttemptLog) (bell : Str × Str)
      (hFamily : ∀ s, ProtocolSourceLogRealized S p (V.msgBound x) ((w s).1.drop bits) (log s) (w s) ∧
        (w s).1.drop boundary = referenceTape.drop boundary ∧
        protocolRosterPlansFromTape lam C boundary (w s).1 = plans ∧
        originalRSPGraphSeed plans (log s) (w s).1 bits = s ∧ p.modes.length ≤ (log s).retained.length ∧
        rspAttemptChecks p.calibration p.defect p.modes.length (log s) = true ∧
        rspVerifierTagMessage p.side (log s) = rspVerifierTagMessage p.side priorLog ∧
        ∀ raw, rspTagReplyAccepted p.side (log s) raw = rspTagReplyAccepted p.side priorLog raw)
      (hBell : rspTagReplyAccepted p.side priorLog (bell.2.take (V.msgBound x)) = true) =>
      have hSeed (s : Seed plans) : originalRSPGraphSeed plans (log s) (w s).1 bits = s := (hFamily s).2.2.2.1
      have hBellSeed (s : Seed plans) : rspTagReplyAccepted p.side (log s) (bell.2.take (V.msgBound x)) = true :=
        ((hFamily s).2.2.2.2.2.2.2 _).trans hBell
      let hOld := protocolNativeTargetCutOutput_originalGraphObserver hFront hAuth hLayout hRun hFour hCCZ hTarget
        hMsg hCap hClocks hNextFront hNextPrior hAcceptPrior (I := Seed plans) P lam C referenceTape
        w (fun s => (w s).1.drop bits) log (fun _ => bell) decode Ref R hCols edge terminal
        (fun s => (hFamily s).2.1) (fun s => (hFamily s).1) (fun s => (hFamily s).2.2.2.2.1)
        (fun s => (hFamily s).2.2.2.2.2.1) hBellSeed
      protocolNativeTargetCutOutput_graphSeedObserver_onSeed (Ref := Ref)
        P plans front prior V lam C start bits hCols edge terminal R.originalRosterTerminalByLeaf w log (fun _ => bell) decode hSeed hOld

end

end QSampVerif.HNTest.NativeMeasurement
