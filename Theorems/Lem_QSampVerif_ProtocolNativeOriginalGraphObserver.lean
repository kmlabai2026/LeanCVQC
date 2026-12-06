import Theorems.Lem_QSampVerif_ProtocolNativeGraphSeedObserver
import Theorems.Lem_QSampVerif_ProtocolNativeGraphObserverGuard
import Theorems.Lem_QSampVerif_ProtocolNativeGraphObserverContinuation

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 14500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RSPMBQCSharedReplay MBQCPadWord
open TriorthogonalCCZ
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationFrontSetup NativeFixedTranscript.Path

private theorem originalGraphSeedHistory_length (P : Prover) (plans : List MBQCCopyPlan) (V : ClassicalVerifier)
    (x : Str) (start : ℕ) (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (keys : List Key) (mask : Str) :
    (originalGraphSeedHistory P plans V x start a b keys mask).length =
      mbqcPlanEdgeRounds plans+(mbqcOriginalTerminalSizes plans).sum := by
  unfold originalGraphSeedHistory
  simp only [adaptiveResourceHistory_length,List.length_nil,zero_add]

/-- The actual downstream verifier after the original accepted graph
has one linear observer on each selected pad table. The source and Bell
proofs select genuine original witnesses, and every original raw response
remains on its literal readout branch. -/
theorem protocolNativeTargetCutOutput_originalGraphObserver
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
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
    {I O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (referenceTape : Str)
    (w : I → Str × Transcript) (later : I → Str) (log : I → RSPAttemptLog) (bell : I → Str × Str)
    (decode : Str → Option O) (Ref : Type*) [Fintype Ref] [DecidableEq Ref]
    {base ambient gates reports : ℕ} {recorded : List Str} :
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
    let _ : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let start : ℕ := 2*N+1
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let e : ℕ := mbqcPlanEdgeRounds plans
    let t : ℕ := (mbqcOriginalTerminalSizes plans).sum
    let m := mbqcPlanVertices plans
    let seed (i : I) := originalRSPGraphSeed plans (log i) (w i).1 bits
    let before (i : I) := (w i).2++[bell i]
    let keys (i : I) := rspMBQCKeyList (log i) m (mbqcKeyTape (w i).1 bits m)
    let mask (i : I) := mbqcMaskTape (w i).1 bits m
    ∀ (R : FourRosterReplay v d c base ambient start gates reports π jobs tapes recorded)
      (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
      (a : Path P start (mbqcPlanEdgeRounds plans))
      (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum),
    let tail (i : I) : Transcript := originalGraphSeedHistory P plans front x start a b (keys i) (mask i)
    let history i := before i++tail i
    let read (i : I) : Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ) := protocolNativeTargetCutOutput front prior V P lam C (w i).1 (front.rounds x) (history i) decode
    let pad (i : I) := mbqcOriginalRosterSeedTerminalPads P plans Ref front x start hCols a (seed i) ∘ R.originalRosterTerminalByLeaf
    (∀ i, (w i).1.drop boundary = referenceTape.drop boundary) →
    (∀ i, ProtocolSourceLogRealized S p (V.msgBound x) (later i) (log i) (w i)) →
    (∀ i, p.modes.length ≤ (log i).retained.length) →
    (∀ i, rspAttemptChecks p.calibration p.defect p.modes.length (log i) = true) →
    (∀ i, rspTagReplyAccepted p.side (log i) ((bell i).2.take (V.msgBound x)) = true) →
    ∃ observer : ((Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)) → ZMod 2 × ZMod 2) →
        Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ),
      (∀ table, observer table = 0 ∨ ∃ i, (front.output (front.view x (w i).1 (history i))).isSome = true ∧
        pad i = table ∧ observer table = read i) ∧
      ∀ i, validateCopies plans 0 (keys i) (mask i) front x (tail i) = true → observer (pad i) = read i := by
  intro x μ v d c boundary π jobs tapes plans p inst N start bits e t m seed before keys mask R hCols a b
    tail history read pad hSame hWitness hKeep hScore hBell
  let path : Path P start (e+t) := appendPath P start e t a b
  let _ : NeZero p.side := inst
  have hCompiled (i : I) : plans = protocolRosterPlansFromTape lam C boundary (w i).1 :=
    protocolRosterPlansFromTape_eq_of_drop lam C boundary boundary referenceTape (w i).1 le_rfl (hSame i).symm
  have hGuard (i : I) : front.rounds x = start+(e+t) ∧
      ((front.output (front.view x (w i).1 (history i))).isSome = true ↔
        validateCopies plans 0 (keys i) (mask i) front x (tail i) = true) := by
    have h := protocolNativeOriginalGraphGuard_onPlans hFront hCap hNextFront P lam C (w i).1 (later i)
      (w i).2 (log i) (bell i) plans (hCompiled i) (hWitness i) (hKeep i) (hScore i) (hBell i)
    exact ⟨h.1,h.2 path⟩
  have hLen (i : I) : (history i).length = front.rounds x := by
    have hBefore : (before i).length = start := by
      simp only [before,List.length_append,List.length_singleton,(hWitness i).1,start,N]
    have hTail : (tail i).length = e+t := originalGraphSeedHistory_length P plans front x start a b (keys i) (mask i)
    change (before i++tail i).length = _
    rw [List.length_append,hBefore,hTail,(hGuard i).1]
  refine protocolNativeTargetCutOutput_graphSeedObserver hCap P lam C boundary referenceTape p w later log bell decode
    Ref R hCols a b hSame hWitness (fun i => (hGuard i).2.mpr) ?_
  intro i j hI hJ hWords
  exact protocolNativeTargetCutOutput_of_commonSelectedTerminalKeys hFront hAuth hLayout hRun hFour hCCZ hTarget
    hMsg hCap hClocks hNextPrior hAcceptPrior P decode lam C referenceTape (w i).1 (w j).1 (history i) (history j)
    (hLen i) (hLen j) hI hJ (hSame i) (hSame j) hWords

end

end QSampVerif.HNTest.NativeMeasurement
