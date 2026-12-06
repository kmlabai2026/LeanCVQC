import Theorems.Lem_QSampVerif_ProtocolNativeGraphBellWitnessInvariant

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 13300

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RSPMBQCSharedReplay MBQCPadWord TriorthogonalCCZ
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup

private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)

/-- The entire post-source graph tape and the same recorded log fix the
seed even when the original source tape prefix is arbitrary. -/
theorem originalRSPGraphSeed_eq_of_drop (plans : List MBQCCopyPlan) (log : RSPAttemptLog)
    (bits : ℕ) (left right : Str) (hDrop : left.drop bits = right.drop bits) :
    originalRSPGraphSeed plans log left bits = originalRSPGraphSeed plans log right bits := by
  have hBit (j : ℕ) : left.getD (bits+j) false = right.getD (bits+j) false := by
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_drop] using
      congrArg (fun w : Str => w.getD j false) hDrop
  have hKeys : mbqcKeyTape left bits (mbqcPlanVertices plans) = mbqcKeyTape right bits (mbqcPlanVertices plans) := by
    unfold mbqcKeyTape
    exact congrArg List.ofFn (funext (fun j => hBit j.val))
  unfold originalRSPGraphSeed
  dsimp only
  rw [hKeys]
  exact Prod.ext rfl (funext (fun j => by simpa only [Nat.add_assoc] using hBit (4*mbqcPlanVertices plans+j.val)))

/-- For one original source ticket, any exact realization of its raw
cell gives the Bell readout of the representative at its analytic seed.
The raw cell provides an opened witness and the family provides a
realization of every seed at the same original suffix. This also applies
to an arbitrary witness chosen by the grouped source effect. -/
theorem protocolNativeGraphSourceBellReadout_ticketRepresentative {O R B I T : Type*}
    [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R] [Fintype I] [Fintype T]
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
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (decode : Str → Option O) (o : O)
    (actual : Str × Transcript) (later after : Str) (log priorLog : RSPAttemptLog)
    (plans : List MBQCCopyPlan) (hPlans : plans = protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length actual.1)
    (seed : Seed plans) (representative : Seed plans → Str × Transcript) (representativeLog : Seed plans → RSPAttemptLog)
    (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R) (ψ φ : B → ℂ) (U : Matrix R T ℂ)
    (aux : Matrix R R ℂ) (K L : I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ) :
    let x := commonInput lam C
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let _ : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let cap := V.msgBound x
    let next (w : Str × Transcript) (l : RSPAttemptLog) :=
      retainedNext plans (rspMBQCKeyList l m (mbqcKeyTape w.1 bits m)) (mbqcMaskTape w.1 bits m) front x
    let score (l : RSPAttemptLog) := rspAttemptChecks p.calibration p.defect p.modes.length l
    ProtocolSourceLogRealized S p cap later log actual →
    (∃ opened, ProtocolSourceLogRealized S p cap later log opened ∧
      opened.1.drop (bits+(4*m+m)) = after ∧ originalRSPGraphSeed plans log opened.1 bits = seed ∧
      p.modes.length ≤ log.retained.length ∧ score log = score priorLog ∧
      rspVerifierTagMessage p.side log = rspVerifierTagMessage p.side priorLog ∧
      ∀ raw, rspTagReplyAccepted p.side log raw = rspTagReplyAccepted p.side priorLog raw) →
    (∀ s, ProtocolSourceLogRealized S p cap ((representative s).1.drop bits) (representativeLog s) (representative s) ∧
      (representative s).1.drop (bits+(4*m+m)) = after ∧
      originalRSPGraphSeed plans (representativeLog s) (representative s).1 bits = s ∧
      p.modes.length ≤ (representativeLog s).retained.length ∧ score (representativeLog s) = true ∧
      rspVerifierTagMessage p.side (representativeLog s) = rspVerifierTagMessage p.side priorLog ∧
      ∀ raw, rspTagReplyAccepted p.side (representativeLog s) raw = rspTagReplyAccepted p.side priorLog raw) →
    score priorLog = true →
    protocolNativeGraphSourceBellReadout front prior V P lam C actual.1 (2*N) p.side actual.2 log decode o plans
      (next actual log) (originalRSPGraphSeed plans log actual.1 bits) E ψ φ U aux K L =
    protocolNativeGraphSourceBellReadout front prior V P lam C (representative seed).1 (2*N) p.side (representative seed).2
      (representativeLog seed) decode o plans (next (representative seed) (representativeLog seed)) seed E ψ φ U aux K L := by
  intro x p inst N bits m cap next score hActual hOpened hFamily hPrior
  let _ : NeZero p.side := inst
  obtain ⟨opened,hOpen,hAfter,hSeed,hKeep,hScore,hMessage,hReplies⟩ := hOpened
  obtain ⟨hRep,hRepAfter,hRepSeed,hRepKeep,hRepScore,hRepMessage,hRepReplies⟩ := hFamily seed
  have hTail : actual.1.drop bits = opened.1.drop bits := hActual.2.1.trans hOpen.2.1.symm
  have hActualSeed := (originalRSPGraphSeed_eq_of_drop plans log bits actual.1 opened.1 hTail).trans hSeed
  have hBoundary : (offset x).length = bits+(4*m+m) := by
    have hFrontAt := (hFront lam C actual.1).2.2.2.2.1
    rw [← hPlans] at hFrontAt
    have hLen := (congrArg List.length hFrontAt).trans List.length_replicate
    change (offset x).length = bits+4*m+m at hLen
    exact hLen.trans (Nat.add_assoc ..)
  have hSame : actual.1.drop (offset x).length = (representative seed).1.drop (offset x).length := by
    rw [hBoundary,← List.drop_drop,hTail,List.drop_drop,hAfter,hRepAfter]
  have hQuestion : (rspVerifierTagMessage p.side log).take cap =
      (rspVerifierTagMessage p.side (representativeLog seed)).take cap :=
    congrArg (List.take cap) (hMessage.trans hRepMessage.symm)
  have hGuard (raw : Str) :
      (score log && rspTagReplyAccepted p.side log (raw.take cap)) =
      (score (representativeLog seed) && rspTagReplyAccepted p.side (representativeLog seed) (raw.take cap)) := by
    rw [hScore,hPrior,hRepScore,hReplies,hRepReplies]
  have h := protocolNativeGraphSourceBellReadout_eq_of_realizedGraphSeed hFront hAuth hLayout hRun hFour hCCZ hTarget
    hMsg hCap hClocks hNextFront hNextPrior hAcceptPrior P lam C decode o actual (representative seed) later
    ((representative seed).1.drop bits) log (representativeLog seed) plans hPlans seed E ψ φ U aux K L
    hSame hActual hRep hKeep hRepKeep hActualSeed hRepSeed hQuestion (fun a => hGuard (reply P.steps[2*N]? a))
  rw [hRepSeed] at h
  exact h

end

end QSampVerif.HNTest.NativeMeasurement
