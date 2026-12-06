import Theorems.Lem_QSampVerif_NativeSourceLowGraphSeedFamily
import Theorems.Lem_QSampVerif_NativeSourceLowGraphTicketWitness
import Theorems.Lem_QSampVerif_ProtocolNativeGraphTicketRepresentative

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 14300

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel MarkedSourcePrepass NativeFixedTranscript
open RSPMBQCSharedReplay MBQCPadWord TriorthogonalCCZ
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup

private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)
private abbrev Ticket := (Qubits 2 × Bool) × Qubits 4

/-- A passing original source cell supplies one complete family of
physical graph witnesses with the authenticated roster of the reference
tape. Every compatible reticketing has an original realization and can
use the reader of its exact seed, including if the caller chooses a
different realization of the same log and post-source tape. -/
theorem protocolNativeGraphSourceBellReadout_referenceCell {O R B I T : Type*}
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
    (P₀ : Prover) (lam : ℕ) (C : TargetCircuit) (decode : Str → Option O) (referenceTape : Str) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let _ : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let cap := V.msgBound x
    let after := referenceTape.drop boundary
    let read (P : Prover) (w : Str × Transcript) (log : RSPAttemptLog) (seed : Seed plans) (o : O)
        (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R) (ψ φ : B → ℂ) (U : Matrix R T ℂ)
        (aux : Matrix R R ℂ) (F G : I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ) :=
      let next := retainedNext plans (rspMBQCKeyList log m (mbqcKeyTape w.1 bits m)) (mbqcMaskTape w.1 bits m) front x
      protocolNativeGraphSourceBellReadout front prior V P lam C w.1 (2*N) p.side w.2 log decode o plans next seed E ψ φ U aux F G
    ∀ (_A : RSPPreparedSourceAdvice S p.security p.depth cap) (_hCode : p.evalCode = sourceCircuit.code)
      {packetSize data gates reports : ℕ} (_hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports),
    reports ≤ cap → 9 ≤ cap →
    ∀ (marks : Finset (RSPTagVertex p.side)) (tags : Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel)
      (setup : Fin N → RSPAttemptSetupCoins p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth),
    let coins := rspSourceSectionCoins setup cipher
    let pick := rspIndexedChoice p.calibration K p.defect coins
    let windows := rspSourceKeepWindows pick K N
    ∀ {defects : Fin windows.before.length → Option SourceDefectFamily}
      (path : NativeSourceLowFixedPath P₀ S p.security p.depth windows defects)
      (hSlots : m ≤ windows.before.length) (_hFull : windows.before.length = p.side*p.side),
    let hFit : m ≤ (rspKeptIndices pick K N).length :=
      hSlots.trans (by rw [← (rspSourceKeepWindows_spec pick K N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick K N m hFit
    let mode (j : Fin m) := decide (p.modes.getD j.val .computational = .computational)
    let priorLog := (path.log K).withCheckedTags p.side marks tags
    path.request = rspIndexedRequest p.calibration p.defect p.modes coins →
    path.decode = sourceFirstDecoder p.evalCode → rspAttemptChecks p.calibration p.defect K (path.log K) = true →
    ∃ (representativeLog : Seed plans → RSPAttemptLog) (representative : Seed plans → Str × Transcript),
      (∀ seed, ProtocolSourceLogRealized S p cap ((representative seed).1.drop bits) (representativeLog seed) (representative seed) ∧
        (representative seed).1.drop boundary = after ∧
        protocolRosterPlansFromTape lam C boundary (representative seed).1 = plans ∧
        originalRSPGraphSeed plans (representativeLog seed) (representative seed).1 bits = seed ∧
        K ≤ (representativeLog seed).retained.length ∧ rspAttemptChecks p.calibration p.defect K (representativeLog seed) = true ∧
        rspVerifierTagMessage p.side (representativeLog seed) = rspVerifierTagMessage p.side priorLog ∧
        ∀ raw, rspTagReplyAccepted p.side (representativeLog seed) raw = rspTagReplyAccepted p.side priorLog raw) ∧
      ∀ (tickets : Fin m → Ticket) (unused : Fin windows.before.length → Bool) (mask : Fin m → Bool),
      let request := rspIndexedRequest p.calibration p.defect p.modes (originalGraphReticketCoins site tickets coins)
      let answer (i : Fin windows.before.length) := if hi : i.val < m then (tickets ⟨i.val,hi⟩).1.2 else unused i
      let path' := path.withFreshLabels request (path.computationReplies answer)
      let log := (path'.log K).withCheckedTags p.side marks tags
      let later := List.ofFn (originalRSPGraphSeedWord (fun j => (tickets j).2))++List.ofFn mask++after
      let seed := ((nativeSourceComputationKeyTableRegroup mode tickets).1,mask)
      (∀ j : Fin m, let i := j.castLE hSlots; (defects i).isSome = true →
        nativeSourceLowActiveKeptLabel (defects i) (path.raw i).2 0 = (tickets j).1.2) →
      (∃ actual, ProtocolSourceLogRealized S p cap later log actual) ∧
      ∀ actual, ProtocolSourceLogRealized S p cap later log actual →
      ∀ (P : Prover) (o : O) (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R) (ψ φ : B → ℂ) (U : Matrix R T ℂ)
        (aux : Matrix R R ℂ) (F G : I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ),
      read P actual log (originalRSPGraphSeed plans log actual.1 bits) o E ψ φ U aux F G =
        read P (representative seed) (representativeLog seed) seed o E ψ φ U aux F G := by
  intro x boundary plans p inst K N bits m cap after read A hCode packetSize data gates reports hPackets hReport hNine
    marks tags setupCoins cipher coins pick windows defects path hSlots hFull hFit site mode priorLog hRequest hDecode hScore
  let _ : NeZero p.side := inst
  have hMode : K = p.side*p.side := (protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.2
  have hPrior : rspAttemptChecks p.calibration p.defect K priorLog = true := by
    unfold priorLog
    rw [RSPAttemptLog.withCheckedTags_score]
    exact hScore
  have hBoundary : boundary = bits+(4*m+m) := by
    have hOffset : offset x = unary (rspFrontPreparationOffset S p plans) := (hFront lam C referenceTape).2.2.2.2.1
    have h := (congrArg List.length hOffset).trans List.length_replicate
    change boundary = bits+4*m+m at h
    exact h.trans (Nat.add_assoc ..)
  obtain ⟨representativeLog,representative,hFamily⟩ := path.originalGraphSeedFamily p P₀ cap A hCode hPackets hReport hNine
    plans after marks tags setupCoins cipher hRequest hDecode hSlots hFull.ge hScore
  refine ⟨representativeLog,representative,?_,?_⟩
  · intro seed
    obtain ⟨hReal,hAfter,hSeed,hKeep,hScore,hMessage,hReplies⟩ := hFamily seed
    have hDrop : (representative seed).1.drop boundary = after := hBoundary.symm ▸ hAfter
    have hPlans : protocolRosterPlansFromTape lam C boundary (representative seed).1 = plans :=
      protocolRosterPlansFromTape_eq_of_drop lam C boundary boundary (representative seed).1 referenceTape le_rfl hDrop
    exact ⟨hReal,hDrop,hPlans,hSeed,hKeep,hScore,hMessage,hReplies⟩
  · intro tickets unused mask request answer path' log later seed hCompatible
    have hOpened := path.graphTickets_realized p P₀ cap A hCode hPackets hReport hNine plans after marks tags
      setupCoins cipher hSlots hFull tickets unused mask hMode hRequest hDecode hCompatible
    have hData := hOpened
    obtain ⟨opened,hOpen,hAfter,_,_,_,_,_⟩ := hData
    refine ⟨⟨opened,hOpen⟩,?_⟩
    intro actual hActual P o E ψ φ U aux F G
    have hTail : actual.1.drop bits = opened.1.drop bits := hActual.2.1.trans hOpen.2.1.symm
    have hDrop : actual.1.drop boundary = after := by
      rw [hBoundary,← List.drop_drop,hTail,List.drop_drop,hAfter]
    have hPlans : plans = protocolRosterPlansFromTape lam C boundary actual.1 :=
      (protocolRosterPlansFromTape_eq_of_drop lam C boundary boundary actual.1 referenceTape le_rfl hDrop).symm
    exact protocolNativeGraphSourceBellReadout_ticketRepresentative hFront hAuth hLayout hRun hFour hCCZ hTarget
      hMsg hCap hClocks hNextFront hNextPrior hAcceptPrior P lam C decode o actual later after log priorLog plans hPlans
      seed representative representativeLog E ψ φ U aux F G hActual hOpened hFamily hPrior

end

end QSampVerif.HNTest.NativeMeasurement
