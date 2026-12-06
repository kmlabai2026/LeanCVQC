import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourcePauliReplay

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 13700
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel MBQCPadWord
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix

attribute [local irreducible] protocolNativeGraphSourceBellReadout protocolRosterPlansFromTape
  protocolPreparationFrontSetup commonInput

private abbrev Ticket := (Qubits 2 × Bool) × Qubits 4
private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × Qubits (mbqcPlanVertices plans)

/-- The actual original raw source cell supplies the representative
table used by the Pauli source readout. Every matched ticket uses an
authenticated source transcript and the representative of its own
long graph key and sweep mask. -/
theorem protocolNativeGraphSourcePauliSeedReadout_referenceCell {O R B I : Type*}
    [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R] [Fintype I]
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
    let read (P : Prover) (w : Str × Transcript) (log : RSPAttemptLog) (o : O)
        (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R) (ψ : B → ℂ) (η : R → ℂ)
        (F G : I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ) :=
      protocolNativeGraphSourcePauliSeedReadout front prior V P lam C (2*N) bits p.side decode o plans w log E ψ η F G
    ∀ (_A : RSPPreparedSourceAdvice S p.security p.depth cap) (_hCode : p.evalCode = sourceCircuit.code)
      {packetSize data gates reports : ℕ} (_hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports),
    reports ≤ cap → 9 ≤ cap →
    ∀ (marks : Finset (RSPTagVertex p.side)) (tags : Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel)
      (setup : Fin N → RSPAttemptSetupCoins p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth),
    let coins := rspSourceSectionCoins setup cipher
    let pick := rspIndexedChoice p.calibration K p.defect coins
    ∀ (clock : ℕ), clock = K →
    let windows := rspSourceKeepWindows pick clock N
    ∀ {defects : Fin windows.before.length → Option SourceDefectFamily}
      (path : NativeSourceLowFixedPath P₀ S p.security p.depth windows defects)
      (hSlots : m ≤ windows.before.length) (_hFull : windows.before.length = p.side*p.side),
    let hFit : m ≤ (rspKeptIndices pick clock N).length :=
      hSlots.trans (by rw [← (rspSourceKeepWindows_spec pick clock N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick clock N m hFit
    let mode (j : Fin m) := decide (p.modes.getD j.val .computational = .computational)
    let priorLog := (path.log K).withCheckedTags p.side marks tags
    path.request = rspIndexedRequest p.calibration p.defect p.modes coins →
    path.decode = sourceFirstDecoder p.evalCode → rspAttemptChecks p.calibration p.defect K (path.log K) = true →
    ∃ (rl : Seed plans → RSPAttemptLog) (rwitness : Seed plans → Str × Transcript),
      (∀ seed, ProtocolSourceLogRealized S p cap ((rwitness seed).1.drop bits) (rl seed) (rwitness seed) ∧
        (rwitness seed).1.drop boundary = after ∧
        protocolRosterPlansFromTape lam C boundary (rwitness seed).1 = plans ∧
        originalRSPGraphSeed plans (rl seed) (rwitness seed).1 bits = seed ∧
        K ≤ (rl seed).retained.length ∧ rspAttemptChecks p.calibration p.defect K (rl seed) = true ∧
        rspVerifierTagMessage p.side (rl seed) = rspVerifierTagMessage p.side priorLog ∧
        ∀ raw, rspTagReplyAccepted p.side (rl seed) raw = rspTagReplyAccepted p.side priorLog raw) ∧
      ∀ (tickets : Fin m → Ticket) (unused : Fin windows.before.length → Bool) (mask : Qubits m),
      let request := rspIndexedRequest p.calibration p.defect p.modes (originalGraphReticketCoins site tickets coins)
      let answer (i : Fin windows.before.length) := if hi : i.val < m then (tickets ⟨i.val,hi⟩).1.2 else unused i
      let path' := path.withFreshLabels request (path.computationReplies answer)
      let log := (path'.log K).withCheckedTags p.side marks tags
      let later := List.ofFn (originalRSPGraphSeedWord (fun j => (tickets j).2))++List.ofFn mask++after
      let seed := ((nativeSourceComputationKeyTableRegroup mode tickets).1,mask)
      (∀ j : Fin m, let i := j.castLE hSlots; (defects i).isSome = true →
        nativeSourceLowActiveKeptLabel (defects i) (path.raw i).2 0 = (tickets j).1.2) →
      rspAttemptChecks p.calibration p.defect K log = true ∧
      (∃ actual, ProtocolSourceLogRealized S p cap later log actual) ∧
      ∀ actual, ProtocolSourceLogRealized S p cap later log actual →
      ∀ (P : Prover) (o : O) (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R) (ψ : B → ℂ) (η : R → ℂ)
        (F G : I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ),
      read P actual log o E ψ η F G = read P (rwitness seed) (rl seed) o E ψ η F G := by
  intro x boundary plans p inst K N bits m cap after read A hCode packetSize data gates reports hPackets hReport hNine
    marks tags setupCoins cipher coins pick clock hClock
  subst clock
  intro windows defects path hSlots hFull hFit site mode priorLog hRequest hDecode hScore
  let _ : NeZero p.side := inst
  have hReference := protocolNativeGraphSourceBellReadout_referenceCell
    (O := O) (R := R) (B := B) (I := I) (T := Unit) hFront hAuth hLayout hRun hFour hCCZ hTarget hMsg hCap hClocks
    hNextFront hNextPrior hAcceptPrior P₀ lam C decode referenceTape
  have hSource := hReference A hCode hPackets hReport hNine
  have hRaw := hSource marks tags setupCoins cipher (defects := defects)
  have hPath := hRaw path
  have hSlotsFull := hPath hSlots hFull
  have hRequestFull := hSlotsFull hRequest
  have hDecodedFull := hRequestFull hDecode
  have hPassed := hDecodedFull hScore
  obtain ⟨rl,rwitness,hFamily,hCell⟩ := hPassed
  refine ⟨rl,rwitness,hFamily,?_⟩
  intro tickets unused mask request answer path' log later seed hCompatible
  have hAt := hCell tickets unused mask
  have hMatch := hAt hCompatible
  obtain ⟨hExists,hSame⟩ := hMatch
  let hMode := (protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.2
  have hGuard := (path.graphTickets_cell P₀ p.calibration p.defect p.modes hMode coins plans marks tags
    hSlots hFull tickets unused hRequest).1.1
  let score (k : ℕ) (u : NativeSourceLowFixedPath P₀ S p.security p.depth windows defects) :=
    rspAttemptChecks p.calibration p.defect k ((u.log k).withCheckedTags p.side marks tags)
  change score (p.side*p.side) path' = score (p.side*p.side) path at hGuard
  have hPriorScore : score K path = true := by
    unfold score
    rw [RSPAttemptLog.withCheckedTags_score]
    exact hScore
  refine ⟨?_,hExists,?_⟩
  · change score K path' = true
    have hKMode : K = p.side*p.side := hMode
    rw [hKMode] at hPriorScore ⊢
    exact hGuard.trans hPriorScore
  intro actual hActual P o E ψ η F G
  have h := hSame actual hActual P o E ψ ψ (Matrix.replicateCol Unit η) (1 : Matrix R R ℂ) F G
  unfold read protocolNativeGraphSourcePauliSeedReadout
  have hSeedRep : originalRSPGraphSeed plans (rl seed) (rwitness seed).1 bits = seed := (hFamily seed).2.2.2.1
  rw [hSeedRep]
  exact h

end QSampVerif.HNTest.NativeMeasurement
