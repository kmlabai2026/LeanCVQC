import Theorems.Lem_QSampVerif_ProtocolNativePristineAuthenticatedCell

set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel MBQCPadWord Distillation
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolNativePristinePhysicalSourceBranch protocolNativeGraphSourcePauliOnSeed
  protocolPreparationFrontSetup protocolRosterPlansFromTape commonInput

private abbrev Ticket := (Qubits 2 × Bool) × Qubits 4
private abbrev Seed (m : ℕ) := (Fin m → Key) × Qubits m

/-- The exact authenticated source cell can be read on any named
schedule proved to equal its literal keep schedule. This keeps the
dependent retained-window chart intact for callers. -/
theorem protocolNativePristinePhysicalSourceBranch_authenticatedSchedule {O : Type*} [Fintype O] [DecidableEq O]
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
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (decode : Str → Option O) (referenceTape : Str)
    {t : ℕ} (q : Fin t → Fin 4) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let originalSetup := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    ∀ (p : RSPPublicSetup) (hp : p = originalSetup),
    let hPublic : p.Valid :=
      hp.symm ▸ protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
    let r := p.side
    let _ : NeZero r := ⟨hPublic.2.2.2.1.ne'⟩
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let cap := V.msgBound x
    let after := referenceTape.drop boundary
    ∀ (_advice : RSPPreparedSourceAdvice S p.security p.depth cap) (_hCode : p.evalCode = sourceCircuit.code)
      {packetSize data gates reports : ℕ} (_hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports),
    reports ≤ cap → 9 ≤ cap →
    ∀ (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
      (copied : Fin (r*r) → Bool) (setup : Fin N → RSPAttemptSetupCoins p.bits)
      (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth),
    let coins := rspSourceSectionCoins setup cipher
    ∀ (pick : ℕ → Bool) (hPick : rspIndexedChoice p.calibration K p.defect coins = pick),
    let windows := rspSourceKeepWindows pick (r*r) N
    ∀ {defects : Fin windows.before.length → Option SourceDefectFamily}
      (path : NativeSourceLowFixedPath P S p.security p.depth windows defects)
      (hSlot : m ≤ windows.before.length) (hFull : windows.before.length = r*r)
      (hMarked : ∀ i, (defects i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks),
    path.request = rspIndexedRequest p.calibration p.defect p.modes coins →
    path.decode = sourceFirstDecoder p.evalCode → rspAttemptChecks p.calibration p.defect K (path.log K) = true →
    let hSize : m ≤ r*r := hSlot.trans hFull.le
    let hFit : m ≤ (rspKeptIndices pick (r*r) N).length :=
      hSlot.trans (by rw [← (rspSourceKeepWindows_spec pick (r*r) N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick (r*r) N m hFit
    let mode (j : Fin m) := decide (p.modes.getD j.val .computational = .computational)
    let addr := nativeSourceGraphPrefixAddresses hSize
    let active := Finset.univ.filter (fun i : Fin m => addr (.inl i) ∈ marks)
    let Comp := NativeSourcePristineSite r marks → Bool
    let Unused := {j : Fin (r*r-m) // addr (.inr j) ∉ marks} → Bool
    let AxisBook := Fin m → Qubits 2
    let Pad := Fin m → Qubits 4
    let Mask := Qubits m
    let F := nativeSourceOriginalGraphPristineAnswerEquiv hSize marks
    let word (j : ↥active) := nativeSourceLowActiveKeptLabel (defects (j.val.castLE hSlot))
      (path.raw (j.val.castLE hSlot)).2 0
    let bitsAt (comp : Comp) (j : {i : Fin m // i ∉ active}) :=
      (F comp).1 ⟨j.val,by simpa only [active,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
    let ticket (axis : AxisBook) (comp : Comp) (pad : Pad) (j : Fin m) :=
      ((axis j,nativeSourceComputationMarkedAnswers active word (bitsAt comp) j),pad j)
    let unused (u : Unused) (i : Fin windows.before.length) :=
      nativeSourceGraphUnusedReply hSize marks u ((rspTagVertexOrder r).symm (Fin.cast hFull i))
    let request (c : Fin m → Ticket) := rspIndexedRequest p.calibration p.defect p.modes (originalGraphReticketCoins site c coins)
    let answer (c : Fin m → Ticket) (u : Unused) (i : Fin windows.before.length) :=
      if hi : i.val < m then (c ⟨i.val,hi⟩).1.2 else unused u i
    let refill (c : Fin m → Ticket) (u : Unused) := path.withFreshLabels (request c) (path.computationReplies (answer c u))
    let hKeep : ∀ c u, r*r ≤ ((refill c u).log (r*r)).retained.length := by
      intro c u
      have hRequest : sourceRequestPrepares (refill c u).request = pick :=
        (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes (originalGraphReticketCoins site c coins)).trans hPick
      have hSchedule : windows.before.map Prod.snd =
          rspKeptIndices (sourceRequestPrepares (refill c u).request) (r*r) N := by
        rw [hRequest]
        exact (rspSourceKeepWindows_spec pick (r*r) N).1
      exact ((((refill c u).retained_length (r*r) N (rspSourceKeepWindows_spec pick (r*r) N).2 hSchedule).trans hFull)).ge
    ∀ (small : tagMinority marks (nativeSourceCopiedOrientation marks copied) ≤ t),
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S p.security p.depth (nativeOriginalRetainedStep P windows false i.val)
    let X (c : Fin m → Ticket) (u : Unused) : NativeSourceOrientationHistory S p.security p.depth P.n r I :=
      {(refill c u).orientationHistory (r := r) hFull (hKeep c u) input hInput false with copied := copied}
    let other (c : Fin m → Ticket) (u : Unused) (i : Fin (r*r)) :=
      ((refill c u).retained (Fin.cast hFull.symm i) true).marked
    let tail (c : Fin m → Ticket) (u : Unused) := cast (congrArg (fun k => Matrix
        (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ) hFull) (refill c u).trailing.2
    let majority := nativeSourceMajority r marks (nativeSourceCopiedOrientation marks copied)
    let physical (o : O) (axis : AxisBook) (comp : Comp) (pad : Pad) (mask : Mask) : ℂ :=
      let later := List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++after
      let c := ticket axis comp pad
      let u := (F comp).2
      let v := refill c u
      let keep := hKeep c u
      let log := (v.log (r*r)).withCheckedTags r marks tags
      let ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ := NativeSourceLowFixedPath.canonicalOrientationDensity v hFull keep marks copied tags
      let reader : NativeSourceCanonicalBranchReader (S := S) P p N ℂ :=
        protocolNativePristinePhysicalSourceBranch front prior V P lam C p N plans hSize later decode
          (fun i => if i = o then 1 else 0) t q
      let eval := reader pick marks hFull defects hMarked
      eval v keep copied tags log ρ
    let priorLog := (path.log K).withCheckedTags r marks tags
    ∃ (rl : Seed m → RSPAttemptLog) (rwitness : Seed m → Str × Transcript),
      (∀ seed, ProtocolSourceLogRealized S p cap ((rwitness seed).1.drop bits) (rl seed) (rwitness seed) ∧
        (rwitness seed).1.drop boundary = after ∧
        protocolRosterPlansFromTape lam C boundary (rwitness seed).1 = plans ∧
        originalRSPGraphSeed plans (rl seed) (rwitness seed).1 bits = seed ∧
        K ≤ (rl seed).retained.length ∧ rspAttemptChecks p.calibration p.defect K (rl seed) = true ∧
        rspVerifierTagMessage r (rl seed) = rspVerifierTagMessage r priorLog ∧
        ∀ raw, rspTagReplyAccepted r (rl seed) raw = rspTagReplyAccepted r priorLog raw) ∧
      ∀ o : O,
        let read (seed : Seed m) (u : Unused) : ℂ :=
          let c : Fin m → Ticket := originalRSPGraphSeedTickets mode seed.1
          protocolNativeGraphSourcePauliOnSeed (S := S) (κ := p.security) (L := p.depth) (r := r) (t := t) (I := I)
            front prior V P lam C (Nat.mul 2 N) bits decode o plans hSize
            (X c u) marks tags (other c u) (tail c u) small (zeroState P.n) majority q (rwitness seed) (rl seed)
        (Fintype.card AxisBook : ℂ)⁻¹ • ∑ axis : AxisBook, ∑ comp : Comp,
          (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad, (Fintype.card Mask : ℂ)⁻¹ • ∑ mask : Mask, physical o axis comp pad mask =
        ((Fintype.card Comp : ℂ)*(2 : ℂ)^active.card) • ((Fintype.card Unused : ℂ)⁻¹ • ∑ u : Unused,
          (Fintype.card (Seed m) : ℂ)⁻¹ • ∑ seed : Seed m,
            if (fun j : ↥active => (nativeSourceComputationKeyAxisReply (mode j.val) (seed.1 j.val)).2) = word then
              read seed u else 0) := by
  intro x boundary plans originalSetup p hp hPublic r inst K N bits m cap after advice hCode packetSize data gates reports hPackets hReport hNine
    marks tags copied setupCoins cipher coins pick hPick
  subst pick
  subst p
  have hAuthenticated := @protocolNativePristinePhysicalSourceBranch_authenticatedCell O _ _ S b front beforeCCZ prior V
    Pprep suffix setup offset config source geometry physicalBase bank retained family split tracks hFront hAuth hLayout hRun hFour hCCZ
    hTarget hMsg hCap hClocks hNextFront hNextPrior hAcceptPrior P lam C decode referenceTape t q
  have hAdvised := @hAuthenticated advice hCode packetSize data gates reports hPackets hReport hNine
  have hMarks := hAdvised marks
  have hTags := hMarks tags
  have hCopied := hTags copied
  have hSetup := hCopied setupCoins
  exact fun {defects} => @hSetup cipher defects

end QSampVerif.HNTest.NativeMeasurement
