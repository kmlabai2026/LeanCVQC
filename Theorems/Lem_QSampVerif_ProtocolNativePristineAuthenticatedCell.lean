import Theorems.Lem_QSampVerif_ProtocolNativeGraphPauliReferenceCell
import Theorems.Lem_QSampVerif_ProtocolNativeGraphPauliCellAverage
import Theorems.Lem_QSampVerif_ProtocolNativePristineReplayOnSeed

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 15800
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel MBQCPadWord Distillation
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolNativePristinePhysicalSourceBranch protocolNativeGraphSourcePauliOnSeed
  protocolNativeGraphSourcePauliSeedReadout protocolNativeGraphSourcePhysicalPauliReadout
  protocolPreparationFrontSetup protocolRosterPlansFromTape commonInput

private abbrev Ticket := (Qubits 2 × Bool) × Qubits 4
private abbrev Seed (m : ℕ) := (Fin m → Key) × Qubits m
private abbrev GraphRef (n r m : ℕ) := Qubits (r*r-m) × (Qubits n × (RSPTagVertex r × Fin 8 → Bool))
private abbrev RawArm (n r : ℕ) (I : Fin (r*r) → Type) :=
  (∀ i : Fin (r*r), Qubits 9 ⊕ (I i × Qubits 9)) ×
    ({j : Fin (nativeSourceWidth n (r*r)) // j ∉ Set.range (nativeSourceLiveCore n (r*r))} → Bool)

/-- On a full scored original raw source cell, the original verifier's
physical branch average is the corresponding guarded graph seed mean.
All replay witnesses are obtained from the actual source log and
the same post-graph ranked preparation tape. -/
theorem protocolNativePristinePhysicalSourceBranch_authenticatedCell {O : Type*} [Fintype O] [DecidableEq O]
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
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let hPublic := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
    let r := p.side
    let _ : NeZero r := ⟨hPublic.2.2.2.1.ne'⟩
    let K := p.modes.length
    let hK : K = r*r := hPublic.2.2.2.2
    let N := rspAttemptCount p.calibration K p.defect
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let cap := V.msgBound x
    let after := referenceTape.drop boundary
    ∀ (advice : RSPPreparedSourceAdvice S p.security p.depth cap) (hCode : p.evalCode = sourceCircuit.code)
      {packetSize data gates reports : ℕ} (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports),
    reports ≤ cap → 9 ≤ cap →
    ∀ (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
      (copied : Fin (r*r) → Bool) (setup : Fin N → RSPAttemptSetupCoins p.bits)
      (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth),
    let coins := rspSourceSectionCoins setup cipher
    let pick := rspIndexedChoice p.calibration K p.defect coins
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
      have h := path.graphTickets_retained_length (N := N) P p.calibration p.defect p.modes coins (r*r) hK.symm hSlot c
        (path.computationReplies (answer c u))
      exact (h.trans hFull).ge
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
  intro x boundary plans p hPublic r inst K hK N bits m cap after advice hCode packetSize data gates reports hPackets hReport hNine
    marks tags copied setupCoins cipher coins pick windows defects path hSlot hFull hMarked hRequest hDecode hScore
    hSize hFit site mode addr active Comp Unused AxisBook Pad Mask F word bitsAt ticket unused request answer refill hKeep
    small input hInput I X other tail majority physical priorLog
  let _ : NeZero r := inst
  let Ref := GraphRef P.n r m
  let Raw := RawArm P.n r I
  have hReference := protocolNativeGraphSourcePauliSeedReadout_referenceCell (R := Ref) (B := Qubits m) (I := Raw)
    hFront hAuth hLayout hRun hFour hCCZ hTarget hMsg hCap hClocks hNextFront hNextPrior hAcceptPrior P lam C decode referenceTape
  have hSource := hReference advice hCode hPackets hReport hNine
  have hBase := hSource marks tags setupCoins cipher (r*r) hK.symm (defects := defects) path
  have hGeometry := hBase hSlot hFull
  have hRequested := hGeometry hRequest
  have hDecoded := hRequested hDecode
  have hPassed := hDecoded hScore
  let rl : Seed m → RSPAttemptLog := hPassed.choose
  let rwitness : Seed m → Str × Transcript := hPassed.choose_spec.choose
  have hFamily := hPassed.choose_spec.choose_spec.1
  have hCell := hPassed.choose_spec.choose_spec.2
  refine ⟨rl,rwitness,hFamily,?_⟩
  intro o
  let G := nativeSourceComputationKeyTableRegroup mode
  have hCompatible (axis : AxisBook) (comp : Comp) (pad : Pad) : ∀ j : Fin m, (defects (j.castLE hSlot)).isSome = true →
      nativeSourceLowActiveKeptLabel (defects (j.castLE hSlot)) (path.raw (j.castLE hSlot)).2 0 = (ticket axis comp pad j).1.2 := by
    have h := nativeSourceOriginalGraphAnswerTickets_raw P pick marks hFull hSlot hMarked path comp
    exact h.2
  have hAt (axis : AxisBook) (comp : Comp) (pad : Pad) (mask : Mask) :=
    hCell (ticket axis comp pad) (unused (F comp).2) mask (hCompatible axis comp pad)
  let actual (axis : AxisBook) (comp : Comp) (pad : Pad) (mask : Mask) : Str × Transcript := (hAt axis comp pad mask).2.1.choose
  let marked := marks.map (rspTagVertexOrder r).toEmbedding
  have hMarks (j : Fin (r*r)) : j ∈ marked ↔ (defects (Fin.cast hFull.symm j)).isSome = true := by
    rw [hMarked,Finset.mem_map_equiv]
    rfl
  have hAveraging := @protocolNativeGraphSourcePhysicalPauliReadout_cellAverage O _ _ S p.security p.depth p.bits N r t inst
    front prior V P lam C (2*N) bits decode o plans p.calibration p.defect p.modes hK (r*r) hK.symm
    coins marks tags copied (zeroState P.n) majority q rwitness rl
  have hRaw := hAveraging (family := defects) path hSlot hFull hMarks hRequest
  have hMean := hRaw small actual
  have hMeanReplay : ∀ axis comp pad mask,
      let c := ticket axis comp pad
      let u := (F comp).2
      let seed : Seed m := ((G c).1,mask)
      let log := (X c u).log.withCheckedTags r marks tags
      ∀ (P' : Prover) (ψ : Qubits m → ℂ) (η : Ref → ℂ)
        (left right : Raw → Matrix (Qubits P'.n) (MBQCOriginalRosterBasis plans Ref 0) ℂ),
        protocolNativeGraphSourcePauliSeedReadout front prior V P' lam C (2*N) bits r decode o plans
          (actual axis comp pad mask) log (mbqcOriginalRosterInputEquiv plans Ref) ψ η left right =
        protocolNativeGraphSourcePauliSeedReadout front prior V P' lam C (2*N) bits r decode o plans
          (rwitness seed) (rl seed) (mbqcOriginalRosterInputEquiv plans Ref) ψ η left right := by
    intro axis comp pad mask c u seed log P' ψ η left right
    have hAt' := hAt axis comp pad mask
    have hLog : log = ((refill c u).log K).withCheckedTags r marks tags :=
      congrArg (fun k => ((refill c u).log k).withCheckedTags r marks tags) hK.symm
    rw [hLog]
    exact hAt'.2.2 _ hAt'.2.1.choose_spec P' o _ ψ η left right
  have hAverage := hMean hMeanReplay
  refine Eq.trans ?_ hAverage
  apply congrArg ((Fintype.card AxisBook : ℂ)⁻¹ • ·)
  refine Finset.sum_congr rfl fun axis _ => Finset.sum_congr rfl fun comp _ => congrArg ((Fintype.card Pad : ℂ)⁻¹ • ·) ?_
  refine Finset.sum_congr rfl fun pad _ => congrArg ((Fintype.card Mask : ℂ)⁻¹ • ·) ?_
  refine Finset.sum_congr rfl fun mask _ => ?_
  let c := ticket axis comp pad
  let u := (F comp).2
  let later := List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++after
  let log := ((refill c u).log (r*r)).withCheckedTags r marks tags
  let seed : Seed m := ((G c).1,mask)
  have hLog : log = ((refill c u).log K).withCheckedTags r marks tags :=
    congrArg (fun k => ((refill c u).log k).withCheckedTags r marks tags) hK.symm
  have hCellScore : rspAttemptChecks p.calibration p.defect K log = true := by
    rw [hLog]
    exact (hAt axis comp pad mask).1
  have hReal : ProtocolSourceLogRealized S p cap later log (actual axis comp pad mask) := by
    rw [hLog]
    exact (hAt axis comp pad mask).2.1.choose_spec
  let E := mbqcOriginalRosterInputEquiv plans Ref
  let graph (P' : Prover) (w : Str × Transcript) (l : RSPAttemptLog) (ψ : Qubits m → ℂ) (η : Ref → ℂ)
      (a b : Raw → Matrix (Qubits P'.n) (MBQCOriginalRosterBasis plans Ref 0) ℂ) :=
    protocolNativeGraphSourcePauliSeedReadout front prior V P' lam C (2*N) bits r decode o plans w l E ψ η a b
  have hReplay (w : Str × Transcript) (h : ProtocolSourceLogRealized S p cap later log w)
      (P' : Prover) (ψ : Qubits m → ℂ) (η : Ref → ℂ)
      (a b : Raw → Matrix (Qubits P'.n) (MBQCOriginalRosterBasis plans Ref 0) ℂ) :
      graph P' w log ψ η a b = graph P' (rwitness seed) (rl seed) ψ η a b := by
    rw [hLog] at h
    unfold graph
    rw [hLog]
    exact (hAt axis comp pad mask).2.2 w h P' o E ψ η a b
  have hPhysical := protocolNativePristinePhysicalSourceBranch_replayOnSeed front prior V P lam C p N plans hSize later
    decode t q o pick marks hFull defects hMarked (refill c u) (hKeep c u) copied tags (rwitness seed) (rl seed)
    small hCellScore ⟨actual axis comp pad mask,hReal⟩ hReplay
  let w := actual axis comp pad mask
  have hRep := protocolNativeGraphSourcePhysicalPauliReadout_representative front prior V P lam C w.1 (2*N) bits w.2
    decode o plans hSize (X c u) marks tags (other c u) (tail c u) small (zeroState P.n) majority q (rwitness seed) (rl seed)
    (hReplay w hReal)
  exact hPhysical.trans hRep.symm

end QSampVerif.HNTest.NativeMeasurement
