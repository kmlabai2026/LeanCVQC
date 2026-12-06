import Theorems.Lem_QSampVerif_ProtocolNativePristineRankedRawChart
import Theorems.Lem_QSampVerif_ProtocolNativePristineAuthenticatedSchedule

set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 16000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel MBQCPadWord Distillation
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolNativePristinePhysicalSourceBranch protocolNativeGraphSourcePauliOnSeed
  protocolPreparationFrontSetup protocolRosterPlansFromTape commonInput

private abbrev Ticket := (Qubits 2 × Bool) × Qubits 4
private abbrev Seed (m : ℕ) := (Fin m → Key) × Qubits m

private theorem canonicalRawCell_retained {S : QFHEScheme} {κ L K N : ℕ} {P : Prover}
    (pick : ℕ → Bool) (hFull : (rspSourceKeepWindows pick K N).before.length = K)
    {family : Fin (rspSourceKeepWindows pick K N).before.length → Option SourceDefectFamily}
    (path : NativeSourceLowFixedPath P S κ L (rspSourceKeepWindows pick K N) family)
    (hRequest : sourceRequestPrepares path.request = pick) :
    K ≤ (path.log K).retained.length := by
  have hSchedule : (rspSourceKeepWindows pick K N).before.map Prod.snd =
      rspKeptIndices (sourceRequestPrepares path.request) K N := by
    rw [hRequest]
    exact (rspSourceKeepWindows_spec pick K N).1
  exact (((path.retained_length K N (rspSourceKeepWindows_spec pick K N).2 hSchedule).trans hFull)).ge

/-- In each canonical raw cell of the exact ranked source chart, the
original marked sector vanishes on a failed original score or a different
marked record. On each admitted cell the exact source mean is the original
authenticated seed mean, with witnesses shared across output coordinates. -/
theorem protocolNativePristineCanonicalRawCell_authenticated {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config source geometry physicalBase bank retained : Str → Str}
    {pubFamily : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source pubFamily)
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
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (decode : Str → Option O) (referenceTape : Str) (reference : Question 9)
    {t : ℕ} (q : Fin t → Fin 4) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let originalSetup := protocolPreparationFrontSetup (pubFamily lam C) b lam C (suffix x).length plans
    ∀ (p : RSPPublicSetup) (hp : p = originalSetup),
    let hPublic : p.Valid :=
      hp.symm ▸ protocolPreparationFrontSetup_valid (pubFamily lam C) b lam C (suffix x).length plans
    let r := p.side
    let _ : NeZero r := ⟨hPublic.2.2.2.1.ne'⟩
    let K := r*r
    let hK : p.modes.length = K := hPublic.2.2.2.2
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let cap := V.msgBound x
    let after := referenceTape.drop boundary
    ∀ (_advice : RSPPreparedSourceAdvice S p.security p.depth cap) (_hCode : p.evalCode = sourceCircuit.code)
      {packetSize data gates reports : ℕ} (_hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports),
    reports ≤ cap → 9 ≤ cap →
    ∀ (hSize : m ≤ K) (bg : Fin N → Qubits p.bits × Qubits (p.bits+120))
      (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth),
    let pick := rspIndexedChoice p.calibration p.modes.length p.defect
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,fun _ => false)) (fun _ _ => Z)) cipher)
    let windows := rspSourceKeepWindows pick K N
    ∀ (hFull : windows.before.length = K) (marks : Finset (RSPTagVertex r)),
    ∀ (T : Finset (Fin p.modes.length)) (majority : Bool) (sectorWord : ↥T → Qubits 9) (neg : Bool)
      (copied : Fin K → Bool) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel),
    let order := nativeSourcePristineRetainedOrder pick hFull
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let hSlot : m ≤ windows.before.length := hSize.trans hFull.symm.le
    let hSource : m ≤ (rspSourceKeepWindows pick p.modes.length N).before.length := by rw [hK]; exact hSlot
    let clock := (finCongr (Nat.min_eq_left hSource).symm).toEmbedding.trans
      (nativeSourceOriginalGraphAxisClock pick p.modes.length N m)
    let hFit : m ≤ (rspKeptIndices pick K N).length :=
      hSlot.trans (by rw [← (rspSourceKeepWindows_spec pick K N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick K N m hFit
    let e := nativeSourcePristineAttemptEmbedding marks pick N hFull
    ∀ (family : Fin windows.before.length → Option SourceDefectFamily)
      (hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (_hRawMarked : ∀ i : ↥T, (family (Fin.cast (hK.trans hFull.symm) i.val)).isSome = true)
      (outside : {j : Fin N // j ∉ Set.range clock} → Qubits 2)
      (raw : ∀ i : Fin windows.before.length, NativeSourceLowWindowBackgroundRaw P S p.security p.depth i.val
        (first i.val) (next i.val) reference (windows.before.get i).1 (family i))
      (outsideTags : {j : Fin N // j ∉ Set.range e} → Fin 8 → Axis)
      (unchecked : NativeSourcePristineUncheckedPort r marks → Axis × Bool)
      (tail : NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S p.security p.depth
        (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true))
        windows.after),
    let initial : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel := fun _ => ((Z,false),(Z,false))
    let baseAxis : Fin m → Qubits 2 := fun _ _ => false
    let baseReply : NativeSourcePristineSite r marks → Bool := fun _ => false
    let chart := nativeSourcePristineLabelEquiv r marks
    let baseTags := (nativeSourceExactTagTicketSplit e).symm
      ((fun v => (chart.symm ((initial,unchecked),baseReply) v).1),outsideTags)
    let axes (active : Fin m → Qubits 2) := (nativeSourceComputationTicketSplit clock).symm (active,outside)
    let setupForAxes (active : Fin m → Qubits 2) := nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,axes active i))
    let baseSetup : Fin N → RSPAttemptSetupCoins p.bits := setupForAxes baseAxis baseTags
    let coins := rspSourceSectionCoins baseSetup cipher
    let request (active : Fin m → Qubits 2) (tag : Fin N → Fin 8 → Axis) :=
      rspIndexedRequest p.calibration p.defect p.modes (rspSourceSectionCoins (setupForAxes active tag) cipher)
    let hAxis (active : Fin m → Qubits 2) (tape : Fin N → Fin 8 → Axis) :
        sourceRequestPrepares (request active tape) = pick :=
      (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes
        (rspSourceSectionCoins (setupForAxes active tape) cipher)).trans
      ((nativeSourceOriginalComputationSetup_controls bg (axes active) (fun _ _ => false) tape cipher
        p.calibration p.defect p.modes).1.trans
        (nativeSourceOriginalTagSetup_controls (fun i => (bg i,fun _ => false)) tape (fun _ _ => Z) cipher
          p.calibration p.defect p.modes).1)
    let path (active : Fin m → Qubits 2) :=
      nativeSourcePristineComputationCell (S := S) (κ := p.security) (L := p.depth) (N := N) (r := r)
        P pick reference marks hFull (sourceFirstDecoder p.evalCode)
        (nativeSourceWindowKeptAnchor (N := N) windows (fun _ => 0)) (request active) family hMarked raw tail outsideTags unchecked initial
    let base := path baseAxis baseReply
    let address := nativeSourceGraphPrefixAddresses hSize
    let marked := Finset.univ.filter (fun i : Fin m => address (.inl i) ∈ marks)
    let F := nativeSourceOriginalGraphPristineAnswerEquiv hSize marks
    let markedReply (j : ↥marked) := nativeSourceLowActiveKeptLabel (family (j.val.castLE hSlot))
      (base.raw (j.val.castLE hSlot)).2 0
    let activeReply (comp : NativeSourcePristineSite r marks → Bool) (j : {i : Fin m // i ∉ marked}) :=
      (F comp).1 ⟨j.val,by simpa only [marked,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
    let unused (comp : NativeSourcePristineSite r marks → Bool) (i : Fin windows.before.length) :=
      nativeSourceGraphUnusedReply hSize marks (F comp).2 ((rspTagVertexOrder r).symm (Fin.cast hFull i))
    let tickets (active : Fin m → Qubits 2) (comp : NativeSourcePristineSite r marks → Bool) (pad : Fin m → Qubits 4) (j : Fin m) :=
      ((active j,nativeSourceComputationMarkedAnswers marked markedReply (activeReply comp) j),pad j)
    let _answer (active : Fin m → Qubits 2) (comp : NativeSourcePristineSite r marks → Bool) (pad : Fin m → Qubits 4)
        (i : Fin windows.before.length) :=
      if hi : i.val < m then (tickets active comp pad ⟨i.val,hi⟩).1.2 else unused comp i
    let _replay (active : Fin m → Qubits 2) (comp : NativeSourcePristineSite r marks → Bool) (pad : Fin m → Qubits 4) :=
      rspIndexedRequest p.calibration p.defect p.modes (originalGraphReticketCoins site (tickets active comp pad) coins)
    let mode (j : Fin m) := decide (p.modes.getD j.val .computational = .computational)
    let Comp := NativeSourcePristineSite r marks → Bool
    let Unused := {j : Fin (r*r-m) // address (.inr j) ∉ marks} → Bool
    let AxisBook := Fin m → Qubits 2
    let Pad := Fin m → Qubits 4
    let Mask := Qubits m
    let unusedByWord (u : Unused) (i : Fin windows.before.length) :=
      nativeSourceGraphUnusedReply hSize marks u ((rspTagVertexOrder r).symm (Fin.cast hFull i))
    let requestByTicket (c : Fin m → Ticket) := rspIndexedRequest p.calibration p.defect p.modes (originalGraphReticketCoins site c coins)
    let answerByWords (c : Fin m → Ticket) (u : Unused) (i : Fin windows.before.length) :=
      if hi : i.val < m then (c ⟨i.val,hi⟩).1.2 else unusedByWord u i
    let refill (c : Fin m → Ticket) (u : Unused) := base.withFreshLabels (requestByTicket c) (base.computationReplies (answerByWords c u))
    let pathKeep (axis : AxisBook) (comp : Comp) : K ≤ ((path axis comp).log K).retained.length :=
      canonicalRawCell_retained pick hFull (path axis comp) (hAxis axis _)
    let hKeep (c : Fin m → Ticket) (u : Unused) : K ≤ ((refill c u).log K).retained.length :=
      let hPick : rspIndexedChoice p.calibration p.modes.length p.defect coins = pick :=
        (nativeSourceOriginalComputationSetup_controls bg (axes baseAxis) (fun _ _ => false) baseTags cipher
          p.calibration p.defect p.modes).1.trans
          (nativeSourceOriginalTagSetup_controls (fun i => (bg i,fun _ => false)) baseTags (fun _ _ => Z) cipher
            p.calibration p.defect p.modes).1
      canonicalRawCell_retained pick hFull (refill c u)
        ((nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes
          (originalGraphReticketCoins site c coins)).trans hPick)
    ∀ (small : tagMinority marks (nativeSourceCopiedOrientation marks copied) ≤ t),
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S p.security p.depth (nativeOriginalRetainedStep P windows false i.val)
    let X (c : Fin m → Ticket) (u : Unused) : NativeSourceOrientationHistory S p.security p.depth P.n r I :=
      {(refill c u).orientationHistory (r := r) hFull (hKeep c u) input hInput false with copied := copied}
    let other (c : Fin m → Ticket) (u : Unused) (i : Fin (r*r)) :=
      ((refill c u).retained (Fin.cast hFull.symm i) true).marked
    let tailDensity (c : Fin m → Ticket) (u : Unused) := cast (congrArg (fun k => Matrix
        (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ) hFull) (refill c u).trailing.2
    let recordedMajority := nativeSourceMajority r marks (nativeSourceCopiedOrientation marks copied)
    let physical (o : O) (axis : AxisBook) (comp : Comp) (pad : Pad) (mask : Mask) : ℂ :=
      let later := List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++after
      let v := path axis comp
      let keep := pathKeep axis comp
      let log := (v.log K).withCheckedTags r marks tags
      let ρ := NativeSourceLowFixedPath.canonicalOrientationDensity v hFull keep marks copied tags
      let reader : NativeSourceCanonicalBranchReader (S := S) P p N ℂ :=
        protocolNativePristinePhysicalSourceBranch front prior V P lam C p N plans hSize later decode
          (fun i => if i = o then 1 else 0) t q
      nativeSourcePristineMarkedSectorBranch P p N hK T q reader majority sectorWord neg
        pick marks hFull family hMarked v keep copied tags log ρ
    let current (o : O) :=
      (Fintype.card AxisBook : ℝ)⁻¹ • ∑ axis : AxisBook, ∑ comp : Comp,
        (Fintype.card Pad : ℝ)⁻¹ • ∑ pad : Pad, (Fintype.card Mask : ℝ)⁻¹ • ∑ mask : Mask, physical o axis comp pad mask
    let record := (recordedMajority,
      fun i : ↥T => nativeSourceLowActiveKeptLabel (family (Fin.cast (hK.trans hFull.symm) i.val))
        (base.raw (Fin.cast (hK.trans hFull.symm) i.val)).2,
      decide (nativeSourceMinorityPauliSign (nativeSourceMinoritySites r marks (nativeSourceCopiedOrientation marks copied)) q = -1))
    let passed := record = (majority,sectorWord,neg) ∧ rspAttemptChecks p.calibration p.defect K (base.log K) = true
    let priorLog := (base.log p.modes.length).withCheckedTags r marks tags
    ((¬ passed) → ∀ o : O, current o = 0) ∧
    (passed →
    ∃ (rl : Seed m → RSPAttemptLog) (rwitness : Seed m → Str × Transcript),
      (∀ seed, ProtocolSourceLogRealized S p cap ((rwitness seed).1.drop bits) (rl seed) (rwitness seed) ∧
        (rwitness seed).1.drop boundary = after ∧
        protocolRosterPlansFromTape lam C boundary (rwitness seed).1 = plans ∧
        originalRSPGraphSeed plans (rl seed) (rwitness seed).1 bits = seed ∧
        p.modes.length ≤ (rl seed).retained.length ∧ rspAttemptChecks p.calibration p.defect p.modes.length (rl seed) = true ∧
        rspVerifierTagMessage r (rl seed) = rspVerifierTagMessage r priorLog ∧
        ∀ raw, rspTagReplyAccepted r (rl seed) raw = rspTagReplyAccepted r priorLog raw) ∧
      ∀ o : O,
        let read (seed : Seed m) (u : Unused) : ℂ :=
          let c : Fin m → Ticket := originalRSPGraphSeedTickets mode seed.1
          protocolNativeGraphSourcePauliOnSeed (S := S) (κ := p.security) (L := p.depth) (r := r) (t := t) (I := I)
            front prior V P lam C (Nat.mul 2 N) bits decode o plans hSize
            (X c u) marks tags (other c u) (tailDensity c u) small (zeroState P.n) recordedMajority q (rwitness seed) (rl seed)
        current o =
        ((Fintype.card Comp : ℂ)*(2 : ℂ)^marked.card) • ((Fintype.card Unused : ℂ)⁻¹ • ∑ u : Unused,
          (Fintype.card (Seed m) : ℂ)⁻¹ • ∑ seed : Seed m,
            if (fun j : ↥marked => (nativeSourceComputationKeyAxisReply (mode j.val) (seed.1 j.val)).2) = markedReply then
              read seed u else 0)) := by
  intro x boundary plans originalSetup p hp hPublic r inst K hK N bits m cap after advice hCode packetSize data gates reports hPackets hReport hNine
    hSize bg cipher pick windows hFull marks T majority sectorWord neg copied tags order first next hSlot hSource clock hFit site e
    family hMarked hRawMarked outside raw outsideTags unchecked tail initial baseAxis baseReply chart baseTags axes setupForAxes baseSetup coins
    request hAxis path base address marked F markedReply activeReply unused tickets answer replay mode Comp Unused AxisBook Pad Mask
    unusedByWord requestByTicket answerByWords refill pathKeep hKeep small input hInput I X other tailDensity recordedMajority
    physical current record passed priorLog
  let _ : NeZero r := inst
  have hChart := nativeSourcePristineComputationCell_graphBase P p N m hK hSize reference (fun _ => 0) bg cipher
    hFull marks family hMarked outside raw outsideTags unchecked tail
  dsimp only at hChart
  have hPick := hChart.1
  have hRequest := hChart.2.1
  have hDecode := hChart.2.2.1
  have hPaths := hChart.2.2.2
  have hPath (axis : AxisBook) (comp : Comp) (pad : Pad) : path axis comp = refill (tickets axis comp pad) (F comp).2 :=
    (hPaths axis comp pad).1
  have hScore (axis : AxisBook) (comp : Comp) : rspAttemptChecks p.calibration p.defect K ((path axis comp).log K) =
      rspAttemptChecks p.calibration p.defect K (base.log K) :=
    (hPaths axis comp (fun _ _ => false)).2.1
  let later (pad : Pad) (mask : Mask) : Str := List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++after
  have hGuard (o : O) := protocolNativePristineMarkedRawCell_guarded front prior V P lam C p N hK plans hSize later decode o q
    T majority sectorWord neg pick marks hFull family hMarked hRawMarked base (pathKeep baseAxis baseReply) path pathKeep copied tags
    replay (fun axis comp pad => base.computationReplies (answer axis comp pad)) (fun axis comp pad => (hPaths axis comp pad).1) hScore
  refine ⟨fun hFail o => (hGuard o).trans (if_neg hFail),fun hPass => ?_⟩
  have hScoreMode : rspAttemptChecks p.calibration p.defect p.modes.length (base.log p.modes.length) = true :=
    (congrArg (fun k => rspAttemptChecks p.calibration p.defect k (base.log k)) hK).trans hPass.2
  have hAuthenticated := @protocolNativePristinePhysicalSourceBranch_authenticatedSchedule O _ _ S b front beforeCCZ prior V
    Pprep suffix setup offset config source geometry physicalBase bank retained pubFamily split tracks hFront hAuth hLayout hRun hFour hCCZ hTarget
    hMsg hCap hClocks hNextFront hNextPrior hAcceptPrior P lam C decode referenceTape t q p hp
  have hAdvised := @hAuthenticated advice hCode packetSize data gates reports hPackets hReport hNine
  have hMarksAuth := hAdvised marks
  have hTagsAuth := hMarksAuth tags
  have hCopiedAuth := hTagsAuth copied
  have hSetupAuth := hCopiedAuth baseSetup
  let cipherForAuth : Fin (rspAttemptCount p.calibration p.modes.length p.defect) →
      RSPAttemptCipherCoins S p.security p.depth := cipher
  let hAuthRead := @hSetupAuth cipherForAuth
  have hRecordedPick : rspIndexedChoice p.calibration p.modes.length p.defect
      (rspSourceSectionCoins baseSetup cipherForAuth) = pick := hPick
  let hAuthOnSchedule := @hAuthRead pick hRecordedPick
  let hAtPath := @hAuthOnSchedule family base
  let hAtGeometry := hAtPath hSlot hFull hMarked
  let hAtSource := hAtGeometry hRequest hDecode hScoreMode
  let hResult := hAtSource small
  let rl := hResult.choose
  let rwitness := hResult.choose_spec.choose
  have hFamily := hResult.choose_spec.choose_spec.1
  have hOutput := hResult.choose_spec.choose_spec.2
  refine ⟨rl,rwitness,hFamily,fun o => ?_⟩
  refine (hGuard o).trans ((if_pos hPass).trans ?_)
  refine Eq.trans ?_ (hOutput o)
  apply congrArg (((Fintype.card AxisBook : ℂ)⁻¹) • ·)
  refine Finset.sum_congr rfl fun axis _ => Finset.sum_congr rfl fun comp _ => congrArg (((Fintype.card Pad : ℂ)⁻¹) • ·) ?_
  refine Finset.sum_congr rfl fun pad _ => congrArg (((Fintype.card Mask : ℂ)⁻¹) • ·) ?_
  refine Finset.sum_congr rfl fun mask _ => ?_
  let B := NativeSourceLowFixedPath P S p.security p.depth windows family
  let eval (v : B) (keep : K ≤ (v.log K).retained.length) :=
    protocolNativePristinePhysicalSourceBranch front prior V P lam C p N plans hSize (later pad mask) decode
      (fun i => if i = o then 1 else 0) t q pick marks hFull family hMarked v keep copied tags
      ((v.log K).withCheckedTags r marks tags)
      (NativeSourceLowFixedPath.canonicalOrientationDensity v hFull keep marks copied tags)
  have hEval (v w : B) (hv : K ≤ (v.log K).retained.length) (hw : K ≤ (w.log K).retained.length)
      (he : v = w) : eval v hv = eval w hw := by subst w; rfl
  exact hEval (path axis comp) (refill (tickets axis comp pad) (F comp).2) (pathKeep axis comp)
    (hKeep (tickets axis comp pad) (F comp).2) (hPath axis comp pad)

end QSampVerif.HNTest.NativeMeasurement
