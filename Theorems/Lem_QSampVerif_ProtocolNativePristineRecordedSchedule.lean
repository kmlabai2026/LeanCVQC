import Theorems.Lem_QSampVerif_ProtocolNativePristineRecordedCell
import Theorems.Lem_QSampVerif_ProtocolNativePristineAuthenticatedSchedule

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 13000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel MBQCPadWord Distillation RSPMBQCSharedReplay
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolNativeGraphSourcePauliOnSeed
  protocolNativeGraphSourcePauliSeedReadout protocolNativeGraphSourcePhysicalPauliReadout
  protocolPreparationFrontSetup protocolNativeTargetCutOutput originalGraphSeedHistory
  NativeFixedTranscript.Path commonInput preparationRosterPlans protocolPreparationJobs
  protocolNativeOriginalGraph_geometryRoster

private abbrev Ticket := (Qubits 2 × Bool) × Qubits 4
private abbrev Seed (m : ℕ) := (Fin m → Key) × Qubits m
private abbrev Workspace (n r : ℕ) := Qubits n × (RSPTagVertex r × Fin 8 → Bool)
private abbrev GraphRef (n r m : ℕ) := Qubits (r*r-m) × Workspace n r
private abbrev RawArm (n r : ℕ) (I : Fin (r*r) → Type) :=
  (∀ i : Fin (r*r), Qubits 9 ⊕ (I i × Qubits 9)) ×
    ({j : Fin (nativeSourceWidth n (r*r)) // j ∉ Set.range (nativeSourceLiveCore n (r*r))} → Bool)

private abbrev OriginalSelectedRows (lam : ℕ) (C : TargetCircuit) :=
  let μ : ℕ := protocolScale lam C.encode.length
  let v : ℕ := Nat.clog 3 (μ^3)
  let d : ℕ := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let jobs := protocolPreparationJobs lam C
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)

@[instance_reducible] private noncomputable def originalSelectedRowsFintype (lam : ℕ) (C : TargetCircuit) :
    Fintype (OriginalSelectedRows lam C) := by
  unfold OriginalSelectedRows
  infer_instance

/-- The recorded physical continuation in a named original
source setup and its proved common retained schedule. -/
def ProtocolNativePristineSeedReadoutOnSchedule {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix offset geometry physicalBase : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (decode : Str → Option O) (referenceTape : Str)
    {t : ℕ} (q : Fin t → Fin 4) (Result : Prop) : Prop :=
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let setup := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    ∀ (p : RSPPublicSetup) (hp : p = setup),
    let hPublic : p.Valid := hp.symm ▸ protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
    let r := p.side
    let _ : NeZero r := ⟨hPublic.2.2.2.1.ne'⟩
    let K := p.modes.length
    let hK : K = r*r := hPublic.2.2.2.2
    let N := rspAttemptCount p.calibration K p.defect
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let cap := V.msgBound x
    let after := referenceTape.drop boundary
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
    ∀ (hRequested : path.request = rspIndexedRequest p.calibration p.defect p.modes coins),
    let hSize : m ≤ r*r := hSlot.trans hFull.le
    let hFit : m ≤ (rspKeptIndices pick (r*r) N).length :=
      hSlot.trans (by rw [← (rspSourceKeepWindows_spec pick (r*r) N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick (r*r) N m hFit
    let mode (j : Fin m) := decide (p.modes.getD j.val .computational = .computational)
    let addr := nativeSourceGraphPrefixAddresses hSize
    let active := Finset.univ.filter (fun i : Fin m => addr (.inl i) ∈ marks)
    let Unused := {j : Fin (r*r-m) // addr (.inr j) ∉ marks} → Bool
    let word (j : ↥active) := nativeSourceLowActiveKeptLabel (defects (j.val.castLE hSlot))
      (path.raw (j.val.castLE hSlot)).2 0
    let unused (u : Unused) (i : Fin windows.before.length) :=
      nativeSourceGraphUnusedReply hSize marks u ((rspTagVertexOrder r).symm (Fin.cast hFull i))
    let request (c : Fin m → Ticket) := rspIndexedRequest p.calibration p.defect p.modes (originalGraphReticketCoins site c coins)
    let answer (c : Fin m → Ticket) (u : Unused) (i : Fin windows.before.length) :=
      if hi : i.val < m then (c ⟨i.val,hi⟩).1.2 else unused u i
    let refill (c : Fin m → Ticket) (u : Unused) := path.withFreshLabels (request c) (path.computationReplies (answer c u))
    let hKeep : ∀ c u, r*r ≤ ((refill c u).log (r*r)).retained.length := by
      intro c u
      have hRequested : sourceRequestPrepares (refill c u).request = pick :=
        (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes (originalGraphReticketCoins site c coins)).trans hPick
      have hSchedule : windows.before.map Prod.snd =
          rspKeptIndices (sourceRequestPrepares (refill c u).request) (r*r) N := by
        rw [hRequested]
        exact (rspSourceKeepWindows_spec pick (r*r) N).1
      exact (((refill c u).retained_length (r*r) N (rspSourceKeepWindows_spec pick (r*r) N).2 hSchedule).trans hFull).ge
    ∀ (small : tagMinority marks (nativeSourceCopiedOrientation marks copied) ≤ t)
      (hKeepBase : r*r ≤ (path.log (r*r)).retained.length),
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
    let priorLog := (path.log K).withCheckedTags r marks tags
    ∀ (log : Seed m → RSPAttemptLog) (w : Seed m → Str × Transcript),
    (∀ seed, ProtocolSourceLogRealized S p cap ((w seed).1.drop bits) (log seed) (w seed) ∧
      (w seed).1.drop boundary = after ∧ protocolRosterPlansFromTape lam C boundary (w seed).1 = plans ∧
      originalRSPGraphSeed plans (log seed) (w seed).1 bits = seed ∧ K ≤ (log seed).retained.length ∧
      rspAttemptChecks p.calibration p.defect K (log seed) = true ∧
      rspVerifierTagMessage r (log seed) = rspVerifierTagMessage r priorLog ∧
      ∀ raw, rspTagReplyAccepted r (log seed) raw = rspTagReplyAccepted r priorLog raw) →
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    let marked := mbqcOriginalActiveMarkedSlots plans hSize D
    let equator := marked.filter fun j => mode j = false
    let comp := marked.filter fun j => mode j = true
    let Letters : Type := (Fin equator.card → ZMod 8) × (Fin comp.card → ZMod 2)
    let describe := mbqcOriginalRosterSourceDescriptions (mbqcOriginalGraphMarkedEmbedding plans equator)
      (mbqcOriginalGraphMarkedEmbedding plans comp)
    let X₀ : NativeSourceOrientationHistory S p.security p.depth P.n r I :=
      {path.orientationHistory (r := r) hFull hKeepBase input hInput false with copied := copied}
    let orientation := if majority then X₀.graphBankOrientation marks true else X₀.orientation marks
    let minority := nativeSourceMinoritySites r marks orientation
    let hMinor : minority.card ≤ t := by
      have h : tagMinority marks (X₀.orientation marks) ≤ t := small
      unfold minority orientation
      split
      · exact (nativeSourceMinoritySites_card r marks (X₀.graphBankOrientation marks true)).trans_le
          ((X₀.graphBankOrientation_minority marks true).trans_le h)
      · exact (nativeSourceMinoritySites_card r marks (X₀.orientation marks)).trans_le h
    let pauli := nativeSourcePauliReadoutWord minority hMinor q
    let missing := Finset.univ.filter (fun i : Fin (r*r-m) => addr (.inr i) ∈ marks)
    let unusedMarked (j : ↥missing) :=
      let i := (nativeSourcePristineRetainedOrder pick hFull) (addr (.inr j.val))
      nativeSourceLowActiveKeptLabel (defects i) (path.raw i).2 0
    let free (unused : Unused) (j : {i : Fin (r*r-m) // i ∉ missing}) :=
      unused ⟨j.val,by simpa only [missing,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
    let completion (u : Unused) := nativeSourceComputationMarkedAnswers missing unusedMarked (free u)
    let ψ (u : Qubits m) := ∏ j : Fin m, (computationSiteLabel ((p.modes.getD j.val .computational).axis 0) false).unpadded (u j)
    let η (u : Unused) : Qubits (r*r-m) × Workspace P.n r → ℂ := nativeSourceGraphSpectatorKet hSize marks orientation
      (nativeSourceGraphSpectatorLabelCompletion hSize (X₀.graphLabels marks tags) (completion u)) (zeroState P.n)
    let Ref := GraphRef P.n r m
    let Raw := RawArm P.n r I
    let Src := Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × (Qubits P.n × (RSPTagVertex r × Fin 8 → Bool))) ℂ
    let Den := Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans Ref 0) ℂ
    let sourceOp (tickets : Fin m → Ticket) (fresh : ∀ i, NativeSourceLowFreshLabel (defects i))
        (side : Bool) (z : Raw) : Src :=
      let newRequest := rspIndexedRequest p.calibration p.defect p.modes (originalGraphReticketCoins site tickets coins)
      let newPath := path.withFreshLabels newRequest fresh
      (nativeSourceOrientationPathOperator (fun i => (newPath.retained (Fin.cast hFull.symm i) side).ideal)
        D I (fun i => (newPath.retained (Fin.cast hFull.symm i) side).marked) copied
        (cast (congrArg (fun k => Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ) hFull)
          newPath.trailing.2) z).submatrix id (nativeSourceMajorityOperatorBasis P.n r)
    let E := mbqcOriginalRosterInputEquiv plans Ref
    let normalized : Src → Den := protocolNativeGraphSourceEntryCipher plans hSize majority pauli minority.card t
    let graphProver : Prover := ⟨P.n,if majority then P.conjugated.steps else P.steps⟩
    let spectator (u : Unused) := if majority then star (η u) else η u
    let R := protocolNativeOriginalGraph_geometryRoster hLayout family b suffix lam C referenceTape
    let hCols := protocolRosterPlansFromTape_columns_pos lam C boundary referenceTape
    let bell := graphProver.steps[2*N]?
    let Ax := Outcome bell
    let Row := Path graphProver (2*N+1) (mbqcPlanEdgeRounds plans)
    let End := Path graphProver (2*N+1+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum
    let A := OriginalSelectedRows lam C
    let _ : Fintype A := originalSelectedRowsFintype lam C
    let selected : A ↪ (Σ i : Fin plans.length, Fin plans[i].shape.rows) := by
      unfold plans protocolRosterPlansFromTape
      exact R.originalRosterTerminalByLeaf
    (∀ (left right : Letters → Raw → Src) (allowL allowR : Letters → Prop)
      (axisL axisR : (Fin m → Axis) → Raw → Src)
      (observe : Ax → Row → End → (A → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ)),
      protocolNativeGraphOriginalRecordedObserverSupported (Ref := Ref) (A := A) front prior V graphProver
        lam C (2*N) r decode plans hCols w priorLog selected observe →
      protocolNativeGraphOriginalRecordedObserverRepresents (Ref := Ref) (A := A) front prior V graphProver
        lam C (2*N) r decode plans hCols w priorLog selected observe →
      (∀ (tickets : Fin m → Ticket) (fresh : ∀ i, NativeSourceLowFreshLabel (defects i)),
        let axes (j : Fin m) := (p.modes.getD j.val .computational).axis (bitsEquivFin 2 (tickets j).1.1)
        axisL axes = sourceOp tickets fresh false ∧ axisR axes = sourceOp tickets fresh true) →
      (∀ book : MBQCOriginalRosterKeys plans 0,
        let key := mbqcOriginalRosterInputKeysEquiv plans book
        let axes (j : Fin m) := (nativeSourceComputationKeyAxisReply (mode j) (key j)).1
        let guard := (fun j : ↥active => (nativeSourceComputationKeyAxisReply (mode j.val) (key j.val)).2) = word
        (allowL (describe book) ↔ guard) ∧ (allowR (describe book) ↔ guard) ∧
          (∀ z, left (describe book) z = if guard then axisL axes z else 0) ∧
          ∀ z, right (describe book) z = if guard then axisR axes z else 0) →
      (∀ o : O,
        let read (s : Seed m) (u : Unused) : ℂ :=
          let c := originalRSPGraphSeedTickets mode s.1
          protocolNativeGraphSourcePauliOnSeed front prior V P lam C (2*N) bits decode o plans hSize
            (X c u) marks tags (other c u) (tail c u) small (zeroState P.n) majority q (w s) (log s)
        (Fintype.card Unused : ℂ)⁻¹ • (∑ u : Unused, (Fintype.card (Seed m) : ℂ)⁻¹ • ∑ s : Seed m,
          if (fun j : ↥active => (nativeSourceComputationKeyAxisReply (mode j.val) (s.1 j.val)).2) = word then read s u else 0) =
        (Fintype.card Unused : ℂ)⁻¹ • (∑ u : Unused,
          protocolNativeGraphOriginalRecordedOutput (A := A) front graphProver x (2*N) cap r plans hCols priorLog E ψ ψ
            (Matrix.replicateCol Unit (spectator u)) (1 : Matrix Ref Ref ℂ)
            (mbqcOriginalGraphMarkedEmbedding plans equator) (mbqcOriginalGraphMarkedEmbedding plans comp)
            (mbqcOriginalGraphMarkedEmbedding plans equator) (mbqcOriginalGraphMarkedEmbedding plans comp)
            (fun ν z => normalized (left ν z)) (fun ν z => normalized (right ν z)) selected allowL allowR observe o)) → Result) → Result

/-- Transport the exact original recorded graph replay to its
canonical retained schedule without changing any physical records. -/
theorem protocolNativePristineAuthenticatedSeedMean_recordedOnSchedule {O : Type*} [Fintype O] [DecidableEq O]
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
    {t : ℕ} (q : Fin t → Fin 4) {Result : Prop} :
    ProtocolNativePristineSeedReadoutOnSchedule (S := S) (b := b) (front := front) (prior := prior) (V := V)
      (suffix := suffix) (family := family) hLayout P lam C decode referenceTape q Result := by
  unfold ProtocolNativePristineSeedReadoutOnSchedule
  intro x boundary plans setup' p hp hPublic r inst K hK N bits m cap after
    marks tags copied setupCoins cipher coins pick hPick
  subst pick
  subst p
  have hExact := @protocolNativePristineAuthenticatedSeedMean_recordedCell O _ _ S b front beforeCCZ prior V Pprep
    suffix setup offset config source geometry physicalBase bank retained family split tracks hFront hAuth hLayout hRun hFour hCCZ
    hTarget hMsg hCap hClocks hNextFront hNextPrior hAcceptPrior P lam C decode referenceTape t q Result
  unfold ProtocolNativePristineSeedReadoutRecorded at hExact
  have hMarks := hExact marks
  have hTags := hMarks tags
  have hCopied := hTags copied
  have hSetup := hCopied setupCoins
  exact fun {defects} => @hSetup cipher defects

end QSampVerif.HNTest.NativeMeasurement
