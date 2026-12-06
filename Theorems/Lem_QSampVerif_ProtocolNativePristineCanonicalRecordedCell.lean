import Theorems.Lem_QSampVerif_ProtocolNativePristineRecordedSchedule
import Theorems.Lem_QSampVerif_ProtocolNativePristineRankedAuthenticatedRawCell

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

private def canonicalRawCellReadoutResult {O : Type*} (replaceReader : Bool) (current : O → ℂ)
    (result : (O → ℂ) → Prop) : Prop :=
  if replaceReader then ∀ read : O → ℂ, (∀ o, read o = current o) → result read else result current

private theorem canonicalRawCellReadoutResult_intro {O : Type*} (replaceReader : Bool) (current : O → ℂ)
    (result : (O → ℂ) → Prop) (prove : ∀ read : O → ℂ, (∀ o, read o = current o) → result read) :
    canonicalRawCellReadoutResult replaceReader current result := by
  cases replaceReader
  · exact prove current (fun _ => rfl)
  · exact prove

/-- At a canonical raw cell, the failed original sector vanishes and
every admitted sector has the physical paired recorded graph readout.
The same original witnesses, responses and source factors serve all
output coordinates. -/
def ProtocolNativePristineCanonicalRawCellRecorded {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset geometry physicalBase : Str → Str}
    {pubFamily : ℕ → TargetCircuit → PublicSource}
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (decode : Str → Option O) (referenceTape : Str) (reference : Question 9)
    {t : ℕ} (q : Fin t → Fin 4) (Result : Prop) (replaceReader : Bool := false) (retainWitness : Bool := false) : Prop :=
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
    let markedReply (j : ↥marked) := nativeSourceLowActiveKeptLabel (family (j.val.castLE hSlot))
      (base.raw (j.val.castLE hSlot)).2 0
    let mode (j : Fin m) := decide (p.modes.getD j.val .computational = .computational)
    let Comp := NativeSourcePristineSite r marks → Bool
    let Unused := {j : Fin (r*r-m) // address (.inr j) ∉ marks} → Bool
    let AxisBook := Fin m → Qubits 2
    let Pad := Fin m → Qubits 4
    let Mask := Qubits m
    let pathKeep (axis : AxisBook) (comp : Comp) : K ≤ ((path axis comp).log K).retained.length :=
      canonicalRawCell_retained pick hFull (path axis comp) (hAxis axis _)
    ∀ (small : tagMinority marks (nativeSourceCopiedOrientation marks copied) ≤ t),
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S p.security p.depth (nativeOriginalRetainedStep P windows false i.val)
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

    let hKeepBase := pathKeep baseAxis baseReply
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    let chargedSites := mbqcOriginalActiveMarkedSlots plans hSize D
    let equator := chargedSites.filter fun j => mode j = false
    let comp := chargedSites.filter fun j => mode j = true
    let Letters : Type := (Fin equator.card → ZMod 8) × (Fin comp.card → ZMod 2)
    let describe := mbqcOriginalRosterSourceDescriptions (mbqcOriginalGraphMarkedEmbedding plans equator)
      (mbqcOriginalGraphMarkedEmbedding plans comp)
    let originalHistory : NativeSourceOrientationHistory S p.security p.depth P.n r I :=
      {base.orientationHistory (r := r) hFull hKeepBase input hInput false with copied := copied}
    let orientation := if recordedMajority then originalHistory.graphBankOrientation marks true else originalHistory.orientation marks
    let minority := nativeSourceMinoritySites r marks orientation
    let hMinor : minority.card ≤ t := by
      have h : tagMinority marks (originalHistory.orientation marks) ≤ t := small
      unfold minority orientation
      split
      · exact (nativeSourceMinoritySites_card r marks (originalHistory.graphBankOrientation marks true)).trans_le
          ((originalHistory.graphBankOrientation_minority marks true).trans_le h)
      · exact (nativeSourceMinoritySites_card r marks (originalHistory.orientation marks)).trans_le h
    let pauli := nativeSourcePauliReadoutWord minority hMinor q
    let missing := Finset.univ.filter (fun i : Fin (r*r-m) => address (.inr i) ∈ marks)
    let unusedMarked (j : ↥missing) :=
      let i := (nativeSourcePristineRetainedOrder pick hFull) (address (.inr j.val))
      nativeSourceLowActiveKeptLabel (family i) (base.raw i).2 0
    let free (unused : Unused) (j : {i : Fin (r*r-m) // i ∉ missing}) :=
      unused ⟨j.val,by simpa only [missing,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
    let completion (u : Unused) := nativeSourceComputationMarkedAnswers missing unusedMarked (free u)
    let ψ (u : Qubits m) := ∏ j : Fin m, (computationSiteLabel ((p.modes.getD j.val .computational).axis 0) false).unpadded (u j)
    let η (u : Unused) : Qubits (r*r-m) × Workspace P.n r → ℂ := nativeSourceGraphSpectatorKet hSize marks orientation
      (nativeSourceGraphSpectatorLabelCompletion hSize (originalHistory.graphLabels marks tags) (completion u)) (zeroState P.n)
    let Ref := GraphRef P.n r m
    let Raw := RawArm P.n r I
    let Src := Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × (Qubits P.n × (RSPTagVertex r × Fin 8 → Bool))) ℂ
    let Den := Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans Ref 0) ℂ
    let sourceOp (tickets : Fin m → Ticket) (fresh : ∀ i, NativeSourceLowFreshLabel (family i))
        (side : Bool) (z : Raw) : Src :=
      let newRequest := rspIndexedRequest p.calibration p.defect p.modes (originalGraphReticketCoins site tickets coins)
      let newPath := base.withFreshLabels newRequest fresh
      (nativeSourceOrientationPathOperator (fun i => (newPath.retained (Fin.cast hFull.symm i) side).ideal)
        D I (fun i => (newPath.retained (Fin.cast hFull.symm i) side).marked) copied
        (cast (congrArg (fun k => Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ) hFull)
          newPath.trailing.2) z).submatrix id (nativeSourceMajorityOperatorBasis P.n r)
    let E := mbqcOriginalRosterInputEquiv plans Ref
    let normalized : Src → Den := protocolNativeGraphSourceEntryCipher plans hSize recordedMajority pauli minority.card t
    let graphProver : Prover := ⟨P.n,if recordedMajority then P.conjugated.steps else P.steps⟩
    let spectator (u : Unused) := if recordedMajority then star (η u) else η u
    let R := protocolNativeOriginalGraph_geometryRoster hLayout pubFamily b suffix lam C referenceTape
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
    let Observer := Ax → Row → End → (A → ZMod 2 × ZMod 2) →
      Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ)
    let sourceLaw (log : Seed m → RSPAttemptLog) (w : Seed m → Str × Transcript) :=
      ∀ seed, ProtocolSourceLogRealized S p cap ((w seed).1.drop bits) (log seed) (w seed) ∧
        (w seed).1.drop boundary = after ∧ protocolRosterPlansFromTape lam C boundary (w seed).1 = plans ∧
        originalRSPGraphSeed plans (log seed) (w seed).1 bits = seed ∧ p.modes.length ≤ (log seed).retained.length ∧
        rspAttemptChecks p.calibration p.defect p.modes.length (log seed) = true ∧
        rspVerifierTagMessage r (log seed) = rspVerifierTagMessage r priorLog ∧
        ∀ raw, rspTagReplyAccepted r (log seed) raw = rspTagReplyAccepted r priorLog raw
    let observerLaw (w : Seed m → Str × Transcript) (observe : Observer) :=
      protocolNativeGraphOriginalRecordedObserverSupported (Ref := Ref) (A := A) front prior V graphProver
        lam C (2*N) r decode plans hCols w priorLog selected observe
    let representsLaw (w : Seed m → Str × Transcript) (observe : Observer) :=
      protocolNativeGraphOriginalRecordedObserverRepresents (Ref := Ref) (A := A) front prior V graphProver
        lam C (2*N) r decode plans hCols w priorLog selected observe
    let axisLaw (axisL axisR : (Fin m → Axis) → Raw → Src) :=
      ∀ (tickets : Fin m → Ticket) (fresh : ∀ i, NativeSourceLowFreshLabel (family i)),
        let axes (j : Fin m) := (p.modes.getD j.val .computational).axis (bitsEquivFin 2 (tickets j).1.1)
        axisL axes = sourceOp tickets fresh false ∧ axisR axes = sourceOp tickets fresh true
    let coefficientLaw (left right : Letters → Raw → Src) (allowL allowR : Letters → Prop)
        (axisL axisR : (Fin m → Axis) → Raw → Src) :=
      ∀ book : MBQCOriginalRosterKeys plans 0,
        let key := mbqcOriginalRosterInputKeysEquiv plans book
        let axes (j : Fin m) := (nativeSourceComputationKeyAxisReply (mode j) (key j)).1
        let guard := (fun j : ↥marked => (nativeSourceComputationKeyAxisReply (mode j.val) (key j.val)).2) = markedReply
        (allowL (describe book) ↔ guard) ∧ (allowR (describe book) ↔ guard) ∧
          (∀ z, left (describe book) z = if guard then axisL axes z else 0) ∧
          ∀ z, right (describe book) z = if guard then axisR axes z else 0
    let outputLaw (read : O → ℂ) (left right : Letters → Raw → Src) (allowL allowR : Letters → Prop)
        (observe : Observer) :=
      ∀ o : O, read o =
        ((Fintype.card Comp : ℂ)*(2 : ℂ)^marked.card) •
          ((Fintype.card Unused : ℂ)⁻¹ • (∑ u : Unused,
          protocolNativeGraphOriginalRecordedOutput (A := A) front graphProver x (2*N) cap r plans hCols priorLog E ψ ψ
            (Matrix.replicateCol Unit (spectator u)) (1 : Matrix Ref Ref ℂ)
            (mbqcOriginalGraphMarkedEmbedding plans equator) (mbqcOriginalGraphMarkedEmbedding plans comp)
            (mbqcOriginalGraphMarkedEmbedding plans equator) (mbqcOriginalGraphMarkedEmbedding plans comp)
            (fun ν z => normalized (left ν z)) (fun ν z => normalized (right ν z)) selected allowL allowR observe o))
    let witness (read : O → ℂ) :=
      ∃ (log : Seed m → RSPAttemptLog) (w : Seed m → Str × Transcript)
        (left right : Letters → Raw → Src) (allowL allowR : Letters → Prop)
        (axisL axisR : (Fin m → Axis) → Raw → Src) (observe : Observer),
        sourceLaw log w ∧ observerLaw w observe ∧ representsLaw w observe ∧ axisLaw axisL axisR ∧
          coefficientLaw left right allowL allowR axisL axisR ∧ outputLaw read left right allowL allowR observe
    let withRecord (read : O → ℂ) :=
      ∀ (log : Seed m → RSPAttemptLog) (w : Seed m → Str × Transcript),
      sourceLaw log w → ∀ (left right : Letters → Raw → Src) (allowL allowR : Letters → Prop)
        (axisL axisR : (Fin m → Axis) → Raw → Src) (observe : Observer),
        observerLaw w observe → axisLaw axisL axisR → coefficientLaw left right allowL allowR axisL axisR →
          outputLaw read left right allowL allowR observe → Result
    canonicalRawCellReadoutResult replaceReader current fun read =>
      ((¬ passed) → ∀ o : O, read o = 0) ∧
      (passed → if retainWitness then witness read else withRecord read → Result)

/-- The original marked-sector reader on the canonical source tape
uses the actual certified recorded graph continuation. -/
theorem protocolNativePristineCanonicalRawCell_recorded {O : Type*} [Fintype O] [DecidableEq O]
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
    {t : ℕ} (q : Fin t → Fin 4) (Result : Prop) (replaceReader : Bool := false) (retainWitness : Bool := false) :
    ProtocolNativePristineCanonicalRawCellRecorded (S := S) (b := b) (front := front) (prior := prior) (V := V)
      (suffix := suffix) (pubFamily := pubFamily) hLayout P lam C decode referenceTape reference q Result replaceReader retainWitness := by
  unfold ProtocolNativePristineCanonicalRawCellRecorded
  intro x boundary plans originalSetup p hp hPublic r inst K hK N bits m cap after advice hCode packetSize data gates reports hPackets hReport hNine
    hSize bg cipher pick windows hFull marks T majority sectorWord neg copied tags order first next hSlot hSource clock hFit site e
    family hMarked hRawMarked outside raw outsideTags unchecked tail initial baseAxis baseReply chart baseTags axes setupForAxes baseSetup coins
    request hAxis path base address marked markedReply mode Comp Unused AxisBook Pad Mask pathKeep small input hInput I recordedMajority
    physical current record passed priorLog hKeepBase D chargedSites equator comp Letters describe originalHistory orientation minority
    hMinor pauli missing unusedMarked free completion ψ η Ref Raw Src Den sourceOp E normalized graphProver spectator R hCols bell Ax Row End
    A instA selected Observer sourceLaw observerLaw representsLaw axisLaw coefficientLaw outputLaw witness withRecord
  let _ : NeZero r := inst
  let _ : Fintype A := instA
  have hChart := nativeSourcePristineComputationCell_graphBase P p N m hK hSize reference (fun _ => 0) bg cipher
    hFull marks family hMarked outside raw outsideTags unchecked tail
  dsimp only at hChart
  have hPick : rspIndexedChoice p.calibration p.modes.length p.defect coins = pick := hChart.1
  have hRequest : base.request = rspIndexedRequest p.calibration p.defect p.modes coins := hChart.2.1
  have hAuthCell := @protocolNativePristineCanonicalRawCell_authenticated O _ _ S b front beforeCCZ prior V Pprep
    suffix setup offset config source geometry physicalBase bank retained pubFamily split tracks hFront hAuth hLayout hRun hFour hCCZ
    hTarget hMsg hCap hClocks hNextFront hNextPrior hAcceptPrior P lam C decode referenceTape reference t q p hp
  have hAdvised := @hAuthCell advice hCode packetSize data gates reports hPackets hReport hNine
  have hBg := hAdvised hSize bg cipher
  have hMarkedCell := hBg hFull marks T majority sectorWord neg copied tags
  have hRawCell := hMarkedCell family hMarked hRawMarked outside raw outsideTags unchecked tail small
  apply canonicalRawCellReadoutResult_intro replaceReader current
  intro read hRead
  refine ⟨fun failed o => (hRead o).trans (hRawCell.1 failed o),fun admissible => ?_⟩
  have stored : witness read := by
    let hTrue := hRawCell.2 admissible
    let log := hTrue.choose
    let w := hTrue.choose_spec.choose
    have hFamily := hTrue.choose_spec.choose_spec.1
    have hValue := hTrue.choose_spec.choose_spec.2
    have hRecorded := @protocolNativePristineAuthenticatedSeedMean_recordedOnSchedule O _ _ S b front beforeCCZ prior V Pprep
      suffix setup offset config source geometry physicalBase bank retained pubFamily split tracks hFront hAuth hLayout hRun hFour hCCZ
      hTarget hMsg hCap hClocks hNextFront hNextPrior hAcceptPrior P lam C decode referenceTape t q (witness read)
    unfold ProtocolNativePristineSeedReadoutOnSchedule at hRecorded
    have hGivenMarks := hRecorded p hp marks tags copied baseSetup
    let hSlots := @hGivenMarks cipher pick hPick family base hSlot hFull hMarked hRequest
    let hPositive := hSlots small hKeepBase log w hFamily
    apply hPositive
    intro left right allowL allowR axisL axisR observe hObserver hRepresents hPhysical hCoefficient hOutcome
    refine ⟨log,w,left,right,allowL,allowR,axisL,axisR,observe,hFamily,hObserver,hRepresents,hPhysical,hCoefficient,?_⟩
    intro o
    let coefficient : ℂ := (Fintype.card Comp : ℂ)*(2 : ℂ)^marked.card
    have hFirst := hValue o
    have hGraph := hOutcome o
    have hScaled := congrArg (fun z : ℂ => coefficient • z) hGraph
    exact (hRead o).trans (hFirst.trans hScaled)
  cases retainWitness
  · intro consume
    obtain ⟨log,w,left,right,allowL,allowR,axisL,axisR,observe,hFamily,hObserver,_,hPhysical,hCoefficient,hOutcome⟩ := stored
    exact consume log w hFamily left right allowL allowR axisL axisR observe hObserver hPhysical hCoefficient hOutcome
  · exact stored

end QSampVerif.HNTest.NativeMeasurement
