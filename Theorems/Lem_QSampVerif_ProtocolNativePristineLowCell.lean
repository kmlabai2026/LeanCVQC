import Theorems.Lem_QSampVerif_NativeSourcePristineSideReference
import Theorems.Lem_QSampVerif_ProtocolNativeMinorityPathGroup

set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 4700000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeFixedTranscript TriorthogonalCCZ
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape

private abbrev Density (n k : ℕ) := Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ

/-- On a fixed cell of the exact original private setup and raw
response average, the physical Bell-minority contribution has its
relative bound against the actual original source-only endpoints. -/
theorem protocolNativePristineLowCell
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hCap : V.msgBound = front.msgBound)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (hWeight : ∀ o, 0 ≤ weight o ∧ weight o ≤ 1) (lam : ℕ) (C : TargetCircuit) (base : Str) (p : RSPPublicSetup)
    (hP : p = protocolPreparationFrontSetup (family lam C) b lam C (suffix (commonInput lam C)).length
      (protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length base)) :
    let x := commonInput lam C
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let cap := V.msgBound x
    let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
    ∀ [_side : NeZero p.side] (_advice : RSPPreparedSourceAdvice S p.security p.depth cap)
      (packetSize data gates reports : ℕ) (_hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports),
    reports ≤ cap → 9 ≤ cap → 2*N+1 ≤ V.rounds x → front.rounds x ≤ V.rounds x →
    ∀ (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
      (pick : ℕ → Bool), K = p.side*p.side →
    rspIndexedChoice p.calibration K p.defect
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N setupCoins (fun _ _ => Z)) cipher) = pick →
    let windows := rspSourceKeepWindows pick (p.side*p.side) N
    ∀ (hLen : windows.before.length = p.side*p.side) (marks : Finset (RSPTagVertex p.side))
      (anchor : ℕ → Fin 9) (reference : Question 9) (t : ℝ),
    let e := nativeSourcePristineAttemptEmbedding marks pick N hLen
    let chart := nativeSourcePristineLabelEquiv p.side marks
    let tag := nativeSourceExactTagTicketSplit e
    let order := nativeSourcePristineRetainedOrder pick hLen
    let count := windows.before.length
    let A := Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel
    ∀ (modes : Fin count → Option SourceDefectFamily)
      (hMarked : ∀ i, (modes i).isSome = true ↔ order.symm i ∈ marks)
      (raw : ∀ i : Fin count, NativeSourceLowWindowBackgroundRaw P S p.security p.depth i.val
        (nativeOriginalRetainedStep P windows false i.val) (nativeOriginalRetainedStep P windows true i.val)
        reference (windows.before.get i).1 (modes i))
      (tail : NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S p.security p.depth
        (nativeOriginalSourceStep P count j false) (nativeOriginalSourceStep P count j true)) windows.after)
      (other : {j : Fin N // j ∉ Set.range e} → Fin 8 → Axis)
      (comp : NativeSourcePristineSite p.side marks → Bool)
      (unchecked : NativeSourcePristineUncheckedPort p.side marks → Axis × Bool) (initial : A)
      (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input),
    let privateLabels (a : A) := chart.symm ((a,unchecked),comp)
    let sampledSetup (a : A) := nativeSourceSetupFromTagAxes p.bits N setupCoins
      (tag.symm ((fun v => (privateLabels a v).1),other))
    let request (a : A) := rspIndexedRequest p.calibration p.defect p.modes (rspSourceSectionCoins (sampledSetup a) cipher)
    let pristine := nativeSourceLowFreshLabelsPristineOfOrder marks order modes hMarked
    let split := nativeSourceLowWindowLabelsSplit P S p.security p.depth windows reference modes
    let path (a : A) : NativeSourceLowFixedPath P S p.security p.depth windows modes :=
      ⟨request a,sourceFirstDecoder p.evalCode,anchor,reference,
        split.symm (raw,pristine.symm (fun v => (privateLabels a v).2)),tail⟩
    let effect := protocolGroupedSourceEffect S p V x P decode weight later
    let total := ∑ a : A, (effect ((path a).log K) * (path a).signedCore input).trace.re
    let side (dir : Bool) := ∑ a : A, (nativeSourcePassEffect P.n K p.calibration p.defect (path a).request
      (path a).trailing.1 * (path a).positiveCore input dir).trace.re
    ∃ hKeep : p.side*p.side ≤ ((path initial).log (p.side*p.side)).retained.length,
    let payoffs := (path initial).checkedOrientationPayoffs hLen hKeep input hInput marks t effect
    total = payoffs.1+payoffs.2 ∧ (∀ dir, 0 ≤ side dir) ∧
      |payoffs.1| ≤ (24 / 25 : ℝ)^(((8-5*Real.sqrt 2)/2)*t - 8*marks.card) *
        Real.sqrt (side false) * Real.sqrt (side true) ∧
      ∀ dir, side dir = (path initial).scoredSourceReferenceMass hLen hKeep input hInput marks
        p.calibration p.defect K dir := by
  intro x K N cap later sideInstance advice packetSize data gates reports hPackets hReports hNine hStop hRounds
    setupCoins cipher pick hK hPick windows hLen marks anchor reference t e chart tag order count A modes hMarked
    raw tail other comp unchecked initial input hInput privateLabels sampledSetup request pristine split path effect total side
  obtain ⟨hKeep,hPath⟩ := @nativeSourcePristineLow_group S p.security p.depth p.bits N p.side sideInstance
    P p.calibration p.defect p.modes hK setupCoins cipher
    pick hLen marks (sourceFirstDecoder p.evalCode) anchor reference hPick modes hMarked raw tail other comp unchecked initial input hInput
  let baseline := path initial
  let I (i : Fin (p.side*p.side)) := NativeSourceMarkedSideKrausIndex S p.security p.depth
    (nativeOriginalRetainedStep P windows false i.val)
  let T := cast (congrArg (Density P.n) hLen) baseline.trailing.2
  let X := baseline.orientationHistory hLen hKeep input hInput false
  let right (i : Fin (p.side*p.side)) := (baseline.retained (Fin.cast hLen.symm i) true).marked
  let X₂ : NativeSourceOrientationHistory S p.security p.depth P.n p.side I := {X with defect := right}
  let Xs (s : Fin (p.side*p.side) → Bool) : NativeSourceOrientationHistory S p.security p.depth P.n p.side I := {X with copied := s}
  let W := nativeSourceFixedOrientationWeight (marks.map (rspTagVertexOrder p.side).toEmbedding)
  let E (a : A) := effect (X.log.withCheckedTags p.side marks a)
  let minority := X.groupedMinorityMass marks t right T E
  have hBaseline : sourceRequestPrepares baseline.request = pick := by
    have same := (nativeSourceOriginalTagSetup_controls setupCoins
      (tag.symm ((fun v => (privateLabels initial v).1),other)) (fun _ _ => Z) cipher
      p.calibration p.defect p.modes).1
    change sourceRequestPrepares (request initial) = _
    unfold request
    rw [nativeSourceIndexedRequest_prepares]
    exact same.trans hPick
  obtain ⟨rows,hClock,hRows,hValid⟩ := baseline.openedRows_atKeptWindows hBaseline
  have hLog : X.log = nativeSourceGroupedLog K (request initial) baseline.trailing.1 :=
    congrArg (fun k => nativeSourceGroupedLog k (request initial) baseline.trailing.1) hK.symm
  have hLogs (a : A) : (path a).log K = X.log.withCheckedTags p.side marks a :=
    (congrArg (fun k => (path a).log k) hK).trans (hPath a).1
  have hLeft (a : A) : (path a).positiveCore input false = X.coreDensity marks a T := (hPath a).2.1
  have hRight (a : A) : (path a).positiveCore input true = X₂.coreDensity marks a T := (hPath a).2.2.1
  have hSigned (a : A) : (path a).signedCore input = ∑ s : Fin (p.side*p.side) → Bool,
      W • (Xs s).signedCoreDensity marks a right T := (hPath a).2.2.2
  let pass (a : A) := if rspAttemptChecks p.calibration p.defect K (X.log.withCheckedTags p.side marks a)
    then (1 : Matrix (Qubits P.n) (Qubits P.n) ℂ) else 0
  have hBound : |minority| ≤ (24 / 25 : ℝ)^(((8-5*Real.sqrt 2)/2)*t - 8*marks.card) *
      Real.sqrt (∑ a : A, (pass a * X.coreDensity marks a T).trace.re) *
      Real.sqrt (∑ a : A, (pass a * X₂.coreDensity marks a T).trace.re) := by
    subst p
    exact protocolNativeClosedMinorityGroup hFront hProj hSuffix hPrior hCap hNext P decode weight hWeight
      lam C base advice packetSize data gates reports hPackets hReports hNine (sampledSetup initial) cipher
      baseline.trailing.1 rows hClock hRows hValid hStop hRounds I X hLog marks t right T
  have hRead := X.groupedMinorityMass_readPaths marks t right T effect p.calibration p.defect K hBound
    (fun a => (path a).log K) (fun a => (path a).positiveCore input false) (fun a => (path a).positiveCore input true)
    (fun a => (path a).signedCore input) hLogs hLeft hRight hSigned
  refine ⟨hKeep,hRead.1,?_,hRead.2.2.2,?_⟩
  · intro dir
    cases dir
    · exact hRead.2.1
    · exact hRead.2.2.1
  · intro dir
    cases dir
    · exact nativeSourcePristineSideMass_eq_scoredCopiedReference X marks p.calibration p.defect K T path false hLogs hLeft
    · exact nativeSourcePristineSideMass_eq_scoredCopiedReference X₂ marks p.calibration p.defect K T path true hLogs hRight

end QSampVerif.HNTest.NativeMeasurement
