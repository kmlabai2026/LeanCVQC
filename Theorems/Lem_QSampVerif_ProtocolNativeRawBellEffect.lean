import Theorems.Lem_QSampVerif_ProtocolNativeBellPulledEffect
import Theorems.Lem_QSampVerif_NativeSourceRawLogRealized

set_option autoImplicit false
set_option maxRecDepth 11700
set_option maxHeartbeats 4500000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape

/-- For one complete original low-order raw source history, all checked
tag assignments use the same Bell instrument. Each keeps that history's
actual source score and is scored by its own original tag predicate. -/
theorem protocolNativeRawBellEffect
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
    (hWeight : ∀ o, 0 ≤ weight o ∧ weight o ≤ 1) (lam : ℕ) (C : TargetCircuit) (base : Str) :
    let x := commonInput lam C
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length base)
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let stop := 2*N
    let cap := V.msgBound x
    let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
    let s := P.steps[stop]?
    ∀ [_side : NeZero p.side] (_A : RSPPreparedSourceAdvice S p.security p.depth cap)
      (packetSize data gates reports : ℕ) (_hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports),
    reports ≤ cap → 9 ≤ cap →
    ∀ (setup : Fin N → RSPAttemptSetupCoins p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
      (history : List NativeSourcePublicRecord) (rows : List (NativeSourceOpenedRow S p.security p.depth))
      (marks : Finset (RSPTagVertex p.side)),
    let request := rspIndexedRequest p.calibration p.defect p.modes (rspSourceSectionCoins setup cipher)
    let log := nativeSourceGroupedLog K request history
    rows.map NativeSourceOpenedRow.clock = List.range N → rows.map NativeSourceOpenedRow.record = history →
    (∀ row ∈ rows, row.valid (sourceFirstDecoder p.evalCode) request) →
    rspAttemptChecks p.calibration p.defect K log = true →
    stop+1 ≤ V.rounds x → front.rounds x ≤ V.rounds x →
    ∃ B : Outcome s → Matrix (Qubits P.n) (Qubits P.n) ℂ,
      IndependentEnsembleHybrid.IsEffect (∑ a, B a) ∧
      (∀ a, (B a).PosSemidef) ∧
      ∀ r, protocolGroupedSourceEffect S p V x P decode weight later (log.withCheckedTags p.side marks r) =
        ∑ a, if rspTagReplyAccepted p.side (log.withCheckedTags p.side marks r) ((reply s a).take cap) then B a else 0 := by
  intro x p K N stop cap later s side A packetSize data gates reports hPackets hFit hNine setupCoins cipher history rows marks
    request log hClock hRows hValid hScore hStop hRounds
  have hCode : p.evalCode = sourceCircuit.code := by
    unfold p protocolPreparationFrontSetup
    exact congrArg COCircuit.code (hFront lam C base).1
  have hReal (tags : Fin (Fintype.card (RSPCheckedTagEdge p.side marks)) → RSPTagPairLabel) :
      ∃ w, ProtocolSourceLogRealized S p cap later (log.withCheckedTags p.side marks tags) w :=
    nativeSourceRawLog_checkedTags_realized p cap A hCode hPackets hFit hNine later history rows marks
      tags setupCoins cipher hClock hRows hValid
  exact protocolNativeBellPulledEffect_checkedTags hFront hProj hSuffix hPrior hCap hNext P decode weight hWeight lam C base
    log marks hReal hScore hStop hRounds

end QSampVerif.HNTest.NativeMeasurement
