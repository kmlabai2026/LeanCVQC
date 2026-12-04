import Theorems.Lem_QSampVerif_ProtocolNativeRawMinorityBound
import Theorems.Lem_QSampVerif_NativeSourceLowOrientationPartition
import Theorems.Lem_QSampVerif_NativeSourceCanonicalMinorityRemainder
import Theorems.Lem_QSampVerif_ProtocolSourceGroupedTerminalKeys

set_option autoImplicit false
set_option maxRecDepth 13300
set_option maxHeartbeats 5600000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeFixedTranscript TriorthogonalCCZ
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix

attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape

/-- On a complete original raw background the many-minority signed
term is bounded by the geometric mean of the original two positive
source-only pass masses over the independent checked tags. A failing
source score makes all three payoffs zero on that background. -/
theorem protocolNativeClosedMinorityGroup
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
    let cap := V.msgBound x
    let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
    ∀ [_side : NeZero p.side] (advice : RSPPreparedSourceAdvice S p.security p.depth cap)
      (packetSize data gates reports : ℕ) (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports),
    reports ≤ cap → 9 ≤ cap →
    ∀ (setupCoins : Fin N → RSPAttemptSetupCoins p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
      (history : List NativeSourcePublicRecord) (rows : List (NativeSourceOpenedRow S p.security p.depth)),
    let request := rspIndexedRequest p.calibration p.defect p.modes (rspSourceSectionCoins setupCoins cipher)
    let log := nativeSourceGroupedLog K request history
    rows.map NativeSourceOpenedRow.clock = List.range N → rows.map NativeSourceOpenedRow.record = history →
    (∀ row ∈ rows, row.valid (sourceFirstDecoder p.evalCode) request) →
    2*N+1 ≤ V.rounds x → front.rounds x ≤ V.rounds x →
    ∀ (I : Fin (p.side*p.side) → Type) [∀ i, Fintype (I i)]
      (H : NativeSourceOrientationHistory S p.security p.depth P.n p.side I),
    H.log = log →
    ∀ (marks : Finset (RSPTagVertex p.side)) (t : ℝ)
      (right : ∀ i : Fin (p.side*p.side), I i →
        Matrix (Qubits (nativeSourceWidth P.n (i.val+1))) (Qubits (nativeSourceWidth P.n i.val)) ℂ)
      (trailing : Matrix (Qubits (nativeSourceWidth P.n (p.side*p.side))) (Qubits (nativeSourceWidth P.n (p.side*p.side))) ℂ),
    let A := Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel
    let H₂ : NativeSourceOrientationHistory S p.security p.depth P.n p.side I := {H with defect := right}
    let E (a : A) := protocolGroupedSourceEffect S p V x P decode weight later (H.log.withCheckedTags p.side marks a)
    let pass (a : A) := if rspAttemptChecks p.calibration p.defect K (H.log.withCheckedTags p.side marks a)
      then (1 : Matrix (Qubits P.n) (Qubits P.n) ℂ) else 0
    let loss := (24 / 25 : ℝ)^(((8-5*Real.sqrt 2)/2)*t - 8*marks.card)
    |H.groupedMinorityMass marks t right trailing E| ≤
      loss * Real.sqrt (∑ a : A, (pass a * H.coreDensity marks a trailing).trace.re) *
        Real.sqrt (∑ a : A, (pass a * H₂.coreDensity marks a trailing).trace.re) := by
  intro x p K N cap later side advice packetSize data gates reports hPackets hFit hNine setupCoins cipher history rows
    request log hClock hRecords hValid hStop hRounds I inst H hLog marks t right trailing A H₂ E pass loss
  cases hScore : rspAttemptChecks p.calibration p.defect K log
  · have hRealizes (a : A) (w : Str × Transcript)
        (hw : ProtocolSourceLogRealized S p cap later (H.log.withCheckedTags p.side marks a) w) :
        p = protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
          (protocolRosterPlansFromTape lam C (offset x).length w.1) := by
      have hb : N*rspAttemptCoinWidth S p.security p.depth p.bits ≤ (offset x).length :=
        hFront.sourceCoins_le_preparationOffset lam C base
      have he := protocolRosterPlansFromTape_eq_of_drop lam C (N*rspAttemptCoinWidth S p.security p.depth p.bits)
        (offset x).length base w.1 hb hw.2.1.symm
      change protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
        (protocolRosterPlansFromTape lam C (offset x).length base) = _
      rw [he]
    have hFalse (a : A) : rspAttemptChecks p.calibration p.defect K (H.log.withCheckedTags p.side marks a) = false :=
      (RSPAttemptLog.withCheckedTags_score p.side marks H.log a p.calibration p.defect K).trans
        ((congrArg (rspAttemptChecks p.calibration p.defect K) hLog).trans hScore)
    have hZero (a : A) : E a = 0 :=
      protocolGroupedSourceEffect_of_sourceChecks_false hFront hCap P decode weight lam C p later
        (H.log.withCheckedTags p.side marks a) hRounds (hPrior lam C) (hRealizes a) (hFalse a)
    have hOff (a : A) : pass a = 0 := by
      simp only [pass,hFalse,Bool.false_eq_true,if_false]
    simp only [NativeSourceOrientationHistory.groupedMinorityMass,hZero,hOff,Matrix.zero_mul,Matrix.trace_zero,
      Complex.zero_re,Finset.sum_const_zero,mul_zero,abs_zero,Real.sqrt_zero,le_refl]
  · have hOn (a : A) : pass a = 1 := by
      have he := (RSPAttemptLog.withCheckedTags_score p.side marks H.log a p.calibration p.defect K).trans
        ((congrArg (rspAttemptChecks p.calibration p.defect K) hLog).trans hScore)
      simp only [pass,he,if_true]
    simp only [hOn,Matrix.one_mul]
    exact protocolNativeRawMinorityBound hFront hProj hSuffix hPrior hCap hNext P decode weight hWeight lam C base
      advice packetSize data gates reports hPackets hFit hNine setupCoins cipher history rows hClock hRecords hValid hScore
      hStop hRounds I H hLog marks t right trailing

end QSampVerif.HNTest.NativeMeasurement
