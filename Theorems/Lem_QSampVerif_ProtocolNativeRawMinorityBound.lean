import Theorems.Lem_QSampVerif_ProtocolNativeRawBellEffect
import Theorems.Lem_QSampVerif_NativeSourceGroupedBellMinority

set_option autoImplicit false
set_option maxRecDepth 11300
set_option maxHeartbeats 4900000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open scoped Classical Matrix

attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape

/-- The paper's relative Bell bound applied to one original raw source
background with the actual grouped acceptance effect. The two sides
retain their full physical source density before the Bell round. -/
theorem protocolNativeRawMinorityBound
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
    ∀ [_side : NeZero p.side] (_A : RSPPreparedSourceAdvice S p.security p.depth cap)
      (packetSize data gates reports : ℕ) (_hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports),
    reports ≤ cap → 9 ≤ cap →
    ∀ (setup : Fin N → RSPAttemptSetupCoins p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
      (history : List NativeSourcePublicRecord) (rows : List (NativeSourceOpenedRow S p.security p.depth)),
    let request := rspIndexedRequest p.calibration p.defect p.modes (rspSourceSectionCoins setup cipher)
    let log := nativeSourceGroupedLog K request history
    rows.map NativeSourceOpenedRow.clock = List.range N → rows.map NativeSourceOpenedRow.record = history →
    (∀ row ∈ rows, row.valid (sourceFirstDecoder p.evalCode) request) →
    rspAttemptChecks p.calibration p.defect K log = true →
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
    let loss := (24 / 25 : ℝ)^(((8-5*Real.sqrt 2)/2)*t - 8*marks.card)
    |H.groupedMinorityMass marks t right trailing E| ≤
      loss * Real.sqrt (∑ a : A, (H.coreDensity marks a trailing).trace.re) *
        Real.sqrt (∑ a : A, (H₂.coreDensity marks a trailing).trace.re) := by
  intro x p K N cap later side A₀ packetSize data gates reports hPackets hFit hNine setupCoins cipher history rows
    request log hClock hRecords hValid hScore hStop hRounds I inst H hLog marks t right trailing A H₂ E loss
  let s := P.steps[2*N]?
  let report (a : Outcome s) := (reply s a).take cap
  obtain ⟨B,hTotal,hB,hBell⟩ := protocolNativeRawBellEffect hFront hProj hSuffix hPrior hCap hNext P decode weight hWeight
    lam C base A₀ packetSize data gates reports hPackets hFit hNine setupCoins cipher history rows marks
    hClock hRecords hValid hScore hStop hRounds
  have hE (a : A) : E a = ∑ b : Outcome s,
      if rspTagReplyAccepted p.side (H.log.withCheckedTags p.side marks a) (report b) then B b else 0 := by
    unfold E
    rw [hLog]
    exact hBell a
  exact H.groupedMinorityMass_le marks t right trailing report B hB hTotal E hE

end QSampVerif.HNTest.NativeMeasurement
