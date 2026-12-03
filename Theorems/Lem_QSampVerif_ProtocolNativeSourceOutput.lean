import Theorems.Lem_QSampVerif_ProtocolPreparationFrontComplete
import Theorems.Lem_QSampVerif_NativeQPIPFiniteReadout
import Theorems.Lem_QSampVerif_RSPPhysicalPrefixReplay

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical

noncomputable section

/-- The fixed-index source program on a single original verifier tape. -/
def protocolNativeSourceMessage (S : QFHEScheme) (b : ℕ) (suffix offset : Str → Str)
    (family : ℕ → TargetCircuit → PublicSource) (lam : ℕ) (C : TargetCircuit) (tape : Str) : ℕ → Str :=
  let x := commonInput lam C
  let plans := protocolRosterPlansFromTape lam C (offset x).length tape
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
  rspIndexedMessage S p.security p.depth p.bits p.calibration p.defect p.modes tape

/-- Every actual outgoing source message on the completed-attempt prefix
is the fixed tape program at that position, including the verifier's cap. -/
theorem protocolNativeSourceMessage_at {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCap : V.msgBound = front.msgBound) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript)
    (hNext : tr.length < front.rounds (commonInput lam C) →
      V.next (V.view (commonInput lam C) tape tr) = front.next (front.view (commonInput lam C) tape tr))
    (hEarly : tr.length < 2*protocolPreparationPublicAttempts lam C) :
    let x := commonInput lam C
    (V.next (V.view x tape tr)).take (V.msgBound x) = protocolNativeSourceMessage S b suffix offset family lam C tape tr.length := by
  intro x
  let plans := protocolRosterPlansFromTape lam C (offset x).length tape
  let src := family lam C
  let p := protocolPreparationFrontSetup src b lam C (suffix x).length plans
  let n := rspAttemptCount p.calibration p.modes.length p.defect
  let raw := tr.map fun row => row.2.take (front.msgBound x)
  have hGeo : plans.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C :=
    protocolRosterPlansFromTape_geometry lam C (offset x).length tape
  have hN : protocolPreparationPublicAttempts lam C = n :=
    (protocolPreparationPublicSetup_sameSizes src b lam C (suffix x).length plans hGeo).2
  obtain ⟨_,hPackets,_,hValid,_,_,hRounds,_,hMsgCap,hSpec⟩ := hFront lam C tape
  have hRounds' : front.rounds x = 2*n+1+mbqcPlanEdgeRounds plans+
      ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum := hRounds
  have hRawLen : raw.length = tr.length := List.length_map _
  have hBefore : tr.length < 2*n := hN ▸ hEarly
  have hLiteral : front.next (front.view x tape tr) =
      rspVerifierNext S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) tape raw := by
    obtain ⟨hSetup,hAt,_⟩ := hSpec tr
    exact (hAt hValid).1 (show tr.length < 2*n+1 by omega) hSetup
  have hPackets' : SourcePacketsFit S p.security p.depth src.packetSize src.data src.gates src.reports := hPackets
  have hLength := rspVerifierNext_fits (bits := p.bits) (C₀ := p.calibration) (depth := p.defect) (r := p.side)
    p.modes (sourceFirstDecoder p.evalCode) tape raw hPackets'
  have hLength' : (front.next (front.view x tape tr)).length ≤ front.msgBound x := by
    have hPublic := protocolPreparationFrontSetup_cap src b lam C (suffix x).length plans hGeo
    change front.msgBound x = p.messageCap at hMsgCap
    rw [hLiteral,hMsgCap,show p.messageCap = _ from hPublic]
    exact hLength.trans (Nat.le_add_right ..)
  have hBeforeFront : tr.length < front.rounds x := by omega
  rw [hNext hBeforeFront,hCap,List.take_of_length_le hLength',hLiteral]
  have hIndexed := rspVerifierNext_eq_indexedMessage S p.security p.depth p.bits p.calibration p.defect p.side p.modes
    (sourceFirstDecoder p.evalCode) tape raw (show raw.length < 2*n by omega)
  rw [hRawLen] at hIndexed
  exact hIndexed

/-- The complete source-attempt prefix precedes the preparation decision. -/
theorem protocolNativeSourceRounds_le {S : QFHEScheme} {b : ℕ} {front : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (lam : ℕ) (C : TargetCircuit) : 2*protocolPreparationPublicAttempts lam C ≤ front.rounds (commonInput lam C) := by
  let x := commonInput lam C
  let plans := protocolRosterPlansFromTape lam C (offset x).length []
  let src := family lam C
  let p := protocolPreparationFrontSetup src b lam C (suffix x).length plans
  have hGeo : plans.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C :=
    protocolRosterPlansFromTape_geometry lam C (offset x).length []
  have hN : protocolPreparationPublicAttempts lam C = rspAttemptCount p.calibration p.modes.length p.defect :=
    (protocolPreparationPublicSetup_sameSizes src b lam C (suffix x).length plans hGeo).2
  have h : front.rounds x = 2*rspAttemptCount p.calibration p.modes.length p.defect+1+mbqcPlanEdgeRounds plans+
    ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum := (hFront lam C []).2.2.2.2.2.2.1
  change 2*protocolPreparationPublicAttempts lam C ≤ front.rounds x
  omega

/-- The final verifier's accepted output is the original fixed-source
path average followed by its actual adaptive continuation. -/
theorem outDist_eq_protocolNativeSourceOutput {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCap : V.msgBound = front.msgBound) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (hRounds : front.rounds (commonInput lam C) ≤ V.rounds (commonInput lam C))
    (hNext : ∀ tape (tr : Transcript), tr.length < front.rounds (commonInput lam C) →
      V.next (V.view (commonInput lam C) tape tr) = front.next (front.view (commonInput lam C) tape tr))
    (symbol : Str) :
    let x := commonInput lam C
    let n := 2*protocolPreparationPublicAttempts lam C
    let weight : ℝ := ((2 : ℝ)^V.coinLen x)⁻¹
    let Y : Str → ℂ := (weight : ℂ) • ∑ tape : Qubits (V.coinLen x), ∑ path : Path P 0 n,
      let raw := List.ofFn tape
      let msg := protocolNativeSourceMessage S b suffix offset family lam C raw
      let tr := pathTranscript P msg 0 n path
      let ψ := pathState P msg 0 n path (zeroState P.n)
      verifierAcceptedSuffix V P x raw n (V.rounds x-n) tr (Matrix.vecMulVec ψ (star ψ))
    outDist V P lam C (some symbol) = (Y symbol).re := by
  intro x n weight Y
  exact outDist_eq_nativeAcceptedSuffix V P lam C n ((protocolNativeSourceRounds_le hFront lam C).trans hRounds)
    (protocolNativeSourceMessage S b suffix offset family lam C)
    (fun tape tr h => protocolNativeSourceMessage_at hFront hCap lam C (List.ofFn tape) tr (hNext (List.ofFn tape) tr) h) symbol

/-- The two Section 14 source tests, an arbitrary distinguisher and the
acceptance flag, both act on the literal original continuation effect. -/
theorem acceptedExpectation_protocolNativeSource {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCap : V.msgBound = front.msgBound) (D : QDistinguisher) (P : Prover) (lam : ℕ) (C : TargetCircuit) (width : ℕ)
    (hRounds : front.rounds (commonInput lam C) ≤ V.rounds (commonInput lam C))
    (hNext : ∀ tape (tr : Transcript), tr.length < front.rounds (commonInput lam C) →
      V.next (V.view (commonInput lam C) tape tr) = front.next (front.view (commonInput lam C) tape tr))
    (hWidth : ∀ (seed : Qubits (V.coinLen (commonInput lam C))) (tr : Transcript),
      let x := commonInput lam C
      tr.length = V.rounds x → ∀ s, V.output (V.view x (List.ofFn seed) tr) = some s → s.length = width) :
    let x := commonInput lam C
    let n := 2*protocolPreparationPublicAttempts lam C
    let weight := fun o => D.accept (some (nativeOutputBits width o))
    acceptedExpectation D (fun s => outDist V P lam C (some s)) = ((2 : ℝ)^V.coinLen x)⁻¹ *
      ∑ seed : Qubits (V.coinLen x), ∑ a : Path P 0 n,
        let tape := List.ofFn seed
        let msg := protocolNativeSourceMessage S b suffix offset family lam C tape
        let tr := pathTranscript P msg 0 n a
        let ψ := pathState P msg 0 n a (zeroState P.n)
        let next := fun h => (V.next (V.view x tape h)).take (V.msgBound x)
        let out := fun h => nativeOutputWord width (V.output (V.view x tape h))
        (nativeAcceptedWeightedEffect P next out n (V.rounds x-n) tr weight * Matrix.vecMulVec ψ (star ψ)).trace.re :=
  acceptedExpectation_outDist_after_fixedPrefix D V P lam C _ width
    ((protocolNativeSourceRounds_le hFront lam C).trans hRounds) (protocolNativeSourceMessage S b suffix offset family lam C)
    (fun tape tr h => protocolNativeSourceMessage_at hFront hCap lam C (List.ofFn tape) tr (hNext (List.ofFn tape) tr) h) hWidth

end

end QSampVerif.HNTest.NativeMeasurement
