import Theorems.Lem_QSampVerif_ProtocolFourRosterCommands
import Theorems.Lem_QSampVerif_ProtocolCCZNativePair

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ TrapCode Distillation

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup protocolCCZRecordedKeys

/-- The completed preparation history fixes the typed Four roster and the
original key records used by the final verifier. The later disclosure and
all subsequent raw replies leave those records and the Four context fixed. -/
theorem of_accepted_front_with_original_keys
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank context : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCap : V.msgBound = beforeCCZ.msgBound) (hFrontCap : beforeCCZ.msgBound = front.msgBound)
    (hContext : ProtocolFourRosterContextSpec beforeCCZ offset bank context)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (history : Transcript) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let bits := protocolCoinPrecision μ
    let boundary := (offset x).length
    let base := (physicalBase x).length
    let ambient := (Pprep lam C).n
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C boundary tape)
    let sourceRounds := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
    let jobs := protocolPreparationJobs lam C
    let π := protocolPrivatePermutation lam C boundary tape
    let tapes := protocolPreparationRunTapes lam C boundary tape
    let keys := protocolCCZRecordedKeys S V lam C boundary tape history p
    let cut := front.rounds x
    history.length = cut → (front.output (front.view x tape history)).isSome = true →
    Nonempty (FourRosterReplay v depth bits base ambient sourceRounds
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π jobs tapes keys) ∧
    ∀ q : Transcript, q.take cut = history →
      protocolCCZRecordedKeys S V lam C boundary tape q p = keys ∧
      context (beforeCCZ.view x tape q) = contextWord v depth bits base sourceRounds π jobs tapes keys := by
  intro x μ v depth bits boundary base ambient p sourceRounds jobs π tapes keys cut hLength hAccept
  obtain ⟨hGeo,hBase,hWires⟩ := hLayout lam C
  have hTake : history.take cut = history := List.take_of_length_le hLength.le
  obtain ⟨⟨R⟩,hCtx⟩ := of_accepted_front hFront hAuth hFrontCap hContext lam C tape history base ambient
    hGeo hBase (hWires tape) hLength.ge (hTake.symm ▸ hAccept)
  have hKeys : protocolCCZRecordedKeys S beforeCCZ lam C boundary tape history p = keys :=
    protocolCCZRecordedKeys_cap S beforeCCZ V hCap.symm lam C boundary tape history p
  refine ⟨⟨hKeys ▸ R⟩,?_⟩
  intro q hPrefix
  have hStable : protocolCCZRecordedKeys S V lam C boundary tape (q.take cut) p =
      protocolCCZRecordedKeys S V lam C boundary tape q p :=
    protocolCCZRecordedKeys_takeFront hFront V lam C tape q
  rw [hPrefix] at hStable
  have hSufficient : cut ≤ q.length := by
    have he := congrArg List.length hPrefix
    rw [List.length_take,hLength] at he
    exact he.symm.trans_le (Nat.min_le_right _ _)
  exact ⟨hStable.symm,(hCtx q hSufficient (hPrefix.trans hTake.symm)).trans
    (congrArg (contextWord v depth bits base sourceRounds π jobs tapes) hKeys)⟩

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
