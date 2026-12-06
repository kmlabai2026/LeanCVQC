import Theorems.Lem_QSampVerif_ProtocolSelectedTerminalEffect
import Theorems.Lem_QSampVerif_ProtocolGroupedSourceEffect

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup

/-- The original post-source readout may use any physical history
realizing the same grouped log and later private tape. -/
theorem protocolNativeTargetCutOutput_eq_of_sourceRealized {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix offset : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (decode : Str → Option O)
    (later : Str) (log : RSPAttemptLog) (left right : Str × Transcript) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length left.1
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    ProtocolSourceLogRealized S p (V.msgBound x) later log left →
    ProtocolSourceLogRealized S p (V.msgBound x) later log right →
    2*N ≤ front.rounds x → front.rounds x ≤ prior.rounds x →
    V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape τ, (V.output (V.view x tape τ)).isSome = true →
      (front.output (front.view x tape (τ.take (front.rounds x)))).isSome = true) →
    (∀ tape τ, (V.output (V.view x tape τ)).isSome = true →
      (prior.output (prior.view x tape (τ.take (prior.rounds x)))).isSome = true) →
    protocolNativeTargetCutOutput front prior V P lam C left.1 (2*N) left.2 decode =
      protocolNativeTargetCutOutput front prior V P lam C right.1 (2*N) right.2 decode := by
  intro x plans p N hLeft hRight hStart hFront hClock hAcceptFront hAcceptPrior
  obtain ⟨hOut,hNext⟩ := hSuffix lam C left.1 right.1 left.2 right.2 hLeft.1 hRight.1
    (hLeft.2.1.trans hRight.2.1.symm) (hLeft.2.2.trans hRight.2.2.symm)
  exact protocolNativeTargetCutOutput_congr_accepting_suffix front prior V P lam C left.1 right.1 left.2 right.2 (2*N) decode
    hLeft.1 hRight.1 hStart hFront hClock (fun tape _ => hAcceptFront tape) (fun tape _ => hAcceptPrior tape) hOut hNext

end QSampVerif.HNTest.NativeMeasurement
