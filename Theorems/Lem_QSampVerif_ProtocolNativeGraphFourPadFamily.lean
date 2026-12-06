import Theorems.Lem_QSampVerif_ProtocolGraphOriginalFourPadProjection
import Theorems.Lem_QSampVerif_ProtocolNativeTargetCutPolarization
import Theorems.Lem_QSampVerif_ProtocolOriginalFourSharedSuffix

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open TrapCode TriorthogonalCCZ RealCompilerLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup protocolCCZRecordedKeys

private abbrev Letter := ZMod 2 × ZMod 2
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)

/-- The original authenticated representatives of the full selected
pad fiber, with the linear observer evaluated on their literal
complete preparation-front histories. -/
def ProtocolNativeOriginalGraphPadFamily
    (S : QFHEScheme) (b : ℕ) (front prior V : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (suffix offset physicalBase : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ((Rows v d (Jobs lam C) → Letter) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ]
      (Qubits (compiledTargetCircuit lam C).outW.length → ℂ)) → Prop :=
  fun observe =>
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let bits := protocolCoinPrecision μ
    let boundary := (offset x).length
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C boundary reference)
    let sourceRounds := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
    let π := protocolPrivatePermutation lam C boundary reference
    let tapes := protocolPreparationRunTapes lam C boundary reference
    let cut := front.rounds x
    let decode s := nativeOutputWord (compiledTargetCircuit lam C).outW.length (some s)
    ∀ table : Rows v d (Jobs lam C) → Letter,
      ∃ (tape : Str) (history : Transcript)
        (R : FourRosterReplay v d bits (physicalBase x).length (Pprep lam C).n sourceRounds
          (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π (Jobs lam C) tapes
          (protocolCCZRecordedKeys S V lam C boundary tape history p)),
      tape.drop boundary = reference.drop boundary ∧ history.length = cut ∧
      (front.output (front.view x tape history)).isSome = true ∧
      R.originalRosterSelectedGraphPadTable = table ∧
      observe table = protocolNativeTargetCutOutput front prior V P lam C tape cut history decode

end

end QSampVerif.HNTest.NativeMeasurement
