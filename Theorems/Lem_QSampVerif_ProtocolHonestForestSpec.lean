import Theorems.Lem_QSampVerif_ProtocolFourRosterForest
import Theorems.Lem_QSampVerif_ProtocolCCZAcceptedLayout
import Theorems.Lem_QSampVerif_ProtocolTargetSuffixSchedule
import Theorems.Lem_QSampVerif_ProtocolPreparationFrontComplete

set_option autoImplicit false
set_option maxRecDepth 10000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript QSampVerif.NativeEvalProgram TriorthogonalCCZ
open Distillation RealCompilerLayout
open scoped Classical

attribute [local irreducible] protocolScale

noncomputable section

/-- The original distillation and target continuation on the authenticated
forest, with the same literal disclosure boundary and private tape. -/
def ProtocolHonestForestOutputLaw (S : QFHEScheme) (p : RSPPublicSetup) (front V : ClassicalVerifier)
    (lam : ℕ) (C : TargetCircuit) (boundary base : ℕ) (later : Str)
    {ambient : ℕ} (Q : Prover) (rounds : ℕ) (embed : QState ambient → QState Q.n) : Prop :=
  let x := commonInput lam C
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := protocolCoinPrecision μ
  let jobs := protocolPreparationJobs lam C
  let N := rspAttemptCount p.calibration p.modes.length p.defect
  let w := N*rspAttemptCoinWidth S p.security p.depth p.bits
  let start := 2*N+1
  ∀ tape (history : Transcript), tape.drop w = later → history.length = front.rounds x+1 →
    (front.output (front.view x tape (history.take (front.rounds x)))).isSome = true →
    ∃ R : FourRosterReplay v depth bits base ambient start (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)
      (protocolPrivatePermutation lam C boundary tape) jobs (protocolPreparationRunTapes lam C boundary tape)
      (protocolCCZRecordedKeys S V lam C boundary tape history p),
      ∀ ref : ({i : Fin ambient // i ∉ Set.range R.originalWirePlacement} → Bool) → ℂ,
        let φ := fourForestState R.originalWirePlacement R.originalColumns ref
        ∀ sample : Option Str,
          runFrom (adaptiveParty (fun q => (V.next (V.view x tape q)).take (V.msgBound x))
            (fun q => V.output (V.view x tape q))) Q sample (front.rounds x+1) rounds history (embed φ) =
            bornWeight (embed φ) * compiledTargetLaw lam C sample

/-- The original full actor starts evaluation on the authenticated
preparation forest after the literal disclosure message. -/
def ProtocolNativeHonestForestLaw {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (_hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (physicalBase : Str → Str) (Pprep : ℕ → TargetCircuit → Prover)
    {decode : Str → Str} (D : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (D.tm.Γ k)]
    (lam : ℕ) (C : TargetCircuit) : Prop :=
  ∀ referenceTape : Str,
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let later := referenceTape.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
    let prep := Pprep lam C
    let rounds := protocolThroughTargetRounds lam C
    let bounds := sharedEvalBounds D prep.n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)
    let Q := appendSharedPipeline D.toTM2ComputableAux prep.appendDisclosure bounds rfl rounds
    ProtocolHonestForestOutputLaw S p front V lam C boundary (physicalBase x).length later Q rounds
      (fun φ => appendZeroState φ (rounds*(bounds.width D.toTM2ComputableAux-bounds.data)))

end

end QSampVerif.HNTest.NativeMeasurement
