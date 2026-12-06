import Theorems.Lem_QSampVerif_ProtocolNativePristineRankShortReply
import Theorems.Lem_QSampVerif_ProtocolNativeFullPositiveReadout

set_option autoImplicit false
set_option maxHeartbeats 2850000
set_option maxRecDepth 13500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ RealCompilerLayout
open scoped Classical

/-- Every target cut of the arbitrary original prover can expose the
physical report prefix required by the verifier. -/
def ProtocolNativeTargetRepliesFit (prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) : Prop :=
  let x := commonInput lam C
  let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
  let entry := prior.rounds x
  ∀ j < (targetReadRounds lam C).length,
    targetReadPadWidth v lam C j ≤ min (V.msgBound x) (nativePacketProverStep P (entry+j)).outW.length

/-- The centered estimate on the original exact-rank output at the
parameters of the principal theorem. -/
def ProtocolNativePristineCenteredAt (S : QFHEScheme) (b : ℕ) (V : ClassicalVerifier) (suffix offset : Str → Str)
    (family : ℕ → TargetCircuit → PublicSource) (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) : Prop :=
  let μ := protocolScale lam C.encode.length
  let p := protocolPreparationPublicSetup lam C
  let K := p.side*p.side
  let J := (protocolPreparationJobs lam C).length
  let M := protocolNativeCheckedBitCap lam C
  let d := 8*μ
  let t := 256*d
  let compiled := compiledTargetCircuit lam C
  let Y := protocolNativePristineRankReadout S b V suffix offset family lam C P reference compiled.outW.length
  acceptedL1 (centerAccepted (fun o => (compiled.outputDist o : ℂ)) Y) ≤
    4*(16 : ℝ)^d*((2 : ℝ)^(t+1)*∑ j ∈ Finset.range d, (K.choose j : ℝ)*2^(60*j)) *
      nativeFactorizableError J M (3^Nat.clog 3 (μ^3)) (μ^3 : ℕ)

/-- The actual sparse centered-output argument only needs a nonempty
output and physically sufficient target replies. The original verifier
and compiled ideal law settle the other cases directly. -/
theorem protocolNativePristineCenteredAt_of_fittingReplies
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained context seed : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : prior.msgBound = front.msgBound)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (hValid : C.Valid) (reference : Question 9) :
    let x := commonInput lam C
    let entry := prior.rounds x
    entry = front.rounds x+1+protocolThroughCCZRounds lam C →
    V.rounds x = entry+(targetReadRounds lam C).length →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true) →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take entry))).isSome = true) →
    (0 < C.outW.length → ProtocolNativeTargetRepliesFit prior V P lam C →
      ProtocolNativePristineCenteredAt S b V suffix offset family lam C P reference) →
    ProtocolNativePristineCenteredAt S b V suffix offset family lam C P reference := by
  intro x entry hPrior hTarget hFrontGuard hPriorGuard hLong
  let μ := protocolScale lam C.encode.length
  let p := protocolPreparationPublicSetup lam C
  let K := p.side*p.side
  let J := (protocolPreparationJobs lam C).length
  let M := protocolNativeCheckedBitCap lam C
  let d := 8*μ
  let t := 256*d
  let compiled := compiledTargetCircuit lam C
  let Y := protocolNativePristineRankReadout S b V suffix offset family lam C P reference compiled.outW.length
  let ε := 4*(16 : ℝ)^d*((2 : ℝ)^(t+1)*∑ j ∈ Finset.range d, (K.choose j : ℝ)*2^(60*j)) *
    nativeFactorizableError J M (3^Nat.clog 3 (μ^3)) (μ^3 : ℕ)
  have hε : 0 ≤ ε := mul_nonneg (by positivity) (nativeFactorizableError_nonneg _ _ _ _)
  change acceptedL1 (centerAccepted (fun o => (compiled.outputDist o : ℂ)) Y) ≤ ε
  by_cases hEmpty : C.outW.length = 0
  · exact (nativeCompiledCentered_zeroWidth lam C hEmpty Y).le.trans (by simpa using hε)
  by_cases hFit : ProtocolNativeTargetRepliesFit prior V P lam C
  · exact hLong (Nat.pos_of_ne_zero hEmpty) hFit
  · have hZero : Y = 0 := protocolNativePristineRankReadout_zero_of_shortTargetReply
      hFront hAuth hLayout hRun hMsg hFrontMsg hContext hSeed hRuntime hSuffix P lam C hValid.1 reference
      hPrior hTarget hFrontGuard hPriorGuard hFit
    rw [hZero,map_zero]
    simpa only [acceptedL1,Pi.zero_apply,norm_zero,Finset.sum_const_zero] using hε

end QSampVerif.HNTest.NativeMeasurement
