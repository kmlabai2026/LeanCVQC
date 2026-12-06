import Theorems.Lem_QSampVerif_ProtocolNativePristineCenteredCases
import Theorems.Lem_QSampVerif_ProtocolNativePristineRankAmplitude

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12700
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open scoped Classical

/-- The common original exact-rank accepted amplitude keeps the complex
cross terms through the full independent preparation coin average. -/
noncomputable def protocolNativePristineRankAmplitude (S : QFHEScheme) (b : ℕ)
    (front prior V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ) : Qubits width → ℂ :=
  fun o =>
    let vertices := ((protocolPreparationGeometry lam C).map MBQCDimensions.vertices).sum
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let slots := protocolPreparationCoinSlots lam C
    let α := ((2 : ℝ)^(4*vertices))⁻¹ * ((2 : ℝ)^vertices)⁻¹ *
      (Fintype.card (PreparationExactCoins slots) : ℝ)⁻¹ * (Fintype.card (PreparationPermutations slots) : ℝ)⁻¹
    α • ∑ key : Qubits (4*vertices), ∑ mask : Qubits vertices, ∑ exactBits : PreparationExactCoins slots,
      ∑ π : PreparationPermutations slots,
        protocolNativePristineTailAmplitude S b front prior V suffix offset family lam C P reference width
          (List.ofFn key++List.ofFn mask++List.ofFn (encodePreparationCoins slots bits exactBits π))
          (fun i => if i = o then 1 else 0)

/-- The real part of the signed reconstruction is exactly the literal
ranked verifier readout, with its original acceptance weight. -/
theorem protocolNativePristineCenteredAt_of_rankAmplitude_re
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hDecoded : ProtocolNativeSourceDecodedCallbacks S b V suffix offset family)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let p := protocolPreparationPublicSetup lam C
    let K := p.side*p.side
    let J := (protocolPreparationJobs lam C).length
    let M := protocolNativeCheckedBitCap lam C
    let d := 8*μ
    let t := 256*d
    let compiled := compiledTargetCircuit lam C
    let Z := protocolNativePristineRankAmplitude S b front prior V suffix offset family lam C P reference compiled.outW.length
    front.rounds x ≤ prior.rounds x → V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true) →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    acceptedL1 (centerAccepted (fun o => (compiled.outputDist o : ℂ)) (fun o => ((Z o).re : ℂ))) ≤
      4*(16 : ℝ)^d*((2 : ℝ)^(t+1)*∑ j ∈ Finset.range d, (K.choose j : ℝ)*2^(60*j)) *
        nativeFactorizableError J M (3^Nat.clog 3 (μ^3)) (μ^3 : ℕ) →
    ProtocolNativePristineCenteredAt S b V suffix offset family lam C P reference := by
  intro x μ p K J M d t compiled Z hTime hTarget hFrontPass hPriorPass hBound
  have hRank : protocolNativePristineRankReadout S b V suffix offset family lam C P reference compiled.outW.length =
      fun o => ((Z o).re : ℂ) := by
    funext o
    exact protocolNativePristineRankReadout_eq_amplitude_re hFront hSuffix hDecoded lam C P reference compiled.outW.length o
      hTime hTarget hFrontPass hPriorPass
  unfold ProtocolNativePristineCenteredAt
  change acceptedL1 (centerAccepted (fun o => (compiled.outputDist o : ℂ))
    (protocolNativePristineRankReadout S b V suffix offset family lam C P reference compiled.outW.length)) ≤ _
  rw [hRank]
  exact hBound

/-- The centered bound on the complex reconstruction implies the bound
on the literal real ranked verifier readout. -/
theorem protocolNativePristineCenteredAt_of_rankAmplitude
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hDecoded : ProtocolNativeSourceDecodedCallbacks S b V suffix offset family)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let p := protocolPreparationPublicSetup lam C
    let K := p.side*p.side
    let J := (protocolPreparationJobs lam C).length
    let M := protocolNativeCheckedBitCap lam C
    let d := 8*μ
    let t := 256*d
    let compiled := compiledTargetCircuit lam C
    let Z := protocolNativePristineRankAmplitude S b front prior V suffix offset family lam C P reference compiled.outW.length
    front.rounds x ≤ prior.rounds x → V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true) →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    acceptedL1 (centerAccepted (fun o => (compiled.outputDist o : ℂ)) Z) ≤
      4*(16 : ℝ)^d*((2 : ℝ)^(t+1)*∑ j ∈ Finset.range d, (K.choose j : ℝ)*2^(60*j)) *
        nativeFactorizableError J M (3^Nat.clog 3 (μ^3)) (μ^3 : ℕ) →
    ProtocolNativePristineCenteredAt S b V suffix offset family lam C P reference := by
  intro x μ p K J M d t compiled Z hTime hTarget hFrontPass hPriorPass hBound
  exact protocolNativePristineCenteredAt_of_rankAmplitude_re hFront hSuffix hDecoded lam C P reference
    hTime hTarget hFrontPass hPriorPass ((acceptedL1_centerAccepted_ofReal_re_le compiled.outputDist Z).trans hBound)

end QSampVerif.HNTest.NativeMeasurement
