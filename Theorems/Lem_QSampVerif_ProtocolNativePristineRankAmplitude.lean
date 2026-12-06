import Theorems.Lem_QSampVerif_ProtocolNativePristineDecodedTail
import Theorems.Lem_QSampVerif_ProtocolNativeTargetCutPolarization

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 11500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open scoped Classical Matrix

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup
  protocolNativePristineSourceTailValue protocolNativePristineLowAmplitude protocolNativePristineRankReadout

/-- The complex signed amplitude on one original tail tape. The
terminal readout uses both literal accepted boundaries. -/
noncomputable def protocolNativePristineTailAmplitude (S : QFHEScheme) (b : ℕ)
    (front prior V : ClassicalVerifier) (suffix offset : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ)
    (later : Str) (weight : Qubits width → ℝ) : ℂ :=
  let x := commonInput lam C
  let base := List.replicate (protocolNativeSourceCoinWidth S b lam C) false++later
  let plans := protocolRosterPlansFromTape lam C (offset x).length base
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
  let h := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans
  letI : NeZero p.side := ⟨h.2.2.2.1.ne'⟩
  let N := rspAttemptCount p.calibration p.modes.length p.defect
  let decode (s : Str) := nativeOutputWord width (some s)
  protocolNativePristineLowAmplitude (S := S) P p N h.2.2.2.2 reference (fun _ => 0) (fun _ => default)
    (fun log ρ => if ha : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w then
      let w := ha.choose
      ∑ o, (weight o : ℂ) * protocolNativeTargetCutOutput front prior V P lam C w.1 (2*N) w.2 decode ρ o
      else 0)

theorem protocolNativePristineSourceTailValue_eq_amplitude_re
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (reference : Question 9) (width : ℕ)
    (later : Str) (weight : Qubits width → ℝ) :
    let x := commonInput lam C
    front.rounds x ≤ prior.rounds x → V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true) →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    protocolNativePristineSourceTailValue S b V suffix offset family lam C P reference width later weight =
      (protocolNativePristineTailAmplitude S b front prior V suffix offset family lam C P reference width later weight).re := by
  intro x hTime hTarget hFrontGuard hPriorGuard
  let base := List.replicate (protocolNativeSourceCoinWidth S b lam C) false++later
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
    (protocolRosterPlansFromTape lam C (offset x).length base)
  let h := protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length
    (protocolRosterPlansFromTape lam C (offset x).length base)
  let _ : NeZero p.side := ⟨h.2.2.2.1.ne'⟩
  rw [protocolNativePristineSourceTailValue_weightedTargetCuts (prior := prior) hFront hSuffix
    P lam C reference width later weight hTime hTarget hFrontGuard hPriorGuard,
    protocolNativePristineLowValue_re, protocolNativePristineTailAmplitude]
  apply congrArg Complex.re
  apply congrArg (protocolNativePristineLowAmplitude (S := S) P p _ _ reference (fun _ => 0) (fun _ => default))
  funext log ρ
  split
  · exact protocolNativeTargetCutOutput_weighted front prior V P lam C _ _ _ _ ρ weight
  · rw [Matrix.zero_mul, Matrix.trace_zero]

/-- The ranked original output is the real part of the exact signed
complex readout on its independent decoded preparation coins. -/
theorem protocolNativePristineRankReadout_eq_amplitude_re
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hDecoded : ProtocolNativeSourceDecodedCallbacks S b V suffix offset family)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9) (width : ℕ) (o : Qubits width) :
    let x := commonInput lam C
    front.rounds x ≤ prior.rounds x → V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true) →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    let vertices := ((protocolPreparationGeometry lam C).map MBQCDimensions.vertices).sum
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let slots := protocolPreparationCoinSlots lam C
    let α := ((2 : ℝ)^(4*vertices))⁻¹ * ((2 : ℝ)^vertices)⁻¹ *
      (Fintype.card (PreparationExactCoins slots) : ℝ)⁻¹ * (Fintype.card (PreparationPermutations slots) : ℝ)⁻¹
    let Z := α • ∑ key : Qubits (4*vertices), ∑ mask : Qubits vertices, ∑ exactBits : PreparationExactCoins slots,
      ∑ π : PreparationPermutations slots,
        protocolNativePristineTailAmplitude S b front prior V suffix offset family lam C P reference width
          (List.ofFn key++List.ofFn mask++List.ofFn (encodePreparationCoins slots bits exactBits π))
          (fun i => if i = o then 1 else 0)
    protocolNativePristineRankReadout S b V suffix offset family lam C P reference width o = (Z.re : ℂ) := by
  intro x hTime hTarget hFrontGuard hPriorGuard vertices bits slots α Z
  rw [protocolNativePristineRankReadout_decoded hFront hDecoded]
  apply congrArg Complex.ofReal
  simp only [Z, Complex.smul_re, Complex.re_sum, smul_eq_mul]
  apply congrArg (α * ·)
  refine Finset.sum_congr rfl fun key _ => Finset.sum_congr rfl fun mask _ => ?_
  refine Finset.sum_congr rfl fun exactBits _ => Finset.sum_congr rfl fun π _ => ?_
  exact protocolNativePristineSourceTailValue_eq_amplitude_re hFront hSuffix P lam C reference width _ _
    hTime hTarget hFrontGuard hPriorGuard

end QSampVerif.HNTest.NativeMeasurement
