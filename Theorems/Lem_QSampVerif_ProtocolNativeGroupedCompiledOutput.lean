import Theorems.Lem_QSampVerif_ProtocolNativeGroupedReadout
import Theorems.Lem_QSampVerif_ProtocolTargetGroupedReadout

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 10500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout NativeFixedTranscript NativeLabel
open scoped Classical Matrix

theorem compiledTarget_outputWidth (lam : ℕ) (C : TargetCircuit) :
    C.outW.length = (compiledTargetCircuit lam C).outW.length :=
  (List.length_map ..).symm

/-- The original verifier's accepted sample has the exact alphabet of
the compiled law used in Theorem 14.5. -/
theorem protocolNativeAcceptedOutput_compiledWidth (V : ClassicalVerifier)
    (hWidth : ∀ lam C tape tr sample, V.output (V.view (commonInput lam C) tape tr) = some sample →
      sample.length = (targetTerminalWires lam C).length) :
    ∀ lam C tape tr sample, V.output (V.view (commonInput lam C) tape tr) = some sample →
      sample.length = (compiledTargetCircuit lam C).outW.length := by
  intro lam C tape tr sample h
  exact (hWidth lam C tape tr sample h).trans
    ((targetTerminalWires_length lam C).trans (compiledTarget_outputWidth lam C))

private theorem nativeOutputBits_cast {n m : ℕ} (h : n = m) (z : Qubits n) :
    nativeOutputBits m (Equiv.cast (congrArg Qubits h) z) = nativeOutputBits n z := by
  cases h
  rfl

theorem compiledTarget_outputDist_atWord (lam : ℕ) (C : TargetCircuit) (z : Qubits C.outW.length) :
    let E := Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))
    (compiledTargetCircuit lam C).outputDist (E z) = compiledTargetLaw lam C (some (List.ofFn z)) := by
  intro E
  rw [← compiledTargetCircuit_pushSome]
  have hWord : List.ofFn (E z) = List.ofFn z := nativeOutputBits_cast (compiledTarget_outputWidth lam C) z
  rw [← hWord]
  change _ = ∑ w : Qubits (compiledTargetCircuit lam C).outW.length,
    if List.ofFn w = List.ofFn (E z) then (compiledTargetCircuit lam C).outputDist w else 0
  simp only [List.ofFn_injective.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- All source sectors contribute to one common complex grouped readout.
Each sector retains the same original source public setup, later tape
and stopped signed matrix for every terminal test. -/
noncomputable def protocolNativeGroupedReadoutAverage {I : Type*} [Fintype I]
    (S : QFHEScheme) (V : ClassicalVerifier) (x : Str) (P : Prover) (width : ℕ)
    (weight : I → ℝ) (p : I → RSPPublicSetup) (k : I → ℕ) (later : I → Str)
    (log : I → List NativeSourcePublicRecord → RSPAttemptLog) (ρ : ∀ i, NativeSourcePublicState P.n (k i)) :
    Qubits width → ℂ :=
  fun z => ∑ i, (weight i : ℂ) * protocolNativeGroupedReadout S (p i) V x P (k i) width (later i) (log i) (ρ i) z

/-- The source's real grouped terminal tests are exactly weighted tests
of this one finite accepted output, including the acceptance flag. -/
theorem acceptedExpectation_protocolNativeGroupedReadoutAverage {I : Type*} [Fintype I]
    (S : QFHEScheme) (V : ClassicalVerifier) (x : Str) (P : Prover) (width : ℕ)
    (weight : I → ℝ) (p : I → RSPPublicSetup) (k : I → ℕ) (later : I → Str)
    (log : I → List NativeSourcePublicRecord → RSPAttemptLog) (ρ : ∀ i, NativeSourcePublicState P.n (k i))
    (D : QDistinguisher) :
    let Y := protocolNativeGroupedReadoutAverage S V x P width weight p k later log ρ
    acceptedExpectation D (finiteNativeOutput (nativeOutputBits width) (fun z => (Y z).re)) =
      ∑ i, weight i * nativeSourceHistoryObservable P.n (k i)
        (fun records => protocolGroupedSourceEffect S (p i) V x P (fun s => nativeOutputWord width (some s))
          (fun z => D.accept (some (nativeOutputBits width z))) (later i) (log i records)) (ρ i) := by
  intro Y
  rw [acceptedExpectation_nativeOutput]
  unfold Y protocolNativeGroupedReadoutAverage
  simp only [Complex.re_sum,Complex.re_ofReal_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = weight i * ∑ z, D.accept (some (nativeOutputBits width z)) *
        (protocolNativeGroupedReadout S (p i) V x P (k i) width (later i) (log i) (ρ i) z).re := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun z _ => mul_left_comm ..)
    _ = _ := congrArg (weight i * ·)
      (protocolNativeGroupedReadout_weighted S (p i) V x P (k i) width (later i) (log i) (ρ i)
        (fun z => D.accept (some (nativeOutputBits width z)))).symm

private theorem protocolNativeGroupedReadoutAverage_cast {I : Type*} [Fintype I]
    (S : QFHEScheme) (V : ClassicalVerifier) (x : Str) (P : Prover) {n m : ℕ} (h : n = m)
    (weight : I → ℝ) (p : I → RSPPublicSetup) (k : I → ℕ) (later : I → Str)
    (log : I → List NativeSourcePublicRecord → RSPAttemptLog) (ρ : ∀ i, NativeSourcePublicState P.n (k i))
    (z : Qubits n) :
    protocolNativeGroupedReadoutAverage S V x P m weight p k later log ρ (Equiv.cast (congrArg Qubits h) z) =
      protocolNativeGroupedReadoutAverage S V x P n weight p k later log ρ z := by
  cases h
  rfl

/-- Center the actual grouped source output at the compiled benchmark.
The literal accepted alphabet and the compiled quantum output alphabet
are the same finite words, so this transport costs no error. -/
theorem protocolNativeGroupedReadoutAverage_compiled_centered {I : Type*} [Fintype I]
    (S : QFHEScheme) (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (P : Prover)
    (weight : I → ℝ) (p : I → RSPPublicSetup) (k : I → ℕ) (later : I → Str)
    (log : I → List NativeSourcePublicRecord → RSPAttemptLog) (ρ : ∀ i, NativeSourcePublicState P.n (k i)) :
    let x := commonInput lam C
    let compiled := compiledTargetCircuit lam C
    let original := protocolNativeGroupedReadoutAverage S V x P C.outW.length weight p k later log ρ
    let Y := protocolNativeGroupedReadoutAverage S V x P compiled.outW.length weight p k later log ρ
    acceptedL1 (centerAccepted (fun z => (compiled.outputDist z : ℂ)) Y) =
      acceptedL1 (centerAccepted (fun z => (compiledTargetLaw lam C (some (List.ofFn z)) : ℂ)) original) := by
  intro x compiled original Y
  let E := Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))
  have hY (z : Qubits C.outW.length) : Y (E z) = original z :=
    protocolNativeGroupedReadoutAverage_cast S V x P (compiledTarget_outputWidth lam C) weight p k later log ρ z
  have hSum : (∑ z, Y z) = ∑ z, original z := by
    rw [← E.sum_comp Y]
    exact Finset.sum_congr rfl (fun z _ => hY z)
  unfold acceptedL1
  rw [← E.sum_comp (fun z => ‖centerAccepted (fun w => (compiled.outputDist w : ℂ)) Y z‖)]
  apply Finset.sum_congr rfl
  intro z _
  change ‖Y (E z) - (∑ w, Y w) * (compiled.outputDist (E z) : ℂ)‖ =
    ‖original z - (∑ w, original w) * (compiledTargetLaw lam C (some (List.ofFn z)) : ℂ)‖
  rw [hY,hSum,compiledTarget_outputDist_atWord]

end QSampVerif.HNTest.NativeMeasurement
