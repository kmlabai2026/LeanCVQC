import Theorems.Lem_QSampVerif_ProtocolNativeGroupedCompiledOutput

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout NativeFixedTranscript NativeLabel
open scoped Classical Matrix

/-- The original weighted grouped source comparison and the target
centered estimate give the same compiled-width residual for every
valid native terminal test, including the original acceptance test. -/
theorem protocolNativeGroupedReadoutAverage_commonResidual {I : Type*} [Fintype I]
    (S : QFHEScheme) (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (P : Prover)
    (weight : I → ℝ) (p : I → RSPPublicSetup) (k : I → ℕ) (later : I → Str)
    (log : I → List NativeSourcePublicRecord → RSPAttemptLog) (ρ : ∀ i, NativeSourcePublicState P.n (k i))
    (testSize : ℕ) (εsrc εnat : ℝ) :
    let x := commonInput lam C
    let compiled := compiledTargetCircuit lam C
    let width := compiled.outW.length
    let actual := outDist V P lam C
    let original := protocolNativeGroupedReadoutAverage S V x P C.outW.length weight p k later log ρ
    acceptedL1 (centerAccepted
      (fun z => (compiledTargetLaw lam C (some (List.ofFn z)) : ℂ)) original) ≤ εnat →
    (∀ D : QDistinguisher, D.Valid → D.size ≤ testSize →
      |acceptedExpectation D (fun s => actual (some s)) -
        ∑ i, weight i * nativeSourceHistoryObservable P.n (k i)
          (fun records => protocolGroupedSourceEffect S (p i) V x P (fun s => nativeOutputWord width (some s))
            (fun z => D.accept (some (nativeOutputBits width z))) (later i) (log i records)) (ρ i)| ≤ εsrc) →
    ∃ Y : Qubits width → ℂ,
      let value := finiteNativeOutput (nativeOutputBits width) (fun z => (Y z).re)
      acceptedL1 (centerAccepted (fun z => (compiled.outputDist z : ℂ)) Y) ≤ εnat ∧
      ∀ D : QDistinguisher, D.Valid → D.size ≤ testSize →
        |acceptedExpectation D (fun s => actual (some s)-value s)| ≤ εsrc := by
  intro x compiled width actual original hCenter hCompare
  let Y := protocolNativeGroupedReadoutAverage S V x P width weight p k later log ρ
  refine ⟨Y,?_,?_⟩
  · exact (protocolNativeGroupedReadoutAverage_compiled_centered S V lam C P weight p k later log ρ).trans_le hCenter
  · intro D hValid hSize
    have hActual : Summable (fun s : Str => actual (some s)) :=
      (outDist_hasSum V P lam C).summable.comp_injective (Option.some_injective Str)
    have hY := (finiteNativeOutput_hasSum (nativeOutputBits width) (fun z => (Y z).re)).summable
    rw [acceptedExpectation_sub D hActual hY,
      acceptedExpectation_protocolNativeGroupedReadoutAverage S V x P width weight p k later log ρ D]
    exact hCompare D hValid hSize

end QSampVerif.HNTest.NativeMeasurement
