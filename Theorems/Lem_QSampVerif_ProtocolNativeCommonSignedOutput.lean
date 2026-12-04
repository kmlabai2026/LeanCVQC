import Theorems.Lem_QSampVerif_ProtocolNativeSoundnessDecay
import Theorems.Lem_QSampVerif_NativeDistinguisherInputNormalization

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout

/-- One replaced source output supplies both the weighted test and the
acceptance test. Polynomial padding admits the two well-formed tests
while preserving the arbitrary distinguisher's actual expectation. -/
theorem protocolNativeSignedOutputBound_of_commonResidual
    (V : ClassicalVerifier) (A : ℝ)
    (hResidual : ∀ q : Polynomial ℕ, ∃ threshold : ℕ, ∀ lam C, threshold ≤ lam → C.Valid →
      ∀ P : Prover, P.size ≤ q.eval (lam+C.encode.length) →
      let μ := protocolScale lam C.encode.length
      let p := protocolPreparationPublicSetup lam C
      let K := p.side*p.side
      let J := (protocolPreparationJobs lam C).length
      let M := protocolNativeCheckedBitCap lam C
      let d := 8*μ
      let t := 256*d
      let compiled := compiledTargetCircuit lam C
      let actual := outDist V P lam C
      let εsrc := A*Real.exp (-(μ : ℝ))
      ∃ Y : Qubits compiled.outW.length → ℂ,
        let value := finiteNativeOutput (nativeOutputBits compiled.outW.length) (fun o => (Y o).re)
        acceptedL1 (centerAccepted (fun o => (compiled.outputDist o : ℂ)) Y) ≤
          4*(16 : ℝ)^d*((2 : ℝ)^(t+1)*∑ j ∈ Finset.range d, (K.choose j : ℝ)*2^(60*j)) *
            nativeFactorizableError J M (3^Nat.clog 3 (μ^3)) (μ^3 : ℕ) ∧
        ∀ D : QDistinguisher, D.Valid → D.size ≤ q.eval (lam+C.encode.length) →
          |acceptedExpectation D (fun s => actual (some s)-value s)| ≤ εsrc) :
    ProtocolNativeSignedOutputBound V A := by
  intro q
  let test := QDistinguisher.normalizedTestBudget q
  obtain ⟨threshold,hFull⟩ := hResidual test
  refine ⟨threshold,?_⟩
  intro lam C hTime hValid P hP D hD
  have hLimits := QDistinguisher.normalizedTestBudget_bounds q (lam+C.encode.length)
  obtain ⟨Y,hCentered,hCompare⟩ := hFull lam C hTime hValid P (hP.trans hLimits.1)
  have hDirect := hCompare D.normalizeInput D.normalizeInput_valid (hLimits.2.2 D hD)
  rw [QDistinguisher.normalizeInput_acceptedExpectation] at hDirect
  exact ⟨Y,hDirect,hCompare acceptedFlagDistinguisher acceptedFlagDistinguisher_valid hLimits.2.1,hCentered⟩

end QSampVerif.HNTest.NativeMeasurement
