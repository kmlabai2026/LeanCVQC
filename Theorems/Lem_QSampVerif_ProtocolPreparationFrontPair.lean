import Theorems.Lem_QSampVerif_ProtocolFrontProver

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

/-- The concrete PPT preparation verifier and the concrete QPT preparation
prover share one serialized source family and one chronological horizon.
The equality holds for the original common input of Theorem 14.5. -/
theorem protocolPreparationFrontPair {S : QFHEScheme} (hS : S.Efficient) (b : ℕ)
    {suffix : Str → Str} (hSuffix : PolyTimeComputable suffix) :
    ∃ (V : ClassicalVerifier) (Pstar : ℕ → TargetCircuit → Prover),
      V.IsPPT ∧ IsQPTProver Pstar ∧ ∀ lam C, (Pstar lam C).steps.length = V.rounds (commonInput lam C) := by
  obtain ⟨V,setup,offset,config,encodeSource,family,hV,hSetup,hOffset,hConfig,hEncode,hFront⟩ :=
    protocolPreparationFrontVerifier hS b hSuffix
  have hCircuit (lam : ℕ) (C : TargetCircuit) : (family lam C).circuit = sourceCircuit := (hFront lam C []).1
  have hSource (lam : ℕ) (C : TargetCircuit) : encodeSource (commonInput lam C) = (family lam C).serialInput :=
    (hFront lam C []).2.2.1
  obtain ⟨sourceFn,tagFn,B,M,A,T,hCompiler,hTag,hProver⟩ := protocolPreparationFrontProver_exists hS family hCircuit hEncode hSource
  let _ : ∀ k, Fintype (B.tm.Γ k) := A
  let _ : ∀ k, Fintype (M.tm.Γ k) := T
  let Pstar := protocolPreparationFrontProver B M family hCircuit
  refine ⟨V,Pstar,hV,hProver,?_⟩
  intro lam C
  let w := commonInput lam C
  let plans := protocolRosterPlansFromTape lam C (offset w).length []
  have hGeo : plans.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C :=
    protocolRosterPlansFromTape_geometry lam C (offset w).length []
  have hRounds := (hFront lam C []).2.2.2.2.2.2.1
  exact (protocolPreparationFrontProver_rounds B M family hCircuit b lam C (suffix w).length plans hGeo).trans hRounds.symm

end QSampVerif.HNTest.NativeMeasurement
