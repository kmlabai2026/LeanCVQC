import Theorems.Lem_QSampVerif_ProtocolNativeSoundnessDecay
import Theorems.Lem_QSampVerif_FinalCompilerReduction

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript

/-- The original native actors satisfy the conclusion of Theorem 14.5
once their signed output comparison is available. The same verifier and
honest prover witness both guarantees. -/
theorem finalProtocol_of_originalNativeSignedOutput
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {Pprep Pstar : ℕ → TargetCircuit → Prover}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hV : V.IsPPT) (hP : IsQPTProver Pstar) (hFit : ProtocolSharedEvalFits V Pprep)
    (hClock : ∀ lam C, V.rounds (commonInput lam C) =
      front.rounds (commonInput lam C)+1+protocolThroughTargetRounds lam C)
    (hHonest : ∃ threshold : ℕ, ∀ lam C, threshold ≤ lam → C.Valid →
      let ε := 4*Real.exp (-(protocolScale lam C.encode.length : ℝ))
      outDist V (Pstar lam C) lam C none ≤ ε ∧
        tvDist (outDist V (Pstar lam C) lam C) (compiledTargetCircuit lam C).pushSome ≤ ε)
    {A : ℝ} (hSigned : ProtocolNativeSignedOutputBound V A) :
    ∃ (V : ClassicalVerifier) (Pstar : ℕ → TargetCircuit → Prover) (c : ℝ),
      V.IsPPT ∧ IsQPTProver Pstar ∧ 0 < c ∧
      (∃ lam₀ : ℕ, ∀ lam : ℕ, lam₀ ≤ lam → ∀ C : TargetCircuit, C.Valid →
        outDist V (Pstar lam C) lam C none ≤ Real.exp (-(c * lam)) ∧
        tvDist (outDist V (Pstar lam C) lam C) C.pushSome ≤ Real.exp (-(c * lam))) ∧
      (∀ q : Polynomial ℕ, ∃ lam₀ : ℕ, ∀ lam : ℕ, lam₀ ≤ lam → ∀ C : TargetCircuit, C.Valid →
        ∀ P : Prover, P.size ≤ q.eval (lam + C.encode.length) →
        ∀ D : QDistinguisher, D.size ≤ q.eval (lam + C.encode.length) →
          advantage D (outDist V P lam C) (idealDist V P lam C) ≤ Real.exp (-(c * lam))) := by
  let K : ℝ := max 4 (2*A+4)
  have hNative := protocolNativeSoundness_of_signedOutput hFront hV hFit hClock A hSigned
  have hComplete (lam : ℕ) (C : TargetCircuit) :
      4*Real.exp (-(protocolScale lam C.encode.length : ℝ)) ≤
        K*Real.exp (-(protocolScale lam C.encode.length : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
  have hSound (lam : ℕ) (C : TargetCircuit) :
      (2*A+4)*Real.exp (-(protocolScale lam C.encode.length : ℝ)) ≤
        K*Real.exp (-(protocolScale lam C.encode.length : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
  have hFinal := finalProtocol_of_nativeOutputBounds V Pstar hV hP K
    (let ⟨threshold,h⟩ := hHonest
     ⟨threshold,fun lam C hLam hC =>
       ⟨(h lam C hLam hC).1.trans (hComplete lam C),(h lam C hLam hC).2.trans (hComplete lam C)⟩⟩)
    (fun q => let ⟨threshold,h⟩ := hNative q
      ⟨threshold,fun lam C hLam hC P hP D hD => (h lam C hLam hC P hP D hD).trans (hSound lam C)⟩)
  obtain ⟨hVPPT,hPQPT,c,hc,hClose,hAdv⟩ := hFinal
  exact ⟨V,Pstar,c,hVPPT,hPQPT,hc,hClose,hAdv⟩

end QSampVerif.HNTest.NativeMeasurement
