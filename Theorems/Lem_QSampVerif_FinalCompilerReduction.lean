import Theorems.Lem_QSampVerif_CompiledOutput
import Theorems.Lem_QSampVerif_RealCompilerNativeEncoding
import Theorems.Lem_QSampVerif_FinalBounds

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity RealCompilerLayout

private theorem compiledTarget_sampleLaw (lam : ℕ) (C : TargetCircuit) :
    sampleOrRejectLaw (fun s => (compiledTargetCircuit lam C).pushSome (some s)) 0 =
      (compiledTargetCircuit lam C).pushSome := by
  funext z
  cases z <;> simp [sampleOrRejectLaw, TargetCircuit.pushSome]

/-- A signed preparation analysis gives the native comparison needed by Theorem 14.5
by testing both its accepted law and its acceptance mass. -/
theorem compiledNativeTrial_advantage_le (D : QDistinguisher) (lam : ℕ) (C : TargetCircuit)
    (μ : Option Str → ℝ) (hμ : HasSum μ 1) (Y : Str → ℝ) (hY : Summable Y) (εsrc εnat : ℝ)
    (hDirect : |acceptedExpectation D (fun s => μ (some s) - Y s)| ≤ εsrc)
    (hFlag : |acceptedExpectation acceptedFlagDistinguisher (fun s => μ (some s) - Y s)| ≤ εsrc)
    (hNative : ∑' s, |Y s - (∑' t, Y t) * (compiledTargetCircuit lam C).pushSome (some s)| ≤ εnat) :
    advantage D μ (sampleOrRejectLaw (fun s => (compiledTargetCircuit lam C).pushSome (some s)) (μ none)) ≤
      2 * εsrc + εnat := by
  exact advantage_le_compiled_of_signed_output D μ hμ _ Y (compiledTargetCircuit lam C).pushSome_hasSum_some
    (fun s => (compiledTargetCircuit lam C).pushSome_nonneg (some s)) hY εsrc εnat hDirect hFlag hNative

/-- Theorem 14.5 follows from completeness and soundness of the implemented native
protocol and its exact-coin comparison experiment, with no exact compilation assumption.
The explicit compiled circuit supplies its own normalized target law and error bound. -/
theorem finalProtocol_of_nativeTrials
    (V : ClassicalVerifier) (Pstar : ℕ → TargetCircuit → Prover)
    (hV : V.IsPPT) (hP : IsQPTProver Pstar)
    (ν : Prover → ℕ → TargetCircuit → Option Str → ℝ)
    (hHonest : ∃ lam₀ : ℕ, ∀ lam C, lam₀ ≤ lam → C.Valid →
      let ε := Real.exp (-(protocolScale lam C.encode.length : ℝ))
      let experiment := ν (Pstar lam C) lam C
      HasSum experiment 1 ∧ experiment none ≤ ε ∧
        tvDist experiment (compiledTargetCircuit lam C).pushSome ≤ ε ∧
        tvDist (outDist V (Pstar lam C) lam C) experiment ≤ ε)
    (hSound : ∀ q : Polynomial ℕ, ∃ lam₀ : ℕ, ∀ lam C, lam₀ ≤ lam → C.Valid →
      ∀ P : Prover, P.size ≤ q.eval (lam + C.encode.length) →
      ∀ D : QDistinguisher, D.size ≤ q.eval (lam + C.encode.length) →
        let ε := Real.exp (-(protocolScale lam C.encode.length : ℝ))
        let experiment := ν P lam C
        HasSum experiment 1 ∧
          advantage D experiment
            (sampleOrRejectLaw (fun s => (compiledTargetCircuit lam C).pushSome (some s)) (experiment none)) ≤ ε ∧
          tvDist (outDist V P lam C) experiment ≤ ε) :
    ∃ (V' : ClassicalVerifier) (P' : ℕ → TargetCircuit → Prover) (c : ℝ),
      V'.IsPPT ∧ IsQPTProver P' ∧ 0 < c ∧
      (∃ lam₀ : ℕ, ∀ lam : ℕ, lam₀ ≤ lam → ∀ C : TargetCircuit, C.Valid →
        outDist V' (P' lam C) lam C none ≤ Real.exp (-(c * lam)) ∧
        tvDist (outDist V' (P' lam C) lam C) C.pushSome ≤ Real.exp (-(c * lam))) ∧
      (∀ q : Polynomial ℕ, ∃ lam₀ : ℕ, ∀ lam : ℕ, lam₀ ≤ lam → ∀ C : TargetCircuit, C.Valid →
        ∀ P : Prover, P.size ≤ q.eval (lam + C.encode.length) →
        ∀ D : QDistinguisher, D.size ≤ q.eval (lam + C.encode.length) →
          advantage D (outDist V' P lam C) (idealDist V' P lam C) ≤ Real.exp (-(c * lam))) := by
  refine finalProtocol_of_compiled_bounds V Pstar hV hP
    (fun lam C s => (compiledTargetCircuit lam C).pushSome (some s)) ν ?_ ?_ ?_
  · intro lam C _
    exact ⟨(compiledTargetCircuit lam C).pushSome_hasSum_some, fun s =>
      (compiledTargetCircuit lam C).pushSome_nonneg (some s)⟩
  · obtain ⟨lam₀, h⟩ := hHonest
    refine ⟨lam₀, fun lam C hLam hC => ?_⟩
    have ⟨hNorm, hReject, hNative, hImpl⟩ := h lam C hLam hC
    simpa only [compiledTarget_sampleLaw] using
      And.intro hNorm ⟨hReject, hNative, hImpl, compiledTargetCircuit_tv_le lam C⟩
  · intro q
    obtain ⟨lam₀, h⟩ := hSound q
    refine ⟨lam₀, fun lam C hLam hC P hPSize D hDSize => ?_⟩
    have ⟨hNorm, hNative, hImpl⟩ := h lam C hLam hC P hPSize D hDSize
    simpa only [compiledTarget_sampleLaw] using
      And.intro hNorm ⟨hNative, hImpl, compiledTargetCircuit_tv_le lam C⟩

end QSampVerif
