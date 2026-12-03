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

/-- A fixed constant multiplying the native bounds is absorbed into the
security threshold. The same verifier, prover and exponent apply to
every admissible adversary polynomial. -/
theorem finalProtocol_of_nativeOutputBounds
    (V : ClassicalVerifier) (Pstar : ℕ → TargetCircuit → Prover) (hV : V.IsPPT) (hP : IsQPTProver Pstar)
    (K : ℝ)
    (hHonest : ∃ lam₀ : ℕ, ∀ lam C, lam₀ ≤ lam → C.Valid →
      let ε := K * Real.exp (-(protocolScale lam C.encode.length : ℝ))
      outDist V (Pstar lam C) lam C none ≤ ε ∧
      tvDist (outDist V (Pstar lam C) lam C) (compiledTargetCircuit lam C).pushSome ≤ ε)
    (hSound : ∀ q : Polynomial ℕ, ∃ lam₀ : ℕ, ∀ lam C, lam₀ ≤ lam → C.Valid →
      ∀ P : Prover, P.size ≤ q.eval (lam + C.encode.length) →
      ∀ D : QDistinguisher, D.size ≤ q.eval (lam + C.encode.length) →
        let ε := K * Real.exp (-(protocolScale lam C.encode.length : ℝ))
        let actual := outDist V P lam C
        advantage D actual (sampleOrRejectLaw (fun s => (compiledTargetCircuit lam C).pushSome (some s)) (actual none)) ≤ ε) :
    V.IsPPT ∧ IsQPTProver Pstar ∧ ∃ (c : ℝ), 0 < c ∧
      (∃ lam₀ : ℕ, ∀ lam : ℕ, lam₀ ≤ lam → ∀ C : TargetCircuit, C.Valid →
        outDist V (Pstar lam C) lam C none ≤ Real.exp (-(c * lam)) ∧
        tvDist (outDist V (Pstar lam C) lam C) C.pushSome ≤ Real.exp (-(c * lam))) ∧
      (∀ q : Polynomial ℕ, ∃ lam₀ : ℕ, ∀ lam : ℕ, lam₀ ≤ lam → ∀ C : TargetCircuit, C.Valid →
        ∀ P : Prover, P.size ≤ q.eval (lam + C.encode.length) →
        ∀ D : QDistinguisher, D.size ≤ q.eval (lam + C.encode.length) →
          advantage D (outDist V P lam C) (idealDist V P lam C) ≤ Real.exp (-(c * lam))) := by
  let b : ℕ := ⌈2*(K+1)⌉₊
  have hRate (lam g : ℕ) (hl : b ≤ lam) :
      (K+1)*Real.exp (-(protocolScale lam g : ℝ)) ≤ Real.exp (-((1/2 : ℝ)*lam)) := by
    have hb : 2*(K+1) ≤ (lam : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hl)
    have hm : (lam : ℝ) ≤ (protocolScale lam g : ℝ) := by
      exact_mod_cast (by unfold protocolScale; omega : lam ≤ protocolScale lam g)
    calc
      _ ≤ Real.exp ((lam : ℝ)/2) * Real.exp (-(lam : ℝ)) :=
        mul_le_mul (by linarith [Real.add_one_le_exp ((lam : ℝ)/2)]) (Real.exp_le_exp.mpr (by linarith))
          (by positivity) (by positivity)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨hV,hP,1/2,by norm_num,?_,?_⟩
  · obtain ⟨threshold,h⟩ := hHonest
    refine ⟨max b threshold,?_⟩
    intro lam hLam C hC
    obtain ⟨hR,hN⟩ := h lam C ((le_max_right _ _).trans hLam) hC
    let compiled (s : Str) := (compiledTargetCircuit lam C).pushSome (some s)
    let actual := outDist V (Pstar lam C) lam C
    have hTransfer := compiledOutput_correctness_le V (Pstar lam C) lam C compiled
      (compiledTargetCircuit lam C).pushSome_hasSum_some actual (outDist_hasSum V (Pstar lam C) lam C)
    have hComp := compiledTargetCircuit_tv_le lam C
    rw [show sampleOrRejectLaw compiled 0 = (compiledTargetCircuit lam C).pushSome from compiledTarget_sampleLaw lam C] at hTransfer
    have hRate' := hRate lam C.encode.length ((le_max_left _ _).trans hLam)
    have hExp := Real.exp_pos (-(protocolScale lam C.encode.length : ℝ))
    have hSelf : tvDist actual actual = 0 := by simp [tvDist]
    have hClose := hTransfer.2
    change tvDist actual C.pushSome ≤ tvDist actual actual +
      tvDist actual (compiledTargetCircuit lam C).pushSome + tvDist (compiledTargetCircuit lam C).pushSome C.pushSome at hClose
    rw [hSelf,zero_add] at hClose
    exact ⟨by linarith, hClose.trans (by linarith)⟩
  · intro q
    obtain ⟨threshold,h⟩ := hSound q
    refine ⟨max b threshold,?_⟩
    intro lam hLam C hC P hPSize D hDSize
    have hNative := h lam C ((le_max_right _ _).trans hLam) hC P hPSize D hDSize
    let compiled (s : Str) := (compiledTargetCircuit lam C).pushSome (some s)
    let actual := outDist V P lam C
    have hTransfer := compiledOutput_soundness_le D V P lam C compiled
      (compiledTargetCircuit lam C).pushSome_hasSum_some (fun s => (compiledTargetCircuit lam C).pushSome_nonneg (some s))
      actual (outDist_hasSum V P lam C)
    rw [show sampleOrRejectLaw compiled 0 = (compiledTargetCircuit lam C).pushSome from compiledTarget_sampleLaw lam C] at hTransfer
    have hComp := compiledTargetCircuit_tv_le lam C
    have hRate' := hRate lam C.encode.length ((le_max_left _ _).trans hLam)
    apply hTransfer.trans
    change advantage D actual (sampleOrRejectLaw compiled (actual none)) + 2*tvDist actual actual + _ ≤ _
    have hSelf : tvDist actual actual = 0 := by simp [tvDist]
    rw [hSelf]
    linarith

end QSampVerif
