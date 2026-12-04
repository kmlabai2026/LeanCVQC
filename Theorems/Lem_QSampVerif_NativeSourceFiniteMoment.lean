import Theorems.Lem_QSampVerif_NativeSourceHistoryMomentCertificate

set_option autoImplicit false
set_option maxRecDepth 11300
set_option maxHeartbeats 3050000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeIndependentPrefixes
open scoped BigOperators Classical

/-- The physical source's bounded run supplies the recorded experiment
for the QFHE moment analysis. All transition premises use its actual
clock. Exact conditional data needs no additional comparison slack. -/
theorem nativeSourceFiniteMoment_of_exactCertificates {S : QFHEScheme} {b : ℕ} {η : ℕ → ℝ}
    (hWindow : ApproximateMarkedSourceMomentAtPower S b η)
    (simulation eventExponent lossExponent loss : ℝ) (hSim : 0 ≤ simulation) (hEvent : 0 ≤ eventExponent) (hLoss : 0 ≤ lossExponent) :
    ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
      let κ := μ ^ b
      let γ := Real.exp (-(eventExponent * (μ : ℝ)^2))
      let ζ := Real.exp (-(lossExponent * (μ : ℝ)^2))
      Real.exp (loss * (μ : ℝ)^2) * η μ ≤ Real.exp (-(μ : ℝ)) ∧
      ∀ {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d) (C₀ L bits : ℕ),
      let N := rspAttemptCount C₀ K d
      let δ := rspScoreTolerance C₀ K d
      let q := (rspKeepThreshold C₀ K d bits : ℝ)/(2 : ℝ)^bits
      let r := (d : ℝ)/(2*K)
      let win := X.winRate q
      let failure := X.failureRate q
      let ε := physicalDriftSlack bits (η μ) ζ
      ∀ (tilt s v : ℝ), K ≤ N → d ≤ N → 0 < rspCalibrationNumerator C₀ K d →
      q ∈ Set.Icc 0 1 → r ∈ Set.Icc 0 1 →
      bornWeight (X.state 0) = 1 → (∀ y, X.state 0 y ≠ 0 → (X.counts 0 y).failures.val = 0) →
      (∀ i < N, ∀ y, X.state (i+1) y ≠ 0 → (X.prior i y).Lawful (X.attempt i y) (X.counts (i+1) y)) →
      (∀ i < N, ∀ c, X.tagMass i c .keep + X.tagMass i c .keepFailure = X.mass i c * q) →
      (∀ i < N, ∀ c, X.tagMass i c .testLoss + X.tagMass i c .testWin = X.mass i c * (1-q)) →
      ((κ + L : ℕ) : ℝ) ≤ Real.exp (simulation * (μ : ℝ)^2) →
      0 ≤ s → 0 ≤ v → v ≤ Real.log 2 →
      r * canonicalPreparationConstant * (Real.exp s - 1) ≤ tilt → (1-q)*v = 2*q*tilt →
      (∀ i < N, ∀ c, γ ≤ X.mass i c →
        ∃ C : SourceCounterEventMixtureCircuit S κ L bits r (X.mass i c) (win i c) (failure i c),
          (sourcePrefixBudget C.base.first C.base.second C.base.program : ℝ) ≤ Real.exp (simulation * (μ : ℝ)^2)) →
      (∑ y : Qubits m, if rspMarkedAccepted C₀ K d (X.counts N y).keeps.val (X.counts N y).tests.val
          (X.counts N y).wins.val (X.counts N y).aborted then
        ‖X.state N y‖^2 * Real.exp (s * (X.counts N y).failures.val) else 0) ≤
        Real.exp (v * δ * N + N * v^2/8) + Real.exp (s*d) * (((2*(N+1)^7 : ℕ) : ℝ)*γ+2*N*ε) := by
  obtain ⟨μ₀,hMoment⟩ := hWindow simulation eventExponent lossExponent loss hSim hEvent hLoss
  refine ⟨μ₀,fun μ hμ => ?_⟩
  obtain ⟨hLossμ,hAt⟩ := hMoment μ hμ
  refine ⟨hLossμ,?_⟩
  intro m K d X C₀ L bits N δ q r win failure ε tilt s v hK hd hCal hq hr hNorm hInit hLegal hKeep hTest hSize
    hs hv hvLog hCost hBalance hCertificates
  let γ := Real.exp (-(eventExponent * (μ : ℝ)^2))
  have hRates (i : ℕ) (hi : i < N) (c : SourceCounters i K d) :=
    X.normalizedRates_of_branch_masses q i c (hKeep i hi c) (hTest i hi c)
  have hBound := hAt N L bits hK hd X.mass X.joint win failure q r tilt s v δ 0 hq hr
    (fun i _ => X.joint_nonneg i) (fun i hi => X.joint_lawful i (hLegal i hi))
    (fun i _ => X.mass_nonneg i) ((X.mass_sum 0).trans hNorm) (X.initial_failure hInit)
    (fun i _ => X.mass_succ i) (fun i hi c => (hRates i hi c).1) (fun i hi c => (hRates i hi c).2.1)
    (fun i hi c a => (hRates i hi c).2.2.1 a) (fun i hi c => (hRates i hi c).2.2.2)
    hSize le_rfl hs hv hvLog hCost hBalance
  have hComparison (i : ℕ) (hi : i < N) (c : SourceCounters i K d) (hc : γ ≤ X.mass i c) :
      ∃ p' w' f' : ℝ, ∃ C : SourceCounterEventMixtureCircuit S (μ^b) L bits r p' w' f',
        γ/2 ≤ p' ∧ |win i c-w'| ≤ 0 ∧ |failure i c-f'| ≤ r*0 ∧
          (sourcePrefixBudget C.base.first C.base.second C.base.program : ℝ) ≤ Real.exp (simulation * (μ : ℝ)^2) := by
    obtain ⟨C,hBudget⟩ := hCertificates i hi c hc
    have hγ : 0 ≤ γ := (Real.exp_pos _).le
    refine ⟨X.mass i c,win i c,failure i c,C,(by linarith),?_,?_,hBudget⟩ <;> simp
  have hFinal := hBound hComparison
  exact (nativeMarkedAcceptedPayoff_le_counter (i := N) X C₀ s hCal).trans
    (by simpa only [mul_zero,add_zero] using hFinal)

end QSampVerif.HNTest.NativeLabel
