import Theorems.Lem_QSampVerif_NativeSourceMomentParameters

set_option autoImplicit false
set_option maxHeartbeats 2700000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeIndependentPrefixes
open scoped BigOperators Classical

/-- The exact rounded keep probability and original score threshold give
the calibrated moment on the physically counted failure register. -/
theorem nativeSourceCalibratedMoment_of_exactCertificates {S : QFHEScheme} {b : ℕ} {η : ℕ → ℝ}
    (hWindow : ApproximateMarkedSourceMomentAtPower S b η)
    (simulation exponent : ℝ) (hSim : 0 ≤ simulation) (hExp : 0 ≤ exponent) :
    ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
      let κ := μ^b
      let γ := Real.exp (-(exponent*(μ : ℝ)^2))
      ∀ {m K d : ℕ} (X : NativeMarkedCounterTrajectory m K d) (C₀ L bits : ℕ),
      let N := rspAttemptCount C₀ K d
      let q := (rspKeepThreshold C₀ K d bits : ℝ)/(2 : ℝ)^bits
      let r := (d : ℝ)/(2*K)
      let s := 2*Real.log (128*63/((d : ℝ)/K))
      let ε := physicalDriftSlack bits (η μ) γ
      1 ≤ C₀ → 0 < d → d ≤ K → canonicalPreparationConstant ≤ C₀ →
      bornWeight (X.state 0) = 1 → (∀ y, (X.counts 0 y).failures.val = 0) →
      (∀ i < N, ∀ y, (X.prior i y).Lawful (X.attempt i y) (X.counts (i+1) y)) →
      (∀ i < N, ∀ c, X.tagMass i c .keep + X.tagMass i c .keepFailure = X.mass i c * q) →
      (∀ i < N, ∀ c, X.tagMass i c .testLoss + X.tagMass i c .testWin = X.mass i c * (1-q)) →
      ((κ + L : ℕ) : ℝ) ≤ Real.exp (simulation*(μ : ℝ)^2) →
      (∀ i < N, ∀ c, γ ≤ X.mass i c →
        ∃ C : SourceCounterEventMixtureCircuit S κ L bits r (X.mass i c) (X.winRate q i c) (X.failureRate q i c),
          (sourcePrefixBudget C.base.first C.base.second C.base.program : ℝ) ≤ Real.exp (simulation*(μ : ℝ)^2)) →
      (∑ y : Qubits m, if rspMarkedAccepted C₀ K d (X.counts N y).keeps.val (X.counts N y).tests.val
          (X.counts N y).wins.val (X.counts N y).aborted then
        ‖X.state N y‖^2 * Real.exp (s * (X.counts N y).failures.val) else 0) ≤
        Real.exp ((101/100 : ℝ)*d) + Real.exp (s*d)*(((2*(N+1)^7 : ℕ) : ℝ)*γ+2*N*ε) := by
  obtain ⟨μ₀,hAt⟩ := nativeSourceFiniteMoment_of_exactCertificates hWindow simulation exponent exponent 0 hSim hExp hExp
  refine ⟨μ₀,?_⟩
  intro μ hμ κ γ m K d X C₀ L bits N q r s ε hC hd hdK hScale hInit hFailure₀ hLaw hKeep hTest hShape hCert
  let β : ℝ := (d : ℝ)/K
  let tilt : ℝ := (C₀ : ℝ)*(8192*63^2/β-β/2)
  let v := 2*q*tilt/(1-q)
  let δ := rspScoreTolerance C₀ K d
  obtain ⟨hK,hDepth,hNum,hq,hr,hs,hv,hLog,hTilt,hBalance,hLead⟩ :=
    rspMarkedMomentParameters C₀ K d bits hC hd hdK hScale
  have h := (hAt μ hμ).2 X C₀ L bits tilt s v hK hDepth hNum hq hr hInit (fun y _ => hFailure₀ y)
    (fun i hi y _ => hLaw i hi y) hKeep hTest hShape hs hv hLog hTilt hBalance hCert
  exact h.trans (add_le_add (Real.exp_le_exp.mpr hLead) le_rfl)

end QSampVerif.HNTest.NativeLabel
