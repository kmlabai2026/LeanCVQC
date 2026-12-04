import Theorems.Lem_QSampVerif_NativeSourceScheduledCompiler
import Theorems.Lem_QSampVerif_NativeSourceCalibratedMoment
import Theorems.Lem_QSampVerif_SubexponentialSecurityScale

set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 5050000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped BigOperators Classical

/-- The calibrated moment bound for the original logical marked histories
uses uniform gates from the scheduled compiler and has no representation
error. The rounding in the history law is the verifier's physical sampling. -/
theorem nativeSourceHistoryCalibratedMoment {S : QFHEScheme} {b : ℕ} {η : ℕ → ℝ}
    (hS : S.Efficient) (hWindow : ApproximateMarkedSourceMomentAtPower S b η)
    (reference : Question 9) (right : Bool) (scale exponent : ℝ) (hScale : 0 ≤ scale) (hExponent : 0 ≤ exponent) :
    ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
      let κ := μ^b
      let γ := Real.exp (-(exponent*(μ : ℝ)^2))
      ∀ (V : ClassicalVerifier) (P : Prover) (input code : Str) (C₀ d L bits : ℕ) (modes : List RSPComputationMode),
      let K := modes.length
      let N := rspAttemptCount C₀ K d
      let original := N*rspAttemptCoinWidth S κ L bits
      let clip := V.msgBound input
      let R := original+N+K+P.size+input.length+code.length+clip+C₀+d+κ+L+bits
      let s := 2*Real.log (128*63/((d : ℝ)/K))
      let ε := physicalDriftSlack bits (η μ) γ
      ∀ (anchor : Fin N → Fin 9),
      1 ≤ μ → 1 ≤ C₀ → 0 < d → d ≤ K → canonicalPreparationConstant ≤ C₀ →
      (N : ℝ)*((2 : ℝ)^bits)⁻¹ ≤ 1 → (R : ℝ) ≤ Real.exp (scale*(μ : ℝ)^2) →
      (∀ coin : RSPAttemptCoins S κ L bits,
        let trial := sourceTrial (sampleSourceCoins (bits+120) coin.test)
        let msg := rspAttemptFirstPacket (.test trial) coin
        (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip) →
      (∀ test : Qubits (bits+120), (sourceTrial (sampleSourceCoins (bits+120) test)).second.answerBits ≤ clip) →
      (∀ (coin : RSPAttemptCoins S κ L bits) (axes : Fin 9 → Axis),
        let msg := rspAttemptFirstPacket (.prepare axes) coin
        (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip) →
      sourceHistoryAverage (original := original) d (nativeSourceHistoryCounterPayoff (bits := bits)
        S reference right P C₀ d κ L modes code clip anchor
        (fun c => if rspMarkedAccepted C₀ K d c.keeps.val c.tests.val c.wins.val c.aborted
          then Real.exp (s*c.failures.val) else 0)) ≤
        Real.exp ((101/100 : ℝ)*d) + Real.exp (s*d)*(((2*(N+1)^7 : ℕ) : ℝ)*γ+2*N*ε) := by
  obtain ⟨p,hCompile⟩ := scheduledSourceCompiler hS reference right
  let E : ℝ := ((p.eval 1 : ℕ) : ℝ)+(p.natDegree : ℝ)*(scale+1)
  let simulation := E+scale
  have hE : 0 ≤ E := by unfold E; positivity
  have hSim : 0 ≤ simulation := add_nonneg hE hScale
  obtain ⟨μ₀,hMoment⟩ := nativeSourceCalibratedMoment_of_exactCertificates hWindow simulation exponent hSim hExponent
  refine ⟨μ₀,?_⟩
  intro μ hμ κ γ V P input code C₀ d L bits modes K N original clip R s ε anchor hμ₁ hC hd hdK hConstant
    hRound hR hTest hSecond hPrep
  have hq := rspKeepThreshold_mem_Ioo C₀ K d bits hC hd hdK hRound
  obtain ⟨m,X,hInit,hInitialFailure,hLaw,hKeep,hTests,hCertificates,hPayoff⟩ :=
    hCompile V P input code C₀ d κ L bits modes anchor hC hd hdK hq hTest hSecond hPrep
  have hScaleμ : 1 ≤ (μ : ℝ)^2 := by
    have h1 : (1 : ℝ) ≤ μ := by exact_mod_cast hμ₁
    nlinarith
  have hBudget : ((p.eval R : ℕ) : ℝ) ≤ Real.exp (simulation*(μ : ℝ)^2) := by
    refine (natPolynomial_eval_le_exp_of_one_le p hScaleμ hScale hR).trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hScale) (sq_nonneg _)
  have hShape : ((κ+L : ℕ) : ℝ) ≤ Real.exp (simulation*(μ : ℝ)^2) := by
    have h : κ+L ≤ R := by unfold R; omega
    refine (by exact_mod_cast h : ((κ+L : ℕ) : ℝ) ≤ R).trans (hR.trans (Real.exp_le_exp.mpr ?_))
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hE) (sq_nonneg _)
  have hCert (i : ℕ) (hi : i < N) (c : SourceCounters i K d) (hc : γ ≤ X.mass i c) :=
    hCertificates i hi c ((Real.exp_pos _).trans_le hc)
  have hBorn := hMoment μ hμ X C₀ L bits hC hd hdK hConstant hInit hInitialFailure hLaw hKeep hTests hShape (by
    intro i hi c hc
    obtain ⟨cert,h⟩ := hCert i hi c hc
    exact ⟨cert,(by exact_mod_cast h : (sourcePrefixBudget cert.base.first cert.base.second cert.base.program : ℝ) ≤ p.eval R).trans hBudget⟩)
  let payoff (c : SourceCounters N K d) :=
    if rspMarkedAccepted C₀ K d c.keeps.val c.tests.val c.wins.val c.aborted then Real.exp (s*c.failures.val) else 0
  have hPayEq : (∑ y : Qubits m, payoff (X.counts N y)*‖X.state N y‖^2) =
      ∑ y : Qubits m, if rspMarkedAccepted C₀ K d (X.counts N y).keeps.val (X.counts N y).tests.val
        (X.counts N y).wins.val (X.counts N y).aborted then
          ‖X.state N y‖^2 * Real.exp (s*(X.counts N y).failures.val) else 0 := by
    apply Finset.sum_congr rfl
    intro y _
    dsimp only [payoff]
    split
    · exact mul_comm _ _
    · exact zero_mul _
  rw [← hPayoff payoff,hPayEq]
  exact hBorn

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
