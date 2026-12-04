import Theorems.Lem_QSampVerif_HNNativeRecordedSourceMoment
import Theorems.Lem_QSampVerif_SourceDefectTicketCompiler
import Theorems.Lem_QSampVerif_FiniteMarkedCounterMoment

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeIndependentPrefixes

private theorem sourceOptimalScore_mem_Icc : (22 + Real.sqrt 2) / 24 ∈ Set.Icc (0 : ℝ) 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hz := Real.sqrt_nonneg 2
  constructor
  · positivity
  · have h₂ : Real.sqrt 2 ≤ 2 := by nlinarith
    linarith

/-- The next kept attempt may draw fresh axes and an anchor from a finite
law that is independent of the prepared prefix conditioned on its counter
event. Branch weights can leave out dummy or aborted positions, and
can account for the mark probability being rounded down. The base circuit
records the event and its associated win rate. -/
structure SourceCounterEventMixtureCircuit (S : QFHEScheme) (κ L bits : ℕ) (r p win failure : ℝ) where
  base : SourceCounterEventCircuit S κ L bits r p win 0
  branches : ℕ
  weight : Fin branches → ℝ
  weightNonneg : ∀ i, 0 ≤ weight i
  weightSum : ∑ i, weight i ≤ 1
  anchor : Fin branches → Fin 9
  axes : Fin branches → Fin 9 → Axis
  active : Fin branches → Bool
  failureRate : failure = ∑ i, weight i *
    (if active i then r * conditionalEffect base.payload base.event (runLayered base.program (zeroState base.prefixWidth))
      (physicalSourceBadEffect S κ L base.first base.second base.decode (anchor i) (axes i)) else 0)

def SourceCounterEventCircuit.asMixture {S : QFHEScheme} {κ L bits : ℕ} {r p win failure : ℝ}
    (C : SourceCounterEventCircuit S κ L bits r p win failure) :
    SourceCounterEventMixtureCircuit S κ L bits r p win failure where
  base := { C with active := false, failureRate := rfl }
  branches := 1
  weight _ := 1
  weightNonneg _ := zero_le_one
  weightSum := by simp
  anchor _ := C.anchor
  axes _ := C.axes
  active _ := C.active
  failureRate := by simpa only [Fin.sum_univ_one, one_mul] using C.failureRate

/-- A rounded native mark and a fresh finite distribution of active
preparation settings give a mixture certificate at the exact paper rate. -/
theorem SourceCounterEventMixtureCircuit.ofRoundedMark {S : QFHEScheme} {κ L bits : ℕ} {r p win : ℝ}
    (C : SourceCounterEventCircuit S κ L bits r p win 0) (hr : 0 ≤ r)
    (ticketCount : ℕ) (hTickets : 0 < ticketCount) (branches : ℕ)
    (weight : Fin branches → ℝ) (hWeight : ∀ i, 0 ≤ weight i) (hSum : ∑ i, weight i ≤ 1)
    (anchor : Fin branches → Fin 9) (axes : Fin branches → Fin 9 → Axis) (active : Fin branches → Bool) :
    let physicalMark := ((FiniteDyadicRounding.tickets ticketCount (sourceMarkCoin r) false true : ℕ) : ℝ) / ticketCount
    let failure := ∑ i, weight i * (if active i then physicalMark *
      conditionalEffect C.payload C.event (runLayered C.program (zeroState C.prefixWidth))
        (physicalSourceBadEffect S κ L C.first C.second C.decode (anchor i) (axes i)) else 0)
    ∃ D : SourceCounterEventMixtureCircuit S κ L bits r p win failure, D.base = C := by
  obtain ⟨scale, hScale, hPhysical⟩ := sourceMarkTicketMass_scale ticketCount hTickets r hr
  dsimp only
  refine ⟨{ base := C
            branches := branches
            weight := fun i => scale * weight i
            weightNonneg := fun i => mul_nonneg hScale.1 (hWeight i)
            weightSum := ?_
            anchor := anchor
            axes := axes
            active := active
            failureRate := ?_ }, rfl⟩
  · rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hSum hScale.1).trans (by simpa using hScale.2)
  · rw [hPhysical]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : active i = true
    · simp only [h, if_true]
      ring
    · simp [h]


/-- The original rational marked experiment may be analyzed using an
approximate native recorder. Its event threshold stays γ. The native recorder
can have half that event mass, with the stated differences in its rates. -/
def ApproximateMarkedSourceMomentAtPower (S : QFHEScheme) (b : ℕ) (η : ℕ → ℝ) : Prop :=
  ∀ (simulation eventExponent lossExponent loss : ℝ),
    0 ≤ simulation → 0 ≤ eventExponent → 0 ≤ lossExponent →
    ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
      let κ := μ ^ b
      Real.exp (loss * (μ : ℝ)^2) * η μ ≤ Real.exp (-(μ : ℝ)) ∧
      ∀ {K d : ℕ} (N L bits : ℕ) (_hK : K ≤ N) (_hd : d ≤ N)
        (mass : (i : ℕ) → SourceCounters i K d → ℝ)
        (joint : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
        (win fail : (i : ℕ) → SourceCounters i K d → ℝ)
        (q r tiltCost s v δ comparison : ℝ),
        q ∈ Set.Icc 0 1 → r ∈ Set.Icc 0 1 →
        (∀ i < N, ∀ x a y, 0 ≤ joint i x a y) →
        (∀ i < N, ∀ x a y, joint i x a y ≠ 0 → x.Lawful a y) →
        (∀ i ≤ N, ∀ x, 0 ≤ mass i x) → (∑ x, mass 0 x = 1) →
        (∀ x, mass 0 x ≠ 0 → x.failures.val = 0) →
        (∀ i < N, ∀ y, mass (i + 1) y = ∑ x, eraseCounterAttempt (joint i x) y) →
        (∀ i < N, ∀ x, win i x ∈ Set.Icc 0 1) → (∀ i < N, ∀ x, fail i x ∈ Set.Icc 0 1) →
        (∀ i < N, ∀ x a, (∑ y, joint i x a y) = mass i x * counterAttemptRate q (win i x) (fail i x) a) →
        (∀ i < N, ∀ x, mass i x = 0 → win i x = 0 ∧ fail i x = 0) →
        ((κ + L : ℕ) : ℝ) ≤ Real.exp (simulation * (μ : ℝ)^2) →
        0 ≤ comparison → 0 ≤ s → 0 ≤ v → v ≤ Real.log 2 →
        r * canonicalPreparationConstant * (Real.exp s - 1) ≤ tiltCost →
        (1 - q) * v = 2 * q * tiltCost →
        let γ := Real.exp (-(eventExponent * (μ : ℝ)^2))
        let ζ := Real.exp (-(lossExponent * (μ : ℝ)^2))
        (∀ i < N, ∀ x, γ ≤ mass i x →
          ∃ p' w' f' : ℝ, ∃ C : SourceCounterEventMixtureCircuit S κ L bits r p' w' f',
            γ / 2 ≤ p' ∧ |win i x - w'| ≤ comparison ∧ |fail i x - f'| ≤ r * comparison ∧
            (sourcePrefixBudget C.base.first C.base.second C.base.program : ℝ) ≤ Real.exp (simulation * (μ : ℝ)^2)) →
        let ω := (22 + Real.sqrt 2) / 24
        let ε := physicalDriftSlack bits (η μ) ζ + (1 + canonicalPreparationConstant) * comparison
        (∑ x, mass N x * sourceAcceptedPayoff ω s (δ * N) x) ≤
          Real.exp (v * δ * N + N * v ^ 2 / 8) +
            Real.exp (s * d) * (((2 * (N + 1)^7 : ℕ) : ℝ) * γ + 2 * N * ε)

theorem nativeRecordedSourceMoment_of_approximate_prefix_mixture_powerSecurity {S : QFHEScheme} (hS : S.Efficient)
    {b : ℕ} {η : ℕ → ℝ} (hη : ∀ μ, 0 < η μ) (hSecure : QFHEPowerSecurity S b η) :
    ApproximateMarkedSourceMomentAtPower S b η := by
  have hWindow := nativePrefixConditionalDrift_of_powerSecurity hS hη hSecure
  intro simulation eventExponent lossExponent loss hSim hE hL
  let scale := simulation + (eventExponent + 1) + lossExponent + 66201
  obtain ⟨μ₀, hμ₀⟩ := hWindow scale loss (by unfold scale; positivity)
  refine ⟨max 1 μ₀, fun μ hμ => ?_⟩
  have hPos : 1 ≤ μ := (le_max_left _ _).trans hμ
  obtain ⟨hLoss, hDrift⟩ := hμ₀ μ ((le_max_right _ _).trans hμ)
  refine ⟨hLoss, ?_⟩
  intro K d N L bits hK hd mass joint win fail q r tiltCost s v δ comparison hq hr hJoint hLegal hMass hNorm
    hInit hNext hWin hFail hRate hZero hκ hComparison hs hv hvLog hCost hTilt
  dsimp only
  intro hCertificates
  let κ := μ ^ b
  let γ := Real.exp (-(eventExponent * (μ : ℝ)^2))
  let ζ := Real.exp (-(lossExponent * (μ : ℝ)^2))
  let ω := (22 + Real.sqrt 2) / 24
  let ε := physicalDriftSlack bits (η μ) ζ + (1 + canonicalPreparationConstant) * comparison
  have hC : 0 ≤ canonicalPreparationConstant := by unfold canonicalPreparationConstant; positivity
  have hη₀ : 0 ≤ η μ := (hη μ).le
  have hε : 0 ≤ ε := by unfold ε physicalDriftSlack physicalScoreSlack ζ; dsimp only; positivity
  apply recordedSourceWeightedAcceptedMoment_finite N hK hd mass joint hMass hNorm hInit hJoint hLegal hNext
    win fail q ω r canonicalPreparationConstant ε γ tiltCost s v δ hq sourceOptimalScore_mem_Icc hr hC hε
    (Real.exp_pos _).le hWin hFail hRate hZero _ hs hv hvLog hCost hTilt
  intro i hi x hCommon
  obtain ⟨p', w', f', C, hMass', hWSmall, hFSmall, hBudget⟩ := hCertificates i hi x hCommon
  let γ' := Real.exp (-((eventExponent + 1) * (μ : ℝ)^2))
  have hExpo : 0 ≤ eventExponent + 1 := by linarith
  have hMu : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hPos
  have hMuSq : (1 : ℝ) ≤ (μ : ℝ)^2 := by nlinarith
  have hExp : (2 : ℝ) ≤ Real.exp ((μ : ℝ)^2) := by linarith [Real.add_one_le_exp ((μ : ℝ)^2)]
  have hExpInv : Real.exp (-((μ : ℝ)^2)) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hExp
  have hHalf : γ' ≤ γ / 2 := by
    have hSplit : -((eventExponent + 1) * (μ : ℝ)^2) =
        -(eventExponent * (μ : ℝ)^2) + -((μ : ℝ)^2) := by ring
    change Real.exp (-((eventExponent + 1) * (μ : ℝ)^2)) ≤ _
    rw [hSplit, Real.exp_add, show Real.exp (-(eventExponent * (μ : ℝ)^2)) = γ from rfl]
    exact (mul_le_mul_of_nonneg_left hExpInv (Real.exp_pos _).le).trans_eq (by ring)
  let reps := sourceRepeatCount γ' ζ
  let ℒ := onBanks reps C.base.payload C.base.event C.base.disjoint
  let w := fallbackWire ℒ
  let A := placeSourceRound w C.base.first
  let B := placeSourceRound w C.base.second
  let gates := sourceLocalSize A B (circuit ℒ C.base.program) (mixedRigidityGateBudget B) (conjugationGateBudget B)
  let m := max (κ + L) gates
  have hPrep := nativeExponentialPrefixLocalSize_le C.base.payload C.base.event C.base.disjoint C.base.program C.base.first C.base.second
    μ hPos simulation (eventExponent + 1) lossExponent hExpo hL hBudget
  have hκ' : ((κ + L : ℕ) : ℝ) ≤ Real.exp (scale * (μ : ℝ)^2) := hκ.trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by unfold scale; linarith) (sq_nonneg _)))
  have hm : (m : ℝ) ≤ Real.exp (scale * (μ : ℝ)^2) := by
    change (↑(max (κ + L) gates) : ℝ) ≤ _
    rw [Nat.cast_max]
    exact max_le hκ' hPrep
  have hActual (anchor : Fin 9) (axes : Fin 9 → Axis) (active : Bool) :=
    hDrift L bits reps C.base.first C.base.second C.base.decode anchor axes C.base.payload C.base.event C.base.disjoint
      C.base.program active γ' ζ r (Real.exp_pos _) (Real.exp_pos _) hr.1 m
      (by rw [C.base.eventMass]; exact hHalf.trans hMass') (sourceRepeatCount_sufficient γ' ζ) (le_max_left _ _) hm
      (le_max_right _ _)
  let ε0 := physicalDriftSlack bits (η μ) ζ
  have hScore : w' ≤ ω + ε0 := C.base.winRate.trans_le (hActual C.base.anchor C.base.axes false).1
  have hFailure : f' ≤ r * canonicalPreparationConstant * (ω - w') + r * ε0 := by
    have hUpperNonneg : 0 ≤ r * canonicalPreparationConstant * (ω - w') + r * ε0 := by
      have h := (hActual C.base.anchor C.base.axes false).2
      simp only [Bool.false_eq_true, if_false, ← C.base.winRate] at h
      exact h
    rw [C.failureRate]
    calc
      _ ≤ ∑ j : Fin C.branches, C.weight j * (r * canonicalPreparationConstant * (ω - w') + r * ε0) := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (C.weightNonneg j)
        refine ((hActual (C.anchor j) (C.axes j) (C.active j)).2).trans_eq ?_
        exact congrArg (fun rate => r * canonicalPreparationConstant * (ω - rate) + r * ε0) C.base.winRate.symm
      _ = (∑ j : Fin C.branches, C.weight j) * (r * canonicalPreparationConstant * (ω - w') + r * ε0) := by
        rw [Finset.sum_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right C.weightSum hUpperNonneg).trans_eq (one_mul _)
  have hsComp := (abs_le.mp hWSmall).2
  have hfComp := (abs_le.mp hFSmall).2
  have hMul := mul_nonneg hC hComparison
  refine ⟨by unfold ε; linarith only [hScore, hsComp, hMul], ?_⟩
  have hGap : ω - w' ≤ ω - win i x + comparison := by linarith
  calc
    fail i x ≤ f' + r * comparison := by linarith
    _ ≤ r * canonicalPreparationConstant * (ω - w') + r * ε0 + r * comparison :=
      add_le_add hFailure le_rfl
    _ ≤ r * canonicalPreparationConstant * (ω - win i x + comparison) + r * ε0 + r * comparison :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hGap (mul_nonneg hr.1 hC)) le_rfl) le_rfl
    _ = _ := by unfold ε; ring

/-- Choose one eventual security parameter for the physical marked source moment. -/
theorem nativeRecordedSourceMoment_of_approximate_prefix_mixture {S : QFHEScheme} (hS : IsSubexpQFHE S) :
    ∃ (b : ℕ) (η : ℕ → ℝ), 0 < b ∧ (∀ μ, 0 < η μ) ∧ ApproximateMarkedSourceMomentAtPower S b η := by
  obtain ⟨b, η, hb, hη, hSecure⟩ := hS.powerSecurityWithLoss
  exact ⟨b, η, hb, hη, nativeRecordedSourceMoment_of_approximate_prefix_mixture_powerSecurity hS.1 hη hSecure⟩

/-- The single-setting recorder is recovered by a one-point mixture. -/
theorem nativeRecordedSourceMoment_of_approximate_prefix {S : QFHEScheme} (hS : IsSubexpQFHE S) :
    ∃ (b : ℕ) (η : ℕ → ℝ), 0 < b ∧ (∀ μ, 0 < η μ) ∧
      ∀ (simulation eventExponent lossExponent loss : ℝ),
        0 ≤ simulation → 0 ≤ eventExponent → 0 ≤ lossExponent →
        ∃ μ₀ : ℕ, ∀ μ : ℕ, μ₀ ≤ μ →
          let κ := μ ^ b
          Real.exp (loss * (μ : ℝ)^2) * η μ ≤ Real.exp (-(μ : ℝ)) ∧
          ∀ {K d : ℕ} (N L bits : ℕ) (_hK : K ≤ N) (_hd : d ≤ N)
            (mass : (i : ℕ) → SourceCounters i K d → ℝ)
            (joint : (i : ℕ) → SourceCounters i K d → SourceAttempt → SourceCounters (i + 1) K d → ℝ)
            (win fail : (i : ℕ) → SourceCounters i K d → ℝ)
            (q r tiltCost s v δ comparison : ℝ),
            q ∈ Set.Icc 0 1 → r ∈ Set.Icc 0 1 →
            (∀ i x a y, 0 ≤ joint i x a y) →
            (∀ i x a y, joint i x a y ≠ 0 → x.Lawful a y) →
            (∀ x, 0 ≤ mass 0 x) → (∑ x, mass 0 x = 1) →
            (∀ x, mass 0 x ≠ 0 → x.failures.val = 0) →
            (∀ i y, mass (i + 1) y = ∑ x, eraseCounterAttempt (joint i x) y) →
            (∀ i x, win i x ∈ Set.Icc 0 1) → (∀ i x, fail i x ∈ Set.Icc 0 1) →
            (∀ i x a, (∑ y, joint i x a y) = mass i x * counterAttemptRate q (win i x) (fail i x) a) →
            (∀ i x, mass i x = 0 → win i x = 0 ∧ fail i x = 0) →
            ((κ + L : ℕ) : ℝ) ≤ Real.exp (simulation * (μ : ℝ)^2) →
            0 ≤ comparison → 0 ≤ s → 0 ≤ v → v ≤ Real.log 2 →
            r * canonicalPreparationConstant * (Real.exp s - 1) ≤ tiltCost →
            (1 - q) * v = 2 * q * tiltCost →
            let γ := Real.exp (-(eventExponent * (μ : ℝ)^2))
            let ζ := Real.exp (-(lossExponent * (μ : ℝ)^2))
            (∀ i < N, ∀ x, γ ≤ mass i x →
              ∃ p' w' f' : ℝ, ∃ C : SourceCounterEventCircuit S κ L bits r p' w' f',
                γ / 2 ≤ p' ∧ |win i x - w'| ≤ comparison ∧ |fail i x - f'| ≤ r * comparison ∧
                (sourcePrefixBudget C.first C.second C.program : ℝ) ≤ Real.exp (simulation * (μ : ℝ)^2)) →
            let ω := (22 + Real.sqrt 2) / 24
            let ε := physicalDriftSlack bits (η μ) ζ + (1 + canonicalPreparationConstant) * comparison
            (∑ x, mass N x * sourceAcceptedPayoff ω s (δ * N) x) ≤
              Real.exp (v * δ * N + N * v ^ 2 / 8) +
                Real.exp (s * d) * (((2 * (N + 1)^7 : ℕ) : ℝ) * γ + 2 * N * ε) := by
  obtain ⟨b, η, hb, hη, hWindow⟩ := nativeRecordedSourceMoment_of_approximate_prefix_mixture hS
  refine ⟨b, η, hb, hη, ?_⟩
  intro simulation eventExponent lossExponent loss hSim hEvent hLoss
  obtain ⟨μ₀, h⟩ := hWindow simulation eventExponent lossExponent loss hSim hEvent hLoss
  refine ⟨μ₀, fun μ hμ => ?_⟩
  obtain ⟨hLoss', hMoment⟩ := h μ hμ
  refine ⟨hLoss', ?_⟩
  intro K d N L bits hK hd mass joint win fail q r tiltCost s v δ comparison
    hq hr hJoint hLegal hMass hNorm hInit hNext hWin hFail hRate hZero hκ hComparison hs hv hvLog hCost hTilt
  dsimp only
  intro hCertificates
  have hMass' (i : ℕ) (_ : i ≤ N) (x : SourceCounters i K d) : 0 ≤ mass i x := by
    cases i with
    | zero => exact hMass x
    | succ j =>
      rw [hNext j x]
      exact Finset.sum_nonneg (fun y _ => add_nonneg (add_nonneg (add_nonneg (hJoint j y .keep x)
        (hJoint j y .keepFailure x)) (hJoint j y .testLoss x)) (hJoint j y .testWin x))
  apply hMoment N L bits hK hd mass joint win fail q r tiltCost s v δ comparison
    hq hr (fun i _ => hJoint i) (fun i _ => hLegal i) hMass' hNorm hInit (fun i _ => hNext i)
    (fun i _ => hWin i) (fun i _ => hFail i) (fun i _ => hRate i) (fun i _ => hZero i) hκ hComparison hs hv hvLog hCost hTilt
  intro i hi x hCommon
  obtain ⟨p', w', f', C, hp, hw, hf, hBudget⟩ := hCertificates i hi x hCommon
  exact ⟨p', w', f', C.asMixture, hp, hw, hf, hBudget⟩

end QSampVerif.HNTest.NativeLabel
