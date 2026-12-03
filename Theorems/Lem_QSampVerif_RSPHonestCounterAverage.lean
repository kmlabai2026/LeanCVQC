import Theorems.Lem_QSampVerif_RSPAttemptCoinSplit
import Theorems.Lem_QSampVerif_RSPHonestLocalLaw
import Theorems.Lem_QSampVerif_HNCompiledSampling

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open BoundedStackExecution Turing
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {r : ℕ} (d : HonestRSPSchedule r)

private def testCoins (S : QFHEScheme) (κ L bits : ℕ) (test : Qubits (bits + 120))
    (keygen : Qubits (S.genCoins κ L)) (encrypt : Qubits (S.encCoins κ (Question.frameWidth 9))) :
    RSPAttemptCoins S κ L bits :=
  ⟨fun _ => false, test, fun _ => false, fun _ => false, keygen, encrypt⟩

private theorem testScore_average (S : QFHEScheme) (κ L bits : ℕ) (decode : RSPFirstDecoder) :
    (rspFairAverage fun test => rspFairAverage fun keygen => rspFairAverage fun encrypt =>
      rspLocalTestScore d decode (testCoins S κ L bits test keygen encrypt)) =
      sampledCliffordScore S κ L (bits + 120) (d.localStep 0) (d.localStep 1) (zeroState d.attempt.n) decode := by
  unfold rspFairAverage sampledCliffordScore
  congr 1
  apply Finset.sum_congr rfl
  intro test _
  let seed := sampleSourceCoins (bits + 120) test
  let trial := sourceTrial seed
  have hWidth : (trial.first.fixedCode (Question.frameWidth 9)).length = Question.frameWidth 9 :=
    trial.first.fixedCode_length _ (trial.first.code_fits_of_jointSize (cliffordTrial_withinFrame seed).1)
  change _ = (trial.questionSet (Question.frameWidth 9) decode).testScore S κ L
    (d.localStep 0) (d.localStep 1) (zeroState d.attempt.n)
  rw [fixedTrial_score_expand trial S κ L _ _ _ _ decode, hWidth]
  simp only [rspLocalTestScore, Fintype.sum_prod_type, fixedTrialBranchScore]
  rfl

private def keepIndicator (C₀ K depth bits : ℕ) (seed : Qubits bits) : ℝ :=
  if rspChoosePreparation C₀ K depth seed then 1 else 0

private theorem keepIndicator_average (C₀ K depth bits : ℕ) (hC₀ : 1 ≤ C₀) (hd : 0 < depth) (hdK : depth ≤ K) :
    rspFairAverage (keepIndicator C₀ K depth bits) = (rspKeepThreshold C₀ K depth bits : ℝ) / (2 : ℝ) ^ bits := by
  unfold rspFairAverage keepIndicator
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, rspChoosePreparation_count C₀ K depth bits hC₀ hd hdK]
  rw [div_eq_mul_inv, mul_comm]

private theorem rspFairAverage_mul_left {w : ℕ} (a : ℝ) (f : Qubits w → ℝ) :
    rspFairAverage (fun x => a * f x) = a * rspFairAverage f := by
  simpa only [mul_comm] using rspFairAverage_mul_right f a

/-- With a uniformly random coin block, the physical three-way event uses
the verifier's exact dyadic keep probability and the actual sampled score. -/
theorem localCounterMass_average (S : QFHEScheme) (κ L bits C₀ K depth : ℕ)
    (decode : RSPFirstDecoder) (hC₀ : 1 ≤ C₀) (hd : 0 < depth) (hdK : depth ≤ K) (b : Fin 3) :
    rspFairAverage (fun tape : Qubits (rspAttemptCoinWidth S κ L bits) =>
      localCounterMass d C₀ K depth decode (rspAttemptCoinsAt S κ L bits 0 (List.ofFn tape)) b) =
      rspIdealTrialMass ((rspKeepThreshold C₀ K depth bits : ℝ) / (2 : ℝ) ^ bits)
        (sampledCliffordScore S κ L (bits + 120) (d.localStep 0) (d.localStep 1) (zeroState d.attempt.n) decode) b := by
  let k := keepIndicator C₀ K depth bits
  let score test keygen encrypt := rspLocalTestScore d decode (testCoins S κ L bits test keygen encrypt)
  have hk := keepIndicator_average C₀ K depth bits hC₀ hd hdK
  have hs := testScore_average d S κ L bits decode
  have hMass (coins : RSPAttemptCoins S κ L bits) :
      localCounterMass d C₀ K depth decode coins b =
        rspIdealTrialMass (k coins.keep) (score coins.test coins.keygen coins.encrypt) b := by
    unfold localCounterMass
    rw [rspLocalTestScore_depends d decode coins (testCoins S κ L bits coins.test coins.keygen coins.encrypt) rfl rfl rfl]
    rfl
  rw [rspAttemptCoinBlock_average S κ L bits (fun coins => localCounterMass d C₀ K depth decode coins b)]
  simp only [hMass, rspFairAverage_const]
  rw [← hk, ← hs]
  change (rspFairAverage fun keep => rspFairAverage fun test => rspFairAverage fun gen =>
    rspFairAverage fun enc => rspIdealTrialMass (k keep) (score test gen enc) b) =
      rspIdealTrialMass (rspFairAverage k) (rspFairAverage fun test => rspFairAverage fun keygen =>
        rspFairAverage fun encrypt => score test keygen encrypt) b
  fin_cases b
  · simp [rspIdealTrialMass, rspFairAverage_const]
  · change (rspFairAverage fun keep => rspFairAverage fun test => rspFairAverage fun gen =>
      rspFairAverage fun enc => (1 - k keep) * (1 - score test gen enc)) =
        (1 - rspFairAverage k) * (1 - (rspFairAverage fun test => rspFairAverage fun gen =>
          rspFairAverage fun enc => score test gen enc))
    simp only [rspFairAverage_mul_left, rspFairAverage_mul_right, rspFairAverage_sub, rspFairAverage_const]
  · change (rspFairAverage fun keep => rspFairAverage fun test => rspFairAverage fun gen =>
      rspFairAverage fun enc => (1 - k keep) * score test gen enc) =
        (1 - rspFairAverage k) * (rspFairAverage fun test => rspFairAverage fun gen =>
          rspFairAverage fun enc => score test gen enc)
    simp only [rspFairAverage_mul_left, rspFairAverage_mul_right, rspFairAverage_sub, rspFairAverage_const]

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

/-- The honest source rejection of the actual verifier prefix, averaged over
its full private tape, is the implemented independent counter experiment. -/
theorem HonestRSPSchedule.fairTape_counter_rejection (S : QFHEScheme) (κ L bits C₀ depth : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (hAttempts : d.attempts = rspAttemptCount C₀ modes.length depth)
    (hC₀ : 1 ≤ C₀) (hd : 0 < depth) (hdK : depth ≤ modes.length) :
    let N := d.attempts
    let delta := rspScoreTolerance C₀ modes.length depth
    let omega := (22 + Real.sqrt 2) / 24
    let u := (rspKeepThreshold C₀ modes.length depth bits : ℝ) / (2 : ℝ) ^ bits
    let score := sampledCliffordScore S κ L (bits + 120) (d.localStep 0) (d.localStep 1) (zeroState d.attempt.n) decode
    rspFairAverage (fun tape : Qubits (N * rspAttemptCoinWidth S κ L bits) =>
      runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes decode (List.ofFn tape)
        (fun log => !(rspAttemptChecks C₀ depth modes.length log))) (d.prover A) (2 * N) (some [true])) =
      ∑ b : Fin N → Fin 3, if delta * N < (∑ i, rspIdealDeficit omega (b i)) ∨
          (∑ i, rspIdealKeep (b i)) < (modes.length : ℝ)
        then ∏ i, rspIdealTrialMass u score (b i) else 0 := by
  let N := d.attempts
  let W := rspAttemptCoinWidth S κ L bits
  let delta := rspScoreTolerance C₀ modes.length depth
  let omega := (22 + Real.sqrt 2) / 24
  let reject (b : Fin N → Fin 3) := delta * N < (∑ i, rspIdealDeficit omega (b i)) ∨
    (∑ i, rspIdealKeep (b i)) < (modes.length : ℝ)
  let mass (b : Fin 3) (coin : Qubits W) :=
    localCounterMass d C₀ modes.length depth decode (rspAttemptCoinsAt S κ L bits 0 (List.ofFn coin)) b
  let branch (tape : Qubits (N * W)) (b : Fin N → Fin 3) := ∏ i, mass (b i) (rspCoinTapeBlocks N W tape i)
  have hBranch (tape : Qubits (N * W)) :
      runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes decode (List.ofFn tape)
        (fun log => !(rspAttemptChecks C₀ depth modes.length log))) (d.prover A) (2 * N) (some [true]) =
        ∑ b : Fin N → Fin 3, if reject b then branch tape b else 0 := by
    have hCal := rspCalibrationNumerator_pos C₀ modes.length depth hC₀ hd hdK
    rw [d.fixedTape_counter_rejection A S κ L bits C₀ depth modes decode (List.ofFn tape) hAttempts hCal]
    dsimp only
    apply Finset.sum_congr rfl
    intro b _
    have hProd : (∏ i : Fin N, ∑ a : d.AttemptOutcome,
        if observedClass d C₀ depth modes decode (fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn tape)) i a = b i then
          bornWeight (d.attemptState (rspIndexedMessage S κ L bits C₀ depth modes (List.ofFn tape)) (fun _ => a) i
            (zeroState d.attempt.n)) else 0) = branch tape b := by
      apply Finset.prod_congr rfl
      intro i _
      rw [observedLocalMass_eq d C₀ depth modes decode (List.ofFn tape) i (b i)]
      change localCounterMass d C₀ modes.length depth decode (rspAttemptCoinsAt S κ L bits i.val (List.ofFn tape)) (b i) = _
      rw [rspAttemptCoinsAt_block S κ L bits N tape i]
    exact if_congr (by rfl) hProd rfl
  have hSwap : (rspFairAverage fun tape => ∑ b, if reject b then branch tape b else 0) =
      ∑ b, if reject b then rspFairAverage (fun tape => branch tape b) else 0 := by
    unfold rspFairAverage
    calc
      _ = ((2 : ℝ) ^ (N * W))⁻¹ * ∑ b : Fin N → Fin 3,
          ∑ tape : Qubits (N * W), if reject b then branch tape b else 0 :=
        congrArg (fun t : ℝ => ((2 : ℝ) ^ (N * W))⁻¹ * t) Finset.sum_comm
      _ = _ := ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    split <;> simp_all
  dsimp only
  refine (congrArg rspFairAverage (funext hBranch)).trans ?_
  rw [hSwap]
  apply Finset.sum_congr rfl
  intro b _
  have hProd : rspFairAverage (fun tape => branch tape b) = ∏ i, rspFairAverage (mass (b i)) :=
    rspFairAverage_product (fun i => mass (b i))
  refine if_congr (by rfl) (hProd.trans ?_) rfl
  exact Finset.prod_congr rfl fun i _ =>
    localCounterMass_average d S κ L bits C₀ modes.length depth decode hC₀ hd hdK (b i)

/-- The actual honest prefix satisfies both source counter bounds with the
one-sided test-score error and the literal dyadic retention error. -/
theorem HonestRSPSchedule.fairTape_counter_rejection_le (S : QFHEScheme) (κ L bits C₀ depth : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (hAttempts : d.attempts = rspAttemptCount C₀ modes.length depth)
    (hC₀ : 1 ≤ C₀) (hd : 0 < depth) (hdK : depth ≤ modes.length)
    (error : ℝ) (hError : 0 ≤ error)
    (hScore : (22 + Real.sqrt 2) / 24 -
      sampledCliffordScore S κ L (bits + 120) (d.localStep 0) (d.localStep 1) (zeroState d.attempt.n) decode ≤ error) :
    let N := d.attempts
    rspFairAverage (fun tape : Qubits (N * rspAttemptCoinWidth S κ L bits) =>
      runParty (rspPrefixTapeParty S κ L bits C₀ depth r modes decode (List.ofFn tape)
        (fun log => !(rspAttemptChecks C₀ depth modes.length log))) (d.prover A) (2 * N) (some [true])) ≤
      Real.exp (-(depth : ℝ) / 8) + Real.exp (-(9 * (modes.length : ℝ) / 8)) +
        N * (((2 : ℝ) ^ bits)⁻¹ + error) := by
  let ω := (22 + Real.sqrt 2) / 24
  let score := sampledCliffordScore S κ L (bits + 120) (d.localStep 0) (d.localStep 1) (zeroState d.attempt.n) decode
  have hω : ω ∈ Set.Icc 0 1 := by
    constructor
    · unfold ω
      positivity
    · have hSqrt := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      have hPositive := Real.sqrt_nonneg (2 : ℝ)
      unfold ω
      by_contra! hGt
      nlinarith
  have hActual : score ∈ Set.Icc 0 1 := by
    let f (coin : Qubits (bits + 120)) :=
      ((sourceTrial (sampleSourceCoins (bits + 120) coin)).questionSet (Question.frameWidth 9) decode).testScore S κ L
        (d.localStep 0) (d.localStep 1) (zeroState d.attempt.n)
    have h (coin : Qubits (bits + 120)) : f coin ∈ Set.Icc 0 1 := by
      have hBounds := ((sourceTrial (sampleSourceCoins (bits + 120) coin)).questionSet (Question.frameWidth 9) decode).testScore_bounds
        S κ L (d.localStep 0) (d.localStep 1) (zeroState d.attempt.n)
      exact ⟨hBounds.1, hBounds.2.trans (bornWeight_zeroState _).le⟩
    have hMoved : score = rspFairAverage f := rfl
    rw [hMoved]
    constructor
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (h _).1)
    · have hh : rspFairAverage f ≤ rspFairAverage (fun _ : Qubits (bits + 120) => 1) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => (h _).2) (by positivity)
      simpa only [rspFairAverage_const] using hh
  have hh := rspRoundedHonestRejection_le C₀ modes.length depth bits hC₀ hd hdK ω score error hω hActual hError hScore
  dsimp only
  rw [d.fairTape_counter_rejection A S κ L bits C₀ depth modes decode hAttempts hC₀ hd hdK]
  let B (N : ℕ) : Prop :=
    (∑ b : Fin N → Fin 3, if rspScoreTolerance C₀ modes.length depth * N <
        (∑ i, rspIdealDeficit ω (b i)) ∨ (∑ i, rspIdealKeep (b i)) < (modes.length : ℝ)
      then ∏ i, rspIdealTrialMass ((rspKeepThreshold C₀ modes.length depth bits : ℝ) / (2 : ℝ) ^ bits) score (b i)
      else 0) ≤
      Real.exp (-(depth : ℝ) / 8) + Real.exp (-(9 * (modes.length : ℝ) / 8)) + N * (((2 : ℝ) ^ bits)⁻¹ + error)
  change B d.attempts
  exact hAttempts.symm ▸ (show B (rspAttemptCount C₀ modes.length depth) from hh)

end

end QSampVerif.HNTest.NativeMeasurement
