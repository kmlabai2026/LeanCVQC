import Theorems.Lem_QSampVerif_NativeSourceRealWindowReplay
import Theorems.Lem_QSampVerif_RSPAttemptCoinSplit

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 450000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity HNTest
open scoped Matrix BigOperators

private theorem response_scalar {n : ℕ} (step : Option (RoundStep n)) (msg : Str)
    (r : Outcome step) (c : ℂ) (ψ : QState n) :
    response step msg (c • ψ) r = c • response step msg ψ r := by
  cases step with
  | none => rfl
  | some s =>
    change project s.outW r (runLayered s.circ (loadX s.inW (padEnc msg) (c • ψ))) =
      c • project s.outW r (runLayered s.circ (loadX s.inW (padEnc msg) ψ))
    have hLoad : loadX s.inW (padEnc msg) (c • ψ) = c • loadX s.inW (padEnc msg) ψ := rfl
    rw [hLoad, Steane.runLayered_smul]
    funext x
    simp [project]

/-- Record the fair private seed amplitude when it is sampled, without
altering the original prover report or its normalization afterwards. -/
noncomputable def weightedPathState (P : Prover) (message : ℕ → Str) (weight : ℕ → ℂ) :
    (i k : ℕ) → Path P i k → QState P.n → QState P.n
  | _, 0, _, ψ => ψ
  | i, k+1, (a,tail), ψ =>
    weightedPathState P message weight (i+1) k tail (weight i • response P.steps[i]? (message i) ψ a)

private theorem pathState_scalar (P : Prover) (message : ℕ → Str) (i k : ℕ)
    (a : Path P i k) (c : ℂ) (ψ : QState P.n) :
    pathState P message i k a (c • ψ) = c • pathState P message i k a ψ := by
  induction k generalizing i ψ with
  | zero => rfl
  | succ k ih =>
    obtain ⟨r,tail⟩ := a
    simpa only [pathState,response_scalar] using
      ih (i+1) tail (response P.steps[i]? (message i) ψ r)

theorem weightedPathState_eq (P : Prover) (message : ℕ → Str) (weight : ℕ → ℂ) (i k : ℕ)
    (a : Path P i k) (ψ : QState P.n) :
    weightedPathState P message weight i k a ψ =
      (∏ j ∈ Finset.range k, weight (i+j)) • pathState P message i k a ψ := by
  induction k generalizing i ψ with
  | zero => simp [weightedPathState,pathState]
  | succ k ih =>
    obtain ⟨r,tail⟩ := a
    simp only [weightedPathState,pathState,ih,pathState_scalar,smul_smul]
    congr 1
    rw [Finset.prod_range_succ']
    simp only [Nat.add_zero]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    congr 1
    omega

/-- A first/second pair contributes the original key and encryption seed
factor once, with unit factor for the second response. -/
noncomputable def sourceCipherAmplitude (S : QFHEScheme) (κ L : ℕ) (j : ℕ) : ℂ :=
  if j % 2 = 0 then Real.sqrt (((2 : ℝ)^S.genCoins κ L)⁻¹ *
    ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹) else 1

theorem sourceCipherAmplitude_two (S : QFHEScheme) (κ L i : ℕ) :
    sourceCipherAmplitude S κ L (2*i) * sourceCipherAmplitude S κ L (2*i+1) =
      (Real.sqrt (((2 : ℝ)^S.genCoins κ L)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹) : ℂ) := by
  simp only [sourceCipherAmplitude, show 2*i % 2 = 0 by omega, show (2*i+1) % 2 = 1 by omega,
    if_true, Nat.one_ne_zero, if_false, mul_one]

theorem sourceCipherAmplitude_prod (S : QFHEScheme) (κ L i N : ℕ) :
    (∏ j ∈ Finset.range (2*N), sourceCipherAmplitude S κ L (2*i+j)) =
      (Real.sqrt (((2 : ℝ)^S.genCoins κ L)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹) : ℂ)^N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*(N+1) = (2*N+1)+1 by omega,Finset.prod_range_succ,Finset.prod_range_succ,ih,pow_succ,mul_assoc]
    rw [show 2*i+2*N = 2*(i+N) by omega,show 2*i+(2*N+1) = 2*(i+N)+1 by omega,sourceCipherAmplitude_two]

/-- The chronological fair amplitudes give exactly the fixed-tape
cryptographic weight on the corresponding original path density. -/
theorem sourceCipherWeightedPath_density (S : QFHEScheme) (κ L i N : ℕ)
    (P : Prover) (msg : ℕ → Str) (a : Path P (2*i) (2*N)) (ψ : QState P.n) :
    let weighted := weightedPathState P msg (sourceCipherAmplitude S κ L) (2*i) (2*N) a ψ
    let original := pathState P msg (2*i) (2*N) a ψ
    Matrix.vecMulVec weighted (star weighted) =
      (((2 : ℝ)^S.genCoins κ L)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹)^N •
        Matrix.vecMulVec original (star original) := by
  let c : ℝ := ((2 : ℝ)^S.genCoins κ L)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹
  have hc : 0 ≤ c := by positivity
  intro weighted original
  have h : weighted = ((Real.sqrt c : ℂ)^N) • original := by
    dsimp only [weighted,original]
    rw [weightedPathState_eq,sourceCipherAmplitude_prod]
  rw [h]
  ext x y
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_mul', map_pow,
    Complex.star_def, Complex.conj_ofReal, Complex.real_smul]
  have hCoeff : (Real.sqrt c : ℂ)^N * (Real.sqrt c : ℂ)^N = (c^N : ℝ) := by
    rw [← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt hc, Complex.ofReal_pow]
  change ((Real.sqrt c : ℂ)^N * original x) * ((Real.sqrt c : ℂ)^N * star (original y)) =
    (c^N : ℝ) * (original x * star (original y))
  rw [← hCoeff]
  ring

/-- Reindex the original source tape with its exact normalization so that
the cryptographic factor can be carried in the projected path density. -/
theorem sourceCipherWeightedTapeExpectation (S : QFHEScheme) (κ L bits N : ℕ)
    (f : (Fin N → RSPAttemptSetupCoins bits) → (Fin N → RSPAttemptCipherCoins S κ L) → ℝ) :
    let setupWidth := bits + (bits+120) + tagSampleBits bits + 2
    let weight := (((2 : ℝ)^S.genCoins κ L)⁻¹ *
      ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹)^N
    rspFairAverage (fun tape => f (rspCoinTapeSections S κ L bits N tape).1
        (rspCoinTapeSections S κ L bits N tape).2) =
      ((2 : ℝ)^(N*setupWidth))⁻¹ *
        ∑ setup : Fin N → RSPAttemptSetupCoins bits, ∑ cipher : Fin N → RSPAttemptCipherCoins S κ L,
          weight * f setup cipher := by
  intro setupWidth weight
  rw [rspFairAverage_tapeSections]
  simp_rw [← Finset.mul_sum]
  rw [← mul_assoc]
  congr 1
  have hWidth : rspAttemptCoinWidth S κ L bits =
      setupWidth + S.genCoins κ L + S.encCoins κ (Question.frameWidth 9) := rfl
  rw [hWidth,Nat.mul_add,Nat.mul_add,pow_add,pow_add,mul_inv_rev,mul_inv_rev]
  simp only [weight,mul_pow,inv_pow, ← pow_mul]
  rw [Nat.mul_comm (S.genCoins κ L) N, Nat.mul_comm (S.encCoins κ (Question.frameWidth 9)) N]
  ring

end QSampVerif.NativeFixedTranscript
