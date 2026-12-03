import Theorems.Lem_QSampVerif_ProtocolPreparationCoinLaw
import Theorems.Lem_QSampVerif_ProtocolNativeSoundnessDecay

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

attribute [local irreducible] protocolScale protocolPreparationJobs

/-- The actual number and precision of the private priority words make
moving to exact uniform permutations cost at most `exp(-μ)`, uniformly
over all bounded downstream output tests. -/
theorem protocolPreparationCoinSlots_expectation_eventually_le {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {Pprep : ℕ → TargetCircuit → Prover}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hV : V.IsPPT) (hFit : ProtocolSharedEvalFits V Pprep)
    (hClock : ∀ lam C, V.rounds (commonInput lam C) =
      front.rounds (commonInput lam C)+1+protocolThroughTargetRounds lam C) :
    ∃ threshold : ℕ, ∀ lam C, threshold ≤ lam →
      let μ := protocolScale lam C.encode.length
      let bits := protocolCoinPrecision μ
      let slots := protocolPreparationCoinSlots lam C
      let Tape := Qubits (slots.map (fun s => s.width bits)).sum
      let Ideal := PreparationExactCoins slots × PreparationPermutations slots
      ∀ (test : PreparationExactCoins slots → PreparationPermutations slots → ℝ),
        (∀ e π, 0 ≤ test e π) → (∀ e π, test e π ≤ 1) →
        |(Fintype.card Tape : ℝ)⁻¹ * (∑ seed : Tape, test (decodePreparationCoins slots bits seed).1 (decodePreparationCoins slots bits seed).2) -
          (Fintype.card Ideal : ℝ)⁻¹ * (∑ z : Ideal, test z.1 z.2)| ≤ Real.exp (-(μ : ℝ)) := by
  obtain ⟨B,hB,hCount⟩ := protocolNativeCounts_le_exp hFront hV hFit hClock
  obtain ⟨threshold,hPrecision⟩ := protocolCoinPrecision_weighted_error (B+1) 1 (by norm_num)
  refine ⟨threshold,?_⟩
  intro lam C hLam μ bits slots Tape Ideal test hLower hUpper
  have hLamLe : lam ≤ μ := by unfold μ; delta protocolScale; omega
  have hμ : (1 : ℝ) ≤ μ := by
    have h : 1 ≤ μ := by unfold μ; delta protocolScale; omega
    exact_mod_cast h
  let J := (protocolPreparationJobs lam C).length
  have hJ : (J : ℝ) ≤ Real.exp (B*μ) := by
    have h := (hCount lam C).2.2
    change (2*J+protocolNativeCheckedBitCap lam C : ℝ) ≤ Real.exp (B*μ) at h
    linarith only [h,Nat.cast_nonneg (α := ℝ) J,Nat.cast_nonneg (α := ℝ) (protocolNativeCheckedBitCap lam C)]
  have hWeight : (J+1 : ℝ) ≤ Real.exp ((B+1)*(μ : ℝ)^2) := by
    have hOne : (1 : ℝ) ≤ Real.exp (B*μ) := Real.one_le_exp (mul_nonneg hB (by positivity))
    have hTwo : (2 : ℝ) ≤ Real.exp μ := by linarith [Real.add_one_le_exp (μ : ℝ)]
    calc
      _ ≤ 2*Real.exp (B*μ) := by linarith only [hJ,hOne]
      _ ≤ Real.exp μ*Real.exp (B*μ) := mul_le_mul_of_nonneg_right hTwo (Real.exp_nonneg _)
      _ = Real.exp ((B+1)*μ) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
  have hActual := protocolPreparationCoinSlots_expectation_le lam C test hLower hUpper
  refine hActual.trans ((mul_le_mul_of_nonneg_right hWeight (by positivity : 0 ≤ ((2 : ℝ)^bits)⁻¹)).trans ?_)
  have hError := hPrecision μ (hLam.trans hLamLe)
  simpa only [one_mul,div_eq_mul_inv,bits] using hError

end QSampVerif.HNTest.NativeMeasurement
