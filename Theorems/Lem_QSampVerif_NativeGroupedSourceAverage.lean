import Theorems.Lem_QSampVerif_ProtocolNativeSourceGroupedWindows

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Classical BigOperators

/-- Uniform averaging over the independent later verifier tape and
source setup coins preserves a pointwise error bound. -/
theorem nativeSourceSetupAverage_abs_sub_le (W N bits : ℕ)
    (left right : Qubits W → (Fin N → RSPAttemptSetupCoins bits) → ℝ)
    (ε : ℝ) (h : ∀ extra base, |left extra base-right extra base| ≤ ε) :
    let setupWidth := bits+(bits+120)+tagSampleBits bits+2
    let probability := ((2 : ℝ)^W)⁻¹ * ((2 : ℝ)^(N*setupWidth))⁻¹
    |probability * (∑ extra, ∑ base, left extra base) -
      probability * (∑ extra, ∑ base, right extra base)| ≤ ε := by
  intro setupWidth probability
  have hCount (n : ℕ) : Fintype.card (Qubits n) = 2^n := by
    simp only [Qubits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  have hSetup : Fintype.card (RSPAttemptSetupCoins bits) = 2^setupWidth := by
    simp only [RSPAttemptSetupCoins,Fintype.card_prod,hCount,setupWidth,Nat.pow_add]
  have hAllSetup : Fintype.card (Fin N → RSPAttemptSetupCoins bits) = 2^(N*setupWidth) := by
    rw [Fintype.card_fun,Fintype.card_fin,hSetup,← pow_mul,Nat.mul_comm setupWidth]
  have hMass : probability * ((Fintype.card (Qubits W) : ℝ) * (Fintype.card (Fin N → RSPAttemptSetupCoins bits) : ℝ)) = 1 := by
    rw [hCount,hAllSetup]
    push_cast
    dsimp only [probability]
    field_simp
  rw [← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg (show 0 ≤ probability by positivity)]
  have hEach (extra : Qubits W) :
      |(∑ base, left extra base)-(∑ base, right extra base)| ≤ ∑ _ : Fin N → RSPAttemptSetupCoins bits, ε := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs (fun base => left extra base - right extra base) Finset.univ).trans
      (Finset.sum_le_sum fun base _ => h extra base)
  have hAll : |∑ extra : Qubits W, ((∑ base, left extra base)-(∑ base, right extra base))| ≤
      ∑ _ : Qubits W, ∑ _ : Fin N → RSPAttemptSetupCoins bits, ε :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun extra _ => hEach extra)
  calc
    _ ≤ probability * (∑ _ : Qubits W, ∑ _ : Fin N → RSPAttemptSetupCoins bits, ε) :=
      mul_le_mul_of_nonneg_left hAll (by positivity)
    _ = ε := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,hMass,one_mul]

/-- The high term is estimated after averaging the actual private source
setup. The signed per-setup comparison can retain that cancellation. -/
theorem nativeSourceSetupAverage_compensated_le (W N bits : ℕ)
    (actual low high : Qubits W → (Fin N → RSPAttemptSetupCoins bits) → ℝ) (ε δ : ℝ)
    (hCompare : ∀ extra setup, |actual extra setup-low extra setup-high extra setup| ≤ ε)
    (hHigh : ∀ extra, |∑ setup, (Fintype.card (Fin N → RSPAttemptSetupCoins bits) : ℝ)⁻¹ * high extra setup| ≤ δ) :
    let setupWidth := bits+(bits+120)+tagSampleBits bits+2
    let probability := ((2 : ℝ)^W)⁻¹ * ((2 : ℝ)^(N*setupWidth))⁻¹
    |probability * (∑ extra, ∑ setup, actual extra setup) -
      probability * (∑ extra, ∑ setup, low extra setup)| ≤ ε+δ := by
  intro setupWidth probability
  let Setup := Fin N → RSPAttemptSetupCoins bits
  let mid (extra : Qubits W) (setup : Setup) := low extra setup+high extra setup
  let avg (v : Qubits W → Setup → ℝ) := probability * ∑ extra, ∑ setup, v extra setup
  have hForward : |avg actual-avg mid| ≤ ε :=
    nativeSourceSetupAverage_abs_sub_le W N bits actual mid ε (by
      intro extra setup
      simpa only [mid,sub_sub] using hCompare extra setup)
  let signed (extra : Qubits W) := ∑ setup : Setup, (Fintype.card Setup : ℝ)⁻¹ * high extra setup
  have hCard : (Fintype.card Setup : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hAvg : (∑ extra : Qubits W, ∑ _ : Setup, signed extra) = ∑ extra : Qubits W, ∑ setup, high extra setup := by
    refine Finset.sum_congr rfl fun extra _ => ?_
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,signed,← Finset.mul_sum,← mul_assoc,mul_inv_cancel₀ hCard,one_mul]
    rfl
  have hBound : |avg high| ≤ δ := by
    have h := nativeSourceSetupAverage_abs_sub_le W N bits (fun extra _ => signed extra) (fun _ _ => 0) δ (by
      intro extra setup
      simpa only [sub_zero] using hHigh extra)
    change |probability * (∑ extra : Qubits W, ∑ _ : Setup, signed extra) -
      probability * (∑ _ : Qubits W, ∑ _ : Setup, (0 : ℝ))| ≤ δ at h
    rw [hAvg] at h
    simpa only [avg,Finset.sum_const_zero,mul_zero,sub_zero] using h
  have hMid : avg mid = avg low+avg high := by
    simp only [avg,mid,Finset.sum_add_distrib,mul_add]
  change |avg actual-avg low| ≤ ε+δ
  have hDifference : avg actual-avg low = (avg actual-avg mid)+avg high := by rw [hMid]; ring
  rw [hDifference]
  exact (abs_add_le _ _).trans (add_le_add hForward hBound)

end QSampVerif.HNTest.NativeMeasurement
