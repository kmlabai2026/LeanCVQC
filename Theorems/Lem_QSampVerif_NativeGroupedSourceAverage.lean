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

end QSampVerif.HNTest.NativeMeasurement
