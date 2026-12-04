import Theorems.Lem_QSampVerif_NativeSourceOriginalTagRounding
import Theorems.Lem_QSampVerif_NativeSourceMinorityAveragedTerms
import Theorems.Lem_QSampVerif_NativeSourceLowRoundingBudget
import Theorems.Lem_QSampVerif_ProtocolMarkedMomentScale

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical BigOperators

/-- Below-cutoff coefficient weights are a subprobability of the
independent original graph mark law. -/
theorem nativeSourceLowMarkedWeight_le_one {K d : ℕ} (hdK : d ≤ K)
    (r : ℝ) (hr : r ∈ Set.Icc 0 1) :
    (∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
      ∑ f : ↥T → SourceDefectFamily,
        (r^j*(1-r)^(K-j)/(63 : ℝ)^j) * |∏ i : ↥T, sourceDefectCoefficient (f i)|) ≤ 1 := by
  let factor (j : ℕ) := r^j*(1-r)^(K-j)/(63 : ℝ)^j
  have hFamily (T : Finset (Fin K)) : (∑ f : ↥T → SourceDefectFamily,
      |∏ i : ↥T, sourceDefectCoefficient (f i)|) = 63^T.card := by
    simp_rw [Finset.abs_prod]
    rw [← Fintype.prod_sum (fun (_ : ↥T) f => |sourceDefectCoefficient f|)]
    simp only [sourceDefectCoefficient_sum_abs,Finset.prod_const,Finset.card_univ,Fintype.card_coe]
  have hTerm (j : ℕ) :
      (∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
        ∑ f : ↥T → SourceDefectFamily, factor j * |∏ i : ↥T, sourceDefectCoefficient (f i)|) =
      r^j*(1-r)^(K-j)*(K.choose j : ℝ) := by
    have hT (T : Finset (Fin K)) (hT : T ∈ (Finset.univ : Finset (Fin K)).powersetCard j) :
        (∑ f : ↥T → SourceDefectFamily, factor j * |∏ i : ↥T, sourceDefectCoefficient (f i)|) = r^j*(1-r)^(K-j) := by
      rw [← Finset.mul_sum,hFamily,(Finset.mem_powersetCard.mp hT).2]
      exact div_mul_cancel₀ _ (by positivity)
    rw [Finset.sum_congr rfl hT]
    simp only [Finset.sum_const,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_comm _ _
  change (∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
    ∑ f : ↥T → SourceDefectFamily, factor j * |∏ i : ↥T, sourceDefectCoefficient (f i)|) ≤ 1
  simp only [hTerm]
  calc
    _ ≤ ∑ j ∈ Finset.range (K+1), r^j*(1-r)^(K-j)*(K.choose j : ℝ) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hdK.trans (Nat.le_succ K)))
        (fun j _ _ => by positivity [hr.1,sub_nonneg.mpr hr.2])
    _ = (r+(1-r))^K := (add_pow r (1-r) K).symm
    _ = 1 := by rw [add_sub_cancel,one_pow]

theorem nativeMarkedFamilyFailures_le_card {K : ℕ} (T : Finset (Fin K))
    (f : ↥T → SourceDefectFamily) (right : Bool) : nativeMarkedFamilyFailures T f right ≤ T.card := by
  unfold nativeMarkedFamilyFailures
  calc
    _ ≤ ∑ _ : ↥T, 1 := by
      apply Finset.sum_le_sum
      intro i _
      let p := sourceDefectPair (f i).2
      change (if (if right then p.2 else p.1) then (0 : ℕ) else 1) ≤ 1
      split <;> split <;> decide
    _ = T.card := by simp

/-- Changing the private axes in the total tilted positive moment
charges one rounding error on the complete calibrated payoff. -/
theorem nativeSourceLowEndpointTagRounding (bits rounds K d : ℕ) (hdK : d ≤ K)
    (r s : ℝ) (hr : r ∈ Set.Icc 0 1) (hs : 0 ≤ s) (right : Bool)
    (side : (Fin rounds → NativeSourceSetupWithoutTags bits) → (Fin rounds → Fin 8 → Axis) →
      (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → ℝ)
    (hSide : ∀ b a T f, T.card < d → side b a T f ∈ Set.Icc 0 1) :
    let U := Fin rounds → RSPAttemptSetupCoins bits
    let B := Fin rounds → NativeSourceSetupWithoutTags bits
    let e := nativeSourceSetupTagArraySplit bits rounds
    let value (b : B) (a : Fin rounds → Fin 8 → Axis) :=
      ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ f : ↥T → SourceDefectFamily,
        (r^j*(1-r)^(K-j)/(63 : ℝ)^j) * |∏ i : ↥T, sourceDefectCoefficient (f i)| *
          Real.exp (s*nativeMarkedFamilyFailures T f right) * side b a T f
    |(Fintype.card U : ℝ)⁻¹ * (∑ u : U, value (e u).1 (fun i => sampleRSPTagAxes bits ((e u).2 i))) -
      (Fintype.card B : ℝ)⁻¹ * (∑ b : B, ∑ a : Fin rounds → Fin 8 → Axis,
        (∏ i, sourceDiagnosticExactLaw (a i)) * value b a)| ≤
      (2*Real.exp (s*d))*(rounds : ℝ)*((2 : ℝ)^bits)⁻¹ := by
  intro U B e value
  let w (j : ℕ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :=
    (r^j*(1-r)^(K-j)/(63 : ℝ)^j) * |∏ i : ↥T, sourceDefectCoefficient (f i)|
  have hw (j : ℕ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) : 0 ≤ w j T f := by
    unfold w
    positivity [hr.1,sub_nonneg.mpr hr.2]
  refine nativeSourceOriginalTagSetup_signedApprox bits rounds (Real.exp (s*d)) (Real.exp_nonneg _) value ?_
  intro b a
  have hNonneg : 0 ≤ value b a := by
    apply Finset.sum_nonneg
    intro j hj
    apply Finset.sum_nonneg
    intro T hT
    apply Finset.sum_nonneg
    intro f _
    have hCard := (Finset.mem_powersetCard.mp hT).2
    have hLess : T.card < d := hCard ▸ Finset.mem_range.mp hj
    exact mul_nonneg (mul_nonneg (hw j T f) (Real.exp_nonneg _)) (hSide b a T f hLess).1
  rw [abs_of_nonneg hNonneg]
  calc
    _ ≤ ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
        ∑ f : ↥T → SourceDefectFamily, Real.exp (s*d) * w j T f := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro T hT
      apply Finset.sum_le_sum
      intro f _
      have hCard := (Finset.mem_powersetCard.mp hT).2
      have hLess : T.card < d := hCard ▸ Finset.mem_range.mp hj
      have hFail : (nativeMarkedFamilyFailures T f right : ℝ) ≤ d := by
        exact_mod_cast (nativeMarkedFamilyFailures_le_card T f right).trans hLess.le
      have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hFail hs)
      calc
        w j T f * Real.exp (s*nativeMarkedFamilyFailures T f right) * side b a T f
            ≤ w j T f * Real.exp (s*nativeMarkedFamilyFailures T f right) := by
          exact mul_le_of_le_one_right (mul_nonneg (hw j T f) (Real.exp_nonneg _)) (hSide b a T f hLess).2
        _ ≤ w j T f * Real.exp (s*d) := mul_le_mul_of_nonneg_left hExp (hw j T f)
        _ = _ := mul_comm _ _
    _ ≤ Real.exp (s*d) := by
      simp only [← Finset.mul_sum]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (nativeSourceLowMarkedWeight_le_one hdK r hr)

/-- The original cubic precision absorbs the exact-axis replacement
for the entire tilted low-source endpoint moment. -/
theorem nativeSourceLowEndpointRoundingBudget_eventually (rate : ℝ) (hRate : 0 ≤ rate) :
    ∃ threshold : ℕ, ∀ μ K N : ℕ, threshold ≤ μ → 1 ≤ μ → 8*μ ≤ K → K ≤ N →
      (N : ℝ) ≤ Real.exp (rate*μ) →
      let d := 8*μ
      let s := 2*Real.log (128*63/((d : ℝ)/K))
      (2*Real.exp (s*d))*(N : ℝ)*((2 : ℝ)^protocolCoinPrecision μ)⁻¹ ≤ Real.exp (-(μ : ℝ)) := by
  let E := 16*(8064+rate)+7*(rate+1)+125
  obtain ⟨threshold,hPrecision⟩ := protocolCoinPrecision_weighted_error E 1 zero_le_one
  refine ⟨threshold,?_⟩
  intro μ K N hThreshold hμ hK hKN hN d s
  have hCoeff := markedMoment_errorCoefficient_le μ K N rate hμ hRate hK hKN hN
  change Real.exp (s*d) * (2*((N : ℝ)+1)^7+2*N+121*K) ≤ Real.exp (E*(μ : ℝ)^2) at hCoeff
  have hSize : 2*(N : ℝ) ≤ 2*((N : ℝ)+1)^7+2*N+121*K := by
    have hp : 0 ≤ (2 : ℝ)*((N : ℝ)+1)^7 := by positivity
    have hk : 0 ≤ (121 : ℝ)*K := by positivity
    linarith only [hp,hk]
  have h := (mul_le_mul_of_nonneg_left hSize (Real.exp_nonneg (s*d))).trans hCoeff
  rw [show (2*Real.exp (s*d))*(N : ℝ) = Real.exp (s*d)*(2*N) by ring,← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_right h (by positivity)).trans (by simpa only [one_mul] using hPrecision μ hThreshold)

/-- Replace the original rounded tag sampling in the complete signed
low expansion. The real coefficient budget accounts for all marked
families and the terminal test remains fixed. -/
theorem nativeSourceLowSignedTagRounding (bits rounds K d : ℕ)
    (signed : (Fin rounds → NativeSourceSetupWithoutTags bits) → (Fin rounds → Fin 8 → Axis) →
      (T : Finset (Fin K)) → (↥T → SourceDefectFamily) → ℝ)
    (hSigned : ∀ b a T f, T.card < d → |signed b a T f| ≤ 1) :
    let U := Fin rounds → RSPAttemptSetupCoins bits
    let B := Fin rounds → NativeSourceSetupWithoutTags bits
    let e := nativeSourceSetupTagArraySplit bits rounds
    let value (b : B) (a : Fin rounds → Fin 8 → Axis) :=
      ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ f : ↥T → SourceDefectFamily,
        (∏ i : ↥T, sourceDefectCoefficient (f i)) * signed b a T f
    |(Fintype.card U : ℝ)⁻¹ * (∑ u : U, value (e u).1 (fun i => sampleRSPTagAxes bits ((e u).2 i))) -
      (Fintype.card B : ℝ)⁻¹ * (∑ b : B, ∑ a : Fin rounds → Fin 8 → Axis,
        (∏ i, sourceDiagnosticExactLaw (a i)) * value b a)| ≤
      2*(1+63*(K : ℝ))^d*(rounds : ℝ)*((2 : ℝ)^bits)⁻¹ := by
  intro U B e value
  refine nativeSourceOriginalTagSetup_signedApprox bits rounds ((1+63*(K : ℝ))^d) (by positivity) value ?_
  intro b a
  refine le_trans ?_ (nativeSourceLowCoefficientSum_le K d)
  let coefficient (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) := ∏ i : ↥T, sourceDefectCoefficient (f i)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T hT => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
  have hCard : T.card = j := (Finset.mem_powersetCard.mp hT).2
  have hLess : T.card < d := hCard ▸ Finset.mem_range.mp hj
  change |coefficient T f * signed b a T f| ≤ |coefficient T f|
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hSigned b a T f hLess)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
