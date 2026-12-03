import Theorems.Lem_QSampVerif_RSPAttemptParameters

set_option autoImplicit false

namespace QSampVerif

/-- Check the real score threshold using only integer arithmetic. The first
comparison checks the sign of the endpoint before the squaring comparison. -/
def rspScoreDecisionOfCounts (P N d tests wins : ℕ) : Bool :=
  let left := 8 * P * tests
  let addends := 192 * P * wins + 24 * d ^ 2 * N
  let offset := 176 * P * tests
  decide (offset ≤ addends ∧ 2 * left ^ 2 ≤ (addends - offset) ^ 2)

def rspScoreAccepted (C₀ K d tests wins : ℕ) : Bool :=
  rspScoreDecisionOfCounts (rspCalibrationNumerator C₀ K d) (rspAttemptCount C₀ K d) d tests wins

theorem rspScoreAccepted_iff (C₀ K d tests wins : ℕ)
    (hPositive : 0 < rspCalibrationNumerator C₀ K d) :
    rspScoreAccepted C₀ K d tests wins = true ↔
      ((22 + Real.sqrt 2) / 24) * (tests : ℝ) - wins ≤
        rspScoreTolerance C₀ K d * rspAttemptCount C₀ K d := by
  let P := rspCalibrationNumerator C₀ K d
  let N := rspAttemptCount C₀ K d
  let left := 8 * P * tests
  let addends := 192 * P * wins + 24 * d ^ 2 * N
  let offset := 176 * P * tests
  have hP : 0 < (P : ℝ) := by exact_mod_cast hPositive
  have hEquiv : (((22 + Real.sqrt 2) / 24) * (tests : ℝ) - wins ≤
      rspScoreTolerance C₀ K d * rspAttemptCount C₀ K d) ↔
      (left : ℝ) * Real.sqrt 2 ≤ (addends : ℝ) - offset := by
    change (22 + Real.sqrt 2) / 24 * tests - wins ≤ ((d : ℝ)^2 / (8 * P)) * N ↔ _
    have he : ((d : ℝ)^2 / (8 * P)) * N = (d : ℝ)^2 * N / (8 * P) := by ring
    rw [he, le_div_iff₀ (by positivity)]
    dsimp only [left, addends, offset]
    push_cast
    constructor <;> intro h <;> nlinarith only [h]
  rw [hEquiv]
  change decide (offset ≤ addends ∧ 2 * left ^ 2 ≤ (addends - offset) ^ 2) = true ↔ _
  rw [decide_eq_true_eq]
  have hLeft : 0 ≤ (left : ℝ) * Real.sqrt 2 := by positivity
  have hLeftSquare : ((left : ℝ) * Real.sqrt 2) ^ 2 = 2 * (left : ℝ)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  constructor
  · rintro ⟨hOrder, hSquare⟩
    have hReal : (offset : ℝ) ≤ addends := by exact_mod_cast hOrder
    have hPow : 2 * (left : ℝ)^2 ≤ ((addends : ℝ) - offset)^2 := by
      rw [← Nat.cast_sub hOrder]
      exact_mod_cast hSquare
    apply (pow_le_pow_iff_left₀ hLeft (sub_nonneg.mpr hReal) (by decide : (2 : ℕ) ≠ 0)).mp
    rwa [hLeftSquare]
  · intro h
    have hReal : (offset : ℝ) ≤ addends := sub_nonneg.mp (hLeft.trans h)
    have hOrder : offset ≤ addends := by exact_mod_cast hReal
    have hPow := pow_le_pow_left₀ hLeft h 2
    rw [hLeftSquare, ← Nat.cast_sub hOrder] at hPow
    exact ⟨hOrder, by exact_mod_cast hPow⟩

end QSampVerif
