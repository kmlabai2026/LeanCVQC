import Definitions.Def_QAlgorithms_Defs_Basic
import Mathlib.Algebra.Order.Floor.Div

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms

abbrev rspCalibrationScale : ℕ := 8192 * 63 ^ 2

/-- The numerator of the published RSP calibration L₀ over 2Kd. -/
def rspCalibrationNumerator (C₀ K d : ℕ) : ℕ :=
  C₀ * (2 * rspCalibrationScale * K ^ 2 - d ^ 2)

def rspKeepNumerator (K d : ℕ) : ℕ := K * d ^ 3

def rspKeepDenominator (C₀ K d : ℕ) : ℕ := rspCalibrationNumerator C₀ K d ^ 2

/-- The exact paper attempt count, computed by natural integer division. -/
def rspAttemptCount (C₀ K d : ℕ) : ℕ := (4 * rspKeepDenominator C₀ K d) ⌈/⌉ d ^ 3

noncomputable def rspKeepProbability (C₀ K d : ℕ) : ℝ :=
  (rspKeepNumerator K d : ℝ) / rspKeepDenominator C₀ K d

noncomputable def rspScoreTolerance (C₀ K d : ℕ) : ℝ :=
  ((d : ℝ) ^ 2) / (8 * rspCalibrationNumerator C₀ K d)

private theorem rspCalibration_inner_lower (K d : ℕ) (hdK : d ≤ K) :
    rspCalibrationScale * K ^ 2 ≤ 2 * rspCalibrationScale * K ^ 2 - d ^ 2 := by
  have hd := Nat.pow_le_pow_left hdK 2
  have hK : K ^ 2 ≤ rspCalibrationScale * K ^ 2 := by
    have h := Nat.mul_le_mul_right (K ^ 2) (show 1 ≤ rspCalibrationScale by decide)
    simpa only [one_mul] using h
  rw [show 2 * rspCalibrationScale * K ^ 2 = rspCalibrationScale * K ^ 2 + rspCalibrationScale * K ^ 2 by ring]
  exact Nat.le_sub_of_add_le (Nat.add_le_add_left (hd.trans hK) _)

private theorem rspCalibrationNumerator_lower (C₀ K d : ℕ) (hC₀ : 1 ≤ C₀) (hdK : d ≤ K) :
    rspCalibrationScale * K ^ 2 ≤ rspCalibrationNumerator C₀ K d := by
  unfold rspCalibrationNumerator
  calc
    _ ≤ 2 * rspCalibrationScale * K ^ 2 - d ^ 2 := rspCalibration_inner_lower K d hdK
    _ ≤ C₀ * (2 * rspCalibrationScale * K ^ 2 - d ^ 2) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (2 * rspCalibrationScale * K ^ 2 - d ^ 2) hC₀

theorem rspCalibrationNumerator_pos (C₀ K d : ℕ) (hC₀ : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K) :
    0 < rspCalibrationNumerator C₀ K d :=
  (Nat.mul_pos (by decide : 0 < rspCalibrationScale) (pow_pos (hd.trans_le hdK) _)).trans_le
    (rspCalibrationNumerator_lower C₀ K d hC₀ hdK)

theorem rspKeepNumerator_le_denominator (C₀ K d : ℕ) (hC₀ : 1 ≤ C₀) (hdK : d ≤ K) :
    rspKeepNumerator K d ≤ rspKeepDenominator C₀ K d := by
  have hl := rspCalibrationNumerator_lower C₀ K d hC₀ hdK
  have hK : K ^ 2 ≤ rspCalibrationScale * K ^ 2 := by
    have h := Nat.mul_le_mul_right (K ^ 2) (show 1 ≤ rspCalibrationScale by decide)
    simpa only [one_mul] using h
  calc
    _ ≤ K * K ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdK 3)
    _ = (K ^ 2) ^ 2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (hK.trans hl) 2

theorem rspKeepNumerator_lt_denominator (C₀ K d : ℕ) (hC₀ : 1 ≤ C₀) (hK : 0 < K) (hdK : d ≤ K) :
    rspKeepNumerator K d < rspKeepDenominator C₀ K d := by
  have hScale : K ^ 2 < rspCalibrationScale * K ^ 2 := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right
      (show 1 < rspCalibrationScale by decide) (pow_pos hK 2)
  have hC := hScale.trans_le (rspCalibrationNumerator_lower C₀ K d hC₀ hdK)
  calc
    rspKeepNumerator K d ≤ K * K ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdK 3)
    _ = (K ^ 2) ^ 2 := by ring
    _ < rspKeepDenominator C₀ K d := Nat.pow_lt_pow_left hC (by decide)

/-- The rational verification parameters coincide with their formulas in
the paper. A single integer numerator supplies both divisions. -/
theorem rspAttemptParameters_exact (C₀ K d : ℕ) (hC₀ : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K) :
    let β : ℝ := d / K
    let L₀ : ℝ := C₀ * (rspCalibrationScale / β - β / 2)
    L₀ = (rspCalibrationNumerator C₀ K d : ℝ) / (2 * K * d) ∧
    rspKeepProbability C₀ K d = β / (4 * L₀ ^ 2) ∧
    rspScoreTolerance C₀ K d = β / (16 * L₀) := by
  let β : ℝ := d / K
  let L₀ : ℝ := C₀ * (rspCalibrationScale / β - β / 2)
  let T := rspCalibrationNumerator C₀ K d
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hKR : (0 : ℝ) < K := by exact_mod_cast hd.trans_le hdK
  have hT : (0 : ℝ) < T := by exact_mod_cast rspCalibrationNumerator_pos C₀ K d hC₀ hd hdK
  have hSub : d ^ 2 ≤ 2 * rspCalibrationScale * K ^ 2 := by
    have h := Nat.pow_le_pow_left hdK 2
    have hg := Nat.mul_le_mul_right (K ^ 2) (show 1 ≤ 2 * rspCalibrationScale by decide)
    simp only [one_mul] at hg
    exact h.trans hg
  have hCal : L₀ = (T : ℝ) / (2 * K * d) := by
    unfold L₀ β T rspCalibrationNumerator
    push_cast [Nat.cast_sub hSub]
    field_simp
  refine ⟨hCal, ?_, ?_⟩
  · change (rspKeepNumerator K d : ℝ) / rspKeepDenominator C₀ K d = β / (4 * L₀ ^ 2)
    rw [hCal]
    unfold rspKeepNumerator rspKeepDenominator β
    change ((K * d ^ 3 : ℕ) : ℝ) / ((T ^ 2 : ℕ) : ℝ) = _
    push_cast
    field_simp
    ring
  · change (d : ℝ)^2 / (8 * T) = β / (16 * L₀)
    rw [hCal]
    unfold β
    field_simp
    ring

/-- Rounding the attempt count upward gives at least 4K expected keeps.
It also preserves the exponent in the paper's honest score tail bound. -/
theorem rspAttemptCount_honest_margins (C₀ K d : ℕ) (hC₀ : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K) :
    let N : ℝ := rspAttemptCount C₀ K d
    N * rspKeepProbability C₀ K d ≥ 4 * K ∧
      2 * rspScoreTolerance C₀ K d ^ 2 * N ≥ d / 8 := by
  let T := rspCalibrationNumerator C₀ K d
  let N := rspAttemptCount C₀ K d
  have hd3 : 0 < d ^ 3 := pow_pos hd _
  have hT : (0 : ℝ) < T := by exact_mod_cast rspCalibrationNumerator_pos C₀ K d hC₀ hd hdK
  have hCount : 4 * T ^ 2 ≤ N * d ^ 3 := by
    have h : (4 * T ^ 2) ⌈/⌉ d ^ 3 ≤ N := le_rfl
    have h' : 4 * T ^ 2 ≤ d ^ 3 • N := (ceilDiv_le_iff_le_smul (α := ℕ) (β := ℕ) hd3).mp h
    change 4 * T ^ 2 ≤ d ^ 3 * N at h'
    exact h'.trans_eq (Nat.mul_comm _ _)
  have hCountR : 4 * (T : ℝ)^2 ≤ (N : ℝ) * (d : ℝ)^3 := by exact_mod_cast hCount
  have hK : (0 : ℝ) ≤ K := by positivity
  constructor
  · change 4 * (K : ℝ) ≤ N * (((K * d ^ 3 : ℕ) : ℝ) / ((T ^ 2 : ℕ) : ℝ))
    push_cast
    have h := mul_le_mul_of_nonneg_left hCountR hK
    field_simp
    nlinarith only [h]
  · change (d : ℝ) / 8 ≤ 2 * ((d : ℝ)^2 / (8 * T))^2 * N
    field_simp
    nlinarith only [hCountR]

/-- The integer implementation has a polynomial upper bound in the public
grid size and the calibration constant. -/
theorem rspAttemptCount_bound (C₀ K d : ℕ) (hd : 0 < d) :
    rspAttemptCount C₀ K d ≤ 4 * (C₀ * (2 * rspCalibrationScale * K ^ 2)) ^ 2 := by
  have h := show 1 ≤ d ^ 3 from pow_pos hd _
  calc
    rspAttemptCount C₀ K d ≤ 4 * rspKeepDenominator C₀ K d := by
      apply (ceilDiv_le_iff_le_smul (α := ℕ) (β := ℕ) (pow_pos hd 3)).2
      change 4 * rspKeepDenominator C₀ K d ≤ d ^ 3 * (4 * rspKeepDenominator C₀ K d)
      simpa only [one_mul] using Nat.mul_le_mul_right (4 * rspKeepDenominator C₀ K d) h
    _ ≤ _ := by
      unfold rspKeepDenominator rspCalibrationNumerator
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)

/-- A bounded fair-coin implementation of the preparation choice. -/
def rspKeepThreshold (C₀ K d bits : ℕ) : ℕ :=
  2 ^ bits * rspKeepNumerator K d / rspKeepDenominator C₀ K d

def rspChoosePreparation (C₀ K d : ℕ) {bits : ℕ} (coin : Qubits bits) : Bool :=
  decide (bitsToNat coin < rspKeepThreshold C₀ K d bits)

theorem rspKeepThreshold_le (C₀ K d bits : ℕ) (hC₀ : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K) :
    rspKeepThreshold C₀ K d bits ≤ 2 ^ bits := by
  let D := rspKeepDenominator C₀ K d
  have hD : 0 < D := pow_pos (rspCalibrationNumerator_pos C₀ K d hC₀ hd hdK) _
  calc
    _ ≤ 2 ^ bits * D / D := Nat.div_le_div_right
      (Nat.mul_le_mul_left _ (rspKeepNumerator_le_denominator C₀ K d hC₀ hdK))
    _ = _ := Nat.mul_div_cancel _ hD

/-- The integer threshold gives exactly the claimed dyadic probability
on the real finite fair-bit sample space. -/
theorem rspChoosePreparation_count (C₀ K d bits : ℕ) (hC₀ : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K) :
    ((Finset.univ : Finset (Qubits bits)).filter (fun coin => rspChoosePreparation C₀ K d coin = true)).card =
      rspKeepThreshold C₀ K d bits := by
  let t := rspKeepThreshold C₀ K d bits
  have ht : t ≤ 2 ^ bits := rspKeepThreshold_le C₀ K d bits hC₀ hd hdK
  let e := bitsEquivFin bits
  let f : {coin : Qubits bits // bitsToNat coin < t} ≃ Fin t := {
    toFun := fun c => ⟨bitsToNat c.1, c.2⟩
    invFun := fun d => ⟨e.symm ⟨d.val, d.isLt.trans_le ht⟩, by
      rw [← bitsEquivFin_apply]
      change (e (e.symm ⟨d.val, d.isLt.trans_le ht⟩)).val < t
      rw [Equiv.apply_symm_apply]
      exact d.isLt⟩
    left_inv := by
      intro c
      apply Subtype.ext
      change e.symm ⟨bitsToNat c.val, _⟩ = c.val
      have h : e c.val = ⟨bitsToNat c.val, c.2.trans_le ht⟩ := Fin.ext (bitsEquivFin_apply c.val)
      rw [← h, Equiv.symm_apply_apply]
    right_inv := by
      intro d
      apply Fin.ext
      change bitsToNat (e.symm ⟨d.val, d.isLt.trans_le ht⟩) = d.val
      rw [← bitsEquivFin_apply]
      change (e (e.symm ⟨d.val, d.isLt.trans_le ht⟩)).val = d.val
      rw [Equiv.apply_symm_apply] }
  have h := Fintype.card_congr f
  simpa only [Fintype.card_subtype, Fintype.card_fin, rspChoosePreparation, decide_eq_true_eq] using h

theorem rspKeepThreshold_error (C₀ K d bits : ℕ) (hC₀ : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K) :
    let q := rspKeepProbability C₀ K d
    let u := (rspKeepThreshold C₀ K d bits : ℝ) / (2 : ℝ)^bits
    u ≤ q ∧ q - u < ((2 : ℝ)^bits)⁻¹ := by
  let m := rspKeepNumerator K d
  let D := rspKeepDenominator C₀ K d
  let H : ℕ := 2 ^ bits
  let t := rspKeepThreshold C₀ K d bits
  have hD : 0 < D := pow_pos (rspCalibrationNumerator_pos C₀ K d hC₀ hd hdK) _
  have hFloor : t * D ≤ H * m := Nat.div_mul_le_self _ _
  have hCeil : H * m < (t + 1) * D := (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self t)
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hHR : (0 : ℝ) < H := by unfold H; positivity
  have hFloorR : (t : ℝ) * D ≤ H * m := by exact_mod_cast hFloor
  have hCeilR : (H : ℝ) * m < ((t : ℝ) + 1) * D := by exact_mod_cast hCeil
  have hH : (H : ℝ) = (2 : ℝ)^bits := by norm_num [H]
  dsimp only
  rw [← hH]
  change (t : ℝ) / H ≤ (m : ℝ) / D ∧ (m : ℝ) / D - (t : ℝ) / H < (H : ℝ)⁻¹
  constructor
  · exact (div_le_div_iff₀ hHR hDR).2 (by simpa only [mul_comm (H : ℝ)] using hFloorR)
  · have he := (div_lt_div_iff₀ hDR hHR).2 (by simpa only [mul_comm (H : ℝ)] using hCeilR)
    rw [add_div, one_div] at he
    linarith only [he]

end QSampVerif
