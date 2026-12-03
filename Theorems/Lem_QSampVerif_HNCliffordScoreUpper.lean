import Theorems.Lem_QSampVerif_HNCliffordCHSH
import Theorems.Lem_QSampVerif_HNCompiledSampling

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

private abbrev RemainingSourceCoins :=
  (Fin 5 × Fin 3 × Fin 3 × Fin 3 × Fin 2 × Fin 5) ×
  (Bool × Bool × Bool × Bool) ×
  (Qubits 9 × Qubits 9 × Qubits 8 × (Fin 9 → Axis) × Qubits 9) ×
  (CommutationCoins × ConjugationCoins)

private def mainCoinReorder :
    CliffordShape 8 ≃ (Fin 6 × Bool × Bool) × RemainingSourceCoins where
  toFun
    | ((i, rest), (r, s, x, y, c, d), words, checks) => ((i, x, y), rest, (r, s, c, d), words, checks)
  invFun
    | ((i, x, y), rest, (r, s, c, d), words, checks) => ((i, rest), (r, s, x, y, c, d), words, checks)
  left_inv := by rintro ⟨⟨i, rest⟩, ⟨r, s, x, y, c, d⟩, words, checks⟩; rfl
  right_inv := by rintro ⟨⟨i, x, y⟩, rest, ⟨r, s, c, d⟩, words, checks⟩; rfl

private def mainCoinSplit : SourceTestCoins ≃ (Fin 6 × Bool × Bool) × RemainingSourceCoins :=
  (cliffordProduct 8).trans mainCoinReorder

private theorem mean_product_left {I R : Type*} [Fintype I] [Fintype R] [Nonempty I] [Nonempty R]
    (f : I → ℝ) :
    (Fintype.card (I × R) : ℝ)⁻¹ * (∑ p : I × R, f p.1) =
      (Fintype.card I : ℝ)⁻¹ * ∑ i, f i := by
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← mul_assoc]
  have hI : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hR : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hCoeff : ((Fintype.card I : ℝ) * Fintype.card R)⁻¹ * Fintype.card R =
      (Fintype.card I : ℝ)⁻¹ := by field_simp
  rw [hCoeff]

private theorem mean_relabel {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) (f : J → ℝ) :
    (Fintype.card I : ℝ)⁻¹ * (∑ i : I, f (e i)) =
      (Fintype.card J : ℝ)⁻¹ * ∑ j, f j := by
  rw [Fintype.card_congr e, Equiv.sum_comp e f]

/-- The top-level test chooses the six branches uniformly, independently of
the two settings in its CHSH branch. -/
theorem cliffordMainCoins_mean (f : Fin 6 → Bool → Bool → ℝ) :
    (Fintype.card SourceTestCoins : ℝ)⁻¹ * (∑ c : SourceTestCoins, f c.item c.pairing c.component) =
      (1 / 24 : ℝ) * ∑ i : Fin 6, ∑ x : Bool, ∑ y : Bool, f i x y := by
  letI : Nonempty RemainingSourceCoins := ⟨(mainCoinSplit (sampleSourceCoins 0 (fun i => i.elim0))).2⟩
  let k (t : Fin 6 × Bool × Bool) := f t.1 t.2.1 t.2.2
  have hRelabel :
      (Fintype.card SourceTestCoins : ℝ)⁻¹ * (∑ c : SourceTestCoins, f c.item c.pairing c.component) =
        (Fintype.card ((Fin 6 × Bool × Bool) × RemainingSourceCoins) : ℝ)⁻¹ *
          ∑ p : (Fin 6 × Bool × Bool) × RemainingSourceCoins, k p.1 :=
    mean_relabel mainCoinSplit (fun p => k p.1)
  rw [hRelabel]
  refine (mean_product_left (R := RemainingSourceCoins) k).trans ?_
  simp [Fintype.card_prod, Fintype.sum_prod_type, k, one_div]

private theorem chshTopAverage (mass : ℝ) (s : Bool → Bool → ℝ) :
    (1 / 24 : ℝ) * (∑ i : Fin 6, ∑ x : Bool, ∑ y : Bool, if i = 4 then s x y else mass) =
      (5 * mass + (1 / 4 : ℝ) * ∑ x : Bool, ∑ y : Bool, s x y) / 6 := by
  have h (i : Fin 6) : (∑ x : Bool, ∑ y : Bool, if i = 4 then s x y else mass) =
      4 * mass + (if i = 4 then (∑ x : Bool, ∑ y : Bool, s x y) - 4 * mass else 0) := by
    by_cases he : i = 4
    · simp only [he, if_pos]
      ring
    · simp [he]
      ring
  simp only [h, Finset.sum_add_distrib, Fintype.sum_ite_eq', Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The full Clifford test can collect at most the full Born mass on the
five perfect-completeness branches and its actual compiled CHSH score on
the remaining branch. -/
theorem idealCliffordScore_le_chsh {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder := rspDefaultDecoder) :
    idealCliffordScore S κ L (Question.frameWidth 9) first second ψ decode ≤
      (5 * bornWeight ψ + compiledCliffordChshScore S κ L first second ψ decode) / 6 := by
  let s (x y : Bool) := ((chsh 9 x y).questionSet (Question.frameWidth 9) decode).testScore S κ L first second ψ
  let f (i : Fin 6) (x y : Bool) := if i = 4 then s x y else bornWeight ψ
  calc
    _ ≤ (Fintype.card SourceTestCoins : ℝ)⁻¹ *
        (∑ c : SourceTestCoins, f c.item c.pairing c.component) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro c _
      by_cases h : c.item = 4
      · simp [sourceTrial, cliffordTrial, h, f, s]
      · simpa only [f, if_neg h] using
          ((sourceTrial c).questionSet (Question.frameWidth 9) decode).testScore_bounds S κ L first second ψ |>.2
    _ = _ := by
      rw [cliffordMainCoins_mean f]
      exact chshTopAverage (bornWeight ψ) s

/-- The full compiled test has the expected value bound, with separate
contributions from hidden-question security and fair-bit sampling. -/
theorem sampledCliffordScore_le {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first second : RoundStep n) (ψ : QState n) (hψ : bornWeight ψ = 1) (η : ℝ)
    (hHide : CliffordChshHiding S κ L first second ψ η) (decode : RSPFirstDecoder := rspDefaultDecoder) :
    sampledCliffordScore S κ L (bits + 120) first second ψ decode ≤
      (22 + Real.sqrt 2) / 24 + η / (24 * Real.sqrt 2) + ((2 : ℝ) ^ bits)⁻¹ := by
  have hSampler := (abs_le.mp (sampledCliffordScore_precision_error S κ L bits first second ψ decode)).2
  have hMain := idealCliffordScore_le_chsh S κ L first second ψ decode
  have hChsh := compiledCliffordChshScore_le S κ L first second ψ hψ η hHide decode
  rw [hψ, mul_one] at hSampler
  rw [hψ] at hMain
  have hScale :
      (5 * 1 + (1 / 2 + Real.sqrt 2 / 4 + η / (4 * Real.sqrt 2))) / 6 =
        (22 + Real.sqrt 2) / 24 + η / (24 * Real.sqrt 2) := by
    have hSqrt : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    field_simp
    ring
  calc
    _ ≤ ((2 : ℝ) ^ bits)⁻¹ + idealCliffordScore S κ L (Question.frameWidth 9) first second ψ decode :=
      (sub_le_iff_le_add).mp hSampler
    _ ≤ ((2 : ℝ) ^ bits)⁻¹ + (5 * 1 + compiledCliffordChshScore S κ L first second ψ decode) / 6 :=
      add_le_add le_rfl hMain
    _ ≤ ((2 : ℝ) ^ bits)⁻¹ +
        (5 * 1 + (1 / 2 + Real.sqrt 2 / 4 + η / (4 * Real.sqrt 2))) / 6 :=
      add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add le_rfl hChsh) (by norm_num : 0 ≤ (6 : ℝ)))
    _ = _ := by rw [hScale, add_comm (((2 : ℝ) ^ bits)⁻¹)]

private abbrev ItemCoins := (Bool × Bool) × RemainingSourceCoins

private def splitItemCoins : SourceTestCoins ≃ Fin 6 × ItemCoins :=
  mainCoinSplit.trans {
    toFun := fun p => (p.1.1, p.1.2, p.2)
    invFun := fun p => ((p.1, p.2.1), p.2.2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private theorem splitItemCoins_item (c : SourceTestCoins) : (splitItemCoins c).1 = c.item := rfl

private theorem conditionalMean {I R : Type*} [Fintype I] [Fintype R] (f : I × R → ℝ) :
    (Fintype.card (I × R) : ℝ)⁻¹ * (∑ p, f p) =
      (Fintype.card I : ℝ)⁻¹ * ∑ i, (Fintype.card R : ℝ)⁻¹ * ∑ r, f (i, r) := by
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.mul_sum]
  simp only [mul_assoc]

private theorem mean_le_constant {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) (b : ℝ)
    (hf : ∀ i, f i ≤ b) :
    (Fintype.card I : ℝ)⁻¹ * (∑ i, f i) ≤ b := by
  have hcard : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ (Fintype.card I : ℝ)⁻¹ * ∑ _ : I, b :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hf i) (inv_nonneg.mpr hcard.le)
    _ = b := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hcard.ne', one_mul]

/-- Condition the original test coins on a selected one of the six protocol items. -/
noncomputable def cliffordItemScore {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (i : Fin 6) (decode : RSPFirstDecoder := rspDefaultDecoder) : ℝ :=
  (Fintype.card ItemCoins : ℝ)⁻¹ * ∑ x : ItemCoins,
    ((sourceTrial (splitItemCoins.symm (i, x))).questionSet (Question.frameWidth 9) decode).testScore S κ L first second ψ

theorem idealCliffordScore_eq_items {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder := rspDefaultDecoder) :
    idealCliffordScore S κ L (Question.frameWidth 9) first second ψ decode =
      (1 / 6 : ℝ) * ∑ i, cliffordItemScore S κ L first second ψ i decode := by
  let f (p : Fin 6 × ItemCoins) :=
    ((sourceTrial (splitItemCoins.symm p)).questionSet (Question.frameWidth 9) decode).testScore S κ L first second ψ
  have h := mean_relabel splitItemCoins f
  simp only [f, Equiv.symm_apply_apply] at h
  unfold idealCliffordScore
  refine h.trans ((conditionalMean f).trans ?_)
  simp only [cliffordItemScore, f, Fintype.card_fin, Nat.cast_ofNat, one_div]

theorem cliffordItemScore_le_mass {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (i : Fin 6) (decode : RSPFirstDecoder := rspDefaultDecoder) :
    cliffordItemScore S κ L first second ψ i decode ≤ bornWeight ψ := by
  letI : Nonempty ItemCoins := ⟨(splitItemCoins (sampleSourceCoins 0 (fun i => i.elim0))).2⟩
  apply mean_le_constant
  intro x
  exact ((sourceTrial (splitItemCoins.symm (i, x))).questionSet (Question.frameWidth 9) decode).testScore_bounds S κ L first second ψ |>.2

theorem cliffordItemScore_chsh {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder := rspDefaultDecoder) :
    cliffordItemScore S κ L first second ψ 4 decode = compiledCliffordChshScore S κ L first second ψ decode := by
  let f (p : Bool × Bool) := ((chsh 9 p.1 p.2).questionSet (Question.frameWidth 9) decode).testScore S κ L first second ψ
  letI : Nonempty RemainingSourceCoins := ⟨(mainCoinSplit (sampleSourceCoins 0 (fun i => i.elim0))).2⟩
  have hItem (x : ItemCoins) :
      ((sourceTrial (splitItemCoins.symm (4, x))).questionSet (Question.frameWidth 9) decode).testScore S κ L first second ψ = f x.1 := by
    have hi : (splitItemCoins.symm (4, x)).item = 4 := by
      rw [← splitItemCoins_item, Equiv.apply_symm_apply]
    rw [sourceTrial, cliffordTrial]
    simp only [hi]
    rfl
  simp only [cliffordItemScore, hItem]
  rw [mean_product_left f, Fintype.sum_prod_type]
  simp [f, compiledCliffordChshScore, Fintype.card_prod, one_div]

/-- A near-optimal global score forces every perfect-completeness item to
have small loss. The only slack comes from the compiled CHSH bound and sampling. -/
theorem cliffordItem_defect_le {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first second : RoundStep n)
    (ψ : QState n) (hψ : bornWeight ψ = 1) (η ε : ℝ) (hHide : CliffordChshHiding S κ L first second ψ η)
    (decode : RSPFirstDecoder)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤ sampledCliffordScore S κ L (bits + 120) first second ψ decode)
    (i : Fin 6) (hi : i ≠ 4) :
    1 - cliffordItemScore S κ L first second ψ i decode ≤
      6 * (ε + ((2 : ℝ) ^ bits)⁻¹) + η / (4 * Real.sqrt 2) := by
  classical
  let b (j : Fin 6) : ℝ := if j = 4 then (1 / 2 + Real.sqrt 2 / 4) + η / (4 * Real.sqrt 2) else 1
  let s (j : Fin 6) := cliffordItemScore S κ L first second ψ j decode
  have hb (j : Fin 6) : s j ≤ b j := by
    by_cases hj : j = 4
    · subst j
      change cliffordItemScore S κ L first second ψ 4 decode ≤ b 4
      rw [cliffordItemScore_chsh (decode := decode)]
      simpa [b] using compiledCliffordChshScore_le S κ L first second ψ hψ η hHide decode
    · simpa [s, b, hj, hψ] using cliffordItemScore_le_mass S κ L first second ψ j decode
  have hTotal : (∑ j : Fin 6, b j) = 5 + (1 / 2 + Real.sqrt 2 / 4) + η / (4 * Real.sqrt 2) := by
    rw [Fin.sum_univ_six]
    simp [b]
    ring
  have hSwitch := (abs_le.mp (sampledCliffordScore_precision_error S κ L bits first second ψ decode)).2
  rw [hψ, mul_one, idealCliffordScore_eq_items (decode := decode)] at hSwitch
  have hS : (22 + Real.sqrt 2) / 24 - ε ≤ (1 / 6 : ℝ) * (∑ j, s j) + ((2 : ℝ) ^ bits)⁻¹ :=
    hScore.trans ((sub_le_iff_le_add.mp hSwitch).trans_eq (add_comm _ _))
  have hSum := Finset.single_le_sum (f := fun j => b j - s j)
    (fun j _ => sub_nonneg.mpr (hb j)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib, hTotal] at hSum
  simp only [b, if_neg hi] at hSum
  linarith

/-- Each exact coin outcome of a perfect-completeness item has a loss at most
the item loss divided by that outcome's fixed probability. -/
theorem sourceTrial_defect_le {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first second : RoundStep n)
    (ψ : QState n) (hψ : bornWeight ψ = 1) (η ε : ℝ) (hHide : CliffordChshHiding S κ L first second ψ η)
    (decode : RSPFirstDecoder)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤ sampledCliffordScore S κ L (bits + 120) first second ψ decode)
    (c : SourceTestCoins) (hc : c.item ≠ 4) :
    1 - ((sourceTrial c).questionSet (Question.frameWidth 9) decode).testScore S κ L first second ψ ≤
      (sourceCoinCount : ℝ) * (6 * (ε + ((2 : ℝ) ^ bits)⁻¹) + η / (4 * Real.sqrt 2)) := by
  let e := splitItemCoins c
  let f (x : ItemCoins) :=
    ((sourceTrial (splitItemCoins.symm (c.item, x))).questionSet (Question.frameWidth 9) decode).testScore S κ L first second ψ
  letI : Nonempty ItemCoins := ⟨e.2⟩
  have hF (x : ItemCoins) : f x ≤ 1 := by
    rw [← hψ]
    exact ((sourceTrial (splitItemCoins.symm (c.item, x))).questionSet _ decode).testScore_bounds S κ L first second ψ |>.2
  have hFirst : e.1 = c.item := rfl
  have hEq : splitItemCoins.symm (c.item, e.2) = c := by
    rw [← hFirst, Prod.eta, Equiv.symm_apply_apply]
  have hPoint := Finset.single_le_sum (f := fun x : ItemCoins => 1 - f x)
    (fun x _ => sub_nonneg.mpr (hF x)) (Finset.mem_univ e.2)
  have hCard : (Fintype.card ItemCoins : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hSum : (∑ x : ItemCoins, (1 - f x)) =
      (Fintype.card ItemCoins : ℝ) * (1 - cliffordItemScore S κ L first second ψ c.item decode) := by
    simp only [cliffordItemScore, f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hCard, one_mul]
  rw [hSum] at hPoint
  simp only [f, hEq] at hPoint
  have hItem := cliffordItem_defect_le S κ L bits first second ψ hψ η ε hHide decode hScore c.item hc
  have hNonneg : 0 ≤ 6 * (ε + ((2 : ℝ) ^ bits)⁻¹) + η / (4 * Real.sqrt 2) :=
    (sub_nonneg.mpr (hψ ▸ cliffordItemScore_le_mass S κ L first second ψ c.item decode)).trans hItem
  have hCount : (Fintype.card ItemCoins : ℝ) ≤ sourceCoinCount := by
    rw [sourceCoinCount_eq_card, Fintype.card_congr splitItemCoins]
    have hProd : Fintype.card (Fin 6 × ItemCoins) = 6 * Fintype.card ItemCoins := by
      rw [Fintype.card_prod, Fintype.card_fin]
    rw [hProd]
    exact_mod_cast (show Fintype.card ItemCoins ≤ 6 * Fintype.card ItemCoins by omega)
  exact hPoint.trans ((mul_le_mul_of_nonneg_left hItem (by positivity)).trans
    (mul_le_mul_of_nonneg_right hCount hNonneg))

end QSampVerif.HNTest
