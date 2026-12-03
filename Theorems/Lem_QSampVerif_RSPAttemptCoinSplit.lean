import Theorems.Lem_QSampVerif_RSPVerifierPrefix

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

private abbrev RSPAttemptCoinFields (S : QFHEScheme) (κ L bits : ℕ) :=
  ((((Qubits bits × Qubits (bits + 120)) × Qubits (tagSampleBits bits)) × Qubits 2) ×
    Qubits (S.genCoins κ L)) × Qubits (S.encCoins κ (Question.frameWidth 9))

private def splitCoins (S : QFHEScheme) (κ L bits : ℕ) :
    Qubits (rspAttemptCoinWidth S κ L bits) ≃ RSPAttemptCoinFields S κ L bits :=
  (qubitsAppendEquiv _ _).trans (((qubitsAppendEquiv _ _).trans
    (((qubitsAppendEquiv _ _).trans (((qubitsAppendEquiv _ _).trans
      ((qubitsAppendEquiv _ _).prodCongr (Equiv.refl _))).prodCongr (Equiv.refl _))).prodCongr
      (Equiv.refl _))).prodCongr (Equiv.refl _))

private def fieldsToCoins {S : QFHEScheme} {κ L bits : ℕ} :
    RSPAttemptCoinFields S κ L bits → RSPAttemptCoins S κ L bits
  | (((((keep, test), tags), equatorial), keygen), encrypt) =>
    ⟨keep, test, tags, equatorial, keygen, encrypt⟩

private theorem fieldsToCoins_split (S : QFHEScheme) (κ L bits : ℕ)
    (tape : Qubits (rspAttemptCoinWidth S κ L bits)) :
    fieldsToCoins (splitCoins S κ L bits tape) = rspAttemptCoinsAt S κ L bits 0 (List.ofFn tape) := by
  apply RSPAttemptCoins.ext
  all_goals
    funext i
    simp only [rspAttemptCoinsAt, Nat.zero_mul, zero_add]
  all_goals
    first
    | change _ = (List.ofFn tape).getD (0 + i.val) false
    | change _ = (List.ofFn tape).getD (bits + i.val) false
    | change _ = (List.ofFn tape).getD (bits + (bits + 120) + i.val) false
    | change _ = (List.ofFn tape).getD (bits + (bits + 120) + tagSampleBits bits + i.val) false
    | change _ = (List.ofFn tape).getD (bits + (bits + 120) + tagSampleBits bits + 2 + i.val) false
    | change _ = (List.ofFn tape).getD (bits + (bits + 120) + tagSampleBits bits + 2 + S.genCoins κ L + i.val) false
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; unfold rspAttemptCoinWidth; omega), List.getElem_ofFn]
    first | rfl | exact congrArg tape (Fin.ext (by simp))

private abbrev RightFields (S : QFHEScheme) (κ L bits : ℕ) :=
  Qubits bits × Qubits (bits + 120) × Qubits (tagSampleBits bits) × Qubits 2 ×
    Qubits (S.genCoins κ L) × Qubits (S.encCoins κ (Question.frameWidth 9))

private def reassociateFields (S : QFHEScheme) (κ L bits : ℕ) :
    RightFields S κ L bits ≃ RSPAttemptCoinFields S κ L bits where
  toFun
    | (keep, test, tags, equatorial, keygen, encrypt) =>
      (((((keep, test), tags), equatorial), keygen), encrypt)
  invFun
    | (((((keep, test), tags), equatorial), keygen), encrypt) =>
      (keep, test, tags, equatorial, keygen, encrypt)
  left_inv := by rintro ⟨_, _, _, _, _, _⟩; rfl
  right_inv := by rintro ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩; rfl

/-- The six parsed coin fields of an attempt under a uniform block of
bits are independent and uniform, in the order used by the verifier. -/
theorem rspAttemptCoinBlock_sum (S : QFHEScheme) (κ L bits : ℕ) (f : RSPAttemptCoins S κ L bits → ℝ) :
    (∑ tape : Qubits (rspAttemptCoinWidth S κ L bits), f (rspAttemptCoinsAt S κ L bits 0 (List.ofFn tape))) =
      ∑ keep : Qubits bits, ∑ test : Qubits (bits + 120), ∑ tags : Qubits (tagSampleBits bits),
        ∑ equatorial : Qubits 2, ∑ keygen : Qubits (S.genCoins κ L),
          ∑ encrypt : Qubits (S.encCoins κ (Question.frameWidth 9)),
            f ⟨keep, test, tags, equatorial, keygen, encrypt⟩ := by
  simp_rw [← fieldsToCoins_split]
  let eval (fields : RSPAttemptCoinFields S κ L bits) := f (fieldsToCoins fields)
  calc
    _ = ∑ fields, eval fields := (splitCoins S κ L bits).sum_comp eval
    _ = ∑ fields : RightFields S κ L bits, eval (reassociateFields S κ L bits fields) :=
      ((reassociateFields S κ L bits).sum_comp eval).symm
    _ = _ := by simp only [Fintype.sum_prod_type, eval, reassociateFields, Equiv.coe_fn_mk, fieldsToCoins]

/-- Average a real-valued observable over a fixed width of independent fair bits. -/
noncomputable def rspFairAverage {width : ℕ} (f : Qubits width → ℝ) : ℝ :=
  ((2 : ℝ) ^ width)⁻¹ * ∑ x, f x

@[simp] theorem rspFairAverage_const (width : ℕ) (a : ℝ) :
    rspFairAverage (fun _ : Qubits width => a) = a := by
  simp only [rspFairAverage, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
  rw [inv_mul_cancel₀ (by positivity), one_mul]

theorem rspFairAverage_add {w : ℕ} (f g : Qubits w → ℝ) :
    rspFairAverage (fun a => f a + g a) = rspFairAverage f + rspFairAverage g := by
  simp only [rspFairAverage, Finset.sum_add_distrib, mul_add]

theorem rspFairAverage_sub {w : ℕ} (f g : Qubits w → ℝ) :
    rspFairAverage (fun a => f a - g a) = rspFairAverage f - rspFairAverage g := by
  simp only [rspFairAverage, Finset.sum_sub_distrib, mul_sub]

theorem rspFairAverage_mul_right {w : ℕ} (f : Qubits w → ℝ) (a : ℝ) :
    rspFairAverage (fun x => f x * a) = rspFairAverage f * a := by
  simp only [rspFairAverage, Finset.sum_mul, mul_assoc]

/-- Independent uniform fields, including fields that are not used by a
particular branch of the source attempt. -/
theorem rspAttemptCoinBlock_average (S : QFHEScheme) (κ L bits : ℕ) (f : RSPAttemptCoins S κ L bits → ℝ) :
    rspFairAverage (fun tape : Qubits (rspAttemptCoinWidth S κ L bits) => f (rspAttemptCoinsAt S κ L bits 0 (List.ofFn tape))) =
      rspFairAverage fun keep => rspFairAverage fun test => rspFairAverage fun tags =>
        rspFairAverage fun equatorial => rspFairAverage fun keygen => rspFairAverage fun encrypt =>
          f ⟨keep, test, tags, equatorial, keygen, encrypt⟩ := by
  unfold rspFairAverage
  rw [rspAttemptCoinBlock_sum]
  simp only [rspAttemptCoinWidth, pow_add, mul_inv_rev, ← Finset.mul_sum, mul_assoc, mul_left_comm]

theorem rspFairAverage_product {N w : ℕ} (f : Fin N → Qubits w → ℝ) :
    rspFairAverage (fun tape => ∏ i, f i (rspCoinTapeBlocks N w tape i)) = ∏ i, rspFairAverage (f i) := by
  rw [rspFairAverage, rspCoinTapeBlocks_sum, Nat.mul_comm N w, pow_mul, ← inv_pow]
  simp only [rspFairAverage, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end QSampVerif.HNTest
