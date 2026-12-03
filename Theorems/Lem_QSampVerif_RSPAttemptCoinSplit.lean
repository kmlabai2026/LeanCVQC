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

/-- The seed fields that determine scheduling, test questions and axes. -/
abbrev RSPAttemptSetupCoins (bits : ℕ) :=
  ((Qubits bits × Qubits (bits + 120)) × Qubits (tagSampleBits bits)) × Qubits 2

/-- The two independent cryptographic seed fields. -/
abbrev RSPAttemptCipherCoins (S : QFHEScheme) (κ L : ℕ) :=
  Qubits (S.genCoins κ L) × Qubits (S.encCoins κ (Question.frameWidth 9))

def rspAttemptCoinsFromSections {S : QFHEScheme} {κ L bits : ℕ}
    (setup : RSPAttemptSetupCoins bits) (cipher : RSPAttemptCipherCoins S κ L) : RSPAttemptCoins S κ L bits :=
  ⟨setup.1.1.1, setup.1.1.2, setup.1.2, setup.2, cipher.1, cipher.2⟩

def rspAttemptCoinSections (S : QFHEScheme) (κ L bits : ℕ) :
    Qubits (rspAttemptCoinWidth S κ L bits) ≃ RSPAttemptSetupCoins bits × RSPAttemptCipherCoins S κ L :=
  (splitCoins S κ L bits).trans (Equiv.prodAssoc _ _ _)

theorem rspAttemptCoinSections_parse (S : QFHEScheme) (κ L bits : ℕ)
    (tape : Qubits (rspAttemptCoinWidth S κ L bits)) :
    rspAttemptCoinsFromSections (rspAttemptCoinSections S κ L bits tape).1 (rspAttemptCoinSections S κ L bits tape).2 =
      rspAttemptCoinsAt S κ L bits 0 (List.ofFn tape) :=
  fieldsToCoins_split S κ L bits tape

private def sectionArraySplit {N : ℕ} {X Y : Type} :
    (Fin N → X × Y) ≃ (Fin N → X) × (Fin N → Y) where
  toFun z := (fun i => (z i).1, fun i => (z i).2)
  invFun z i := (z.1 i, z.2 i)
  left_inv z := by funext i; rfl
  right_inv z := by rcases z with ⟨_, _⟩; rfl

/-- The original random tape separates into independent setup and
cryptographic arrays while preserving the exact indexed parser. -/
def rspCoinTapeSections (S : QFHEScheme) (κ L bits N : ℕ) :
    Qubits (N * rspAttemptCoinWidth S κ L bits) ≃
      (Fin N → RSPAttemptSetupCoins bits) × (Fin N → RSPAttemptCipherCoins S κ L) :=
  (rspCoinTapeBlocks N (rspAttemptCoinWidth S κ L bits)).trans
    ((Equiv.arrowCongr (Equiv.refl _) (rspAttemptCoinSections S κ L bits)).trans sectionArraySplit)

theorem rspCoinTapeSections_parse (S : QFHEScheme) (κ L bits N : ℕ)
    (tape : Qubits (N * rspAttemptCoinWidth S κ L bits)) (i : Fin N) :
    rspAttemptCoinsFromSections ((rspCoinTapeSections S κ L bits N tape).1 i)
      ((rspCoinTapeSections S κ L bits N tape).2 i) =
      rspAttemptCoinsAt S κ L bits i.val (List.ofFn tape) := by
  change rspAttemptCoinsFromSections
    (rspAttemptCoinSections S κ L bits (rspCoinTapeBlocks N (rspAttemptCoinWidth S κ L bits) tape i)).1
    (rspAttemptCoinSections S κ L bits (rspCoinTapeBlocks N (rspAttemptCoinWidth S κ L bits) tape i)).2 = _
  rw [rspAttemptCoinSections_parse, rspAttemptCoinsAt_block S κ L bits N tape i]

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

/-- Reindex an entire private-tape expectation into setup and encryption
arrays, preserving the uniform normalization. -/
theorem rspFairAverage_tapeSections (S : QFHEScheme) (κ L bits N : ℕ)
    (f : (Fin N → RSPAttemptSetupCoins bits) → (Fin N → RSPAttemptCipherCoins S κ L) → ℝ) :
    rspFairAverage (fun tape =>
      f (rspCoinTapeSections S κ L bits N tape).1 (rspCoinTapeSections S κ L bits N tape).2) =
      ((2 : ℝ) ^ (N * rspAttemptCoinWidth S κ L bits))⁻¹ *
        ∑ setup : Fin N → RSPAttemptSetupCoins bits, ∑ cipher : Fin N → RSPAttemptCipherCoins S κ L, f setup cipher := by
  unfold rspFairAverage
  congr 1
  exact ((rspCoinTapeSections S κ L bits N).sum_comp (fun s => f s.1 s.2)).trans (Fintype.sum_prod_type _)

/-- A fixed multiplicative bound after averaging cryptographic choices
holds also after averaging the independent public-layout coins. -/
theorem rspFairAverage_tape_lower (S : QFHEScheme) (κ L bits N : ℕ) (c : ℝ)
    (f g : (Fin N → RSPAttemptSetupCoins bits) → (Fin N → RSPAttemptCipherCoins S κ L) → ℝ)
    (h : ∀ setup, c * (∑ cipher, f setup cipher) ≤ ∑ cipher, g setup cipher) :
    c * rspFairAverage (fun tape =>
      f (rspCoinTapeSections S κ L bits N tape).1 (rspCoinTapeSections S κ L bits N tape).2) ≤
      rspFairAverage (fun tape =>
        g (rspCoinTapeSections S κ L bits N tape).1 (rspCoinTapeSections S κ L bits N tape).2) := by
  rw [rspFairAverage_tapeSections, rspFairAverage_tapeSections]
  rw [← mul_assoc, mul_comm c, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun setup _ => h setup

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
