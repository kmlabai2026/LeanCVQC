import Theorems.Lem_QSampVerif_ExtendedPauliDilation

set_option autoImplicit false

namespace QSampVerif.ExtendedPauli

open scoped Matrix

/-- Coordinates remaining after pairing the two phases that differ by the
central involution. The other two registers are unchanged. -/
abbrev MinusBasis (n : ℕ) (A : Type*) :=
  ((Bool × (Fin n → ExtendedPauliLetter)) × ExtendedPauli n) × A

private def phaseBits : ZMod 4 ≃ Bool × Bool :=
  (show Fin 2 × Fin 2 ≃ ZMod 4 from finProdFinEquiv).symm.trans (finTwoEquiv.prodCongr finTwoEquiv)

private theorem phaseBits_add_two (p : ZMod 4) :
    phaseBits (p + 2) = (!(phaseBits p).1, (phaseBits p).2) := by
  fin_cases p <;> rfl

def minusBasisSplit (n : ℕ) (A : Type*) :
    ((ExtendedPauli n × ExtendedPauli n) × A) ≃ Bool × MinusBasis n A where
  toFun q :=
    let p := phaseBits q.1.1.phase
    (p.1, (((p.2, q.1.1.word), q.1.2), q.2))
  invFun q := ((⟨phaseBits.symm (q.1, q.2.1.1.1), q.2.1.1.2⟩, q.2.1.2), q.2.2)
  left_inv := by rintro ⟨⟨⟨p, w⟩, g⟩, a⟩; simp
  right_inv := by rintro ⟨p, ⟨⟨q, w⟩, g⟩, a⟩; simp

private theorem minusBasisSplit_central {n : ℕ} {A : Type*}
    (p : (ExtendedPauli n × ExtendedPauli n) × A) :
    minusBasisSplit n A ((central n 2 * p.1.1, p.1.2), p.2) =
      (!(minusBasisSplit n A p).1, (minusBasisSplit n A p).2) := by
  rw [central_commutes, central_mul_coords]
  simp only [minusBasisSplit, Equiv.coe_fn_mk, phaseBits_add_two]

private noncomputable def basisSign (b : Bool) : ℂ :=
  if b then -((Real.sqrt 2 : ℂ)⁻¹) else (Real.sqrt 2 : ℂ)⁻¹

private theorem basisSign_star (b : Bool) : star (basisSign b) = basisSign b := by
  cases b <;> simp [basisSign]

private theorem star_basisSign_ite (p : Prop) [Decidable p] (b : Bool) :
    star (if p then basisSign b else 0) = if p then basisSign b else 0 := by
  split <;> simp [basisSign_star]

private theorem inverseSqrtTwo_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
  rw [inv_pow, one_div]
  congr 1
  exact_mod_cast Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))

private theorem basisSign_mul (b c : Bool) :
    basisSign b * basisSign c = if b = c then (1 / 2 : ℂ) else -(1 / 2 : ℂ) := by
  have h := inverseSqrtTwo_sq
  rw [pow_two] at h
  cases b <;> cases c <;>
    simp only [basisSign, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false,
      mul_neg, neg_mul, neg_neg, h]

/-- The normalized difference of the two group basis vectors at phases
separated by the central involution. -/
noncomputable def minusBasisEmbedding {n : ℕ} {A : Type*} [DecidableEq A] :
    Matrix ((ExtendedPauli n × ExtendedPauli n) × A) (MinusBasis n A) ℂ :=
  Matrix.of fun p q =>
    if (minusBasisSplit n A p).2 = q then basisSign (minusBasisSplit n A p).1 else 0

theorem minusBasisEmbedding_isometry {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A] :
    (minusBasisEmbedding (n := n) (A := A))ᴴ * minusBasisEmbedding (n := n) (A := A) = 1 := by
  classical
  let e := minusBasisSplit n A
  let J := minusBasisEmbedding (n := n) (A := A)
  ext p q
  change (∑ i, star (J i p) * J i q) = (1 : Matrix (MinusBasis n A) _ ℂ) p q
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp only [J, minusBasisEmbedding, Matrix.of_apply, e, Equiv.apply_symm_apply, star_basisSign_ite]
  by_cases h : p = q
  · subst q
    simp only [ite_mul, mul_ite, zero_mul, mul_zero, ite_self, Fintype.sum_ite_eq', basisSign_mul,
      if_pos rfl, Fintype.sum_bool, Matrix.one_apply_eq]
    norm_num
  · rw [Matrix.one_apply_ne h]
    apply Finset.sum_eq_zero
    intro b _
    apply Finset.sum_eq_zero
    intro w _
    by_cases hp : w = p
    · subst w
      simp [h]
    · simp [hp]

private theorem groupDilation_centralTwo_inv (n : ℕ) : (central n 2)⁻¹ = central n 2 :=
  inv_eq_of_mul_eq_one_right (central_two_squared n)

theorem minusBasisEmbedding_projection {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A] :
    minusBasisEmbedding (n := n) (A := A) * minusBasisEmbeddingᴴ =
      groupDilationMinusSector (central n 2) := by
  classical
  let e := minusBasisSplit n A
  let J := minusBasisEmbedding (n := n) (A := A)
  ext p q
  have hc : (( (central n 2) * p.1.1, p.1.2), p.2) = q ↔
      (! (e p).1, (e p).2) = e q := by
    rw [← minusBasisSplit_central, Equiv.apply_eq_iff_eq]
  have hq : p = q ↔ e p = e q := (Equiv.apply_eq_iff_eq e).symm
  change (∑ i, J p i * star (J q i)) = ((1 / 2 : ℂ) • (1 - groupDilationAction (central n 2))) p q
  rw [Matrix.smul_apply, Matrix.sub_apply, groupDilationAction_entry,
    groupDilation_centralTwo_inv]
  simp only [hc, Matrix.one_apply, hq]
  change (∑ i, (if (e p).2 = i then basisSign (e p).1 else 0) *
    star (if (e q).2 = i then basisSign (e q).1 else 0)) = _
  simp only [star_basisSign_ite, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_mul, zero_mul]
  rcases hp : e p with ⟨b, x⟩
  rcases hq' : e q with ⟨c, y⟩
  by_cases h : x = y
  · subst y
    cases b <;> cases c <;> simp [hp, hq', basisSign_mul, smul_eq_mul] <;> norm_num
  · cases b <;> cases c <;> simp [hp, hq', h, Ne.symm h, basisSign_mul, smul_eq_mul]

end QSampVerif.ExtendedPauli
