import Definitions.Def_QAlgorithms_Defs_Channel

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix ComplexConjugate

private theorem absSq_prod_star (z : ℂ) : z * star z = (‖z‖ ^ 2 : ℝ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem sum_absSq_zero {J : Type*} [Fintype J] (f : J → ℂ)
    (h : (∑ j, f j * star (f j)) = 0) : ∀ j, f j = 0 := by
  have hr : (∑ j, ‖f j‖ ^ 2) = 0 := by
    simpa only [absSq_prod_star, Complex.re_sum, Complex.ofReal_re, Complex.zero_re] using congrArg Complex.re h
  intro j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖f i‖)).mp hr j (Finset.mem_univ j)
  simpa using hj

private theorem proportional_of_rankOneGram {J V : Type*} [Fintype J]
    (v : J → V → ℂ) (u : V → ℂ) (q : V) (hq : u q ≠ 0)
    (hGram : ∀ x y, (∑ j, v j x * star (v j y)) = u x * star (u y)) :
    ∃ c : J → ℂ, (∀ j x, v j x = c j * u x) ∧ ∑ j, ‖c j‖ ^ 2 = 1 := by
  let c (j : J) := v j q / u q
  have hScalar (j : J) (x : V) : v j x = c j * u x := by
    let f (i : J) := v i x * u q - v i q * u x
    have hExpand (i : J) :
        f i * star (f i) =
          (u q * star (u q)) * (v i x * star (v i x)) -
          (u q * star (u x)) * (v i x * star (v i q)) -
          (u x * star (u q)) * (v i q * star (v i x)) +
          (u x * star (u x)) * (v i q * star (v i q)) := by
      simp only [f, star_sub, star_mul]
      ring
    have hSum : (∑ i, f i * star (f i)) = 0 := by
      simp only [hExpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hGram x x, hGram x q, hGram q x, hGram q q]
      ring
    have hx : v j x * u q = v j q * u x := sub_eq_zero.mp (sum_absSq_zero f hSum j)
    change v j x = v j q / u q * u x
    rw [div_mul_eq_mul_div, eq_div_iff hq]
    exact hx
  refine ⟨c, hScalar, ?_⟩
  have hWeight : (∑ j, c j * star (c j)) * (u q * star (u q)) = 1 * (u q * star (u q)) := by
    rw [Finset.sum_mul, one_mul]
    calc
      _ = ∑ j, v j q * star (v j q) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hScalar j q, star_mul]
        ring
      _ = _ := hGram q q
  have hWeight' := mul_right_cancel₀ (mul_ne_zero hq (by simpa using hq)) hWeight
  simpa only [absSq_prod_star, Complex.re_sum, Complex.ofReal_re, Complex.one_re] using congrArg Complex.re hWeight'

private theorem kraus_single_apply {A B : Type*} [Fintype A] [DecidableEq A]
    (K L : Matrix B A ℂ) (i j : A) (a b : B) :
    (K * Matrix.single i j (1 : ℂ) * Lᴴ) a b = K a i * star (L b j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same, Matrix.conjTranspose_apply, mul_one]
  · intro k _ hk
    rw [Matrix.mul_single_apply_of_ne (1 : ℂ) i j a k hk, zero_mul]
  · simp

/-- Every record of an instrument implementing a single nonzero operator is a scalar
multiple of that operator. This applies to fine refinements of a corrected teleportation
or injection, including when its input is entangled with arbitrary reference registers. -/
theorem krausFamily_proportional_of_single_operator {A B J : Type*}
    [Fintype A] [DecidableEq A] [Fintype J]
    (U : Matrix B A ℂ) (hU : U ≠ 0) (K : J → Matrix B A ℂ)
    (h : ∀ X : Matrix A A ℂ, krausApply K X = U * X * Uᴴ) :
    ∃ c : J → ℂ, (∀ j, K j = c j • U) ∧ ∑ j, ‖c j‖ ^ 2 = 1 := by
  have hEntry : ∃ (b : B) (a : A), U b a ≠ 0 := by
    by_contra! hAll
    exact hU (Matrix.ext hAll)
  obtain ⟨b, a, hEntry⟩ := hEntry
  let v (j : J) (p : B × A) := K j p.1 p.2
  let u (p : B × A) := U p.1 p.2
  have hGram (x y : B × A) : (∑ j, v j x * star (v j y)) = u x * star (u y) := by
    have hxy := congrFun (congrFun (h (Matrix.single x.2 y.2 (1 : ℂ))) x.1) y.1
    simpa only [v, u, krausApply, Matrix.sum_apply, kraus_single_apply] using hxy
  obtain ⟨c, hc, hn⟩ := proportional_of_rankOneGram v u (b, a) hEntry hGram
  exact ⟨c, fun j => Matrix.ext fun x y => hc j (x, y), hn⟩

/-- Arbitrary nonnegative weighting of internal instrument records affects the accepted
logical law only through a common scalar. A terminal output test can keep any reference. -/
theorem weightedScalarBranches_trace {A B J : Type*} [Fintype A] [Fintype B] [Fintype J]
    (U : Matrix B A ℂ) (K : J → Matrix B A ℂ) (c : J → ℂ) (hc : ∀ j, K j = c j • U)
    (w : J → ℝ) (X : Matrix A A ℂ) (effect : Matrix B B ℂ) :
    (∑ j, w j * (effect * (K j * X * (K j)ᴴ)).trace.re) =
      (∑ j, w j * ‖c j‖ ^ 2) * (effect * (U * X * Uᴴ)).trace.re := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hc, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_smul, smul_eq_mul]
  rw [mul_comm (star (c j)) (c j), absSq_prod_star, Complex.re_ofReal_mul, mul_assoc]

end QSampVerif
