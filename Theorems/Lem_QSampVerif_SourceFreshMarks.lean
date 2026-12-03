import Theorems.Lem_QSampVerif_SourceMarkDyadic

set_option autoImplicit false

namespace QSampVerif

open scoped BigOperators

/-- A not-yet-used coordinate of an independent private tape factors out
of every weighted prefix experiment that is insensitive to that coordinate. -/
theorem independentTapeCoordinate_factor {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [Nonempty A] (j : I) (w g : A → ℝ) (f : (I → A) → ℝ)
    (hNorm : ∑ a, w a = 1)
    (hBlind : ∀ x y, (∀ i, i ≠ j → x i = y i) → f x = f y) :
    (∑ x : I → A, (∏ i, w (x i)) * f x * g (x j)) =
      (∑ a, w a * g a) * ∑ x : I → A, (∏ i, w (x i)) * f x := by
  classical
  let E := Equiv.piSplitAt j (fun _ : I => A)
  let a₀ := Classical.choice (inferInstance : Nonempty A)
  let rest := fun t : {i : I // i ≠ j} → A => (∏ i, w (t i)) * f (E.symm (a₀, t))
  have hValue (a : A) (t : {i : I // i ≠ j} → A) : E.symm (a, t) j = a :=
    congrArg Prod.fst (E.apply_symm_apply (a, t))
  have hOutside (a : A) (t : {i : I // i ≠ j} → A) (i : {i : I // i ≠ j}) :
      E.symm (a, t) i.val = t i :=
    congrFun (congrArg Prod.snd (E.apply_symm_apply (a, t))) i
  have hSplit (h : A → ℝ) :
      (∑ x : I → A, (∏ i, w (x i)) * f x * h (x j)) = (∑ a, w a * h a) * ∑ t, rest t := by
    let L (x : I → A) := (∏ i, w (x i)) * f x * h (x j)
    let R (p : A × ({i : I // i ≠ j} → A)) := (w p.1 * h p.1) * rest p.2
    have hReindex : (∑ x : I → A, L x) = ∑ p : A × ({i : I // i ≠ j} → A), R p := by
      symm
      refine Fintype.sum_equiv E.symm R L ?_
      rintro ⟨a, t⟩
      have hf : f (E.symm (a, t)) = f (E.symm (a₀, t)) := hBlind _ _ (fun i hi =>
        (hOutside a t ⟨i, hi⟩).trans (hOutside a₀ t ⟨i, hi⟩).symm)
      simp only [L, R, rest, Fintype.prod_eq_mul_prod_subtype_ne (fun i => w (E.symm (a, t) i)) j,
        hValue, hOutside, hf]
      ring
    change (∑ x, L x) = _
    rw [hReindex, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    change (∑ t, (w a * h a) * rest t) = _
    exact (Finset.mul_sum ..).symm
  rw [hSplit]
  have hBase := hSplit (fun _ => 1)
  simp only [mul_one, hNorm, one_mul] at hBase
  rw [hBase]

/-- Seeing the exact prefix counters cannot bias the next private mark,
provided the prefix never inspected that retained-position tape entry. -/
theorem sourceNextMark_factor {K nFamilies : ℕ}
    (coeff : Fin nFamilies → ℝ) (C r : ℝ) (j : Fin K)
    (prefixMass : (Fin K → Bool × Option (Fin nFamilies)) → ℝ)
    (hBlind : ∀ x y, (∀ i, i ≠ j → x i = y i) → prefixMass x = prefixMass y) :
    (∑ x : Fin K → Bool × Option (Fin nFamilies),
      (∏ i, sourceMarkLaw coeff C r (x i)) * prefixMass x * (if (x j).1 then 1 else 0)) =
        r * ∑ x : Fin K → Bool × Option (Fin nFamilies), (∏ i, sourceMarkLaw coeff C r (x i)) * prefixMass x := by
  have hMark : (∑ a : Bool × Option (Fin nFamilies), sourceMarkLaw coeff C r a * (if a.1 then 1 else 0)) = r := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [sourceMarkLaw, sourceMarkCoin, if_true, Bool.false_eq_true, if_false, mul_one, mul_zero,
      Finset.sum_const_zero, add_zero]
    rw [← Finset.mul_sum, sourceFamilyCoin_sum, mul_one]
  rw [independentTapeCoordinate_factor j (sourceMarkLaw coeff C r) (fun a => if a.1 then 1 else 0)
      prefixMass (sourceMarkLaw_sum coeff C r) hBlind, hMark]

end QSampVerif
