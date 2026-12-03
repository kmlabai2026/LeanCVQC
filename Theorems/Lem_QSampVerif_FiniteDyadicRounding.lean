import Theorems.Lem_QSampVerif_SimulationError

set_option autoImplicit false

namespace QSampVerif.FiniteDyadicRounding

open scoped BigOperators

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Round all nonfallback categories down, placing the remaining tickets
in a distinguished fallback category. -/
noncomputable def tickets (m : ℕ) (μ : A → ℝ) (fallback : A) (a : A) : ℕ :=
  if a = fallback then m - ∑ b ∈ Finset.univ.erase fallback, ⌊(m : ℝ) * μ b⌋₊
  else ⌊(m : ℝ) * μ a⌋₊

noncomputable def law (m : ℕ) (μ : A → ℝ) (fallback : A) (a : A) : ℝ :=
  (tickets m μ fallback a : ℝ) / m

private theorem spent_le (m : ℕ) (μ : A → ℝ) (fallback : A) (hμ : ∀ a, 0 ≤ μ a)
    (hNorm : ∑ a, μ a = 1) :
    (∑ b ∈ Finset.univ.erase fallback, ⌊(m : ℝ) * μ b⌋₊) ≤ m := by
  have hCast (a : A) : (⌊(m : ℝ) * μ a⌋₊ : ℝ) ≤ (m : ℝ) * μ a :=
    Nat.floor_le (mul_nonneg (by positivity) (hμ a))
  have hSum : (∑ a ∈ Finset.univ.erase fallback, μ a) ≤ 1 := by
    have h := Finset.sum_erase_add (Finset.univ : Finset A) μ (Finset.mem_univ fallback)
    linarith [hμ fallback]
  exact_mod_cast (calc
    ((∑ b ∈ Finset.univ.erase fallback, ⌊(m : ℝ) * μ b⌋₊ : ℕ) : ℝ) =
        ∑ b ∈ Finset.univ.erase fallback, (⌊(m : ℝ) * μ b⌋₊ : ℝ) := by push_cast; rfl
    _ ≤ ∑ b ∈ Finset.univ.erase fallback, (m : ℝ) * μ b := Finset.sum_le_sum fun a _ => hCast a
    _ = (m : ℝ) * (∑ b ∈ Finset.univ.erase fallback, μ b) := (Finset.mul_sum ..).symm
    _ ≤ (m : ℝ) := by exact mul_le_of_le_one_right (by positivity) hSum)

theorem tickets_sum (m : ℕ) (μ : A → ℝ) (fallback : A) (hμ : ∀ a, 0 ≤ μ a)
    (hNorm : ∑ a, μ a = 1) : ∑ a, tickets m μ fallback a = m := by
  have hSpent := spent_le m μ fallback hμ hNorm
  rw [← Finset.sum_erase_add (Finset.univ : Finset A) (tickets m μ fallback) (Finset.mem_univ fallback)]
  have hOthers : (∑ a ∈ Finset.univ.erase fallback, tickets m μ fallback a) =
      ∑ a ∈ Finset.univ.erase fallback, ⌊(m : ℝ) * μ a⌋₊ := by
    exact Finset.sum_congr rfl fun a ha => if_neg (Finset.ne_of_mem_erase ha)
  rw [hOthers, tickets, if_pos rfl]
  omega

theorem law_nonneg (m : ℕ) (μ : A → ℝ) (fallback a : A) : 0 ≤ law m μ fallback a := by
  unfold law
  positivity

theorem law_sum (m : ℕ) (hm : 0 < m) (μ : A → ℝ) (fallback : A) (hμ : ∀ a, 0 ≤ μ a)
    (hNorm : ∑ a, μ a = 1) : ∑ a, law m μ fallback a = 1 := by
  have h := tickets_sum m μ fallback hμ hNorm
  unfold law
  rw [← Finset.sum_div, ← Nat.cast_sum, h, div_self (by exact_mod_cast hm.ne')]

private theorem nonfallback_deficit (m : ℕ) (hm : 0 < m) (μ : A → ℝ) (fallback a : A)
    (hμ : 0 ≤ μ a) (ha : a ≠ fallback) :
    0 ≤ μ a - law m μ fallback a ∧ μ a - law m μ fallback a ≤ (1 : ℝ) / m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hPos : 0 ≤ (m : ℝ) * μ a := mul_nonneg hmR.le hμ
  have hLo := Nat.floor_le hPos
  have hHi := Nat.lt_floor_add_one ((m : ℝ) * μ a)
  rw [law, tickets, if_neg ha]
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hmR).mpr (by simpa only [mul_comm] using hLo))
  · apply (le_div_iff₀ hmR).mpr
    rw [sub_mul, div_mul_cancel₀ _ hmR.ne']
    linarith

/-- The exact statistical error is the sum of the losses incurred by
rounding the nonfallback categories, at most one ticket per category. -/
theorem finiteTvDist_law_le (m : ℕ) (hm : 0 < m) (μ : A → ℝ) (fallback : A)
    (hμ : ∀ a, 0 ≤ μ a) (hNorm : ∑ a, μ a = 1) :
    finiteTvDist μ (law m μ fallback) ≤ ((Finset.univ.erase fallback).card : ℝ) / m := by
  let R := law m μ fallback
  let E := Finset.univ.erase fallback
  let δ := ∑ a ∈ E, (μ a - R a)
  have hDeficit (a : A) (ha : a ∈ E) : 0 ≤ μ a - R a ∧ μ a - R a ≤ (1 : ℝ) / m :=
    nonfallback_deficit m hm μ fallback a (hμ a) (Finset.ne_of_mem_erase ha)
  have hδ : 0 ≤ δ := Finset.sum_nonneg fun a ha => (hDeficit a ha).1
  have hBalance : R fallback - μ fallback = δ := by
    have ha := Finset.sum_erase_add (Finset.univ : Finset A) μ (Finset.mem_univ fallback)
    have hb := Finset.sum_erase_add (Finset.univ : Finset A) R (Finset.mem_univ fallback)
    have hb' : ∑ a, R a = 1 := law_sum m hm μ fallback hμ hNorm
    change R fallback - μ fallback = ∑ a ∈ E, (μ a - R a)
    rw [Finset.sum_sub_distrib]
    linarith
  have hFallback : |μ fallback - R fallback| = δ := by
    rw [abs_sub_comm, hBalance, abs_of_nonneg hδ]
  have hExact : finiteTvDist μ R = δ := by
    unfold finiteTvDist
    rw [← Finset.sum_erase_add (Finset.univ : Finset A) (fun a => |μ a - R a|) (Finset.mem_univ fallback),
      hFallback]
    have hS : (∑ a ∈ E, |μ a - R a|) = δ := by
      exact Finset.sum_congr rfl fun a ha => abs_of_nonneg (hDeficit a ha).1
    rw [hS]
    ring
  rw [hExact]
  calc
    δ ≤ ∑ a ∈ E, (1 : ℝ) / m := Finset.sum_le_sum fun a ha => (hDeficit a ha).2
    _ = (E.card : ℝ) / m := by simp [div_eq_mul_inv]

/-- An exact integer ticket allocation can be implemented by a uniform
binary draw. Each ticket belongs to one outcome, with the declared law. -/
theorem exists_uniform_ticket_rule (bits : ℕ) (μ : A → ℝ) (fallback : A)
    (hμ : ∀ a, 0 ≤ μ a) (hNorm : ∑ a, μ a = 1) :
    ∃ choose : Fin (2 ^ bits) → A, ∀ a : A,
      ((Finset.univ.filter fun j => choose j = a).card : ℝ) / (2 ^ bits : ℕ) =
        law (2 ^ bits) μ fallback a := by
  classical
  let m := 2 ^ bits
  let C := tickets m μ fallback
  have h := tickets_sum m μ fallback hμ hNorm
  have hCard : Fintype.card (Σ a : A, Fin (C a)) = Fintype.card (Fin m) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simpa only [Fintype.card_fin] using h
  let e : Fin m ≃ Σ a : A, Fin (C a) := (Fintype.equivOfCardEq hCard).symm
  refine ⟨fun j => (e j).1, fun a => ?_⟩
  have hCount : (Finset.univ.filter fun j : Fin m => (e j).1 = a).card = C a := by
    let fiber : {p : (Σ b : A, Fin (C b)) // p.1 = a} ≃ Fin (C a) :=
      { toFun := fun p => p.property ▸ p.val.2
        invFun := fun k => ⟨⟨a, k⟩, rfl⟩
        left_inv := by rintro ⟨⟨b, k⟩, hBa⟩; cases hBa; rfl
        right_inv := fun _ => rfl }
    let equivalence : {j : Fin m // (e j).1 = a} ≃ Fin (C a) :=
      (e.subtypeEquivOfSubtype (p := fun p => p.1 = a)).trans fiber
    rw [← Fintype.card_subtype, Fintype.card_congr equivalence, Fintype.card_fin]
  change ((Finset.univ.filter fun j : Fin m => (e j).1 = a).card : ℝ) / m = law m μ fallback a
  rw [hCount]
  rfl

omit [DecidableEq A] in
theorem finiteTvDist_product_le {B : Type*} [Fintype B]
    (μ ν : A → ℝ) (p q : B → ℝ) (hν : ∀ a, 0 ≤ ν a) (hp : ∀ b, 0 ≤ p b)
    (hνNorm : ∑ a, ν a = 1) (hpNorm : ∑ b, p b = 1) :
    finiteTvDist (fun z : A × B => μ z.1 * p z.2) (fun z : A × B => ν z.1 * q z.2) ≤
      finiteTvDist μ ν + finiteTvDist p q := by
  unfold finiteTvDist
  rw [Fintype.sum_prod_type]
  have hPoint (a : A) (b : B) : |μ a * p b - ν a * q b| ≤
      |μ a - ν a| * p b + ν a * |p b - q b| := by
    rw [show μ a * p b - ν a * q b = (μ a - ν a) * p b + ν a * (p b - q b) by ring]
    exact (abs_add_le ..).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg (hν a), abs_of_nonneg (hp b)])
  have hSum (a : A) :
      (∑ b, (|μ a - ν a| * p b + ν a * |p b - q b|)) =
        |μ a - ν a| + ν a * (∑ b, |p b - q b|) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hpNorm, mul_one]
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ a, ∑ b, (|μ a - ν a| * p b + ν a * |p b - q b|) := by
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hPoint a b) (by norm_num)
    _ = _ := by simp only [hSum, Finset.sum_add_distrib, ← Finset.sum_mul, hνNorm, one_mul]; ring

omit [DecidableEq A] in
private theorem product_sum (μ : A → ℝ) (hμ : ∑ a, μ a = 1) (k : ℕ) :
    (∑ word : Fin k → A, ∏ i, μ (word i)) = 1 := by
  rw [← Fintype.prod_sum]
  simp [hμ]

omit [DecidableEq A] in
/-- Independent mark/family draws amplify a one-draw TV error only linearly,
even when their later use is adaptive in the prover's quantum transcript. -/
theorem finiteTvDist_iid_le (μ ν : A → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ a, 0 ≤ ν a)
    (hμNorm : ∑ a, μ a = 1) (hνNorm : ∑ a, ν a = 1) (k : ℕ) :
    finiteTvDist (fun word : Fin k → A => ∏ i, μ (word i)) (fun word : Fin k → A => ∏ i, ν (word i)) ≤
      (k : ℝ) * finiteTvDist μ ν := by
  classical
  induction k with
  | zero => simp [finiteTvDist]
  | succ k ih =>
    let p : (Fin k → A) → ℝ := fun w => ∏ i, μ (w i)
    let q : (Fin k → A) → ℝ := fun w => ∏ i, ν (w i)
    let e : (Fin (k + 1) → A) ≃ A × (Fin k → A) :=
      ⟨fun w => (w 0, Fin.tail w), fun z => Fin.cons z.1 z.2,
        Fin.cons_self_tail, fun z => by simp⟩
    have hReindex :
        finiteTvDist (fun word : Fin (k + 1) → A => ∏ i, μ (word i))
          (fun word : Fin (k + 1) → A => ∏ i, ν (word i)) =
        finiteTvDist (fun z : A × (Fin k → A) => μ z.1 * p z.2)
          (fun z : A × (Fin k → A) => ν z.1 * q z.2) := by
      unfold finiteTvDist
      congr 1
      refine Fintype.sum_equiv e _ _ (fun word => ?_)
      dsimp only
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      rfl
    rw [hReindex]
    have hp (w : Fin k → A) : 0 ≤ p w := Finset.prod_nonneg fun _ _ => hμ _
    have hh := finiteTvDist_product_le μ ν p q hν hp hνNorm (product_sum μ hμNorm k)
    change finiteTvDist p q ≤ (k : ℝ) * finiteTvDist μ ν at ih
    apply hh.trans
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith

/-- Independent coordinates can have different state spaces and different
rounding errors. Their joint error is bounded by the sum of the individual
errors, before any adaptive continuation uses the sampled coordinates. -/
theorem finiteTvDist_dependentProduct_le (n : ℕ) (B : Fin n → Type*) [∀ i, Fintype (B i)]
    (μ ν : ∀ i, B i → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (hν : ∀ i a, 0 ≤ ν i a)
    (hμNorm : ∀ i, ∑ a, μ i a = 1) (hνNorm : ∀ i, ∑ a, ν i a = 1) :
    finiteTvDist (fun w : ∀ i, B i => ∏ i, μ i (w i)) (fun w : ∀ i, B i => ∏ i, ν i (w i)) ≤
      ∑ i, finiteTvDist (μ i) (ν i) := by
  classical
  induction n with
  | zero => simp [finiteTvDist]
  | succ n ih =>
    let tail (i : Fin n) := B i.succ
    let p (w : ∀ i, tail i) := ∏ i, μ i.succ (w i)
    let q (w : ∀ i, tail i) := ∏ i, ν i.succ (w i)
    let e := (Fin.consEquiv B).symm
    have hReindex :
        finiteTvDist (fun w : ∀ i, B i => ∏ i, μ i (w i)) (fun w : ∀ i, B i => ∏ i, ν i (w i)) =
        finiteTvDist (fun z : B 0 × (∀ i, tail i) => μ 0 z.1*p z.2)
          (fun z : B 0 × (∀ i, tail i) => ν 0 z.1*q z.2) := by
      unfold finiteTvDist
      congr 1
      refine Fintype.sum_equiv e _ _ (fun w => ?_)
      dsimp only
      rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
      rfl
    have hp (w : ∀ i, tail i) : 0 ≤ p w := Finset.prod_nonneg fun i _ => hμ i.succ (w i)
    have hpNorm : ∑ w, p w = 1 := by
      unfold p
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun i _ => hμNorm i.succ
    rw [hReindex,Fin.sum_univ_succ]
    refine (finiteTvDist_product_le (μ 0) (ν 0) p q (hν 0) hp (hνNorm 0) hpNorm).trans ?_
    exact add_le_add_right (ih tail (fun i => μ i.succ) (fun i => ν i.succ) (fun i => hμ i.succ) (fun i => hν i.succ)
      (fun i => hμNorm i.succ) (fun i => hνNorm i.succ)) _

/-- Every normalized stochastic experiment using the rounded mark tape differs
by at most the number of draws times the category rounding error. -/
theorem finiteTvDist_after_dyadic_tape_le {B : Type*} [Fintype B] (μ : A → ℝ) (fallback : A)
    (hμ : ∀ a, 0 ≤ μ a) (hNorm : ∑ a, μ a = 1) (bits rounds : ℕ)
    (K : (Fin rounds → A) → B → ℝ) (hK : ∀ x y, 0 ≤ K x y) (hKNorm : ∀ x, ∑ y, K x y = 1) :
    let ν := law (2 ^ bits) μ fallback
    finiteTvDist (applyFiniteKernel (fun w : Fin rounds → A => ∏ r, μ (w r)) K)
      (applyFiniteKernel (fun w : Fin rounds → A => ∏ r, ν (w r)) K) ≤
        (rounds : ℝ) * (((Finset.univ.erase fallback).card : ℝ) / (2 ^ bits : ℕ)) := by
  let ν := law (2 ^ bits) μ fallback
  have hm : 0 < 2 ^ bits := by positivity
  have hν : ∀ a, 0 ≤ ν a := law_nonneg _ μ fallback
  have hνNorm : ∑ a, ν a = 1 := law_sum _ hm μ fallback hμ hNorm
  dsimp only
  apply (finiteTvDist_applyFiniteKernel_le _ _ _ hK hKNorm).trans
  apply (finiteTvDist_iid_le μ ν hμ hν hNorm hνNorm rounds).trans
  exact mul_le_mul_of_nonneg_left (finiteTvDist_law_le _ hm μ fallback hμ hNorm) (by positivity)

omit [DecidableEq A] in
/-- One bounded effect on a normalized finite law changes by at most
total variation. -/
theorem expectation_error_le (μ ν f : A → ℝ) (hμ : ∑ a, μ a = 1) (hν : ∑ a, ν a = 1)
    (hZero : ∀ a, 0 ≤ f a) (hOne : ∀ a, f a ≤ 1) :
    |(∑ a, μ a * f a) - (∑ a, ν a * f a)| ≤ finiteTvDist μ ν := by
  have hCenter :
      (∑ a, (μ a - ν a) * (f a - 1 / 2)) = (∑ a, μ a * f a) - ∑ a, ν a * f a := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ, hν, sub_self, sub_zero]
  rw [← hCenter]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  unfold finiteTvDist
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [abs_mul, mul_comm (1 / 2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith [hZero a], by linarith [hOne a]⟩

omit [DecidableEq A] in
noncomputable def eventMass (μ : A → ℝ) (event : A → Bool) : ℝ :=
  ∑ a, μ a * (if event a then 1 else 0)

omit [DecidableEq A] in
noncomputable def eventEffect (μ : A → ℝ) (event : A → Bool) (f : A → ℝ) : ℝ :=
  ∑ a, μ a * (if event a then f a else 0)

omit [DecidableEq A] in
/-- A common event stays common up to the unconditional TV error, and the
normalized conditional effect loses at most (2delta/gamma). This applies
after every randomized adaptive history has been included in the state. -/
theorem conditionalEffect_error_le (μ ν f : A → ℝ) (event : A → Bool) (γ δ : ℝ)
    (hμ : ∑ a, μ a = 1) (hν : ∑ a, ν a = 1) (hνZero : ∀ a, 0 ≤ ν a)
    (hfZero : ∀ a, 0 ≤ f a) (hfOne : ∀ a, f a ≤ 1)
    (hγ : 0 < γ) (hCommon : γ ≤ eventMass μ event) (hδ : finiteTvDist μ ν ≤ δ) (hSmall : δ < γ) :
    γ - δ ≤ eventMass ν event ∧
      |eventEffect μ event f / eventMass μ event - eventEffect ν event f / eventMass ν event| ≤ 2 * δ / γ := by
  let p := eventMass μ event
  let q := eventMass ν event
  let u := eventEffect μ event f
  let v := eventEffect ν event f
  have hpq : |p - q| ≤ δ :=
    (expectation_error_le μ ν (fun a => if event a then 1 else 0) hμ hν
      (fun a => by split <;> norm_num) (fun a => by split <;> norm_num)).trans hδ
  have huv : |u - v| ≤ δ :=
    (expectation_error_le μ ν (fun a => if event a then f a else 0) hμ hν
      (fun a => by split <;> simp_all) (fun a => by split <;> simp_all)).trans hδ
  have hQ : γ - δ ≤ q := by linarith [(abs_le.mp hpq).2]
  have hp : 0 < p := hγ.trans_le hCommon
  have hq : 0 < q := by linarith
  have hv : 0 ≤ v ∧ v ≤ q := by
    constructor
    · exact Finset.sum_nonneg fun a _ =>
        mul_nonneg (hνZero a) (by split <;> simp_all)
    · apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left (by split <;> simp_all) (hνZero a)
  have hvRatio : 0 ≤ v / q ∧ v / q ≤ 1 :=
    ⟨div_nonneg hv.1 hq.le, (div_le_iff₀ hq).mpr (by simpa using hv.2)⟩
  have hRearrange : u / p - v / q = ((u - v) + (v / q) * (q - p)) / p := by
    field_simp [hp.ne', hq.ne']
    ring
  refine ⟨hQ, ?_⟩
  change |u / p - v / q| ≤ _
  rw [hRearrange, abs_div, abs_of_pos hp]
  calc
    _ ≤ (|u - v| + |v / q * (q - p)|) / p := div_le_div_of_nonneg_right (abs_add_le ..) hp.le
    _ ≤ (δ + δ) / p := by
      apply div_le_div_of_nonneg_right _ hp.le
      rw [abs_mul, abs_of_nonneg hvRatio.1, abs_sub_comm q p]
      exact add_le_add huv ((mul_le_of_le_one_left (abs_nonneg _) hvRatio.2).trans hpq)
    _ ≤ _ := by
      rw [← two_mul δ]
      exact div_le_div_of_nonneg_left (by linarith [abs_nonneg (p - q)]) hγ hCommon

end QSampVerif.FiniteDyadicRounding
