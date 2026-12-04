import Mathlib

set_option autoImplicit false

namespace QSampVerif

section Expansion

variable {R ι : Type*} {M : ι → Type*} {V : Type*} [LinearOrder ι]

/-- The input on a stopped expansion branch. On a low-defect branch every unmarked
expanded coordinate is ideal. On a branch that reached the cutoff, only coordinates
before the last defect are ideal, and later calls remain real. -/
noncomputable def stoppedDefectInput (indices S : Finset ι) (d : ℕ)
    (real ideal defect : ∀ i, M i) (i : ι) : M i :=
  if i ∈ S then defect i
  else if i ∈ indices ∧ (S.card < d ∨ ∃ j ∈ S, i < j) then ideal i else real i

private lemma stopped_subsets_insert (i : ι) (indices : Finset ι) (hi : i ∉ indices) (d : ℕ) :
    ((insert i indices).powerset.filter fun S => S.card ≤ d + 1) =
      (indices.powerset.filter fun S => S.card ≤ d + 1) ∪
        (indices.powerset.filter fun S => S.card ≤ d).image (insert i) := by
  rw [Finset.powerset_insert, Finset.filter_union]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨T, hT, rfl⟩, hBound⟩
    have hiT := Finset.notMem_of_mem_powerset_of_notMem hT hi
    rw [Finset.card_insert_of_notMem hiT] at hBound
    exact ⟨T, ⟨hT, by omega⟩, rfl⟩
  · rintro ⟨T, ⟨hT, hBound⟩, rfl⟩
    have hiT := Finset.notMem_of_mem_powerset_of_notMem hT hi
    rw [Finset.card_insert_of_notMem hiT]
    exact ⟨⟨T, hT, rfl⟩, by omega⟩

private lemma stopped_input_skip (i : ι) (indices S : Finset ι) (d : ℕ)
    (hlt : ∀ j ∈ indices, i < j) (hS : S ⊆ indices) (hCard : S.card ≤ d + 1)
    (real ideal defect : ∀ j, M j) :
    stoppedDefectInput (insert i indices) S (d + 1) real ideal defect =
      stoppedDefectInput indices S (d + 1) (Function.update real i (ideal i)) ideal defect := by
  have hi : i ∉ indices := fun h => (lt_irrefl _ (hlt _ h))
  have hiS : i ∉ S := fun h => hi (hS h)
  funext j
  by_cases hij : j = i
  · subst j
    have hStop : S.card < d + 1 ∨ ∃ j ∈ S, i < j := by
      by_cases hLess : S.card < d + 1
      · exact Or.inl hLess
      · obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        exact Or.inr ⟨j, hj, hlt j (hS hj)⟩
    simp only [stoppedDefectInput, if_neg hiS, Finset.mem_insert_self, true_and, if_pos hStop,
      hi, false_and, if_false, Function.update_self]
  · simp [stoppedDefectInput, hij]

private lemma stopped_input_take (i : ι) (indices S : Finset ι) (d : ℕ)
    (hlt : ∀ j ∈ indices, i < j) (hS : S ⊆ indices)
    (real ideal defect : ∀ j, M j) :
    stoppedDefectInput (insert i indices) (insert i S) (d + 1) real ideal defect =
      stoppedDefectInput indices S d (Function.update real i (defect i)) ideal defect := by
  have hi : i ∉ indices := fun h => (lt_irrefl _ (hlt _ h))
  have hiS : i ∉ S := fun h => hi (hS h)
  funext j
  by_cases hij : j = i
  · subst j
    simp [stoppedDefectInput, hi, hiS]
  · by_cases hji : j ∈ indices
    · simp [stoppedDefectInput, hij, Finset.card_insert_of_notMem hiS, not_lt_of_gt (hlt _ hji)]
    · simp [stoppedDefectInput, hij, hji]

variable [CommSemiring R] [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [AddCommMonoid V] [Module R V]

/-- Chronological multilinear expansion that stops expanding a branch at its `d`th
defect. The sum ranges over all subsets of at most `d` defect positions exactly once.
This identity applies to a fixed score or acceptance filter included in the multilinear map. -/
theorem multilinear_stopped_defect_expansion (F : MultilinearMap R M V)
    (indices : Finset ι) (d : ℕ) (real ideal defect : ∀ i, M i)
    (hDecomp : ∀ i ∈ indices, real i = ideal i + defect i) :
    F real =
      ∑ S ∈ indices.powerset.filter (fun S => S.card ≤ d),
        F (stoppedDefectInput indices S d real ideal defect) := by
  classical
  induction indices using Finset.induction_on_min generalizing d real with
  | empty =>
    simp only [Finset.powerset_empty, Finset.filter_singleton, Finset.card_empty, Nat.zero_le,
      if_true, Finset.sum_singleton]
    congr 1
  | insert i indices hlt ih =>
    have hi : i ∉ indices := fun h => lt_irrefl _ (hlt _ h)
    cases d with
    | zero =>
      have hOnly : ((insert i indices).powerset.filter fun S => S.card ≤ 0) = {∅} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Nat.le_zero, Finset.card_eq_zero,
          Finset.mem_singleton]
        exact ⟨And.right, fun h => by subst S; exact ⟨Finset.empty_subset _, rfl⟩⟩
      rw [hOnly, Finset.sum_singleton]
      congr 1
      funext j
      simp [stoppedDefectInput]
    | succ d =>
      let skip := Function.update real i (ideal i)
      let take := Function.update real i (defect i)
      have hSkip (j : ι) (hj : j ∈ indices) : skip j = ideal j + defect j := by
        simpa only [skip, Function.update_of_ne (hlt _ hj).ne'] using
          hDecomp j (Finset.mem_insert_of_mem hj)
      have hTake (j : ι) (hj : j ∈ indices) : take j = ideal j + defect j := by
        simpa only [take, Function.update_of_ne (hlt _ hj).ne'] using
          hDecomp j (Finset.mem_insert_of_mem hj)
      have hRoot : F real = F skip + F take := by
        have hr : Function.update real i (ideal i + defect i) = real := by
          rw [← hDecomp i (Finset.mem_insert_self _ _), Function.update_eq_self]
        rw [← hr]
        exact F.map_update_add real i (ideal i) (defect i)
      let A := indices.powerset.filter fun S => S.card ≤ d + 1
      let B := indices.powerset.filter fun S => S.card ≤ d
      have hA (S : Finset ι) (hS : S ∈ A) : S ⊆ indices ∧ S.card ≤ d + 1 := by
        simpa only [A, Finset.mem_filter, Finset.mem_powerset] using hS
      have hB (S : Finset ι) (hS : S ∈ B) : S ⊆ indices := by
        exact Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      have hDisjoint : Disjoint A (B.image (insert i)) := by
        apply Finset.disjoint_left.mpr
        intro S hS hSI
        obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hSI
        exact hi ((hA _ hS).1 (Finset.mem_insert_self _ _))
      have hInj : Set.InjOn (insert i) (B : Set (Finset ι)) := by
        intro S hS T hT hEq
        have he := congrArg (fun U : Finset ι => U.erase i) hEq
        simpa only [Finset.erase_insert (fun h => hi (hB _ hS h)),
          Finset.erase_insert (fun h => hi (hB _ hT h))] using he
      rw [hRoot, ih (d + 1) skip hSkip, ih d take hTake, stopped_subsets_insert i indices hi d]
      rw [Finset.sum_union hDisjoint, Finset.sum_image hInj]
      congr 1
      · exact Finset.sum_congr rfl fun S hS => congrArg F
          (stopped_input_skip i indices S d hlt (hA _ hS).1 (hA _ hS).2 real ideal defect).symm
      · exact Finset.sum_congr rfl fun S hS => congrArg F
          (stopped_input_take i indices S d hlt (hB _ hS) real ideal defect).symm

/-- The stopped expansion splits into branches with fewer than `d` defects and a
remainder indexed by exactly `d` defects. -/
theorem multilinear_low_add_stopped_high (F : MultilinearMap R M V)
    (indices : Finset ι) (d : ℕ) (real ideal defect : ∀ i, M i)
    (hDecomp : ∀ i ∈ indices, real i = ideal i + defect i) :
    F real =
      (∑ S ∈ indices.powerset.filter (fun S => S.card < d),
        F (S.piecewise defect (indices.piecewise ideal real))) +
      ∑ S ∈ indices.powersetCard d, F (stoppedDefectInput indices S d real ideal defect) := by
  classical
  let cuts := indices.powerset.filter fun S => S.card ≤ d
  have hLow : cuts.filter (fun S => S.card < d) = indices.powerset.filter (fun S => S.card < d) := by
    ext S
    simp only [cuts, Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · exact fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩
  have hHigh : cuts.filter (fun S => ¬ S.card < d) = indices.powersetCard d := by
    ext S
    simp only [cuts, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · exact fun h => ⟨h.1.1, le_antisymm h.1.2 (le_of_not_gt h.2)⟩
    · exact fun h => ⟨⟨h.1, h.2.le⟩, by simp [h.2]⟩
  rw [multilinear_stopped_defect_expansion _ _ _ _ _ _ hDecomp]
  change (∑ S ∈ cuts, F (stoppedDefectInput indices S d real ideal defect)) = _
  rw [← Finset.sum_filter_add_sum_filter_not (p := fun S : Finset ι => S.card < d), hLow, hHigh]
  congr 1
  apply Finset.sum_congr rfl
  intro S hS
  have hCard := (Finset.mem_filter.mp hS).2
  apply congrArg F
  funext j
  simp [stoppedDefectInput, hCard, Finset.piecewise]

end Expansion

/-- The independent mark and family choices contribute a common factor times the
absolute coefficient of each branch. This is the source marking law before multiplying
by the conditional probability of its physical records. -/
theorem stopped_defect_mark_probability {ι : Type*} [DecidableEq ι]
    (indices S : Finset ι) (hS : S ⊆ indices) (r C : ℝ) (coeff : ι → ℝ) :
    (∏ i ∈ indices, if i ∈ S then r * (|coeff i| / C) else 1 - r) =
      (r ^ S.card * (1 - r) ^ (indices.card - S.card) / C ^ S.card) *
        |∏ i ∈ S, coeff i| := by
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS, ← Finset.sdiff_eq_filter,
    Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const, Finset.prod_const,
    Finset.prod_const, Finset.card_sdiff_of_subset hS, Finset.abs_prod]
  ring

/-- The parameter choice for the stopped remainder saturates the one-step condition,
and the part of the high-defect bound proportional to `exp H` is at most `exp(-2.64 d)`. -/
theorem stopped_high_defect_parameter_bound (K d : ℕ) (hd : 1 ≤ d) (hdK : d ≤ K)
    (C C₀ H : ℝ) (hC : 1 ≤ C) (hH : H ≤ (101 / 100 : ℝ) * d) :
    let β : ℝ := d / K
    let r := β / 2
    let s := 2 * Real.log (128 * C / β)
    let L := C₀ * (8192 * C ^ 2 / β - β / 2)
    0 ≤ s ∧ r * C₀ * (Real.exp s - 1) = L ∧
      (C ^ d * Real.exp (-s * d / 2) / (r ^ d * (1 - r) ^ (K - d))) * Real.exp H <
        Real.exp (-(264 / 100 : ℝ) * d) := by
  let β : ℝ := d / K
  let r := β / 2
  let A := 128 * C / β
  let s := 2 * Real.log A
  let L := C₀ * (8192 * C ^ 2 / β - β / 2)
  change 0 ≤ s ∧ r * C₀ * (Real.exp s - 1) = L ∧
    (C ^ d * Real.exp (-s * d / 2) / (r ^ d * (1 - r) ^ (K - d))) * Real.exp H <
      Real.exp (-(264 / 100 : ℝ) * d)
  have hdPos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hKPos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hCPos : 0 < C := by linarith
  have hβPos : 0 < β := div_pos hdPos hKPos
  have hβOne : β ≤ 1 := (div_le_one hKPos).mpr (by exact_mod_cast hdK)
  have hβK : β * (K : ℝ) = d := div_mul_cancel₀ _ hKPos.ne'
  have hrOne : 0 < 1 - r := by dsimp only [r]; linarith
  have hA : 1 ≤ A := (le_div_iff₀ hβPos).mpr (by linarith)
  have hAPos : 0 < A := by linarith
  have hExpS : Real.exp s = A ^ 2 := by
    rw [show s = (↑(2 : ℕ) : ℝ) * Real.log A by simp [s], Real.exp_nat_mul, Real.exp_log hAPos]
  have hExpHalf : Real.exp (-s / 2) = A⁻¹ := by
    rw [show -s / 2 = -Real.log A by dsimp only [s]; ring, Real.exp_neg, Real.exp_log hAPos]
  refine ⟨mul_nonneg (by norm_num) (Real.log_nonneg hA), ?_, ?_⟩
  · rw [hExpS]
    dsimp only [r, A, L]
    field_simp [hβPos.ne']
    ring
  have hRatio : C * Real.exp (-s / 2) / r = 1 / 64 := by
    rw [hExpHalf]
    dsimp only [A, r]
    field_simp [hβPos.ne', hCPos.ne']
    ring
  have hLog : -Real.log (1 - r) ≤ r / (1 - r) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hrOne)
    rw [Real.log_inv] at h
    calc
      _ ≤ (1 - r)⁻¹ - 1 := h
      _ = _ := by field_simp [hrOne.ne']; ring
  have hTailRatio : ((K - d : ℕ) : ℝ) * r / (1 - r) ≤ (d : ℝ) / 2 := by
    apply (div_le_iff₀ hrOne).mpr
    rw [Nat.cast_sub hdK]
    dsimp only [r]
    nlinarith only [hβK, mul_nonneg hdPos.le hβPos.le]
  have hTail : -(↑(K - d : ℕ) : ℝ) * Real.log (1 - r) ≤ (d : ℝ) / 2 := by
    calc
      _ = ((K - d : ℕ) : ℝ) * (-Real.log (1 - r)) := by ring
      _ ≤ ((K - d : ℕ) : ℝ) * (r / (1 - r)) :=
        mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg _)
      _ = ((K - d : ℕ) : ℝ) * r / (1 - r) := by ring
      _ ≤ _ := hTailRatio
  have hLog64 : (415 / 100 : ℝ) < Real.log 64 := by
    rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]
    linarith only [Real.log_two_gt_d9]
  calc
    _ = (1 / 64 : ℝ) ^ d / (1 - r) ^ (K - d) * Real.exp H := by
      rw [show -s * d / 2 = (d : ℝ) * (-s / 2) by ring,
        Real.exp_nat_mul, ← mul_pow, div_mul_eq_div_div, ← div_pow, hRatio]
    _ = Real.exp (-(d : ℝ) * Real.log 64 - ↑(K - d) * Real.log (1 - r) + H) := by
      rw [Real.exp_add, Real.exp_sub, neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 64), Real.exp_log hrOne, one_div, inv_pow]
    _ < _ := Real.exp_lt_exp.mpr (by
      nlinarith only [hTail, hH, mul_pos hdPos (sub_pos.mpr hLog64)])


/-- The stopped estimate keeps the geometric mean of the two physical
moments. This allows disjoint mark counts to share one total bound. -/
theorem stopped_defect_bound_of_physical_sides_geometric {ι V : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (terms : Finset ι) (coeff : ι → ℝ) (X : ι → V) (pL pR bL bR : ι → ℝ)
    (d : ℕ) (s markFactor BL BR : ℝ) (hs : 0 ≤ s) (hFactor : 0 < markFactor) (hBL : 0 ≤ BL) (hBR : 0 ≤ BR)
    (hPL : ∀ j, 0 ≤ pL j) (hPR : ∀ j, 0 ≤ pR j)
    (hCross : ∀ j ∈ terms, ‖X j‖ ≤ Real.sqrt (pL j * pR j))
    (hFailures : ∀ j ∈ terms, (d : ℝ) ≤ bL j + bR j)
    (hLeft : ∑ j ∈ terms, markFactor * |coeff j| * Real.exp (s * bL j) * pL j ≤ BL)
    (hRight : ∑ j ∈ terms, markFactor * |coeff j| * Real.exp (s * bR j) * pR j ≤ BR) :
    ‖∑ j ∈ terms, coeff j • X j‖ ≤ Real.exp (-s * d / 2) / markFactor * Real.sqrt BL * Real.sqrt BR := by
  let u j := |coeff j| * Real.exp (s * bL j) * pL j
  let v j := |coeff j| * Real.exp (s * bR j) * pR j
  let t := Real.exp (-s * d / 2)
  have hu j : 0 ≤ u j := by dsimp only [u]; positivity [hPL j]
  have hv j : 0 ≤ v j := by dsimp only [v]; positivity [hPR j]
  have ht : 0 ≤ t := (Real.exp_pos _).le
  have hRoots (j : ι) : Real.sqrt (u j) * Real.sqrt (v j) =
      Real.exp (s * (bL j + bR j) / 2) * (|coeff j| * Real.sqrt (pL j * pR j)) := by
    calc
      _ = (Real.sqrt |coeff j| * Real.sqrt |coeff j|) *
          (Real.exp (s * bL j / 2) * Real.exp (s * bR j / 2)) *
          (Real.sqrt (pL j) * Real.sqrt (pR j)) := by
        dsimp only [u, v]
        rw [Real.sqrt_mul (by positivity : 0 ≤ |coeff j| * Real.exp (s * bL j)),
          Real.sqrt_mul (by positivity : 0 ≤ |coeff j| * Real.exp (s * bR j)),
          Real.sqrt_mul (abs_nonneg (coeff j)), Real.sqrt_mul (abs_nonneg (coeff j)),
          ← Real.exp_half, ← Real.exp_half]
        ring
      _ = _ := by
        rw [Real.mul_self_sqrt (abs_nonneg (coeff j)), ← Real.exp_add, ← Real.sqrt_mul (hPL j),
          show s * bL j / 2 + s * bR j / 2 = s * (bL j + bR j) / 2 by ring]
        ring
  have hTerm (j : ι) (hj : j ∈ terms) : |coeff j| * ‖X j‖ ≤ t * (Real.sqrt (u j) * Real.sqrt (v j)) := by
    have hScale : 1 ≤ t * Real.exp (s * (bL j + bR j) / 2) := by
      dsimp only [t]
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith only [mul_le_mul_of_nonneg_left (hFailures j hj) hs]
    calc
      _ ≤ |coeff j| * Real.sqrt (pL j * pR j) :=
        mul_le_mul_of_nonneg_left (hCross j hj) (abs_nonneg _)
      _ ≤ (t * Real.exp (s * (bL j + bR j) / 2)) *
          (|coeff j| * Real.sqrt (pL j * pR j)) := le_mul_of_one_le_left (by positivity) hScale
      _ = _ := by rw [hRoots]; ring
  have hFactor_sum (f : ι → ℝ) : (∑ j ∈ terms, f j) * markFactor = ∑ j ∈ terms, markFactor * f j := by
    rw [mul_comm, Finset.mul_sum]
  have huBound : ∑ j ∈ terms, u j ≤ BL / markFactor := by
    apply (le_div_iff₀ hFactor).mpr
    rw [hFactor_sum]
    simpa only [u, mul_assoc] using hLeft
  have hvBound : ∑ j ∈ terms, v j ≤ BR / markFactor := by
    apply (le_div_iff₀ hFactor).mpr
    rw [hFactor_sum]
    simpa only [v, mul_assoc] using hRight
  calc
    _ ≤ ∑ j ∈ terms, |coeff j| * ‖X j‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using norm_sum_le terms (fun j => coeff j • X j)
    _ ≤ ∑ j ∈ terms, t * (Real.sqrt (u j) * Real.sqrt (v j)) :=
      Finset.sum_le_sum hTerm
    _ ≤ t * (Real.sqrt (∑ j ∈ terms, u j) * Real.sqrt (∑ j ∈ terms, v j)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le terms hu hv) ht
    _ ≤ t * (Real.sqrt (BL / markFactor) * Real.sqrt (BR / markFactor)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.sqrt_le_sqrt huBound) (Real.sqrt_le_sqrt hvBound)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ht
    _ = _ := by
      rw [Real.sqrt_div hBL,Real.sqrt_div hBR,div_mul_div_comm,Real.mul_self_sqrt hFactor.le]
      dsimp only [t]
      ring

/-- The stopped high-defect estimate once a physical decomposition is supplied.
The side masses must dominate each cross term through the square-root bound, and each
branch must count at least `d` failures across the two sides. The common marking factor
converts both weighted sums into physical moments. -/
theorem stopped_defect_bound_of_physical_sides {ι V : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (terms : Finset ι) (coeff : ι → ℝ) (X : ι → V) (pL pR bL bR : ι → ℝ)
    (d : ℕ) (s markFactor B : ℝ) (hs : 0 ≤ s) (hFactor : 0 < markFactor) (hB : 0 ≤ B)
    (hPL : ∀ j, 0 ≤ pL j) (hPR : ∀ j, 0 ≤ pR j)
    (hCross : ∀ j ∈ terms, ‖X j‖ ≤ Real.sqrt (pL j * pR j))
    (hFailures : ∀ j ∈ terms, (d : ℝ) ≤ bL j + bR j)
    (hLeft : ∑ j ∈ terms, markFactor * |coeff j| * Real.exp (s * bL j) * pL j ≤ B)
    (hRight : ∑ j ∈ terms, markFactor * |coeff j| * Real.exp (s * bR j) * pR j ≤ B) :
    ‖∑ j ∈ terms, coeff j • X j‖ ≤ Real.exp (-s * d / 2) / markFactor * B := by
  have h := stopped_defect_bound_of_physical_sides_geometric terms coeff X pL pR bL bR d s markFactor B B hs hFactor
    hB hB hPL hPR hCross hFailures hLeft hRight
  rw [mul_assoc,Real.mul_self_sqrt hB] at h
  exact h

end QSampVerif
