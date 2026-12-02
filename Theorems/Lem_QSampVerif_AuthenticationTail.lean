import Theorems.Lem_QSampVerif_HighWeightRejection

set_option autoImplicit false

namespace QSampVerif

private theorem exists_perm_map_finset {V : Type*} [Fintype V] [DecidableEq V]
    {W S : Finset V} (hCard : W.card = S.card) :
    ∃ π : Equiv.Perm V, W.map π.toEmbedding = S := by
  let f : W ≃ S := Finset.equivOfCardEq hCard
  let p (x : V) := if h : x ∈ W then (f ⟨x, h⟩ : V) else x
  obtain ⟨e, he⟩ := Finset.exists_equiv_extend_of_card_eq (t := Finset.univ)
    (show Fintype.card V = (Finset.univ : Finset V).card by simp) (s := W) (f := p) (Finset.subset_univ _)
    (fun x hx y hy hxy => by
      have hx' : x ∈ W := hx
      have hy' : y ∈ W := hy
      have hp : (f ⟨x, hx'⟩ : V) = f ⟨y, hy'⟩ := by simpa only [p, dif_pos hx', dif_pos hy'] using hxy
      exact congrArg Subtype.val (f.injective (Subtype.ext hp)))
  let unwrap : ↥(Finset.univ : Finset V) ≃ V :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, Finset.mem_univ x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let π : Equiv.Perm V := e.trans unwrap
  refine ⟨π, Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by simpa using hCard.ge)⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
  change (e x : V) ∈ S
  rw [he x hx, show p x = f ⟨x, hx⟩ by simp only [p, dif_pos hx]]
  exact (f ⟨x, hx⟩).property

private theorem map_perm_trans {V : Type*} (W : Finset V) (π τ : Equiv.Perm V) :
    W.map (π.trans τ).toEmbedding = (W.map π.toEmbedding).map τ.toEmbedding := by
  rw [Finset.map_map]
  congr 1

/-- A uniform physical permutation places a fixed support uniformly among all sets of
its cardinality. The other coordinate is a permutation that preserves the fixed support. -/
private noncomputable def permutationSupportEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (W : Finset V) :
    Equiv.Perm V ≃ ↥(Finset.univ.powersetCard W.card : Finset (Finset V)) ×
      {π : Equiv.Perm V // W.map π.toEmbedding = W} := by
  classical
  let Target := ↥(Finset.univ.powersetCard W.card : Finset (Finset V))
  let S (π : Equiv.Perm V) : Target := ⟨W.map π.toEmbedding, by simp⟩
  let e (s : Target) : Equiv.Perm V :=
    Classical.choose (exists_perm_map_finset (Finset.mem_powersetCard.mp s.property).2.symm)
  have he (s : Target) : W.map (e s).toEmbedding = (s : Finset V) := Classical.choose_spec
    (exists_perm_map_finset (Finset.mem_powersetCard.mp s.property).2.symm)
  have hS (s : Target) (g : Equiv.Perm V) (hg : W.map g.toEmbedding = W) :
      S (g.trans (e s)) = s := by
    apply Subtype.ext
    change W.map (g.trans (e s)).toEmbedding = _
    rw [map_perm_trans, hg, he]
  refine {
    toFun := fun π => ⟨S π, ⟨π.trans (e (S π)).symm, ?_⟩⟩
    invFun := fun p => p.2.val.trans (e p.1)
    left_inv := ?_
    right_inv := ?_ }
  · rw [map_perm_trans, show W.map π.toEmbedding = (S π : Finset V) from rfl, ← he (S π),
      ← map_perm_trans, Equiv.self_trans_symm]
    simp
  · intro π
    ext x
    change (e (S π)) ((e (S π)).symm (π x)) = π x
    exact Equiv.apply_symm_apply _ _
  · rintro ⟨s, g, hg⟩
    have hImage := hS s g hg
    apply Prod.ext hImage
    apply Subtype.ext
    change (g.trans (e s)).trans (e (S (g.trans (e s)))).symm = g
    rw [hImage]
    ext x
    exact Equiv.symm_apply_apply _ _

/-- Section 9 calculation for a uniform trap permutation. The attack support can
avoid the checked traps exactly when its preimage is in the untested locations. -/
theorem permutation_support_probability {V : Type*} [Fintype V] [DecidableEq V]
    (W free : Finset V) :
    (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ *
      (∑ π : Equiv.Perm V, if W.map π.toEmbedding ⊆ free then (1 : ℝ) else 0) =
        (free.card.choose W.card : ℝ) / (Fintype.card V).choose W.card := by
  classical
  let Base := (Finset.univ.powersetCard W.card : Finset (Finset V))
  let Fix := {π : Equiv.Perm V // W.map π.toEmbedding = W}
  let e := permutationSupportEquiv W
  have hFix : (Fintype.card Fix : ℝ) ≠ 0 := by
    let _ : Nonempty Fix := ⟨⟨Equiv.refl V, by simp⟩⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hBase : (Fintype.card V).choose W.card ≠ 0 := by
    apply Nat.ne_of_gt (Nat.choose_pos ?_)
    simpa using Finset.card_le_card (Finset.subset_univ W)
  have hReindex :
      (∑ π : Equiv.Perm V, if W.map π.toEmbedding ⊆ free then (1 : ℝ) else 0) =
        ∑ p : Base × Fix, if p.1.val ⊆ free then (1 : ℝ) else 0 :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  have hSub : (Base.filter (· ⊆ free)) = free.powersetCard W.card := by
    ext s
    simp only [Base, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    tauto
  have hCount : (∑ s : Base, if s.val ⊆ free then (1 : ℝ) else 0) =
      (free.card.choose W.card : ℝ) := by
    rw [Finset.sum_coe_sort Base (fun s : Finset V => if s ⊆ free then (1 : ℝ) else 0)]
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      hSub, Finset.card_powersetCard]
  have hInner (x : Base) : (∑ _ : Fix, if x.val ⊆ free then (1 : ℝ) else 0) =
      (Fintype.card Fix : ℝ) * (if x.val ⊆ free then 1 else 0) := by simp
  have hCardProd : Fintype.card (Equiv.Perm V) = (Fintype.card V).choose W.card * Fintype.card Fix := by
    rw [Fintype.card_congr e, Fintype.card_prod]
    simp [Fix]
  rw [hReindex, Fintype.sum_prod_type]
  change (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ *
    (∑ x : Base, ∑ _ : Fix, if x.val ⊆ free then (1 : ℝ) else 0) = _
  simp only [hInner, ← Finset.mul_sum, hCount, hCardProd, Nat.cast_mul]
  have hBase' : ((Fintype.card V).choose W.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hBase
  field_simp

private theorem choose_two_thirds_bound (n w : ℕ) :
    ((2 * n).choose w : ℝ) ≤ (2 / 3 : ℝ) ^ w * ((3 * n).choose w : ℕ) := by
  have hNat : 3 ^ w * (2 * n).descFactorial w ≤ 2 ^ w * (3 * n).descFactorial w := by
    have hProd (a : ℕ) : a ^ w = ∏ _i ∈ Finset.range w, a := by simp
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, hProd 3, hProd 2,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' fun i _ => by omega
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hNat
  have hReal : (3 : ℝ) ^ w * ((w.factorial : ℝ) * (2 * n).choose w) ≤
      (2 : ℝ) ^ w * ((w.factorial : ℝ) * (3 * n).choose w) := by exact_mod_cast hNat
  rw [div_pow, div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 3 ^ w)).mpr
  have hFact : (0 : ℝ) < w.factorial := by exact_mod_cast Nat.factorial_pos w
  apply (mul_le_mul_iff_right₀ hFact).mp
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hReal

/-- The accepted mass of a fixed high-weight measurement is bounded using the original
uniform permutation and the live-mass domination, even after earlier checks. -/
theorem highWeightMeasurement_mass_le {V : Type*} [Fintype V] [DecidableEq V]
    (n d : ℕ) (hV : Fintype.card V = 3 * n) (W free : Finset V)
    (hW : d ≤ W.card) (hFree : free.card = 2 * n) (μ : ℝ) (hμ : 0 ≤ μ)
    (acceptMass : Equiv.Perm V → ℝ)
    (hAccept : ∀ π, acceptMass π ≤ if W.map π.toEmbedding ⊆ free then μ else 0) :
    (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ * (∑ π, acceptMass π) ≤ μ * (2 / 3 : ℝ) ^ d := by
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => hAccept π) (by positivity)).trans
  have hMul (π : Equiv.Perm V) :
      (if W.map π.toEmbedding ⊆ free then μ else 0) =
        μ * (if W.map π.toEmbedding ⊆ free then (1 : ℝ) else 0) := by
    split_ifs <;> simp
  simp only [hMul, ← Finset.mul_sum]
  rw [mul_left_comm, permutation_support_probability W free, hFree, hV]
  refine mul_le_mul_of_nonneg_left ?_ hμ
  have hCard : W.card ≤ 3 * n := by simpa [hV] using Finset.card_le_card (Finset.subset_univ W)
  have hDenom : (0 : ℝ) < (3 * n).choose W.card := by exact_mod_cast Nat.choose_pos hCard
  exact ((div_le_iff₀ hDenom).mpr (choose_two_thirds_bound n W.card)).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hW)

end QSampVerif
