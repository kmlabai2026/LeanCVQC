import Solutions.Sol_QSampVerif_lemma_13_11
import Theorems.Lem_QSampVerif_InstrumentFourier

set_option autoImplicit false

namespace QSampVerif

open scoped Matrix ComplexOrder ComplexConjugate

/-- A tensor of the local cross terms in an expansion of the MBQC preparation. -/
noncomputable def copywiseOuterProduct {I : Type*} [Fintype I] {R : I → Type*} [∀ i, Fintype (R i)]
    (a b : ∀ i, EuclideanSpace ℂ (R i)) : Matrix (∀ i, R i) (∀ i, R i) ℂ :=
  Matrix.of fun x y => ∏ i, (a i).ofLp (x i) * star ((b i).ofLp (y i))

/-- A term in the positive decomposition changes only the chosen affected copies. -/
noncomputable def copywisePolarizedVector {I : Type*} [DecidableEq I] {R : I → Type*}
    [∀ i, Fintype (R i)] (U : Finset I) (a b : ∀ i, EuclideanSpace ℂ (R i))
    (zs : U → Fin 4) (i : I) : EuclideanSpace ℂ (R i) :=
  if h : i ∈ U then (2⁻¹ : ℂ) • (a i + zPhase (zs ⟨i, h⟩) • b i) else a i

/-- Tensoring Lemma 13.10 only over the differing copies gives the paper's exact
product polarization. The bounds on the local vector norms survive the expansion. -/
theorem copywiseOuterProduct_polarization {I : Type*} [Fintype I] [DecidableEq I]
    {R : I → Type*} [∀ i, Fintype (R i)] (U : Finset I)
    (a b : ∀ i, EuclideanSpace ℂ (R i))
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hAgree : ∀ i, i ∉ U → a i = b i) :
    copywiseOuterProduct a b =
      ∑ zs : U → Fin 4, (∏ i : U, zPhase (zs i)) •
        copywiseOuterProduct (copywisePolarizedVector U a b zs) (copywisePolarizedVector U a b zs) ∧
    ∀ (zs : U → Fin 4) i, ‖copywisePolarizedVector U a b zs i‖ ≤ 1 := by
  constructor
  · ext x y
    let localCross (i : I) : ℂ := (a i).ofLp (x i) * star ((b i).ofLp (y i))
    let localPolar (i : U) (k : Fin 4) : ℂ :=
      let u := (2⁻¹ : ℂ) • (a i + zPhase k • b i)
      zPhase k * (u.ofLp (x i) * star (u.ofLp (y i)))
    let remainder := ∏ i ∈ Finset.univ \ U, localCross i
    have hLocal (i : U) : localCross i = ∑ k, localPolar i k := by
      have h := congrFun (congrFun (vector_polarization (a i) (b i) (ha i) (hb i)).1 (x i)) (y i)
      simpa only [Matrix.vecMulVec_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Pi.star_apply,
        localCross, localPolar] using h
    change (∏ i, localCross i) = _
    calc
      _ = remainder * ∏ i : U, localCross i := by
        rw [Finset.prod_coe_sort]
        exact (Finset.prod_sdiff (Finset.subset_univ U)).symm
      _ = ∑ zs : U → Fin 4, remainder * ∏ i : U, localPolar i (zs i) := by
        simp_rw [hLocal]
        rw [Fintype.prod_sum, Finset.mul_sum]
      _ = _ := by
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, copywiseOuterProduct, Matrix.of_apply]
        apply Finset.sum_congr rfl
        intro zs _
        let positive (i : I) : ℂ :=
          let u := copywisePolarizedVector U a b zs i
          u.ofLp (x i) * star (u.ofLp (y i))
        change remainder * (∏ i : U, localPolar i (zs i)) = (∏ i : U, zPhase (zs i)) * ∏ i, positive i
        have hInside (i : U) : localPolar i (zs i) = zPhase (zs i) * positive i := by
          simp only [localPolar, positive, copywisePolarizedVector, dif_pos i.property]
        have hOutside : (∏ i ∈ Finset.univ \ U, positive i) = remainder := by
          apply Finset.prod_congr rfl
          intro i hi
          have hn := (Finset.mem_sdiff.mp hi).2
          simp [positive, localCross, copywisePolarizedVector, hn, ← hAgree i hn]
        simp_rw [hInside]
        rw [Finset.prod_mul_distrib, ← Finset.prod_sdiff (Finset.subset_univ U), hOutside, Finset.prod_coe_sort]
        ring
  · intro zs i
    unfold copywisePolarizedVector
    by_cases h : i ∈ U
    · rw [dif_pos h]
      exact (vector_polarization (a i) (b i) (ha i) (hb i)).2 _
    · simpa only [dif_neg h] using ha i

/-- The absolute coefficients of the product polarization are bounded by `16^d`
when the two terms each affect at most `d` copies. -/
theorem copywisePolarization_coefficient_bound {I : Type*} [DecidableEq I] (S T : Finset I)
    (d : ℕ) (hS : S.card ≤ d) (hT : T.card ≤ d) :
    (∑ zs : (S ∪ T : Finset I) → Fin 4, ‖∏ i, zPhase (zs i)‖) ≤ (16 : ℝ) ^ d := by
  have hCard : (S ∪ T).card ≤ 2 * d := (Finset.card_union_le S T).trans (by omega)
  simp only [norm_prod, norm_zPhase, Finset.prod_const_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  norm_cast
  rw [show 16 = 4 ^ 2 by decide, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) hCard

/-- Center the accepted output by its own mass times the desired output law. This is
the complex-linear version of the centering used for signed accepted output. -/
def centerAccepted {O : Type*} [Fintype O] (target : O → ℂ) : (O → ℂ) →ₗ[ℂ] (O → ℂ) where
  toFun f x := f x - (∑ y, f y) * target x
  map_add' f g := by
    ext x
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' c f := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
    ring

/-- The sum of the entrywise absolute errors for a finite output alphabet. -/
noncomputable def acceptedL1 {O : Type*} [Fintype O] (f : O → ℂ) : ℝ := ∑ x, ‖f x‖

private theorem acceptedL1_sum_le {O J : Type*} [Fintype O] [Fintype J] (f : J → O → ℂ) :
    acceptedL1 (∑ j, f j) ≤ ∑ j, acceptedL1 (f j) := by
  unfold acceptedL1
  simp only [Fintype.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun _ _ => norm_sum_le _ _

private theorem acceptedL1_smul {O : Type*} [Fintype O] (c : ℂ) (f : O → ℂ) :
    acceptedL1 (c • f) = ‖c‖ * acceptedL1 f := by
  simp only [acceptedL1, Pi.smul_apply, norm_smul, Finset.mul_sum]

private theorem acceptedL1_operatorCross_le {A B O : Type*} [Fintype A] [Fintype B]
    [Fintype O] [DecidableEq A] [DecidableEq B] (F X : Matrix A A ℂ) (K L : Matrix B A ℂ)
    (T : Matrix B B ℂ →ₗ[ℂ] (O → ℂ)) (η : ℝ)
    (hPositive : ∀ M, acceptedL1 (T (M * (Fᴴ * X * F) * Mᴴ)) ≤ 2 * η * refMass (Fᴴ * F) M) :
    acceptedL1 (T (K * (Fᴴ * X * F) * Lᴴ)) ≤
      4 * η * Real.sqrt (refMass (Fᴴ * F) K * refMass (Fᴴ * F) L) := by
  have hF := Matrix.posSemidef_conjTranspose_mul_self F
  have hNonneg (M : Matrix B A ℂ) : 0 ≤ refMass (Fᴴ * F) M := by
    simpa only [refMass, Matrix.one_mul] using
      physicalCrossTerm_self_nonneg (1 : Matrix B B ℂ) (Fᴴ * F) Matrix.PosSemidef.one hF M
  obtain hK | hK := (hNonneg K).eq_or_lt
  · simp [refMass_zero_cross_left F X K L hK.symm, hK.symm, acceptedL1]
  obtain hL | hL := (hNonneg L).eq_or_lt
  · simp [refMass_zero_cross_right F X K L hL.symm, hL.symm, acceptedL1]
  let r : ℝ := (refMass (Fᴴ * F) L / refMass (Fᴴ * F) K) ^ (1 / 4 : ℝ)
  let M (k : Fin 4) := (2⁻¹ : ℂ) • ((r : ℂ) • K + zPhase k • ((r⁻¹ : ℝ) : ℂ) • L)
  have hPolar : K * (Fᴴ * X * F) * Lᴴ = ∑ k, zPhase k • (M k * (Fᴴ * X * F) * (M k)ᴴ) ∧
      (∑ k, refMass (Fᴴ * F) (M k)) = 2 * Real.sqrt (refMass (Fᴴ * F) K * refMass (Fᴴ * F) L) :=
    balanced_operator_polarization _ hF K L hK hL _
  rw [hPolar.1, map_sum]
  refine (acceptedL1_sum_le _).trans ?_
  simp only [map_smul, acceptedL1_smul, norm_zPhase, one_mul]
  calc
    _ ≤ ∑ k, 2 * η * refMass (Fᴴ * F) (M k) := Finset.sum_le_sum fun k _ => hPositive (M k)
    _ = _ := by rw [← Finset.mul_sum, hPolar.2]; ring

/-- The centered error of one preparation cross term follows from the positive-input
estimate for the affected copies. The continuation can include conditioning on public
records, averaging over hidden verifier keys, and discarding private records. -/
theorem acceptedPreparationCross_le {I A B O : Type*} [Fintype I] [DecidableEq I]
    {R : I → Type*} [∀ i, Fintype (R i)] [Fintype A] [Fintype B] [Fintype O]
    [DecidableEq A] [DecidableEq B] (S U : Finset I) (d : ℕ) (hS : S.card ≤ d) (hU : U.card ≤ d)
    (a b : ∀ i, EuclideanSpace ℂ (R i)) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hAgree : ∀ i, i ∉ S ∪ U → a i = b i) (F X : Matrix A A ℂ) (K L : Matrix B A ℂ)
    (target : O → ℂ)
    (T : Matrix (∀ i, R i) (∀ i, R i) ℂ →ₗ[ℂ] (Matrix B B ℂ →ₗ[ℂ] (O → ℂ)))
    (η : ℝ) (hη : 0 ≤ η)
    (hPositive : ∀ u : ∀ i, EuclideanSpace ℂ (R i),
      (∀ i, ‖u i‖ ≤ 1) → (∀ i, i ∉ S ∪ U → u i = a i) → ∀ M,
      acceptedL1 (centerAccepted target (T (copywiseOuterProduct u u) (M * (Fᴴ * X * F) * Mᴴ))) ≤
        2 * η * refMass (Fᴴ * F) M) :
    acceptedL1 (centerAccepted target (T (copywiseOuterProduct a b) (K * (Fᴴ * X * F) * Lᴴ))) ≤
      4 * 16 ^ d * η * Real.sqrt (refMass (Fᴴ * F) K * refMass (Fᴴ * F) L) := by
  let budget := 4 * η * Real.sqrt (refMass (Fᴴ * F) K * refMass (Fᴴ * F) L)
  let P := copywisePolarizedVector (S ∪ U) a b
  obtain ⟨hPolar, hNorm⟩ := copywiseOuterProduct_polarization (S ∪ U) a b ha hb hAgree
  have hEach (zs : (S ∪ U : Finset I) → Fin 4) :
      acceptedL1 (centerAccepted target (T (copywiseOuterProduct (P zs) (P zs))
        (K * (Fᴴ * X * F) * Lᴴ))) ≤ budget :=
    acceptedL1_operatorCross_le F X K L
      ((centerAccepted target).comp (T (copywiseOuterProduct (P zs) (P zs)))) η
      (hPositive (P zs) (hNorm zs) (fun i hi => dif_neg hi))
  rw [hPolar, map_sum, LinearMap.sum_apply, map_sum]
  refine (acceptedL1_sum_le _).trans ?_
  simp only [map_smul, LinearMap.smul_apply, acceptedL1_smul]
  calc
    _ ≤ ∑ zs : (S ∪ U : Finset I) → Fin 4, ‖∏ i, zPhase (zs i)‖ * budget :=
      Finset.sum_le_sum fun zs _ => mul_le_mul_of_nonneg_left (hEach zs) (norm_nonneg _)
    _ ≤ (16 : ℝ) ^ d * budget := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (copywisePolarization_coefficient_bound S U d hS hU)
        (by unfold budget; positivity)
    _ = _ := by unfold budget; ring

/-- The secret average permits different local record alphabets on
different physical rosters. Only the actual polarized factors are used
in the positive estimate, preserving all their dependence on secrets. -/
theorem acceptedPreparationCross_dependentCopies_le {Θ I A B O : Type*} [Fintype I] [DecidableEq I]
    {R : Θ → I → Type*} [∀ θ i, Fintype (R θ i)] [Fintype A] [Fintype B] [Fintype O]
    [DecidableEq A] [DecidableEq B] (S U : Finset I) (d : ℕ) (hS : S.card ≤ d) (hU : U.card ≤ d)
    (a b : ∀ θ : Θ, ∀ i, EuclideanSpace ℂ (R θ i)) (ha : ∀ θ i, ‖a θ i‖ ≤ 1) (hb : ∀ θ i, ‖b θ i‖ ≤ 1)
    (hAgree : ∀ θ i, i ∉ S ∪ U → a θ i = b θ i) (F X : Matrix A A ℂ) (K L : Matrix B A ℂ)
    (target : O → ℂ) (T : ((θ : Θ) → Matrix (∀ i, R θ i) (∀ i, R θ i) ℂ) →ₗ[ℂ] (Matrix B B ℂ →ₗ[ℂ] (O → ℂ)))
    (η : ℝ) (hη : 0 ≤ η)
    (hPositive : ∀ (z : (S ∪ U : Finset I) → Fin 4) M,
      let u (θ : Θ) := copywisePolarizedVector (S ∪ U) (a θ) (b θ) z
      acceptedL1 (centerAccepted target (T (fun θ => copywiseOuterProduct (u θ) (u θ)) (M * (Fᴴ * X * F) * Mᴴ))) ≤
        2 * η * refMass (Fᴴ * F) M) :
    acceptedL1 (centerAccepted target (T (fun θ => copywiseOuterProduct (a θ) (b θ)) (K * (Fᴴ * X * F) * Lᴴ))) ≤
      4 * 16 ^ d * η * Real.sqrt (refMass (Fᴴ * F) K * refMass (Fᴴ * F) L) := by
  let budget := 4 * η * Real.sqrt (refMass (Fᴴ * F) K * refMass (Fᴴ * F) L)
  let P (zs : (S ∪ U : Finset I) → Fin 4) (θ : Θ) := copywisePolarizedVector (S ∪ U) (a θ) (b θ) zs
  have hθ (θ : Θ) := copywiseOuterProduct_polarization (S ∪ U) (a θ) (b θ) (ha θ) (hb θ) (hAgree θ)
  have hPolar : (fun θ => copywiseOuterProduct (a θ) (b θ)) =
      ∑ zs : (S ∪ U : Finset I) → Fin 4, (∏ i, zPhase (zs i)) •
        (fun θ => copywiseOuterProduct (P zs θ) (P zs θ)) := by
    funext θ
    simpa only [Finset.sum_apply, Pi.smul_apply, P] using (hθ θ).1
  have hEach (zs : (S ∪ U : Finset I) → Fin 4) :
      acceptedL1 (centerAccepted target (T (fun θ => copywiseOuterProduct (P zs θ) (P zs θ))
        (K * (Fᴴ * X * F) * Lᴴ))) ≤ budget :=
    acceptedL1_operatorCross_le F X K L
      ((centerAccepted target).comp (T (fun θ => copywiseOuterProduct (P zs θ) (P zs θ)))) η
      (hPositive zs)
  rw [hPolar, map_sum, LinearMap.sum_apply, map_sum]
  refine (acceptedL1_sum_le _).trans ?_
  simp only [map_smul, LinearMap.smul_apply, acceptedL1_smul]
  calc
    _ ≤ ∑ zs : (S ∪ U : Finset I) → Fin 4, ‖∏ i, zPhase (zs i)‖ * budget :=
      Finset.sum_le_sum fun zs _ => mul_le_mul_of_nonneg_left (hEach zs) (norm_nonneg _)
    _ ≤ (16 : ℝ) ^ d * budget := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (copywisePolarization_coefficient_bound S U d hS hU)
        (by unfold budget; positivity)
    _ = _ := by unfold budget; ring

/-- Polarize the secret-dependent copy states before averaging native
histories, using a single phase choice for each affected copy. Every local
state stays bounded separately at each secret, and the ciphertext operators
and their reference masses stay independent of that secret. -/
theorem acceptedPreparationCross_varyingSecrets_le {Θ I A B O : Type*} [Fintype I] [DecidableEq I]
    {R : I → Type*} [∀ i, Fintype (R i)] [Fintype A] [Fintype B] [Fintype O]
    [DecidableEq A] [DecidableEq B] (S U : Finset I) (d : ℕ) (hS : S.card ≤ d) (hU : U.card ≤ d)
    (a b : Θ → ∀ i, EuclideanSpace ℂ (R i)) (ha : ∀ θ i, ‖a θ i‖ ≤ 1) (hb : ∀ θ i, ‖b θ i‖ ≤ 1)
    (hAgree : ∀ θ i, i ∉ S ∪ U → a θ i = b θ i) (F X : Matrix A A ℂ) (K L : Matrix B A ℂ)
    (target : O → ℂ) (T : (Θ → Matrix (∀ i, R i) (∀ i, R i) ℂ) →ₗ[ℂ] (Matrix B B ℂ →ₗ[ℂ] (O → ℂ)))
    (η : ℝ) (hη : 0 ≤ η)
    (hPositive : ∀ u : Θ → ∀ i, EuclideanSpace ℂ (R i),
      (∀ θ i, ‖u θ i‖ ≤ 1) → (∀ θ i, i ∉ S ∪ U → u θ i = a θ i) → ∀ M,
      acceptedL1 (centerAccepted target (T (fun θ => copywiseOuterProduct (u θ) (u θ)) (M * (Fᴴ * X * F) * Mᴴ))) ≤
        2 * η * refMass (Fᴴ * F) M) :
    acceptedL1 (centerAccepted target (T (fun θ => copywiseOuterProduct (a θ) (b θ)) (K * (Fᴴ * X * F) * Lᴴ))) ≤
      4 * 16 ^ d * η * Real.sqrt (refMass (Fᴴ * F) K * refMass (Fᴴ * F) L) := by
  refine acceptedPreparationCross_dependentCopies_le S U d hS hU a b ha hb hAgree F X K L target T η hη ?_
  intro zs
  apply hPositive
  · exact fun θ => (copywiseOuterProduct_polarization (S ∪ U) (a θ) (b θ) (ha θ) (hb θ) (hAgree θ)).2 zs
  · exact fun _ _ hi => dif_neg hi

private theorem sqrt_cross_sum_le {J : Type*} [Fintype J] (a b : J → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) :
    (∑ j, Real.sqrt (a j * b j)) ≤ Real.sqrt (∑ j, a j) * Real.sqrt (∑ j, b j) := by
  simp_rw [Real.sqrt_mul (ha _)]
  exact Real.sum_sqrt_mul_sqrt_le _ ha hb

/-- Sum the centered error budgets of all cross terms, including both off-diagonal
indices and the common Kraus record, as in the Section 13 composition theorem. -/
theorem centeredPreparationExpansion_le {O S I J : Type*}
    [Fintype O] [Fintype S] [Fintype I] [Fintype J]
    (target : O → ℂ) (w : S → ℂ) (Y : S → I → I → J → O → ℂ)
    (mass : S → I → J → ℝ) (hMass : ∀ s i j, 0 ≤ mass s i j)
    (d : ℕ) (η W : ℝ) (hη : 0 ≤ η)
    (hCross : ∀ s i k j,
      acceptedL1 (centerAccepted target (Y s i k j)) ≤
        4 * 16 ^ d * η * Real.sqrt (mass s i j * mass s k j))
    (hW : (∑ s, ‖w s‖ * (∑ i, Real.sqrt (∑ j, mass s i j)) ^ 2) ≤ W) :
    acceptedL1 (centerAccepted target (∑ s, w s • ∑ i, ∑ k, ∑ j, Y s i k j)) ≤
      4 * 16 ^ d * W * η := by
  let budget : ℝ := 4 * 16 ^ d * η
  have hBudget : 0 ≤ budget := by unfold budget; positivity
  have hSector (s : S) :
      acceptedL1 (∑ i, ∑ k, ∑ j, centerAccepted target (Y s i k j)) ≤
        budget * (∑ i, Real.sqrt (∑ j, mass s i j)) ^ 2 := by
    calc
      _ ≤ ∑ i, ∑ k, ∑ j, acceptedL1 (centerAccepted target (Y s i k j)) := by
        refine (acceptedL1_sum_le _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact (acceptedL1_sum_le _).trans (Finset.sum_le_sum fun k _ => acceptedL1_sum_le _)
      _ ≤ budget * (∑ i, Real.sqrt (∑ j, mass s i j)) ^ 2 := by
        let f (i : I) := Real.sqrt (∑ j, mass s i j)
        have hProduct : budget * (∑ i, f i) ^ 2 = ∑ i, ∑ k, budget * (f i * f k) := by
          simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm
        change _ ≤ budget * (∑ i, f i) ^ 2
        rw [hProduct]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        calc
          _ ≤ ∑ j, budget * Real.sqrt (mass s i j * mass s k j) :=
            Finset.sum_le_sum fun j _ => hCross s i k j
          _ ≤ _ := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (sqrt_cross_sum_le _ _ (hMass s i) (hMass s k)) hBudget
  simp only [map_sum, map_smul]
  refine (acceptedL1_sum_le _).trans ?_
  simp only [acceptedL1_smul]
  calc
    _ ≤ ∑ s, ‖w s‖ * (budget * (∑ i, Real.sqrt (∑ j, mass s i j)) ^ 2) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hSector s) (norm_nonneg _)
    _ = budget * ∑ s, ‖w s‖ * (∑ i, Real.sqrt (∑ j, mass s i j)) ^ 2 := by
      simp only [Finset.mul_sum, mul_left_comm budget]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hW hBudget).trans_eq (by unfold budget; ring)

end QSampVerif
