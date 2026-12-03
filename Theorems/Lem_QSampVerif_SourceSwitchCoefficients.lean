import Theorems.Lem_QSampVerif_NativeSourceWindowSwitch

set_option autoImplicit false
set_option maxRecDepth 5100
set_option maxHeartbeats 760000

namespace QSampVerif

open scoped Classical

/-- Independent choices at the remaining selected sites multiply their
absolute weights. The supplied bound applies to each unweighted term. -/
theorem sourceMultilinearFamily_abs_le {I T : Type*} [DecidableEq I] [Fintype T]
    {X : I → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    (F : MultilinearMap ℝ X ℝ) (A : Finset I) (outside : ∀ i, X i)
    (coeff : I → T → ℝ) (term : ∀ i, T → X i) (bound C : ℝ)
    (hBound : 0 ≤ bound) (hWeight : ∀ i ∈ A, ∑ f, |coeff i f| ≤ C)
    (hTerm : ∀ mode : ↥A → T, |F (fun i => if h : i ∈ A then term i (mode ⟨i,h⟩) else outside i)| ≤ bound) :
    |F (fun i => if i ∈ A then ∑ f, coeff i f • term i f else outside i)| ≤ C ^ A.card * bound := by
  let F' := F.domDomRestrict (fun i => i ∈ A) (fun i => outside i.val)
  change |F' (fun i => ∑ f, coeff i.val f • term i.val f)| ≤ _
  rw [F'.map_sum]
  calc
    _ ≤ ∑ mode : ↥A → T, |F' (fun i => coeff i.val (mode i) • term i.val (mode i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ mode : ↥A → T, (∏ i : ↥A, |coeff i.val (mode i)|) * bound := by
      apply Finset.sum_le_sum
      intro mode _
      rw [F'.map_smul_univ]
      simp only [smul_eq_mul, abs_mul, Finset.abs_prod]
      exact mul_le_mul_of_nonneg_left (hTerm mode) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    _ = (∏ i : ↥A, ∑ f, |coeff i.val f|) * bound := by
      rw [← Finset.sum_mul, Fintype.prod_sum]
    _ ≤ C ^ A.card * bound := by
      apply mul_le_mul_of_nonneg_right _ hBound
      calc
        _ ≤ ∏ _ : ↥A, C := Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (fun i _ => hWeight i.val i.property)
        _ = _ := by simp

/-- The cost of the low switch counted by selected positions. Cutting
before `d` excludes the cardinality-`d` stopped terms. -/
theorem sourceSwitchBudget_low (K d : ℕ) (hd : d ≤ K+1) (base η : ℝ) :
    (∑ A ∈ (Finset.univ : Finset (Fin K)).powerset.filter (fun A => A.card < d),
      ∑ _ ∈ A, base^(A.card-1) * η) =
      ∑ j ∈ Finset.range d, (K.choose j : ℝ) * (j : ℝ) * base^(j-1) * η := by
  rw [Finset.sum_filter, Finset.sum_powerset]
  have hSum (j : ℕ) : (∑ A ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
      if A.card < d then ∑ _ ∈ A, base^(A.card-1) * η else 0) =
      if j < d then (K.choose j : ℝ) * (j : ℝ) * base^(j-1) * η else 0 := by
    calc
      _ = ∑ _ ∈ (Finset.univ : Finset (Fin K)).powersetCard j,
          if j < d then (j : ℝ) * base^(j-1) * η else 0 := by
        apply Finset.sum_congr rfl
        intro A hA
        have hc := (Finset.mem_powersetCard.mp hA).2
        simp only [Finset.sum_const, nsmul_eq_mul, hc]
        split <;> ring
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        split <;> ring
  simp only [Finset.card_univ,Fintype.card_fin,hSum]
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- At the cutoff the selected positions have exactly `d` elements. -/
theorem sourceSwitchBudget_high (K d : ℕ) (base η : ℝ) :
    (∑ A ∈ (Finset.univ : Finset (Fin K)).powersetCard d, ∑ _ ∈ A, base^(A.card-1) * η) =
      (K.choose d : ℝ) * (d : ℝ) * base^(d-1) * η := by
  rw [show (∑ A ∈ (Finset.univ : Finset (Fin K)).powersetCard d, ∑ _ ∈ A, base^(A.card-1) * η) =
      ∑ A ∈ (Finset.univ : Finset (Fin K)).powersetCard d, (A.card : ℝ) * base^(A.card-1) * η by
    simp only [Finset.sum_const,nsmul_eq_mul,mul_assoc]]
  let f (j : ℕ) : ℝ := (j : ℝ) * base^(j-1) * η
  change (∑ A ∈ (Finset.univ : Finset (Fin K)).powersetCard d, f A.card) = _
  rw [Finset.sum_powersetCard,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  dsimp only [f]
  ring

private noncomputable def sourceHybridCoefficient (early : Bool) : Bool ⊕ SourceDefectFamily → ℝ
  | .inl real => if early then if real then 1 else -1 else 0
  | .inr family => if early then 0 else sourceDefectCoefficient family

private def sourceHybridTerm {X : Type*} (real ideal : X) (family : SourceDefectFamily → X) :
    Bool ⊕ SourceDefectFamily → X :=
  Sum.elim (fun b => if b then real else ideal) family

/-- At the challenged site the hybrid uses the residual. Earlier
selected sites expand into real or ideal calls, and later selected
sites expand into switched families. This is the coefficient budget
for the exact single-residual context. -/
theorem sourceSelectedResidual_abs_le {K : ℕ} {X : Fin K → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    (F : MultilinearMap ℝ X ℝ) (A : Finset (Fin K)) (i : Fin K) (hi : i ∈ A)
    (real ideal outside : ∀ j, X j) (family : ∀ j, SourceDefectFamily → X j)
    (residual : X i) (bound : ℝ) (hBound : 0 ≤ bound)
    (hTerm : ∀ mode : ↥(A.erase i) → Bool ⊕ SourceDefectFamily,
      |F (fun j => if h : j ∈ A.erase i then Sum.elim (fun b => if b then real j else ideal j) (family j) (mode ⟨j,h⟩)
        else Function.update outside i residual j)| ≤ bound) :
    let exactCall (j : Fin K) := real j - ideal j
    let switched (j : Fin K) := ∑ f : SourceDefectFamily, sourceDefectCoefficient f • family j f
    |F (Function.update (sourceSwitchPrefix (A.piecewise exactCall outside) (A.piecewise switched outside) i.val)
        i residual)| ≤ (63 : ℝ)^(A.card-1) * bound := by
  intro exactCall switched
  let coeff (j : Fin K) := sourceHybridCoefficient (decide (j.val < i.val))
  let term (j : Fin K) := sourceHybridTerm (real j) (ideal j) (family j)
  have hSum (j : Fin K) : (∑ f, coeff j f • term j f) = sourceSwitchPrefix exactCall switched i.val j := by
    by_cases h : j < i
    · simp [coeff,term,sourceHybridCoefficient,sourceHybridTerm,Fintype.sum_sum_type,
        sourceSwitchPrefix,exactCall,switched,h,sub_eq_add_neg]
    · simp [coeff,term,sourceHybridCoefficient,sourceHybridTerm,Fintype.sum_sum_type,
        sourceSwitchPrefix,exactCall,switched,h]
  have hWeight (j : Fin K) : (∑ f, |coeff j f|) ≤ 63 := by
    by_cases h : j < i
    all_goals norm_num [coeff,sourceHybridCoefficient,Fintype.sum_sum_type,Fintype.sum_bool,← Fin.lt_def,h,sourceDefectCoefficient_sum_abs]
  have hInput : Function.update (sourceSwitchPrefix (A.piecewise exactCall outside) (A.piecewise switched outside) i.val)
      i residual = fun j => if j ∈ A.erase i then ∑ f, coeff j f • term j f else Function.update outside i residual j := by
    funext j
    by_cases hj : j ∈ A.erase i
    · obtain ⟨hne, hA⟩ := Finset.mem_erase.mp hj
      rw [Function.update_of_ne hne, if_pos hj, hSum]
      simp only [sourceSwitchPrefix, Finset.piecewise_eq_of_mem _ _ _ hA]
    · by_cases hne : j = i
      · subst j
        simp
      · have hA : j ∉ A := fun h => hj (Finset.mem_erase.mpr ⟨hne,h⟩)
        rw [if_neg hj, Function.update_of_ne hne, Function.update_of_ne hne]
        simp [sourceSwitchPrefix,Finset.piecewise_eq_of_notMem _ _ _ hA]
  rw [hInput, ← Finset.card_erase_of_mem hi]
  exact sourceMultilinearFamily_abs_le F (A.erase i) (Function.update outside i residual) coeff term bound 63 hBound
    (fun j _ => hWeight j) hTerm

end QSampVerif
