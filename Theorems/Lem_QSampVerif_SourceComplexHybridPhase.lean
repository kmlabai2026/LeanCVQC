import Theorems.Lem_QSampVerif_NativeSourceComplexTimeline
import Theorems.Lem_QSampVerif_SourceSwitchCoefficients

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7500

namespace QSampVerif

open scoped Classical

private theorem sourceComplexMultilinearFamily_norm_le {I T : Type*} [DecidableEq I] [Fintype T]
    {X : I → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)]
    (F : MultilinearMap ℂ X ℂ) (A : Finset I) (outside : ∀ i, X i)
    (coeff : I → T → ℂ) (term : ∀ i, T → X i) (bound C : ℝ)
    (hBound : 0 ≤ bound) (hWeight : ∀ i ∈ A, ∑ f, ‖coeff i f‖ ≤ C)
    (hTerm : ∀ mode : ↥A → T, ‖F (fun i => if h : i ∈ A then term i (mode ⟨i,h⟩) else outside i)‖ ≤ bound) :
    ‖F (fun i => if i ∈ A then ∑ f, coeff i f • term i f else outside i)‖ ≤ C ^ A.card * bound := by
  let F' := F.domDomRestrict (fun i => i ∈ A) (fun i => outside i.val)
  change ‖F' (fun i => ∑ f, coeff i.val f • term i.val f)‖ ≤ _
  rw [F'.map_sum]
  calc
    _ ≤ ∑ mode : ↥A → T, ‖F' (fun i => coeff i.val (mode i) • term i.val (mode i))‖ := norm_sum_le _ _
    _ ≤ ∑ mode : ↥A → T, (∏ i : ↥A, ‖coeff i.val (mode i)‖) * bound := by
      apply Finset.sum_le_sum
      intro mode _
      rw [F'.map_smul_univ]
      simp only [smul_eq_mul,norm_mul,norm_prod]
      exact mul_le_mul_of_nonneg_left (hTerm mode) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = (∏ i : ↥A, ∑ f, ‖coeff i.val f‖) * bound := by
      rw [← Finset.sum_mul,Fintype.prod_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hBound
      calc
        _ ≤ ∏ _ : ↥A, C := Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (fun i _ => hWeight i.val i.property)
        _ = _ := by simp

/-- At a nonchallenged location, choose a real or ideal call, or a
specified native defect family and its physical phase. -/
abbrev SourcePhysicalPhaseMode := Bool ⊕ (SourceDefectFamily × Fin 4)

private noncomputable def sourceHybridPhaseCoefficient (early : Bool) : SourcePhysicalPhaseMode → ℂ
  | .inl real => if early then if real then 1 else -1 else 0
  | .inr (family,z) => if early then 0 else (sourceDefectCoefficient family : ℂ) * zPhase z

def sourceHybridPhaseTerm {X : Type*} (real ideal : X) (phase : SourceDefectFamily → Fin 4 → X) :
    SourcePhysicalPhaseMode → X := Sum.elim (fun b => if b then real else ideal) (fun p => phase p.1 p.2)

private theorem sourceHybridPhaseWeight (early : Bool) :
    (∑ f : SourcePhysicalPhaseMode, ‖sourceHybridPhaseCoefficient early f‖) ≤ 252 := by
  cases early
  · rw [Fintype.sum_sum_type]
    simp only [sourceHybridPhaseCoefficient,Bool.false_eq_true,if_false,norm_zero,Finset.sum_const_zero,zero_add]
    change (∑ p : SourceDefectFamily × Fin 4, ‖(sourceDefectCoefficient p.1 : ℂ)*zPhase p.2‖) ≤ 252
    rw [Fintype.sum_prod_type]
    simp only [norm_mul,Complex.norm_real,norm_zPhase,mul_one,Real.norm_eq_abs,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← Finset.mul_sum,sourceDefectCoefficient_sum_abs]
    norm_num
  · simp only [Fintype.sum_sum_type,sourceHybridPhaseCoefficient,norm_zero,Finset.sum_const_zero,add_zero,
      Fintype.sum_bool,Bool.false_eq_true,if_false,if_true,norm_neg,norm_one]
    norm_num

/-- A selected residual in the exact stopped hybrid can be bounded by
the uniform gap of its physical local-phase comparisons. The weight
depends only on the selected sites and the fixed family coefficients. -/
theorem sourceSelectedResidual_localPhases_norm_le {K : ℕ} {X : Fin K → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)]
    (F : MultilinearMap ℂ X ℂ) (A : Finset (Fin K)) (i : Fin K) (hi : i ∈ A)
    (real ideal outside : ∀ j, X j) (phase : ∀ j, SourceDefectFamily → Fin 4 → X j)
    (residual : X i) (bound : ℝ) (hBound : 0 ≤ bound)
    (hTerm : ∀ mode : ↥(A.erase i) → SourcePhysicalPhaseMode,
      ‖F (fun j => if h : j ∈ A.erase i then sourceHybridPhaseTerm (real j) (ideal j) (phase j) (mode ⟨j,h⟩)
        else Function.update outside i residual j)‖ ≤ bound) :
    let exactCall (j : Fin K) := real j - ideal j
    let switched (j : Fin K) := ∑ f : SourceDefectFamily,
      (sourceDefectCoefficient f : ℂ) • ∑ z : Fin 4, zPhase z • phase j f z
    ‖F (Function.update (sourceSwitchPrefix (A.piecewise exactCall outside) (A.piecewise switched outside) i.val)
        i residual)‖ ≤ (252 : ℝ)^(A.card-1)*bound := by
  intro exactCall switched
  let coeff (j : Fin K) := sourceHybridPhaseCoefficient (decide (j.val < i.val))
  let term (j : Fin K) := sourceHybridPhaseTerm (real j) (ideal j) (phase j)
  have hSum (j : Fin K) : (∑ f, coeff j f • term j f) = sourceSwitchPrefix exactCall switched i.val j := by
    by_cases h : j < i
    · simp [coeff,term,sourceHybridPhaseCoefficient,sourceHybridPhaseTerm,Fintype.sum_sum_type,
        sourceSwitchPrefix,exactCall,h,sub_eq_add_neg]
    · simp [coeff,term,sourceHybridPhaseCoefficient,sourceHybridPhaseTerm,Fintype.sum_sum_type,Fintype.sum_prod_type,
        sourceSwitchPrefix,switched,h,Finset.smul_sum,smul_smul]
  have hInput : Function.update (sourceSwitchPrefix (A.piecewise exactCall outside) (A.piecewise switched outside) i.val)
      i residual = fun j => if j ∈ A.erase i then ∑ f, coeff j f • term j f else Function.update outside i residual j := by
    funext j
    by_cases hj : j ∈ A.erase i
    · obtain ⟨hne, hA⟩ := Finset.mem_erase.mp hj
      rw [Function.update_of_ne hne,if_pos hj,hSum]
      simp only [sourceSwitchPrefix,Finset.piecewise_eq_of_mem _ _ _ hA]
    · by_cases hne : j = i
      · subst j
        simp
      · have hA : j ∉ A := fun h => hj (Finset.mem_erase.mpr ⟨hne,h⟩)
        rw [if_neg hj, Function.update_of_ne hne, Function.update_of_ne hne]
        simp [sourceSwitchPrefix,Finset.piecewise_eq_of_notMem _ _ _ hA]
  rw [hInput,← Finset.card_erase_of_mem hi]
  exact sourceComplexMultilinearFamily_norm_le F (A.erase i) (Function.update outside i residual) coeff term bound 252 hBound
    (fun j _ => sourceHybridPhaseWeight _) hTerm

end QSampVerif
