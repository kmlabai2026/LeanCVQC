import Solutions.Sol_QSampVerif_lemma_13_11
import Theorems.Lem_QSampVerif_NativeSourceOriginalWindows

set_option autoImplicit false
set_option maxRecDepth 4900
set_option maxHeartbeats 850000

namespace QSampVerif

open scoped Matrix BigOperators

/-- The physical branch used to test two common-environment operators. -/
noncomputable def sourcePolarizedBranch {A B : Type*} (K L : Matrix B A ℂ) (z : Fin 4) : Matrix B A ℂ :=
  (2⁻¹ : ℂ) • (K + zPhase z • L)

/-- A bilinear source switch is the exact phase-weighted sum of the
sixteen tests with equal prefix branches and equal suffix branches. -/
theorem sourcePhysicalSwitch_polarization {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (ξ : Matrix A A ℂ) (M : Matrix D D ℂ) (K L : Matrix B A ℂ) (U V : Matrix D C ℂ)
    (switch : Matrix B B ℂ →ₗ[ℂ] Matrix C C ℂ) :
    let p (z w : Fin 4) := (M * (sourcePolarizedBranch U V w *
      switch (sourcePolarizedBranch K L z * ξ * (sourcePolarizedBranch K L z)ᴴ) *
        (sourcePolarizedBranch U V w)ᴴ)).trace
    (M * (U * switch (K * ξ * Lᴴ) * Vᴴ)).trace = ∑ z : Fin 4, ∑ w : Fin 4, (zPhase z * zPhase w) * p z w := by
  intro p
  let X (z : Fin 4) := sourcePolarizedBranch K L z * ξ * (sourcePolarizedBranch K L z)ᴴ
  have hInput : K * ξ * Lᴴ = ∑ z : Fin 4, zPhase z • X z := operator_polarization K L ξ
  rw [hInput]
  simp only [map_sum,map_smul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro z _
  have hOutput : U * switch (X z) * Vᴴ = ∑ w : Fin 4, zPhase w •
      (sourcePolarizedBranch U V w * switch (X z) * (sourcePolarizedBranch U V w)ᴴ) :=
    operator_polarization U V (switch (X z))
  rw [hOutput]
  simp only [Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  change zPhase z * (zPhase w * p z w) = (zPhase z * zPhase w) * p z w
  rw [mul_assoc]

/-- A physical one-call bound of twenty times the encryption advantage
contributes at most 320 times that advantage to a bilinear switch. -/
theorem sourcePhysicalSwitch_norm_le {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (ξ : Matrix A A ℂ) (M : Matrix D D ℂ) (K L : Matrix B A ℂ) (U V : Matrix D C ℂ)
    (switch : Matrix B B ℂ →ₗ[ℂ] Matrix C C ℂ) (η : ℝ)
    (hTest : ∀ z w : Fin 4, ‖(M * (sourcePolarizedBranch U V w *
      switch (sourcePolarizedBranch K L z * ξ * (sourcePolarizedBranch K L z)ᴴ) *
        (sourcePolarizedBranch U V w)ᴴ)).trace‖ ≤ 20*η) :
    ‖(M * (U * switch (K * ξ * Lᴴ) * Vᴴ)).trace‖ ≤ 320*η := by
  rw [sourcePhysicalSwitch_polarization]
  calc
    _ ≤ ∑ z : Fin 4, ‖∑ w : Fin 4, (zPhase z * zPhase w) * _‖ := norm_sum_le _ _
    _ ≤ ∑ z : Fin 4, ∑ w : Fin 4, ‖(zPhase z * zPhase w) * _‖ :=
      Finset.sum_le_sum fun z _ => norm_sum_le _ _
    _ ≤ ∑ _ : Fin 4, ∑ _ : Fin 4, 20*η := by
      simp only [norm_mul,norm_zPhase,one_mul]
      exact Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => hTest z w
    _ = _ := by simp; ring

/-- The hybrid at a cut uses the exact calls on earlier coordinates
and the switched calls on those still to come. -/
def sourceSwitchPrefix {K : ℕ} {X : Fin K → Type*} (exactCall switched : ∀ i, X i)
    (cut : ℕ) (i : Fin K) : X i :=
  if i.val < cut then exactCall i else switched i

/-- Replacing a complete chronological family telescopes into single
local differences with the same fixed terminal observable. -/
theorem sourceSwitch_telescoping {K : ℕ} {X : Fin K → Type*} {Y : Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)] [AddCommGroup Y] [Module ℝ Y]
    (F : MultilinearMap ℝ X Y) (exactCall switched : ∀ i, X i) :
    F exactCall - F switched = ∑ i : Fin K,
      F (Function.update (sourceSwitchPrefix exactCall switched i.val) i (exactCall i - switched i)) := by
  let A := sourceSwitchPrefix exactCall switched
  have hLeft : A K = exactCall := funext fun i => if_pos i.isLt
  have hRight : A 0 = switched := funext fun i => if_neg (Nat.not_lt_zero _)
  have hUpdate (i : Fin K) : A (i.val+1) = Function.update (A i.val) i (exactCall i) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [A,sourceSwitchPrefix]
    · rw [Function.update_of_ne h]
      have hj : j.val < i.val+1 ↔ j.val < i.val := by
        have hValue := Fin.val_ne_of_ne h
        omega
      simp only [A,sourceSwitchPrefix,hj]
  have hSame (i : Fin K) : Function.update (A i.val) i (switched i) = A i.val := by
    apply Function.update_eq_self_iff.mpr
    exact (if_neg (Nat.lt_irrefl _)).symm
  have hStep (i : Fin K) :
      F (Function.update (A i.val) i (exactCall i - switched i)) = F (A (i.val+1)) - F (A i.val) := by
    rw [F.map_update_sub,← hUpdate,hSame]
  change F exactCall - F switched = ∑ i : Fin K,
    F (Function.update (A i.val) i (exactCall i - switched i))
  simp only [hStep]
  rw [← hLeft,← hRight]
  let f (j : ℕ) := F (A j)
  exact ((Finset.sum_range_sub f K).symm.trans (Fin.sum_univ_eq_sum_range (fun j => f (j+1)-f j) K).symm)

/-- A fixed subset changes only its designated operations. The same
outside calls and terminal filter are used throughout the replacements. -/
theorem sourceSelectedSwitch_abs_le {K : ℕ} {X : Fin K → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    (F : MultilinearMap ℝ X ℝ) (A : Finset (Fin K))
    (exactCall switched outside : ∀ i, X i) (cost : Fin K → ℝ)
    (hLocal : ∀ i ∈ A,
      |F (Function.update
        (sourceSwitchPrefix (A.piecewise exactCall outside) (A.piecewise switched outside) i.val)
        i (exactCall i - switched i))| ≤ cost i) :
    |F (A.piecewise exactCall outside) - F (A.piecewise switched outside)| ≤ ∑ i ∈ A, cost i := by
  classical
  rw [sourceSwitch_telescoping]
  let term (i : Fin K) := F (Function.update
    (sourceSwitchPrefix (A.piecewise exactCall outside) (A.piecewise switched outside) i.val) i
    (A.piecewise exactCall outside i - A.piecewise switched outside i))
  change |∑ i,term i| ≤ _
  have hZero (i : Fin K) (hi : i ∉ A) : term i = 0 := by
    apply MultilinearMap.map_coord_zero _ i
    simp [Finset.piecewise_eq_of_notMem, hi]
  rw [← Finset.sum_subset (Finset.subset_univ A) (fun i _ hi => hZero i hi)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => by
    simpa only [term,Finset.piecewise_eq_of_mem _ _ _ hi] using hLocal i hi)

/-- Sum the local estimates over the selected subsets, including a stopped
expansion where a subset determines which outside calls are real. -/
theorem sourceWindowSwitch_abs_le {K : ℕ} {X : Fin K → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℝ (X i)]
    (subsets : Finset (Finset (Fin K))) (F : Finset (Fin K) → MultilinearMap ℝ X ℝ)
    (exactCall switched : ∀ i, X i) (outside : Finset (Fin K) → ∀ i, X i)
    (cost : Finset (Fin K) → Fin K → ℝ)
    (hLocal : ∀ A ∈ subsets, ∀ i ∈ A,
      |F A (Function.update
        (sourceSwitchPrefix (A.piecewise exactCall (outside A)) (A.piecewise switched (outside A)) i.val)
        i (exactCall i - switched i))| ≤ cost A i) :
    |∑ A ∈ subsets, (F A (A.piecewise exactCall (outside A)) - F A (A.piecewise switched (outside A)))| ≤
      ∑ A ∈ subsets, ∑ i ∈ A, cost A i := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun A hA => sourceSelectedSwitch_abs_le (F A) A exactCall switched (outside A) (cost A) (hLocal A hA)

end QSampVerif
