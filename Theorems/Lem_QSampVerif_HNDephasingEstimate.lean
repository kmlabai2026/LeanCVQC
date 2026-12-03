import Theorems.Lem_QSampVerif_CircuitApproximation

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private theorem bornWeight_abs_sub_le {A : Type*} [Fintype A] (u v : A → ℂ)
    (K D : ℝ) (_hK : 0 ≤ K) (hu : bornWeight u ≤ K) (hv : bornWeight v ≤ K)
    (hD : bornWeight (u - v) ≤ D) :
    |bornWeight u - bornWeight v| ≤ (2 * Real.sqrt K) * Real.sqrt D := by
  let d (i : A) : ℝ := ‖u i - v i‖
  let m (i : A) : ℝ := ‖u i‖ + ‖v i‖
  have hPoint (i : A) : |‖u i‖ ^ 2 - ‖v i‖ ^ 2| ≤ d i * m i := by
    rw [show ‖u i‖ ^ 2 - ‖v i‖ ^ 2 = (‖u i‖ - ‖v i‖) * m i by dsimp [m]; ring,
      abs_mul, abs_of_nonneg (by dsimp [m]; positivity : 0 ≤ m i)]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le (u i) (v i)) (by dsimp [m]; positivity)
  have hM : ∑ i, m i ^ 2 ≤ 4 * K := by
    calc
      _ ≤ ∑ i, (2 * ‖u i‖ ^ 2 + 2 * ‖v i‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        dsimp [m]
        nlinarith [sq_nonneg (‖u i‖ - ‖v i‖)]
      _ = 2 * bornWeight u + 2 * bornWeight v := by simp only [bornWeight, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by linarith
  have hRoot : Real.sqrt (4 * K) = 2 * Real.sqrt K := by
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), show Real.sqrt 4 = 2 by norm_num]
  have hS : ∑ i, d i ^ 2 ≤ D := hD
  change |(∑ i, ‖u i‖ ^ 2) - (∑ i, ‖v i‖ ^ 2)| ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |‖u i‖ ^ 2 - ‖v i‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, d i * m i := Finset.sum_le_sum fun i _ => hPoint i
    _ ≤ Real.sqrt (∑ i, d i ^ 2) * Real.sqrt (∑ i, m i ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ d m
    _ ≤ Real.sqrt D * Real.sqrt (4 * K) := by gcongr
    _ = _ := by rw [hRoot, mul_comm]

/-- Total Born mass of an ensemble retaining all of its classical records. -/
noncomputable def dephasingEnsembleWeight {R A : Type*} [Fintype R] [Fintype A] (φ : R → A → ℂ) : ℝ :=
  ∑ r, bornWeight (φ r)

private theorem dephasingEnsembleWeight_abs_sub_le {R A : Type*} [Fintype R] [Fintype A]
    (u v : R → A → ℂ) (K D : ℝ) (hK : 0 ≤ K)
    (hu : dephasingEnsembleWeight u ≤ K) (hv : dephasingEnsembleWeight v ≤ K)
    (hD : dephasingEnsembleWeight (fun r => u r - v r) ≤ D) :
    |dephasingEnsembleWeight u - dephasingEnsembleWeight v| ≤ 2 * Real.sqrt K * Real.sqrt D := by
  have h := bornWeight_abs_sub_le (fun p : R × A => u p.1 p.2) (fun p : R × A => v p.1 p.2) K D hK
  simp only [bornWeight, Fintype.sum_prod_type, Pi.sub_apply] at h
  exact h hu hv hD

private theorem detectorLipschitz {R A C : Type*} [Fintype R] [Fintype A] [Fintype C]
    (M : (A → ℂ) →ₗ[ℂ] (C → ℂ)) (hM : ∀ u, bornWeight (M u) ≤ bornWeight u)
    (u v : R → A → ℂ) (K D : ℝ) (hK : 0 ≤ K)
    (hu : dephasingEnsembleWeight u ≤ K) (hv : dephasingEnsembleWeight v ≤ K)
    (hD : dephasingEnsembleWeight (fun r => u r - v r) ≤ D) :
    |dephasingEnsembleWeight (fun r => M (u r)) - dephasingEnsembleWeight (fun r => M (v r))| ≤
      2 * Real.sqrt K * Real.sqrt D := by
  have hWeight (w : R → A → ℂ) : dephasingEnsembleWeight (fun r => M (w r)) ≤ dephasingEnsembleWeight w :=
    Finset.sum_le_sum fun r _ => hM (w r)
  apply dephasingEnsembleWeight_abs_sub_le _ _ K D hK ((hWeight u).trans hu) ((hWeight v).trans hv)
  simp only [← map_sub]
  exact (hWeight _).trans hD

private theorem detector_unit_phase {R A C : Type*} [Fintype R] [Fintype C]
    (M : (A → ℂ) →ₗ[ℂ] (C → ℂ)) (u : R → A → ℂ) (c : ℂ) (hc : ‖c‖ = 1) :
    dephasingEnsembleWeight (fun r => M (c • u r)) = dephasingEnsembleWeight (fun r => M (u r)) := by
  simp only [dephasingEnsembleWeight, bornWeight, map_smul, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]

/-- The three source consistency insertions and three representation
intertwining estimates bound detection of the flag reflection. The POVM
is represented by its acceptance amplitude contraction. -/
theorem flag_dephasing_six_steps {R A H C : Type*}
    [Fintype R] [Fintype A] [Fintype H] [Fintype C]
    (φ : R → A → ℂ) (V : (A → ℂ) →ₗ[ℂ] (H → ℂ))
    (U : Fin 3 → (A → ℂ) →ₗ[ℂ] (A → ℂ))
    (P : Fin 3 → (H → ℂ) →ₗ[ℂ] (H → ℂ))
    (F : (H → ℂ) →ₗ[ℂ] (H → ℂ)) (M : (H → ℂ) →ₗ[ℂ] (C → ℂ))
    (hV : ∀ u, bornWeight (V u) = bornWeight u)
    (hU : ∀ i u, bornWeight (U i u) = bornWeight u)
    (hP : ∀ i u, bornWeight (P i u) = bornWeight u)
    (hF : ∀ u, bornWeight (F u) = bornWeight u)
    (hM : ∀ u, bornWeight (M u) ≤ bornWeight u)
    (c : ℂ) (hc : ‖c‖ = 1) (hProduct : ∀ u, F (P 0 (P 1 u)) = c • P 2 u)
    (ε : Fin 3 → ℝ) (δ : Fin 3 → ℝ)
    (hDefect : ∀ i, dephasingEnsembleWeight
      (fun r => V (U i (φ r)) - P i (V (φ r))) ≤ δ i)
    (hX : |dephasingEnsembleWeight (fun r => M (F (V (φ r)))) -
      dephasingEnsembleWeight (fun r => M (F (V (U 0 (φ r)))))| ≤ ε 0)
    (hZ : |dephasingEnsembleWeight (fun r => M (F (P 0 (V (φ r))))) -
      dephasingEnsembleWeight (fun r => M (F (P 0 (V (U 1 (φ r))))))| ≤ ε 1)
    (hY : |dephasingEnsembleWeight (fun r => M (V (U 2 (φ r)))) -
      dephasingEnsembleWeight (fun r => M (V (φ r)))| ≤ ε 2) :
    |dephasingEnsembleWeight (fun r => M (F (V (φ r)))) -
      dephasingEnsembleWeight (fun r => M (V (φ r)))| ≤
      ∑ i, (ε i + 2 * Real.sqrt (dephasingEnsembleWeight φ) * Real.sqrt (δ i)) := by
  let K := dephasingEnsembleWeight φ
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let C₀ := M.comp F
  let C₁ := C₀.comp (P 0)
  have hC₀ (u) : bornWeight (C₀ u) ≤ bornWeight u := by simpa [C₀, hF] using hM (F u)
  have hC₁ (u) : bornWeight (C₁ u) ≤ bornWeight u := by simpa [C₁, hP] using hC₀ (P 0 u)
  have hReplace (i : Fin 3) (T : (H → ℂ) →ₗ[ℂ] (C → ℂ))
      (hT : ∀ u, bornWeight (T u) ≤ bornWeight u) :
      |dephasingEnsembleWeight (fun r => T (V (U i (φ r)))) -
        dephasingEnsembleWeight (fun r => T (P i (V (φ r))))| ≤
        2 * Real.sqrt K * Real.sqrt (δ i) := by
    apply detectorLipschitz T hT _ _ K (δ i) hK _ _ (hDefect i)
    · simp only [K, dephasingEnsembleWeight, hV, hU, le_rfl]
    · simp only [K, dephasingEnsembleWeight, hP, hV, le_rfl]
  have h₁ := hReplace 0 C₀ hC₀
  have h₃ := hReplace 1 C₁ hC₁
  have h₄ := hReplace 2 M hM
  simp only [C₀, C₁, LinearMap.comp_apply] at h₁ h₃
  rw [abs_sub_comm] at h₄
  have hPha : dephasingEnsembleWeight (fun r => M (F (P 0 (P 1 (V (φ r)))))) =
      dephasingEnsembleWeight (fun r => M (P 2 (V (φ r)))) := by
    simp only [hProduct]
    exact detector_unit_phase M _ c hc
  rw [← hPha] at h₄
  rw [Fin.sum_univ_three]
  apply abs_le.mpr
  have hX' := abs_le.mp hX
  have hZ' := abs_le.mp hZ
  have hY' := abs_le.mp hY
  have h₁' := abs_le.mp h₁
  have h₃' := abs_le.mp h₃
  have h₄' := abs_le.mp h₄
  dsimp only [K] at h₁' h₃' h₄'
  constructor <;> linarith only [hX'.1, hX'.2, hZ'.1, hZ'.2, hY'.1, hY'.2,
    h₁'.1, h₁'.2, h₃'.1, h₃'.2, h₄'.1, h₄'.2]

/-- Transporting both acceptance experiments to the matching question
allows insertion of the reflected observable despite arbitrary retained reports. -/
theorem detector_insert_via_matched_question {R A C : Type*} [Fintype R] [Fintype A] [Fintype C]
    (target matched : R → A → ℂ) (U : (A → ℂ) →ₗ[ℂ] (A → ℂ)) (M : (A → ℂ) →ₗ[ℂ] (C → ℂ))
    (sign : R → ℂ) (hSign : ∀ r, ‖sign r‖ = 1) (hU : ∀ u, bornWeight (U u) = bornWeight u)
    (hM : ∀ u, bornWeight (M u) ≤ bornWeight u)
    (hTotal : dephasingEnsembleWeight matched ≤ 1) (δ η : ℝ)
    (hDefect : dephasingEnsembleWeight (fun r => U (matched r) - sign r • matched r) ≤ 4 * δ)
    (hHide : |dephasingEnsembleWeight (fun r => M (target r)) -
      dephasingEnsembleWeight (fun r => M (matched r))| ≤ η)
    (hHideU : |dephasingEnsembleWeight (fun r => M (U (target r))) -
      dephasingEnsembleWeight (fun r => M (U (matched r)))| ≤ η) :
    |dephasingEnsembleWeight (fun r => M (target r)) -
      dephasingEnsembleWeight (fun r => M (U (target r)))| ≤ 4 * Real.sqrt δ + 2 * η := by
  have hu : dephasingEnsembleWeight (fun r => U (matched r)) ≤ 1 := by
    simpa only [dephasingEnsembleWeight, hU] using hTotal
  have hv : dephasingEnsembleWeight (fun r => sign r • matched r) ≤ 1 := by
    simpa only [dephasingEnsembleWeight, bornWeight, Pi.smul_apply, smul_eq_mul, norm_mul, hSign, one_mul] using hTotal
  have hL := detectorLipschitz M hM _ _ 1 (4 * δ) (by norm_num) hu hv hDefect
  have hPhase :
      dephasingEnsembleWeight (fun r => M (sign r • matched r)) =
      dephasingEnsembleWeight (fun r => M (matched r)) := by
    simp only [dephasingEnsembleWeight, bornWeight, map_smul, Pi.smul_apply, smul_eq_mul, norm_mul, hSign, one_mul]
  rw [hPhase, Real.sqrt_one, mul_one, Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)),
    show Real.sqrt 4 = 2 by norm_num] at hL
  have h₀ := abs_le.mp hHide
  have h₁ := abs_le.mp hHideU
  have h₂ := abs_le.mp hL
  apply abs_le.mpr
  constructor <;> linarith only [h₀.1, h₀.2, h₁.1, h₁.2, h₂.1, h₂.2]

end QSampVerif.HNTest
