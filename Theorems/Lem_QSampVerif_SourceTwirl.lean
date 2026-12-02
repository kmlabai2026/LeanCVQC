import Mathlib

set_option autoImplicit false

namespace QSampVerif

section LinearTwirl

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The (n)-step prefix of the source twirl, with the first map acting last. -/
noncomputable def sourceTwirlPrefix (A : ℕ → E →ₗ[ℝ] E) : ℕ → E →ₗ[ℝ] E
  | 0 => LinearMap.id
  | n + 1 => (sourceTwirlPrefix A n).comp ((1 / 2 : ℝ) • (LinearMap.id + A n))

/-- The difference contributed by the next Pauli average in the twirl. -/
noncomputable def sourceTwirlTerm (A : ℕ → E →ₗ[ℝ] E) (n : ℕ) : E →ₗ[ℝ] E :=
  (1 / 2 : ℝ) • (sourceTwirlPrefix A n - (sourceTwirlPrefix A n).comp (A n))

private theorem sourceTwirlTerm_eq_sub (A : ℕ → E →ₗ[ℝ] E) (n : ℕ) (x : E) :
    sourceTwirlTerm A n x = sourceTwirlPrefix A n x - sourceTwirlPrefix A (n + 1) x := by
  simp only [sourceTwirlPrefix, sourceTwirlTerm, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul, map_add]
  module

/-- Telescoping the Pauli averages followed by a flag dephasing. The flag operation
commutes through the final twirl in the form used in the paper, with (C) the corrected
Pauli conjugation and (F) the flag-only conjugation. -/
theorem sourceTwirl_difference (A : ℕ → E →ₗ[ℝ] E) (n : ℕ) (C F : E →ₗ[ℝ] E)
    (hCommute : (sourceTwirlPrefix A n).comp C = F.comp (sourceTwirlPrefix A n)) (x : E) :
    x - ((1 / 2 : ℝ) • (LinearMap.id + F) : E →ₗ[ℝ] E) (sourceTwirlPrefix A n x) =
      (∑ j ∈ Finset.range n, sourceTwirlTerm A j x) +
        (1 / 2 : ℝ) • (sourceTwirlPrefix A n (x - C x)) := by
  have hTerm : ∀ k, (∑ j ∈ Finset.range k, sourceTwirlTerm A j x) =
      x - sourceTwirlPrefix A k x := by
    intro k
    induction k with
    | zero => simp [sourceTwirlPrefix]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, sourceTwirlTerm_eq_sub]
      abel
  have hPoint := LinearMap.congr_fun hCommute x
  simp only [LinearMap.comp_apply] at hPoint
  rw [hTerm, map_sub, hPoint]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply]
  module

/-- Once the successful branches are invariant, the (j)-th twirl term decomposes
into a difference of outcome-forgotten states and a projector defect. -/
theorem sourceTwirl_split (A : ℕ → E →ₗ[ℝ] E) (j : ℕ) (reference alternate projected : E)
    (hInvariant : A j projected = projected) :
    sourceTwirlTerm A j reference =
      sourceTwirlTerm A j (reference - alternate) +
        sourceTwirlTerm A j (alternate - projected) := by
  simp only [map_sub]
  have hZero : sourceTwirlTerm A j projected = 0 := by
    simp [sourceTwirlTerm, hInvariant]
  rw [hZero]
  abel

end LinearTwirl

/-- The source defect identity in Section 12, evaluated on one input. The retained expression
uses projector defects only, while the residual uses differences between outcome-forgotten
states. The twirl and reconstruction identities supply the three hypotheses. -/
theorem source_defect_decomposition_at {Q E L : Type*} [Fintype Q]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup L] [Module ℝ L]
    (forget : L →ₗ[ℝ] E) (measure : E →ₗ[ℝ] L) (T : Q → E →ₗ[ℝ] E)
    (real good : L) (reference dephased : E) (alternate projected : Q → E)
    (hGood : measure (forget good) = good)
    (hTwirl : reference - dephased = ∑ j, T j reference)
    (hProjected : ∀ j, T j (projected j) = 0) :
    real - measure dephased =
      ((real - good) - measure (forget (real - good)) +
        measure (∑ j, T j (alternate j - projected j))) +
      measure ((forget real - reference) + ∑ j, T j (reference - alternate j)) := by
  have hSplit (j : Q) : T j reference =
      T j (alternate j - projected j) + T j (reference - alternate j) := by
    rw [map_sub, hProjected j, sub_zero, map_sub]
    abel
  have hTwirl' : reference - dephased =
      (∑ j, T j (alternate j - projected j)) + ∑ j, T j (reference - alternate j) := by
    simpa only [Finset.sum_add_distrib] using hTwirl.trans (Finset.sum_congr rfl fun j _ => hSplit j)
  have hMeasured := congrArg measure hTwirl'
  simp only [map_sub, map_add] at hMeasured ⊢
  rw [hGood]
  have hDephased : measure dephased = measure reference -
      (measure (∑ j, T j (alternate j - projected j)) +
        measure (∑ j, T j (reference - alternate j))) := by
    simp only [map_sub]
    rw [← hMeasured, sub_sub_cancel]
  simp only [map_sub] at hDephased
  rw [hDephased]
  abel

/-- The 120 families in Section 12: a pair of Kraus branches for each of the two
label operations and the two outer operations at each of the 19 twirl terms. -/
abbrev SourceDefectFamily := (Option (Fin 19) × Bool) × Fin 3

/-- The sign distinguishes the two outer operations. The label operations have unit
weight, and every twirl term contributes two half-weight operations. -/
noncomputable def sourceDefectCoefficient (f : SourceDefectFamily) : ℝ :=
  (if f.1.2 then -1 else 1) * (if f.1.1.isSome then 1 / 2 else 1)

theorem card_sourceDefectFamily : Fintype.card SourceDefectFamily = 120 := by decide

theorem sourceDefectCoefficient_sum_abs :
    (∑ f : SourceDefectFamily, |sourceDefectCoefficient f|) = 63 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option,
    sourceDefectCoefficient, Option.isSome, if_true]
  norm_num [Finset.sum_const, Finset.card_univ]

/-- A hiding comparison for the requested question and one per twirl term gives the
`20 * η` bound on the residual in any fixed downstream test. -/
theorem source_hiding_residual_bound {E : Type*} [AddCommGroup E] [Module ℝ E]
    (test : E →ₗ[ℝ] ℝ) (T : Fin 19 → E →ₗ[ℝ] E) (requested reference : E)
    (alternate : Fin 19 → E) (η : ℝ) (hRequested : |test (requested - reference)| ≤ η)
    (hAlternate : ∀ j, |test (T j (reference - alternate j))| ≤ η) :
    |test ((requested - reference) + ∑ j, T j (reference - alternate j))| ≤ 20 * η := by
  rw [map_add, map_sum]
  calc
    _ ≤ |test (requested - reference)| + ∑ j, |test (T j (reference - alternate j))| :=
      (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ η + ∑ _j : Fin 19, η := add_le_add hRequested (Finset.sum_le_sum fun j _ => hAlternate j)
    _ = _ := by simp [Finset.sum_const]; ring

end QSampVerif
