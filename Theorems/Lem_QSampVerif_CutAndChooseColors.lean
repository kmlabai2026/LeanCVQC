import Theorems.Lem_QSampVerif_TrapCopy
import Theorems.Lem_QSampVerif_HighWeightRejection

set_option autoImplicit false

namespace QSampVerif

/-- Probability that all tested copies pass after drawing their trap colors independently. -/
noncomputable def trapColorsAllPass {V : Type*} [Fintype V] [DecidableEq V]
    (tested : Finset V) (passes : V → Bool → Bool) : ℝ :=
  open Classical in
  ((2 : ℝ) ^ Fintype.card V)⁻¹ *
    ∑ colors : V → Bool, if ∀ i ∈ tested, passes i (colors i) = true then 1 else 0

private theorem average_colors_factor {V : Type*} [Fintype V] [DecidableEq V]
    (tested : Finset V) (passes : V → Bool → Bool) :
    trapColorsAllPass tested passes =
      ∏ i, (1 / 2 : ℝ) * ∑ d : Bool, if i ∈ tested ∧ passes i d = false then (0 : ℝ) else 1 := by
  classical
  let f (i : V) (d : Bool) : ℝ := if i ∈ tested ∧ passes i d = false then 0 else 1
  have hProd (colors : V → Bool) :
      (if ∀ i ∈ tested, passes i (colors i) = true then (1 : ℝ) else 0) =
        ∏ i, f i (colors i) := by
    split_ifs with h
    · exact (Finset.prod_eq_one fun i _ => by
        by_cases hi : i ∈ tested
        · simp [f, h i hi]
        · simp [f, hi]).symm
    · push Not at h
      obtain ⟨i, hi, hFalse⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, hi, hFalse])).symm
  change ((2 : ℝ) ^ Fintype.card V)⁻¹ *
    (∑ colors : V → Bool, if ∀ i ∈ tested, passes i (colors i) = true then (1 : ℝ) else 0) =
      ∏ i, (1 / 2 : ℝ) * ∑ d, f i d
  simp_rw [hProd]
  rw [← Fintype.prod_sum f, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, one_div, inv_pow]

/-- Fix the real positions. Every attacked trap position for which one color detects the
error supplies a factor at most one half in the independent product of pass probabilities. -/
theorem trapColorsAllPass_le {V : Type*} [Fintype V] [DecidableEq V]
    (U A real : Finset V) (hA : A ⊆ U) (passes : V → Bool → Bool)
    (hDetected : ∀ i ∈ A, ∃ d, passes i d = false) :
    trapColorsAllPass (U \ real) passes ≤ (1 / 2 : ℝ) ^ (A \ real).card := by
  rw [average_colors_factor]
  have hPoint (i : V) :
      (1 / 2 : ℝ) * (∑ d : Bool, if i ∈ U \ real ∧ passes i d = false then (0 : ℝ) else 1) ≤
        if i ∈ A \ real then (1 / 2 : ℝ) else 1 := by
    by_cases hi : i ∈ A \ real
    · obtain ⟨ha, hr⟩ := Finset.mem_sdiff.mp hi
      have ht : i ∈ U \ real := Finset.mem_sdiff.mpr ⟨hA ha, hr⟩
      obtain ⟨d, hd⟩ := hDetected i ha
      cases d <;> simp only [Fintype.sum_bool, ht, hd, true_and, if_true, add_zero, zero_add, if_pos hi] <;>
        split_ifs <;> norm_num
    · rw [if_neg hi, Fintype.sum_bool]
      split_ifs <;> norm_num
  calc
    _ ≤ ∏ i : V, if i ∈ A \ real then (1 / 2 : ℝ) else 1 := by
      apply Finset.prod_le_prod
      · intro _ _
        positivity
      · intro i _
        exact hPoint i
    _ = _ := by
      rw [← Finset.prod_filter]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]

private theorem half_power_count {V : Type*} [DecidableEq V] (A real : Finset V) :
    (1 / 2 : ℝ) ^ (A \ real).card =
      (1 / 2 : ℝ) ^ A.card * (∑ S ∈ A.powerset, if S ⊆ real then (1 : ℝ) else 0) := by
  rw [← Finset.sum_filter]
  have h : A.powerset.filter (· ⊆ real) = (A ∩ real).powerset := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
  rw [h, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
  conv_rhs => rw [← Finset.card_sdiff_add_card_inter A real, pow_add, mul_assoc]
  rw [← mul_pow]
  norm_num

/-- The cut-and-choose count is the actual average over independent choices of trap colors.
Each detected copy must either be retained as real or have a color that misses it. -/
theorem cutAndChoose_trapColors_accept_le {V : Type*} [Fintype V] [DecidableEq V]
    (U A : Finset V) (n : ℕ) (hU : U.card = 2 * n) (hA : A ⊆ U)
    (passes : V → Bool → Bool) (hDetected : ∀ i ∈ A, ∃ d, passes i d = false) :
    (∑ real ∈ U.powersetCard n, trapColorsAllPass (U \ real) passes) / (U.powersetCard n).card ≤
      (3 / 4 : ℝ) ^ A.card := by
  let R := U.powersetCard n
  calc
    _ ≤ (∑ real ∈ R, (1 / 2 : ℝ) ^ (A \ real).card) / R.card :=
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun real _ => trapColorsAllPass_le U A real hA passes hDetected) (by positivity)
    _ = (1 / 2 : ℝ) ^ A.card * ∑ S ∈ A.powerset,
        ((R.filter (S ⊆ ·)).card : ℝ) / R.card := by
      simp_rw [half_power_count]
      rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_comm]
      simp only [Finset.sum_div, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := cutAndChoose_accept_le U A n hU hA

/-- The Boolean flag used by the color check for one fixed Pauli history. -/
noncomputable def cutAndChoosePasses {V W : Type*} [DecidableEq W]
    (measured : V → Finset W) (color flip : V → W → Bool) (i : V) (d : Bool) : Bool :=
  open Classical in decide (TrapCopy.acceptsTrapColor (measured i) (color i) (flip i) d)

/-- Applying the independent-color estimate to the actual trap flag bounds high-weight
histories. Here each attacked copy has a detectable flip on a measured vertex. -/
theorem cutAndChoose_pauliFlags_accept_le {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (U A : Finset V) (n : ℕ) (hU : U.card = 2 * n) (hA : A ⊆ U)
    (measured : V → Finset W) (color flip : V → W → Bool)
    (hDetected : ∀ i ∈ A, ∃ v ∈ measured i, flip i v = true) :
    (∑ real ∈ U.powersetCard n, trapColorsAllPass (U \ real) (cutAndChoosePasses measured color flip)) /
      (U.powersetCard n).card ≤ (3 / 4 : ℝ) ^ A.card := by
  apply cutAndChoose_trapColors_accept_le U A n hU hA
  intro i hi
  obtain ⟨v, hv, hFlip⟩ := hDetected i hi
  refine ⟨color i v, ?_⟩
  have hReject : ¬ TrapCopy.acceptsTrapColor (measured i) (color i) (flip i) (color i v) := by
    intro h
    exact Bool.noConfusion (hFlip.symm.trans (h v hv rfl))
  simp [cutAndChoosePasses, hReject]

end QSampVerif
