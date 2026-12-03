import Theorems.Lem_QSampVerif_RSPAttemptReplay

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms

private theorem rspTagAxes_card : Fintype.card (Fin 8 → Axis) = 5 ^ 8 := by
  simp [Axis]

/-- The eight tag selectors have the same finite residue law as uniform
tickets, with a total variation error that decreases by one bit per bit. -/
theorem sampleRSPTagAxes_tv (bits : ℕ) :
    (1 / 2 : ℝ) * (∑ tags : Fin 8 → Axis,
      |(Fintype.card {u : Qubits (tagSampleBits bits) // sampleRSPTagAxes bits u = tags} : ℝ) /
        (2 ^ tagSampleBits bits : ℕ) - 1 / Fintype.card (Fin 8 → Axis)|) ≤ ((2 : ℝ)^bits)⁻¹ := by
  letI : NeZero (5 ^ 8 : ℕ) := ⟨by decide⟩
  let e : (Fin 8 → Axis) ≃ Fin (5 ^ 8) := finFunctionFinEquiv
  let f := bitsEquivFin (tagSampleBits bits)
  have hf (tags : Fin 8 → Axis) :
      Fintype.card {u : Qubits (tagSampleBits bits) // sampleRSPTagAxes bits u = tags} =
        Fintype.card {u : Fin (2 ^ tagSampleBits bits) // residueTicket u = e tags} := by
    apply Fintype.card_congr (f.subtypeEquiv ?_)
    intro u
    change e.symm (residueTicket (f u)) = tags ↔ residueTicket (f u) = e tags
    exact Equiv.symm_apply_eq e
  simp only [hf, rspTagAxes_card]
  let g (tag : Fin (5 ^ 8)) :=
    |(Fintype.card {u : Fin (2 ^ tagSampleBits bits) // residueTicket u = tag} : ℝ) /
        (2 ^ tagSampleBits bits : ℕ) - 1 / ((5 ^ 8 : ℕ) : ℝ)|
  change (1 / 2 : ℝ) * (∑ tags, g (e tags)) ≤ _
  rw [e.sum_comp g]
  refine (residueTicket_totalVariation_le (tagSampleBits bits) (5 ^ 8)).trans ?_
  change ((5 ^ 8 : ℕ) : ℝ) / (2 * (2 : ℝ) ^ (bits + 19)) ≤ _
  rw [pow_add, ← one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  norm_num
  nlinarith [pow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) bits]

/-- Uniform equatorial choice and uniform tag bases induce exactly the
basis request probability used in the paper's domination step. -/
theorem rspPreparationAxes_ideal_fiber (mode : RSPComputationMode) (w : Fin 9 → Axis) :
    Fintype.card {c : Fin 4 × (Fin 8 → Axis) // rspPreparationAxes mode c.1 c.2 = w} =
      Fintype.card {c : Fin 4 // mode.axis c = w 0} := by
  let h : {c : Fin 4 × (Fin 8 → Axis) // rspPreparationAxes mode c.1 c.2 = w} ≃
      {c : Fin 4 // mode.axis c = w 0} := {
    toFun := fun c => ⟨c.val.1, congrFun c.2 0⟩
    invFun := fun c => ⟨(c.val, Fin.tail w), by
      funext i
      refine Fin.cases c.2 (fun j => rfl) i⟩
    left_inv := by
      intro c
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · funext i
        exact (congrFun c.2 i.succ).symm
    right_inv := fun c => Subtype.ext rfl }
  exact Fintype.card_congr h

theorem rspPreparationAxes_ideal_domination (mode : RSPComputationMode) (w : Fin 9 → Axis) :
    (Fintype.card {c : Fin 4 × (Fin 8 → Axis) // rspPreparationAxes mode c.1 c.2 = w} : ℝ) /
      (4 * (5 : ℝ)^8) ≤ 5 / (5 : ℝ)^9 := by
  rw [rspPreparationAxes_ideal_fiber]
  have h : Fintype.card {c : Fin 4 // mode.axis c = w 0} ≤ 4 := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun c : Fin 4 => mode.axis c = w 0)
  have hR : (Fintype.card {c : Fin 4 // mode.axis c = w 0} : ℝ) ≤ 4 := by exact_mod_cast h
  exact (div_le_div_of_nonneg_right hR (by positivity)).trans_eq (by norm_num)

end QSampVerif.HNTest
