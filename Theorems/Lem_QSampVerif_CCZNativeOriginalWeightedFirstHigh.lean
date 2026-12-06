import Theorems.Lem_QSampVerif_NativePacketPauliHighWeight
import Theorems.Lem_QSampVerif_DistillationOuterResidual

set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms Distillation
open scoped Classical

/-- Clear refinements of one original ciphertext history may have
code-dependent weights. Their conditional weights sum to at most one
before averaging the code, so the same unchecked-support estimate
applies to the complete history. -/
theorem originalCCZWeightedFirstHigh_le {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (N k : ℕ) (t unchecked : Finset V) (hCard : Fintype.card V = 3*N)
    (hSupport : k ≤ t.card) (hUnchecked : unchecked.card = 2*N)
    (budget : ℝ) (hBudget : 0 ≤ budget)
    (weight mass : Equiv.Perm V → I → ℝ) (hWeight : ∀ π i, 0 ≤ weight π i)
    (hSum : ∀ π, (∑ i, weight π i) ≤ 1)
    (hMass : ∀ π i, mass π i ≤
      if t.map π.symm.toEmbedding ⊆ unchecked then budget else 0) :
    (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ * (∑ π, ∑ i, weight π i * mass π i) ≤
      (2/3 : ℝ)^k * budget := by
  let F (π : Equiv.Perm V) := ∑ i, weight π.symm i * mass π.symm i
  have hPoint (π : Equiv.Perm V) : F π ≤
      if t.map π.toEmbedding ⊆ unchecked then budget else 0 := by
    let d : ℝ := if t.map π.toEmbedding ⊆ unchecked then budget else 0
    have hd : 0 ≤ d := by
      dsimp only [d]
      split
      · exact hBudget
      · exact le_rfl
    calc
      F π ≤ ∑ i, weight π.symm i * d := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by simpa only [Equiv.symm_symm,d] using hMass π.symm i) (hWeight π.symm i)
      _ = (∑ i, weight π.symm i) * d := (Finset.sum_mul _ _ _).symm
      _ ≤ 1*d := mul_le_mul_of_nonneg_right (hSum π.symm) hd
      _ = _ := one_mul _
  have h := highWeightMeasurement_mass_le (V := V) N k hCard t unchecked hSupport hUnchecked budget hBudget F hPoint
  rw [show (∑ π, F π) = ∑ π : Equiv.Perm V, ∑ i, weight π i * mass π i from
    Equiv.sum_comp (Equiv.inv (Equiv.Perm V)) (fun π => ∑ i, weight π i * mass π i)] at h
  exact h.trans_eq (mul_comm _ _)

/-- The strict private refinement index may itself depend on the code.
The original visible branch still has the same reference budget and
the same unchecked-support event. -/
theorem originalCCZWeightedFirstHigh_dependent_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : Equiv.Perm V → Type*) [∀ π, Fintype (H π)]
    (N k : ℕ) (t unchecked : Finset V) (hCard : Fintype.card V = 3*N)
    (hSupport : k ≤ t.card) (hUnchecked : unchecked.card = 2*N)
    (budget : ℝ) (hBudget : 0 ≤ budget)
    (weight mass : (π : Equiv.Perm V) → H π → ℝ) (hWeight : ∀ π i, 0 ≤ weight π i)
    (hSum : ∀ π, (∑ i, weight π i) ≤ 1)
    (hMass : ∀ π i, mass π i ≤
      if t.map π.symm.toEmbedding ⊆ unchecked then budget else 0) :
    (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ * (∑ π, ∑ i, weight π i * mass π i) ≤
      (2/3 : ℝ)^k * budget := by
  let F (π : Equiv.Perm V) := ∑ i, weight π.symm i * mass π.symm i
  have hPoint (π : Equiv.Perm V) : F π ≤
      if t.map π.toEmbedding ⊆ unchecked then budget else 0 := by
    let d : ℝ := if t.map π.toEmbedding ⊆ unchecked then budget else 0
    have hd : 0 ≤ d := by
      dsimp only [d]
      split
      · exact hBudget
      · exact le_rfl
    calc
      F π ≤ ∑ i, weight π.symm i * d := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by simpa only [Equiv.symm_symm,d] using hMass π.symm i) (hWeight π.symm i)
      _ = (∑ i, weight π.symm i) * d := (Finset.sum_mul _ _ _).symm
      _ ≤ 1*d := mul_le_mul_of_nonneg_right (hSum π.symm) hd
      _ = _ := one_mul _
  have h := highWeightMeasurement_mass_le (V := V) N k hCard t unchecked hSupport hUnchecked budget hBudget F hPoint
  rw [show (∑ π, F π) = ∑ π : Equiv.Perm V, ∑ i, weight π i * mass π i from
    Equiv.sum_comp (Equiv.inv (Equiv.Perm V)) (fun π => ∑ i, weight π i * mass π i)] at h
  exact h.trans_eq (mul_comm _ _)

/-- The original physical budget is conserved across ciphertext
refinements. Summing the successive first-high charges therefore uses
one authentication factor per chronological node. -/
theorem originalCCZChronologicalHigh_le {I : Type*} [Fintype I]
    (steps : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (budget high : (k : ℕ) → (Fin k → I) → ℝ)
    (hBudget : ∀ k (p : Fin k → I), (∑ i, budget (k+1) (Fin.snoc p i)) ≤ budget k p)
    (hHigh : ∀ k < steps, ∀ p, high k p ≤ δ * budget k p) :
    (∑ k ∈ Finset.range steps, ∑ p, high k p) ≤ (steps : ℝ) * δ * budget 0 Fin.elim0 := by
  calc
    _ ≤ ∑ _ ∈ Finset.range steps, δ * budget 0 Fin.elim0 := by
      apply Finset.sum_le_sum
      intro k hk
      calc
        _ ≤ ∑ p, δ * budget k p := Finset.sum_le_sum fun p _ => hHigh k (Finset.mem_range.mp hk) p
        _ = δ * ∑ p, budget k p := (Finset.mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (joint_outer_history_budget budget hBudget k) hδ
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

end QSampVerif.TriorthogonalCCZ
