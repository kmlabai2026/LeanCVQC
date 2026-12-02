import Theorems.Lem_QSampVerif_CompiledRSPRigidity

set_option autoImplicit false

namespace QSampVerif

/-- Apply an ordered product of operators. The rightmost operator acts first. -/
def orderedAction {G T : Type*} (A : G → T → T) (gs : List G) (v : T) : T :=
  gs.foldr A v

/-- Squared error from replacing the factors in order, each on its actual
remaining right suffix. -/
noncomputable def orderedIntertwiningBudget {G : Type*} (defect : G → List G → ℝ) : List G → ℝ
  | [] => 0
  | g :: gs => 2 * defect g gs + 2 * orderedIntertwiningBudget defect gs

/-- The averaged telescoping estimate corresponding to successive
replacements of the pure-basis factors in the mixed-basis comparison.
The local errors are evaluated on the original operators to their right. -/
theorem orderedAction_intertwining_le {G I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    (V : I → (A → ℂ) → (B → ℂ))
    (U : I → G → (A → ℂ) → (A → ℂ)) (P : I → G → (B → ℂ) →ₗ[ℂ] (B → ℂ))
    (hP : ∀ i g v, bornWeight (P i g v) = bornWeight v)
    (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i) (ψ : I → A → ℂ) (gs : List G) :
    let defect (g : G) (tail : List G) := ∑ i,
      let φ := orderedAction (U i) tail (ψ i)
      weight i * bornWeight (V i (U i g φ) - P i g (V i φ))
    (∑ i, weight i * bornWeight (V i (orderedAction (U i) gs (ψ i)) -
      orderedAction (fun g => P i g) gs (V i (ψ i)))) ≤ orderedIntertwiningBudget defect gs := by
  let D (g : G) (tail : List G) := ∑ i,
    let φ := orderedAction (U i) tail (ψ i)
    weight i * bornWeight (V i (U i g φ) - P i g (V i φ))
  change (∑ i, weight i * bornWeight (V i (orderedAction (U i) gs (ψ i)) -
    orderedAction (fun g => P i g) gs (V i (ψ i)))) ≤ orderedIntertwiningBudget D gs
  induction gs with
  | nil => simp [orderedAction, orderedIntertwiningBudget, bornWeight]
  | cons g gs ih =>
    let v (i : I) := orderedAction (U i) gs (ψ i)
    let w (i : I) := orderedAction (fun g => P i g) gs (V i (ψ i))
    let localError (i : I) := V i (U i g (v i)) - P i g (V i (v i))
    let tailError (i : I) := V i (v i) - w i
    change (∑ i, weight i * bornWeight (V i (U i g (v i)) - P i g (w i))) ≤
      2 * D g gs + 2 * orderedIntertwiningBudget D gs
    have hTel (i : I) : V i (U i g (v i)) - P i g (w i) = localError i + P i g (tailError i) := by
      dsimp only [localError, tailError]
      rw [map_sub]
      abel
    have hPoint (i : I) : bornWeight (V i (U i g (v i)) - P i g (w i)) ≤
        2 * bornWeight (localError i) + 2 * bornWeight (tailError i) := by
      rw [hTel, ← hP i g (tailError i)]
      exact bornWeight_add_le _ _
    calc
      _ ≤ ∑ i, weight i * (2 * bornWeight (localError i) + 2 * bornWeight (tailError i)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hPoint i) (hWeight i)
      _ = 2 * D g gs + 2 * ∑ i, weight i * bornWeight (tailError i) := by
        simp only [D, localError, v, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
        congr 1 <;> refine Finset.sum_congr rfl (fun i _ => ?_) <;> ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ 2 by norm_num))

end QSampVerif
