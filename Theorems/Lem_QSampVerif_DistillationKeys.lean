import Theorems.Lem_QSampVerif_DistillationOneBad

set_option autoImplicit false

namespace QSampVerif.Distillation

open QAlgorithms

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Masks (n : ℕ) := Word n × Word n
private abbrev Copies (n : ℕ) := Fin 4 → Word n
private abbrev FourPads (n : ℕ) := Copies n × Copies n

private def updateXEquiv (n : ℕ) : Copies n ≃ Copies n where
  toFun := propagateXLabels
  invFun := transversalBackward
  left_inv x := by
    funext j k
    fin_cases j <;> simp [transversalBackward, propagateXLabels] <;> ring_nf
    all_goals simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero]
  right_inv x := by
    funext j k
    fin_cases j <;> simp [transversalBackward, propagateXLabels] <;> ring_nf
    all_goals simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero]

private def updateZEquiv (n : ℕ) : Copies n ≃ Copies n where
  toFun := propagateZLabels
  invFun := transversalBackwardReverse
  left_inv x := by
    funext j k
    fin_cases j <;> simp [transversalBackwardReverse, propagateZLabels] <;> ring_nf
    all_goals simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero, zero_add]
  right_inv x := by
    funext j k
    fin_cases j <;> simp [transversalBackwardReverse, propagateZLabels] <;> ring_nf
    all_goals simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero, zero_add]

theorem sum_transversalBackward {n : ℕ} {T : Type*} [AddCommMonoid T] (f : Copies n → T) :
    (∑ x : Copies n, f (transversalBackward x)) = ∑ x : Copies n, f x :=
  Equiv.sum_comp (updateXEquiv n).symm f

/-- The concrete four-copy CNOT pad update permutes all input keys. -/
def distillationPadUpdate (n : ℕ) : FourPads n ≃ FourPads n :=
  (updateXEquiv n).prodCongr (updateZEquiv n)

private theorem transversalBackward_map_add {n : ℕ} (x y : Copies n) :
    transversalBackward (x + y) = transversalBackward x + transversalBackward y := by
  funext j k
  fin_cases j <;> simp [transversalBackward] <;> abel

private theorem transversalBackward_phaseCharacter {n : ℕ} (z y : Copies n) :
    (∏ j : Fin 4, PauliBinary.sign (z j ⬝ᵥ transversalBackward y j)) =
      ∏ j : Fin 4, PauliBinary.sign (propagateZLabels z j ⬝ᵥ y j) := by
  have hDot : (∑ j : Fin 4, z j ⬝ᵥ transversalBackward y j) =
      ∑ j : Fin 4, propagateZLabels z j ⬝ᵥ y j := by
    simp [transversalBackward, propagateZLabels, Fin.sum_univ_four, add_dotProduct, dotProduct_add]
    ring
  have he := congrArg PauliBinary.sign hDot
  simpa [Fin.sum_univ_four, Fin.prod_univ_four, PauliBinary.sign_add, mul_assoc] using he

/-- The paper's key update conjugates the pad exactly through the physical aligned CNOTs.
The amplitude vector may contain arbitrary entanglement. -/
theorem pauliCopies_distillationPadUpdate {n : ℕ} (p : FourPads n) (ψ : Copies n → ℂ) :
    (pauliCopies p.1 p.2 ψ ∘ transversalBackward) =
      pauliCopies (distillationPadUpdate n p).1 (distillationPadUpdate n p).2 (ψ ∘ transversalBackward) := by
  funext x
  change _ =
    pauliCopies (propagateXLabels p.1) (propagateZLabels p.2) (ψ ∘ transversalBackward) x
  have he : transversalBackward x + p.1 = transversalBackward (x + propagateXLabels p.1) := by
    rw [transversalBackward_map_add]
    exact congrArg (transversalBackward x + ·) ((updateXEquiv n).left_inv p.1).symm
  simp only [Function.comp_apply, pauliCopies]
  change (∏ j : Fin 4, PauliBinary.sign (p.2 j ⬝ᵥ (transversalBackward x + p.1) j)) *
      ψ (transversalBackward x + p.1) =
    (∏ j : Fin 4, PauliBinary.sign (propagateZLabels p.2 j ⬝ᵥ (x + propagateXLabels p.1) j)) *
      ψ (transversalBackward (x + propagateXLabels p.1))
  rw [he, transversalBackward_phaseCharacter]

private theorem trapJoin_trapBlock {n : ℕ} (x : Word (3 * n)) : trapJoin (trapBlock x) = x := by
  funext j
  change x (finProdFinEquiv (finProdFinEquiv.symm j)) = x j
  rw [Equiv.apply_symm_apply]

/-- The first-copy key remains live. The three measured-copy keys are flattened in
measurement order, independently of the surviving key. -/
def splitDistillationKeys (n : ℕ) : FourPads n ≃ Masks n × Masks (3 * n) where
  toFun p := ((p.1 0, p.2 0), (trapJoin (fun j => p.1 j.succ), trapJoin (fun j => p.2 j.succ)))
  invFun p := (Fin.cons p.1.1 (trapBlock p.2.1), Fin.cons p.1.2 (trapBlock p.2.2))
  left_inv p := by
    apply Prod.ext <;> funext j <;> refine Fin.cases ?_ (fun k => ?_) j
    all_goals simp
  right_inv p := by
    apply Prod.ext
    · rfl
    · change (trapJoin (trapBlock p.2.1), trapJoin (trapBlock p.2.2)) = p.2
      rw [trapJoin_trapBlock, trapJoin_trapBlock, Prod.eta]

/-- Measuring X instead of Z exchanges the roles of the two pad bits on that coordinate. -/
def measurementPadEquiv {m : ℕ} (inX : Fin m → Bool) : Masks m ≃ Masks m where
  toFun p := (fun j => if inX j then p.2 j else p.1 j,
              fun j => if inX j then p.1 j else p.2 j)
  invFun p := (fun j => if inX j then p.2 j else p.1 j,
               fun j => if inX j then p.1 j else p.2 j)
  left_inv p := by
    apply Prod.ext <;> funext j <;>
      change (if inX j then (if inX j then _ else _) else (if inX j then _ else _)) = _
    all_goals cases inX j <;> simp
  right_inv p := by
    apply Prod.ext <;> funext j <;>
      change (if inX j then (if inX j then _ else _) else (if inX j then _ else _)) = _
    all_goals cases inX j <;> simp

/-- Reindex a joint uniform key sum after the honest CNOTs and the public basis choice.
The test may read the live key and any consumed key simultaneously. -/
theorem distillation_uniformKeys_reindex {n : ℕ} {T : Type*} [AddCommMonoid T]
    (inX : Fin (3 * n) → Bool) (f : Masks n → Masks (3 * n) → T) :
    (∑ p : FourPads n, f (splitDistillationKeys n (distillationPadUpdate n p)).1
      (measurementPadEquiv inX (splitDistillationKeys n (distillationPadUpdate n p)).2)) =
      ∑ live : Masks n, ∑ consumed : Masks (3 * n), f live consumed := by
  let e := ((distillationPadUpdate n).trans (splitDistillationKeys n)).trans
    ((Equiv.refl (Masks n)).prodCongr (measurementPadEquiv inX))
  calc
    _ = ∑ p : Masks n × Masks (3 * n), f p.1 p.2 := Equiv.sum_comp e _
    _ = _ := Fintype.sum_prod_type _

end QSampVerif.Distillation
