import Theorems.Lem_QSampVerif_GadgetWholePair

set_option autoImplicit false

namespace QSampVerif.Distillation

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Copies (n : ℕ) := Fin 4 → Word n
private abbrev Key (n : ℕ) := Word n × Word n
private abbrev FourKeys (n : ℕ) := Copies n × Copies n

private def transposeKeys (n : ℕ) : FourKeys n ≃ (Fin 4 → Key n) where
  toFun p j := (p.1 j, p.2 j)
  invFun p := (fun j => (p j).1, fun j => (p j).2)
  left_inv _ := rfl
  right_inv _ := rfl

private def swapCopyKeys {n : ℕ} (pattern : Fin n → Bool) : Equiv.Perm (FourKeys n) :=
  (transposeKeys n).trans
    ((Equiv.piCongrRight fun _ : Fin 4 => measurementPadEquiv pattern).trans (transposeKeys n).symm)

/-- Correct physical pad-key update for the mixed-control CNOT bank. Its inputs and
outputs are in their original physical coordinates. -/
def mixedDistillationPadUpdate {n : ℕ} (pattern : Fin n → Bool) : Equiv.Perm (FourKeys n) :=
  (swapCopyKeys pattern).trans ((distillationPadUpdate n).trans (swapCopyKeys pattern))

private theorem distillationPadUpdate_apply {n : ℕ} (p : FourKeys n) :
    distillationPadUpdate n p = (propagateXLabels p.1, propagateZLabels p.2) := rfl

private theorem mixedDistillationPadUpdate_shift {n : ℕ} (pattern : Fin n → Bool)
    (p : FourKeys n) (i : Fin 4) (j : Fin n) :
    (mixedDistillationPadUpdate pattern p).1 i j =
      if pattern j then propagateZLabels p.1 i j else propagateXLabels p.1 i j := by
  cases h : pattern j <;> fin_cases i <;>
    simp [mixedDistillationPadUpdate, swapCopyKeys, transposeKeys, measurementPadEquiv,
      distillationPadUpdate_apply, propagateZLabels, propagateXLabels, h]

private theorem mixedDistillationPadUpdate_phase {n : ℕ} (pattern : Fin n → Bool)
    (p : FourKeys n) (i : Fin 4) (j : Fin n) :
    (mixedDistillationPadUpdate pattern p).2 i j =
      if pattern j then propagateXLabels p.2 i j else propagateZLabels p.2 i j := by
  cases h : pattern j <;> fin_cases i <;>
    simp [mixedDistillationPadUpdate, swapCopyKeys, transposeKeys, measurementPadEquiv,
      distillationPadUpdate_apply, propagateZLabels, propagateXLabels, h]

private theorem mixedControlBackward_add {n : ℕ} (pattern : Fin n → Bool) (x y : Copies n) :
    mixedControlBackward (publicFrameSplit pattern) (x + y) =
      mixedControlBackward (publicFrameSplit pattern) x + mixedControlBackward (publicFrameSplit pattern) y := by
  funext i j
  simp only [Pi.add_apply, mixedControlBackward_publicFrame_coordinate]
  cases h : pattern j <;> fin_cases i <;>
    simp [transversalBackward, transversalBackwardReverse] <;> abel

private theorem mixedControlBackward_shift {n : ℕ} (pattern : Fin n → Bool) (p : FourKeys n) :
    mixedControlBackward (publicFrameSplit pattern) (mixedDistillationPadUpdate pattern p).1 = p.1 := by
  funext i j
  rw [mixedControlBackward_publicFrame_coordinate]
  cases h : pattern j <;> fin_cases i <;>
    simp [h, transversalBackward, transversalBackwardReverse, mixedDistillationPadUpdate_shift,
      propagateXLabels, propagateZLabels] <;> ring_nf
  all_goals simp [show (2 : ZMod 2) = 0 by decide]

private theorem mixedControlBackward_phase {n : ℕ} (pattern : Fin n → Bool) (p : FourKeys n) (y : Copies n) :
    (∑ i : Fin 4, p.2 i ⬝ᵥ mixedControlBackward (publicFrameSplit pattern) y i) =
      ∑ i : Fin 4, (mixedDistillationPadUpdate pattern p).2 i ⬝ᵥ y i := by
  simp only [dotProduct]
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mixedControlBackward_publicFrame_coordinate, mixedDistillationPadUpdate_phase]
  cases h : pattern j <;>
    simp [Fin.sum_univ_four, transversalBackward, transversalBackwardReverse,
      propagateXLabels, propagateZLabels] <;> ring

/-- The physical mixed-control bank propagates the one-time pad using the mixed
key update. No tensor factorization of the incoming amplitudes is required. -/
theorem pauliCopies_mixedDistillationPadUpdate {n : ℕ} (pattern : Fin n → Bool) (p : FourKeys n)
    (ψ : Copies n → ℂ) :
    pauliCopies p.1 p.2 ψ ∘ mixedControlBackward (publicFrameSplit pattern) =
      pauliCopies (mixedDistillationPadUpdate pattern p).1 (mixedDistillationPadUpdate pattern p).2
        (ψ ∘ mixedControlBackward (publicFrameSplit pattern)) := by
  funext x
  let U := mixedControlBackward (publicFrameSplit pattern)
  let q := mixedDistillationPadUpdate pattern p
  have hx : U x + p.1 = U (x + q.1) := by
    dsimp only [U, q]
    rw [mixedControlBackward_add, mixedControlBackward_shift]
  change (∏ i : Fin 4, PauliBinary.sign (p.2 i ⬝ᵥ (U x + p.1) i)) * ψ (U x + p.1) =
    (∏ i : Fin 4, PauliBinary.sign (q.2 i ⬝ᵥ (x + q.1) i)) * ψ (U (x + q.1))
  rw [hx]
  have h := congrArg PauliBinary.sign (mixedControlBackward_phase pattern p (x + q.1))
  apply congrArg (fun t => t * ψ (U (x + q.1)))
  simpa only [Fin.sum_univ_four, Fin.prod_univ_four, PauliBinary.sign_add, mul_assoc, U, q] using h

private def measuredPattern {n : ℕ} (p : Fin n → Bool) (i : Fin (3 * n)) : Bool :=
  let q := (finProdFinEquiv : Fin 3 × Fin n ≃ Fin (3 * n)).symm i
  if q.1 = 1 then !p q.2 else p q.2

/-- Separate the updated live pad from the consumed pad, with the consumed bits
written in the coordinates of the actual public physical measurement. -/
def distillationMixedKeySplit {n : ℕ} (pattern : Fin n → Bool) :
    (Fin 4 → Key n) ≃ Key n × Key (3 * n) :=
  (transposeKeys n).symm.trans ((mixedDistillationPadUpdate pattern).trans
    ((splitDistillationKeys n).trans ((Equiv.refl _).prodCongr (measurementPadEquiv (measuredPattern pattern)))))

/-- Independent initial leaf pads. -/
def LeafPads (n : ℕ) : ℕ → Type
  | 0 => Key n
  | h + 1 => Fin 4 → LeafPads n h

/-- Consumed measurement pads, stored with the same tree shape and independently
of the last live pad. -/
def ConsumedPads (n : ℕ) : ℕ → Type
  | 0 => Unit
  | h + 1 => (Fin 4 → ConsumedPads n h) × Key (3 * n)

noncomputable instance (n h : ℕ) : Fintype (LeafPads n h) := by
  induction h with
  | zero => change Fintype (Key n); infer_instance
  | succ h ih => letI := ih; change Fintype (Fin 4 → LeafPads n h); infer_instance

noncomputable instance (n h : ℕ) : Fintype (ConsumedPads n h) := by
  induction h with
  | zero => change Fintype Unit; infer_instance
  | succ h ih =>
    letI := ih
    change Fintype ((Fin 4 → ConsumedPads n h) × Key (3 * n))
    infer_instance

private def splitChildPads {A B : Type*} : (Fin 4 → A × B) ≃ (Fin 4 → A) × (Fin 4 → B) where
  toFun x := (fun j => (x j).1, fun j => (x j).2)
  invFun x := fun j => (x.1 j, x.2 j)
  left_inv _ := rfl
  right_inv _ := rfl

/-- A single bijection simultaneously accounts for every honest Clifford update,
every consumed basis key, and the root pad. -/
def distillationTreePadEquiv {n : ℕ} (pattern : Fin n → Bool) :
    (h : ℕ) → LeafPads n h ≃ Key n × ConsumedPads n h
  | 0 => (Equiv.prodPUnit (Key n)).symm
  | h + 1 =>
    (Equiv.piCongrRight fun _ : Fin 4 => distillationTreePadEquiv pattern h).trans
      (splitChildPads.trans (((distillationMixedKeySplit pattern).prodCongr (Equiv.refl _)).trans
        ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodComm _ _)))))

/-- The exact original independent uniform leaf-pad sum is the product sum over
the single retained root pad and one fresh consumed pad at every node. The
function may be an arbitrary adaptive calculation on those keys. -/
theorem distillationTree_uniformPads {n h : ℕ} {A : Type*} [AddCommMonoid A]
    (pattern : Fin n → Bool) (f : Key n → ConsumedPads n h → A) :
    (∑ p : LeafPads n h, f (distillationTreePadEquiv pattern h p).1 (distillationTreePadEquiv pattern h p).2) =
      ∑ root : Key n, ∑ c : ConsumedPads n h, f root c := by
  rw [Equiv.sum_comp (distillationTreePadEquiv pattern h) (fun p => f p.1 p.2), Fintype.sum_prod_type]

end QSampVerif.Distillation
