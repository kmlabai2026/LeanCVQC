import Theorems.Lem_QSampVerif_BrickworkNativeTiles
import Theorems.Lem_QSampVerif_BrickworkRouting

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker

private abbrev Pair := Bool × Bool

private abbrev Outside (leading pairs trailing : ℕ) (j : Fin pairs) :=
  ({ i : Fin pairs // i ≠ j } → Pair) × ((Fin leading ⊕ Fin trailing) → Bool)

private def splitPair (leading pairs trailing : ℕ) (j : Fin pairs) :
    Qubits (leading + (pairs * 2 + trailing)) ≃ Pair × Outside leading pairs trailing j :=
  (brickworkRowGrouping leading pairs trailing).trans
    ((Equiv.prodCongr (Equiv.funSplitAt j Pair) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

/-- The upper row of an embedded gate is followed by its lower row in the actual
circuit order. -/
def brickworkPairEmbedding (leading pairs trailing : ℕ) (j : Fin pairs) :
    Fin 2 ↪ Fin (leading + (pairs * 2 + trailing)) where
  toFun b := brickworkRowAddresses leading pairs trailing (.inl (j, finTwoEquiv b))
  inj' := by
    intro a b h
    have he := (brickworkRowAddresses leading pairs trailing).injective h
    exact finTwoEquiv.injective ((Prod.mk.inj (Sum.inl.inj he)).2)

theorem brickworkPairEmbedding_val (leading pairs trailing : ℕ) (j : Fin pairs) (b : Fin 2) :
    (brickworkPairEmbedding leading pairs trailing j b).val = leading + 2 * j.val + b.val := by
  change (brickworkRowAddresses leading pairs trailing (.inl (j, finTwoEquiv b))).val = _
  rw [brickworkRowAddresses_pair]
  fin_cases b <;> rfl

private noncomputable def placedPair (leading pairs trailing : ℕ) (j : Fin pairs)
    (A : Matrix Pair Pair ℂ) :
    Matrix (Qubits (leading + (pairs * 2 + trailing))) (Qubits (leading + (pairs * 2 + trailing))) ℂ :=
  let e := splitPair leading pairs trailing j
  (A ⊗ₖ (1 : Matrix (Outside leading pairs trailing j) _ ℂ)).submatrix e e

private theorem placedPair_one (leading pairs trailing : ℕ) (j : Fin pairs) :
    placedPair leading pairs trailing j 1 = 1 := by
  unfold placedPair
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

private theorem placedPair_mul (leading pairs trailing : ℕ) (j : Fin pairs) (A B : Matrix Pair Pair ℂ) :
    placedPair leading pairs trailing j A * placedPair leading pairs trailing j B =
      placedPair leading pairs trailing j (A * B) := by
  simp only [placedPair, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

private theorem placedPair_smul (leading pairs trailing : ℕ) (j : Fin pairs) (a : ℂ) (A : Matrix Pair Pair ℂ) :
    placedPair leading pairs trailing j (a • A) = a • placedPair leading pairs trailing j A := by
  ext x y
  simp [placedPair, Matrix.kroneckerMap_apply, mul_assoc]

private theorem prod_one_eq {ι β : Type*} [Fintype ι] [DecidableEq β] (x y : ι → β) :
    (∏ i, (1 : Matrix β β ℂ) (x i) (y i)) = (1 : Matrix (ι → β) _ ℂ) x y := by
  classical
  exact congrFun (congrFun (rowTensor_one (I := ι) (A := β)) x) y

/-- Only one adjacent pair carries a gate. All other pairs use the identity
angles and the same public vertical edges. -/
def brickworkPlacedInstruction {pairs : ℕ} (j : Fin pairs) (g : BrickworkTileInstruction) :
    Fin pairs → BrickworkTileInstruction := Function.update (fun _ => .identity) j g

private theorem placedInstruction_same {pairs : ℕ} (j : Fin pairs) (g : BrickworkTileInstruction) :
    brickworkPlacedInstruction j g j = g := by simp [brickworkPlacedInstruction]

private theorem placedInstruction_other {pairs : ℕ} (j : Fin pairs) (g : BrickworkTileInstruction)
    (i : { i : Fin pairs // i ≠ j }) : brickworkPlacedInstruction j g i.1 = .identity :=
  Function.update_of_ne i.2 _ _

private theorem orderedBrickworkStrip_place (leading pairs trailing : ℕ) (j : Fin pairs)
    (g : BrickworkTileInstruction) :
    orderedBrickworkStrip leading pairs trailing (brickworkPlacedInstruction j g) =
      placedPair leading pairs trailing j (brickworkPhysicalTile g) := by
  classical
  let p := brickworkPlacedInstruction j g
  have hp : (∏ i, (p i).phase) = g.phase := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ j]
    simp only [p, placedInstruction_same, placedInstruction_other, BrickworkTileInstruction.phase]
    rw [Finset.prod_const_one, mul_one]
  have h := (orderedBrickworkStrip_eq leading pairs trailing p).2
  rw [hp] at h
  rw [h, brickworkPhysicalTile, BrickworkTileInstruction.tile_eq, placedPair_smul]
  congr 1
  ext x y
  simp only [placedPair, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, rowTensor, Matrix.of_apply]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ j]
  simp only [p, placedInstruction_same, placedInstruction_other,
    BrickworkTileInstruction.ideal, prod_one_eq]
  simp only [splitPair, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.prodAssoc_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

private theorem splitPair_bit (leading pairs trailing : ℕ) (j : Fin pairs)
    (x : Qubits (leading + (pairs * 2 + trailing))) :
    brickworkPairBits (splitPair leading pairs trailing j x).1 =
      x ∘ brickworkPairEmbedding leading pairs trailing j := by
  funext i
  fin_cases i <;> rfl

private theorem splitPair_replace (leading pairs trailing : ℕ) (j : Fin pairs)
    (x : Qubits (leading + (pairs * 2 + trailing))) (p : Pair) :
    (splitPair leading pairs trailing j).symm (p, (splitPair leading pairs trailing j x).2) =
      Steane.replaceBits (brickworkPairEmbedding leading pairs trailing j) x (brickworkPairBits p) := by
  let addr := brickworkRowAddresses leading pairs trailing
  let reg := brickworkPairEmbedding leading pairs trailing j
  apply (splitPair leading pairs trailing j).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · apply Prod.ext
    · change p.1 = Steane.replaceBits reg x (brickworkPairBits p) (reg 0)
      exact (Steane.replaceBits_inside reg x (brickworkPairBits p) 0).symm
    · change p.2 = Steane.replaceBits reg x (brickworkPairBits p) (reg 1)
      exact (Steane.replaceBits_inside reg x (brickworkPairBits p) 1).symm
  · apply Prod.ext
    · funext k
      apply Prod.ext
      · change x (addr (.inl (k.1, false))) =
          Steane.replaceBits reg x (brickworkPairBits p) (addr (.inl (k.1, false)))
        rw [Steane.replaceBits_outside]
        rintro ⟨i, hi⟩
        exact k.2 ((Prod.mk.inj (Sum.inl.inj (addr.injective hi))).1.symm)
      · change x (addr (.inl (k.1, true))) =
          Steane.replaceBits reg x (brickworkPairBits p) (addr (.inl (k.1, true)))
        rw [Steane.replaceBits_outside]
        rintro ⟨i, hi⟩
        exact k.2 ((Prod.mk.inj (Sum.inl.inj (addr.injective hi))).1.symm)
    · funext k
      change x (addr (.inr k)) = Steane.replaceBits reg x (brickworkPairBits p) (addr (.inr k))
      rw [Steane.replaceBits_outside]
      rintro ⟨i, hi⟩
      cases addr.injective hi

private theorem placedPair_apply (leading pairs trailing : ℕ) (j : Fin pairs)
    (g : Instr 2) (ψ : QState (leading + (pairs * 2 + trailing))) :
    (placedPair leading pairs trailing j (nativePairOperator g)).mulVec ψ =
      (Steane.embedInstr (brickworkPairEmbedding leading pairs trailing j) g).apply ψ := by
  classical
  let e := splitPair leading pairs trailing j
  let reg := brickworkPairEmbedding leading pairs trailing j
  funext x
  have hFiber (y : Pair) : ψ (e.symm (y, (e x).2)) = ψ (Steane.replaceBits reg x (brickworkPairBits y)) := by
    exact congrArg ψ (splitPair_replace leading pairs trailing j x y)
  have hMul : (placedPair leading pairs trailing j (nativePairOperator g)).mulVec ψ x =
      (nativePairOperator g).mulVec (fun y => ψ (Steane.replaceBits reg x (brickworkPairBits y))) (e x).1 := by
    unfold placedPair
    change ((nativePairOperator g ⊗ₖ (1 : Matrix (Outside leading pairs trailing j) _ ℂ)).submatrix e e).mulVec ψ x = _
    rw [Matrix.submatrix_mulVec_equiv]
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, hFiber]
  rw [hMul]
  change (nativePairOperator g).mulVec ((fun y => ψ (Steane.replaceBits reg x y)) ∘ brickworkPairBits) (e x).1 = _
  rw [nativePairOperator_apply, splitPair_bit]
  have h := Steane.runEmbedded_apply reg [[g]] ψ x
  exact h.symm

/-- A chronological list of the physical strips with a common matching. A
compiler can separate any two with an identity strip of the other matching. -/
noncomputable def brickworkPlacedStripWord (leading pairs trailing : ℕ) (j : Fin pairs)
    (gs : List BrickworkTileInstruction) :
    Matrix (Qubits (leading + (pairs * 2 + trailing))) (Qubits (leading + (pairs * 2 + trailing))) ℂ :=
  (gs.reverse.map (orderedBrickworkStrip leading pairs trailing ∘ brickworkPlacedInstruction j)).prod

private theorem brickworkPlacedStripWord_operator (leading pairs trailing : ℕ) (j : Fin pairs)
    (gs : List BrickworkTileInstruction) :
    brickworkPlacedStripWord leading pairs trailing j gs =
      placedPair leading pairs trailing j (brickworkTileProduct brickworkPhysicalTile gs) := by
  induction gs with
  | nil => exact (placedPair_one leading pairs trailing j).symm
  | cons g gs ih =>
    simp only [brickworkPlacedStripWord, brickworkTileProduct, List.reverse_cons, List.map_append, List.map_singleton,
      List.prod_append, List.prod_singleton, Function.comp_apply]
    rw [orderedBrickworkStrip_place, ← placedPair_mul]
    exact congrArg (fun A => A * placedPair leading pairs trailing j (brickworkPhysicalTile g)) ih

/-- Running the public strips for one native pair instruction gives the exact
native action on the original ordered wires, up to a unit global phase. -/
theorem brickworkPlacedStripWord_apply (leading pairs trailing : ℕ) (j : Fin pairs)
    (g : Instr 2) (ψ : QState (leading + (pairs * 2 + trailing))) :
    let a := ((brickworkNativeTileWord g).map BrickworkTileInstruction.phase).prod
    ‖a‖ = 1 ∧ (brickworkPlacedStripWord leading pairs trailing j (brickworkNativeTileWord g)).mulVec ψ =
      a • (Steane.embedInstr (brickworkPairEmbedding leading pairs trailing j) g).apply ψ := by
  have h := brickworkNativeTileWord_exact g
  exact ⟨h.1, by rw [brickworkPlacedStripWord_operator, h.2, placedPair_smul,
    Matrix.smul_mulVec, placedPair_apply]⟩

end QSampVerif
