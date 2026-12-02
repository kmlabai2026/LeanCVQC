import Theorems.Lem_QSampVerif_BrickworkStrip

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker

private def ungroupRowAddresses (leading pairs trailing : ℕ) :
    ((Fin pairs × Bool) ⊕ (Fin leading ⊕ Fin trailing)) ≃
      (Fin leading ⊕ ((Fin pairs × Bool) ⊕ Fin trailing)) where
  toFun
    | .inl p => .inr (.inl p)
    | .inr (.inl r) => .inl r
    | .inr (.inr r) => .inr (.inr r)
  invFun
    | .inl r => .inr (.inl r)
    | .inr (.inl p) => .inl p
    | .inr (.inr r) => .inr (.inr r)
  left_inv := by rintro (p | (l | r)) <;> rfl
  right_inv := by rintro (l | (p | r)) <;> rfl

/-- Row addresses for one matching. Leading and trailing unmatched rows keep
their actual positions, and the two endpoints of a pair are consecutive. -/
def brickworkRowAddresses (leading pairs trailing : ℕ) :
    ((Fin pairs × Bool) ⊕ (Fin leading ⊕ Fin trailing)) ≃ Fin (leading + (pairs * 2 + trailing)) :=
  (ungroupRowAddresses leading pairs trailing).trans <|
    (Equiv.sumCongr (Equiv.refl (Fin leading))
      ((Equiv.sumCongr
        ((Equiv.prodCongr (Equiv.refl (Fin pairs)) finTwoEquiv.symm).trans finProdFinEquiv)
        (Equiv.refl (Fin trailing))).trans finSumFinEquiv)).trans finSumFinEquiv

theorem brickworkRowAddresses_pair (leading pairs trailing : ℕ) (j : Fin pairs) (b : Bool) :
    (brickworkRowAddresses leading pairs trailing (.inl (j, b))).val = leading + 2 * j.val + b.toNat := by
  cases b <;>
    change leading + ((finTwoEquiv.symm _).val + 2 * j.val) = _ <;>
    simp [finTwoEquiv, Bool.toNat] <;> omega

theorem brickworkRowAddresses_leading (leading pairs trailing : ℕ) (j : Fin leading) :
    (brickworkRowAddresses leading pairs trailing (.inr (.inl j))).val = j.val := rfl

theorem brickworkRowAddresses_trailing (leading pairs trailing : ℕ) (j : Fin trailing) :
    (brickworkRowAddresses leading pairs trailing (.inr (.inr j))).val = leading + (pairs * 2 + j.val) := rfl

/-- Reindex the physical strip without changing any bit values. -/
def brickworkRowGrouping (leading pairs trailing : ℕ) :
    Qubits (leading + (pairs * 2 + trailing)) ≃
      ((Fin pairs → Bool × Bool) × ((Fin leading ⊕ Fin trailing) → Bool)) :=
  (Equiv.arrowCongr (brickworkRowAddresses leading pairs trailing).symm (Equiv.refl Bool)).trans <|
    (Equiv.sumArrowEquivProdArrow _ _ Bool).trans <|
      Equiv.prodCongr
        ((Equiv.curry (Fin pairs) Bool Bool).trans
          (Equiv.piCongrRight fun _ : Fin pairs => Equiv.boolArrowEquivProd Bool))
        (Equiv.refl _)

theorem brickworkRowGrouping_pair (leading pairs trailing : ℕ)
    (x : Qubits (leading + (pairs * 2 + trailing))) (j : Fin pairs) :
    (brickworkRowGrouping leading pairs trailing x).1 j =
      (x (brickworkRowAddresses leading pairs trailing (.inl (j, false))),
        x (brickworkRowAddresses leading pairs trailing (.inl (j, true)))) := rfl

theorem brickworkRowGrouping_unpaired (leading pairs trailing : ℕ)
    (x : Qubits (leading + (pairs * 2 + trailing))) (j : Fin leading ⊕ Fin trailing) :
    (brickworkRowGrouping leading pairs trailing x).2 j =
      x (brickworkRowAddresses leading pairs trailing (.inr j)) := rfl

/-- Independent operations on the physical rows can be grouped into the same
pair-and-endpoint basis as the public vertical matching. -/
theorem brickworkRowGrouping_rowTensor (leading pairs trailing : ℕ)
    (U : Fin (leading + (pairs * 2 + trailing)) → Matrix Bool Bool ℂ) :
    let e := brickworkRowGrouping leading pairs trailing
    let a := brickworkRowAddresses leading pairs trailing
    rowTensor U = ((rowTensor fun j => U (a (.inl (j, false))) ⊗ₖ U (a (.inl (j, true)))) ⊗ₖ
      (rowTensor fun j => U (a (.inr j)))).submatrix e e := by
  let a := brickworkRowAddresses leading pairs trailing
  ext x y
  change (∏ j, U j (x j) (y j)) = _
  rw [← a.prod_comp (fun j => U j (x j) (y j)), Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, rowTensor, Matrix.of_apply,
    brickworkRowGrouping_pair, brickworkRowGrouping_unpaired]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [Fintype.prod_bool, mul_comm]

/-- The brickwork strip on the actual ordered circuit wires. -/
noncomputable def orderedBrickworkStrip (leading pairs trailing : ℕ) (g : Fin pairs → BrickworkTileInstruction) :
    Matrix (Qubits (leading + (pairs * 2 + trailing))) (Qubits (leading + (pairs * 2 + trailing))) ℂ :=
  (brickworkStrip (Unpaired := Fin leading ⊕ Fin trailing) g).submatrix
    (brickworkRowGrouping leading pairs trailing) (brickworkRowGrouping leading pairs trailing)

/-- The exact strip identity applies in the original circuit's row order, so
disjoint-program placement does not change the meaning of an entangled state. -/
theorem orderedBrickworkStrip_eq (leading pairs trailing : ℕ) (g : Fin pairs → BrickworkTileInstruction) :
    let c := ∏ i, (g i).phase
    let e := brickworkRowGrouping leading pairs trailing
    ‖c‖ = 1 ∧ orderedBrickworkStrip leading pairs trailing g =
      c • ((rowTensor (fun i => (g i).ideal) ⊗ₖ
        (1 : Matrix ((Fin leading ⊕ Fin trailing) → Bool) ((Fin leading ⊕ Fin trailing) → Bool) ℂ)).submatrix e e) := by
  have h := brickworkStrip_eq (Unpaired := Fin leading ⊕ Fin trailing) g
  refine ⟨h.1, ?_⟩
  rw [orderedBrickworkStrip, h.2, Matrix.submatrix_smul]
  rfl

theorem orderedBrickworkStrip_identity (leading pairs trailing : ℕ) :
    orderedBrickworkStrip leading pairs trailing (fun _ => .identity) = 1 := by
  simpa only [BrickworkTileInstruction.phase, Finset.prod_const_one, one_smul,
    BrickworkTileInstruction.ideal, rowTensor_one, Matrix.one_kronecker_one,
    Matrix.submatrix_one_equiv] using
    (orderedBrickworkStrip_eq leading pairs trailing (fun _ => .identity)).2

/-- Strip `s` uses the two public vertical edge columns with the parity matching
of `s`. This is the coordinate congruence connecting the tile to the public sweep. -/
theorem brickworkVertical_strip (s row : ℕ) :
    brickworkVertical row (4 * s + 2) = decide (row % 2 = s % 2) ∧
      brickworkVertical row (4 * s + 4) = decide (row % 2 = s % 2) := by
  unfold brickworkVertical
  by_cases hr : row % 2 = 0 <;> by_cases hs : s % 2 = 0
  all_goals
    simp only [hr, if_false, if_true]
    constructor <;> apply Bool.decide_congr <;> omega

def brickworkPairs (rows leading : ℕ) : ℕ := (rows - leading) / 2

def brickworkTrailing (rows leading : ℕ) : ℕ := (rows - leading) % 2

theorem brickworkRowLayout_width (rows leading : ℕ) (h : leading ≤ rows) :
    leading + (brickworkPairs rows leading * 2 + brickworkTrailing rows leading) = rows := by
  unfold brickworkPairs brickworkTrailing
  have hDiv := Nat.div_add_mod (rows - leading) 2
  omega

/-- Every allowed vertical edge belongs to the adjacent row pair indexed by the
integer quotient of its upper row after the leading endpoint. -/
theorem brickworkRowLayout_find_pair (rows row leading : ℕ) (h : row + 1 < rows)
    (hlead : leading ≤ 1) (hparity : row % 2 = leading) :
    ∃ i : Fin (brickworkPairs rows leading), row = leading + 2 * i.val := by
  have hsub : leading ≤ row := by omega
  have heven : (row - leading) % 2 = 0 := by omega
  have hquot : (row - leading) / 2 < brickworkPairs rows leading := by unfold brickworkPairs; omega
  refine ⟨⟨(row - leading) / 2, hquot⟩, ?_⟩
  change row = leading + 2 * ((row - leading) / 2)
  omega

end QSampVerif
