import Theorems.Lem_QSampVerif_BrickworkRowLayout
import Theorems.Lem_QSampVerif_RealCopySweep

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker

/-- A retained real-copy wire carries its exact physical X and T exponents. -/
abbrev RealCopyWireKey := ZMod 2 × ZMod 8

noncomputable def realCopyWirePad (k : RealCopyWireKey) : Matrix Bool Bool ℂ := padXT k.1 k.2

/-- The product pad on all the live wires, in their original row order. -/
noncomputable def realCopyRowPad {rows : ℕ} (key : Fin rows → RealCopyWireKey) :
    Matrix (Qubits rows) (Qubits rows) ℂ := rowTensor fun row => realCopyWirePad (key row)

/-- Physical CZ on each disjoint pair in the current matching. -/
noncomputable def realCopyVerticalMatching (leading pairs trailing : ℕ) :
    Matrix (Qubits (leading + (pairs * 2 + trailing))) (Qubits (leading + (pairs * 2 + trailing))) ℂ :=
  let e := brickworkRowGrouping leading pairs trailing
  ((rowTensor fun _ : Fin pairs => controlled pauliZ) ⊗ₖ
    (1 : Matrix ((Fin leading ⊕ Fin trailing) → Bool) _ ℂ)).submatrix e e

private def matchingKeys (p q : RealCopyWireKey) : RealCopyWireKey × RealCopyWireKey :=
  let k := updateCZ p.1 p.2 q.1 q.2
  ((k.1, k.2.1), (k.2.2.1, k.2.2.2))

/-- A vertical matching updates the two exponents at each paired endpoint and
leaves the unpaired leading and trailing rows at their existing pads. -/
def realCopyVerticalMatchingKey (leading pairs trailing : ℕ)
    (key : Fin (leading + (pairs * 2 + trailing)) → RealCopyWireKey) :
    Fin (leading + (pairs * 2 + trailing)) → RealCopyWireKey :=
  let a := brickworkRowAddresses leading pairs trailing
  fun row => match a.symm row with
    | .inl (j, side) =>
      let k := matchingKeys (key (a (.inl (j, false)))) (key (a (.inl (j, true))))
      if side then k.2 else k.1
    | .inr _ => key row

private theorem verticalKey_upper (leading pairs trailing : ℕ)
    (key : Fin (leading + (pairs * 2 + trailing)) → RealCopyWireKey) (j : Fin pairs) :
    let a := brickworkRowAddresses leading pairs trailing
    realCopyVerticalMatchingKey leading pairs trailing key (a (.inl (j, false))) =
      (matchingKeys (key (a (.inl (j, false)))) (key (a (.inl (j, true))))).1 := by
  simp [realCopyVerticalMatchingKey]

private theorem verticalKey_lower (leading pairs trailing : ℕ)
    (key : Fin (leading + (pairs * 2 + trailing)) → RealCopyWireKey) (j : Fin pairs) :
    let a := brickworkRowAddresses leading pairs trailing
    realCopyVerticalMatchingKey leading pairs trailing key (a (.inl (j, true))) =
      (matchingKeys (key (a (.inl (j, false)))) (key (a (.inl (j, true))))).2 := by
  simp [realCopyVerticalMatchingKey]

private theorem verticalKey_unpaired (leading pairs trailing : ℕ)
    (key : Fin (leading + (pairs * 2 + trailing)) → RealCopyWireKey) (j : Fin leading ⊕ Fin trailing) :
    let a := brickworkRowAddresses leading pairs trailing
    realCopyVerticalMatchingKey leading pairs trailing key (a (.inr j)) = key (a (.inr j)) := by
  simp [realCopyVerticalMatchingKey]

/-- The complete vertical matching transports the physical pads by the published
CZ rule. Its phase is independent of the quantum state, including all entangled rows. -/
theorem realCopyVerticalMatching_transport (leading pairs trailing : ℕ)
    (key : Fin (leading + (pairs * 2 + trailing)) → RealCopyWireKey) :
    let V := realCopyVerticalMatching leading pairs trailing
    ∃ c : ℂ, ‖c‖ = 1 ∧ V * realCopyRowPad key =
      c • (realCopyRowPad (realCopyVerticalMatchingKey leading pairs trailing key) * V) := by
  classical
  let a := brickworkRowAddresses leading pairs trailing
  let p j := key (a (.inl (j, false)))
  let q j := key (a (.inl (j, true)))
  let CZ := controlled pauliZ
  have hPair (j : Fin pairs) : ∃ c : ℂ, ‖c‖ = 1 ∧
      CZ * (realCopyWirePad (p j) ⊗ₖ realCopyWirePad (q j)) =
        c • ((realCopyWirePad (matchingKeys (p j) (q j)).1 ⊗ₖ
          realCopyWirePad (matchingKeys (p j) (q j)).2) * CZ) :=
    encryptedCZ_pad_order (p j).1 (q j).1 (p j).2 (q j).2
  choose co hNorm hEq using hPair
  refine ⟨∏ j, co j, by simp only [Complex.norm_prod, hNorm, Finset.prod_const_one], ?_⟩
  simp only [realCopyVerticalMatching, realCopyRowPad, brickworkRowGrouping_rowTensor,
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    verticalKey_upper, verticalKey_lower, verticalKey_unpaired, rowTensor_mul]
  simp only [p, q, CZ, a] at hEq
  simp only [hEq, rowTensor_smul, Matrix.smul_kronecker]
  ext x y
  rfl

end QSampVerif
