import Theorems.Lem_QSampVerif_BrickworkSchedule

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker

/-- All instructions share the identical public four-transition tile. -/
inductive BrickworkTileInstruction where
  | identity | upperH | lowerH | upperT | lowerT | upperCNOT | lowerCNOT
  deriving DecidableEq

namespace BrickworkTileInstruction

def angles : BrickworkTileInstruction → (Fin 4 → ZMod 8) × (Fin 4 → ZMod 8)
  | .identity => (![0, 0, 0, 0], ![0, 0, 0, 0])
  | .upperH => (![2, 2, 2, 0], ![0, 0, 0, 0])
  | .lowerH => (![0, 0, 0, 0], ![2, 2, 2, 0])
  | .upperT => (![1, 0, 0, 0], ![0, 0, 0, 0])
  | .lowerT => (![0, 0, 0, 0], ![1, 0, 0, 0])
  | .upperCNOT => (![0, 0, 2, 0], ![0, 2, 0, 6])
  | .lowerCNOT => (![0, 2, 0, 6], ![0, 0, 2, 0])

noncomputable def ideal : BrickworkTileInstruction → Matrix (Bool × Bool) (Bool × Bool) ℂ
  | .identity => 1
  | .upperH => hadamard ⊗ₖ (1 : Matrix Bool Bool ℂ)
  | .lowerH => (1 : Matrix Bool Bool ℂ) ⊗ₖ hadamard
  | .upperT => gateT ⊗ₖ (1 : Matrix Bool Bool ℂ)
  | .lowerT => (1 : Matrix Bool Bool ℂ) ⊗ₖ gateT
  | .upperCNOT => cnot
  | .lowerCNOT => Matrix.of fun (x y : Bool × Bool) =>
      if x.2 = y.2 ∧ x.1 = xor y.1 y.2 then 1 else 0

noncomputable def phase : BrickworkTileInstruction → ℂ
  | .upperH | .lowerH => brickworkHadamardPhase
  | _ => 1

theorem phase_norm (g : BrickworkTileInstruction) : ‖g.phase‖ = 1 := by
  cases g <;> simp [phase, brickworkHadamardPhase_norm]

theorem tile_eq (g : BrickworkTileInstruction) : brickworkTile g.angles.1 g.angles.2 = g.phase • g.ideal := by
  cases g
  · simpa only [angles, phase, ideal, one_smul] using brickworkTile_identity
  · exact brickworkTile_upper_H
  · exact brickworkTile_lower_H
  · simpa only [angles, phase, ideal, one_smul] using brickworkTile_upper_T
  · simpa only [angles, phase, ideal, one_smul] using brickworkTile_lower_T
  · simpa only [angles, phase, ideal, one_smul] using brickworkTile_cnot
  · simpa only [angles, phase, ideal, one_smul] using brickworkTile_cnot_lowerControl

end BrickworkTileInstruction

private abbrev StripBasis (Pairs Unpaired : Type*) := (Pairs → Bool × Bool) × (Unpaired → Bool)

noncomputable def brickworkStripHorizontal {Pairs Unpaired : Type*} [Fintype Pairs] [Fintype Unpaired]
    (g : Pairs → BrickworkTileInstruction) (column : Fin 4) :
    Matrix (StripBasis Pairs Unpaired) (StripBasis Pairs Unpaired) ℂ :=
  rowTensor (fun i => brickworkStep ((g i).angles.1 column) ⊗ₖ brickworkStep ((g i).angles.2 column)) ⊗ₖ
    rowTensor (fun _ : Unpaired => hadamard)

noncomputable def brickworkStripVertical (Pairs Unpaired : Type*) [Fintype Pairs] [Fintype Unpaired] [DecidableEq Unpaired] :
    Matrix (StripBasis Pairs Unpaired) (StripBasis Pairs Unpaired) ℂ :=
  rowTensor (fun _ : Pairs => controlled pauliZ) ⊗ₖ (1 : Matrix (Unpaired → Bool) (Unpaired → Bool) ℂ)

/-- One strip of the physical public template, with a matching of disjoint adjacent
pairs and explicit identity propagation on endpoint rows outside the matching. -/
noncomputable def brickworkStrip {Pairs Unpaired : Type*}
    [Fintype Pairs] [Fintype Unpaired] [DecidableEq Pairs] [DecidableEq Unpaired]
    (g : Pairs → BrickworkTileInstruction) :
    Matrix (StripBasis Pairs Unpaired) (StripBasis Pairs Unpaired) ℂ :=
  let V := brickworkStripVertical Pairs Unpaired
  let J := brickworkStripHorizontal (Unpaired := Unpaired) g
  V * (J 3 * J 2) * V * (J 1 * J 0)

/-- Every strip implements the prescribed gates on its disjoint pairs and the
identity on all remaining rows, with one global unit phase. The matrix identity
applies directly to arbitrary entangled inputs on the entire strip. -/
theorem brickworkStrip_eq {Pairs Unpaired : Type*}
    [Fintype Pairs] [Fintype Unpaired] [DecidableEq Pairs] [DecidableEq Unpaired]
    (g : Pairs → BrickworkTileInstruction) :
    let c := ∏ i, (g i).phase
    ‖c‖ = 1 ∧
      brickworkStrip (Unpaired := Unpaired) g = c •
        (rowTensor (fun i => (g i).ideal) ⊗ₖ (1 : Matrix (Unpaired → Bool) (Unpaired → Bool) ℂ)) := by
  have hPair : brickworkStrip (Unpaired := Unpaired) g =
      rowTensor (fun i => brickworkTile (g i).angles.1 (g i).angles.2) ⊗ₖ
        (1 : Matrix (Unpaired → Bool) (Unpaired → Bool) ℂ) := by
    simp only [brickworkStrip, brickworkStripVertical, brickworkStripHorizontal, ← Matrix.mul_kronecker_mul,
      rowTensor_mul, hadamard_mul_self, rowTensor_one, Matrix.one_mul, Matrix.mul_one, brickworkTile]
  constructor
  · simp only [Complex.norm_prod, BrickworkTileInstruction.phase_norm, Finset.prod_const_one]
  · simp only [hPair, BrickworkTileInstruction.tile_eq, rowTensor_smul, Matrix.smul_kronecker]

end QSampVerif
