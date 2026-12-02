import Theorems.Lem_QSampVerif_BrickworkStrip

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker

private abbrev Pair := Bool × Bool

private def pairedWire (upper : Bool) (B : Matrix Bool Bool ℂ) : Matrix Pair Pair ℂ :=
  if upper then B ⊗ₖ (1 : Matrix Bool Bool ℂ) else (1 : Matrix Bool Bool ℂ) ⊗ₖ B

private theorem pairedWire_mul (upper : Bool) (A B : Matrix Bool Bool ℂ) :
    pairedWire upper A * pairedWire upper B = pairedWire upper (A * B) := by
  cases upper <;> simp [pairedWire, ← Matrix.mul_kronecker_mul]

private theorem pairedWire_pow (upper : Bool) (A : Matrix Bool Bool ℂ) (n : ℕ) :
    pairedWire upper A ^ n = pairedWire upper (A ^ n) := by
  induction n with
  | zero => cases upper <;> simp [pairedWire]
  | succ n ih => rw [pow_succ, pow_succ, ih, pairedWire_mul]

private def tileH (upper : Bool) : BrickworkTileInstruction := if upper then .upperH else .lowerH

private def tileT (upper : Bool) : BrickworkTileInstruction := if upper then .upperT else .lowerT

private def tileCNOT (upper : Bool) : BrickworkTileInstruction := if upper then .upperCNOT else .lowerCNOT

/-- Exact brickwork words for every native gate acting on a pair. Phase S uses
two T tiles. X uses a Hadamard, four T tiles, and a final Hadamard. -/
def brickworkNativeTileWord : Instr 2 → List BrickworkTileInstruction
  | .h i => [tileH (i == 0)]
  | .s i => List.replicate 2 (tileT (i == 0))
  | .t i => [tileT (i == 0)]
  | .x i => [tileH (i == 0)] ++ List.replicate 4 (tileT (i == 0)) ++ [tileH (i == 0)]
  | .cnot i _ _ => [tileCNOT (i == 0)]

theorem brickworkNativeTileWord_length_le (g : Instr 2) : (brickworkNativeTileWord g).length ≤ 6 := by
  cases g <;> simp [brickworkNativeTileWord]

noncomputable def nativePairOperator : Instr 2 → Matrix Pair Pair ℂ
  | .h i => pairedWire (i == 0) hMat
  | .s i => pairedWire (i == 0) sMat
  | .t i => pairedWire (i == 0) tMat
  | .x i => pairedWire (i == 0) xMat
  | .cnot i _ _ => (tileCNOT (i == 0)).ideal

noncomputable def brickworkTileProduct (f : BrickworkTileInstruction → Matrix Pair Pair ℂ)
    (g : List BrickworkTileInstruction) : Matrix Pair Pair ℂ := (g.reverse.map f).prod

private theorem chronologicalProduct_append (f : BrickworkTileInstruction → Matrix Pair Pair ℂ)
    (a b : List BrickworkTileInstruction) : brickworkTileProduct f (a ++ b) =
      brickworkTileProduct f b * brickworkTileProduct f a := by
  simp [brickworkTileProduct, List.reverse_append, List.prod_append]

private theorem chronologicalProduct_repeat (f : BrickworkTileInstruction → Matrix Pair Pair ℂ)
    (g : BrickworkTileInstruction) (n : ℕ) :
    brickworkTileProduct f (List.replicate n g) = (f g) ^ n := by
  simp [brickworkTileProduct]

private theorem chronologicalProduct_singleton (f : BrickworkTileInstruction → Matrix Pair Pair ℂ)
    (g : BrickworkTileInstruction) : brickworkTileProduct f [g] = f g := by
  simp [brickworkTileProduct]

private theorem hMat_eq : hMat = hadamard := by
  ext i j
  cases i <;> cases j <;> simp [hMat, hadamard, Complex.ofReal_inv]

private theorem sMat_eq : sMat = phaseS := by
  ext i j
  cases i <;> cases j <;> simp [sMat, phaseS]

private theorem tMat_eq : tMat = gateT := by
  ext i j
  cases i <;> cases j <;> simp [tMat, gateT]

private theorem xMat_eq : xMat = pauliX := rfl

private theorem hadamard_z_hadamard : hadamard * pauliZ * hadamard = pauliX := by
  have h₂ : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
    rw [inv_pow, h, one_div]
  ext a b
  cases a <;> cases b <;> simp [hadamard, pauliZ, pauliX, Matrix.mul_apply] <;>
    ring_nf <;> simp [h₂]

private theorem tileH_ideal (upper : Bool) : (tileH upper).ideal = pairedWire upper hadamard := by
  cases upper <;> rfl

private theorem tileT_ideal (upper : Bool) : (tileT upper).ideal = pairedWire upper gateT := by
  cases upper <;> rfl

private theorem nativeTileWord_ideal (g : Instr 2) :
    brickworkTileProduct BrickworkTileInstruction.ideal (brickworkNativeTileWord g) = nativePairOperator g := by
  cases g with
  | h i => simp [brickworkNativeTileWord, nativePairOperator, brickworkTileProduct, tileH_ideal, hMat_eq]
  | s i =>
    rw [brickworkNativeTileWord, chronologicalProduct_repeat, tileT_ideal, pairedWire_pow, brickworkT_squared]
    simp only [nativePairOperator, sMat_eq]
  | t i => simp [brickworkNativeTileWord, nativePairOperator, brickworkTileProduct, tileT_ideal, tMat_eq]
  | x i =>
    simp only [brickworkNativeTileWord, nativePairOperator, chronologicalProduct_append,
      chronologicalProduct_repeat, chronologicalProduct_singleton]
    rw [← Matrix.mul_assoc]
    simp only [tileH_ideal, tileT_ideal, pairedWire_pow, gateT_pow_four_eq_pauliZ,
      pairedWire_mul, hadamard_z_hadamard, xMat_eq]
  | cnot i j h => simp [brickworkNativeTileWord, nativePairOperator, brickworkTileProduct]

noncomputable def brickworkPhysicalTile (g : BrickworkTileInstruction) : Matrix Pair Pair ℂ :=
  brickworkTile g.angles.1 g.angles.2

private theorem tileWord_phase (gs : List BrickworkTileInstruction) :
    brickworkTileProduct brickworkPhysicalTile gs = (gs.map BrickworkTileInstruction.phase).prod •
      brickworkTileProduct BrickworkTileInstruction.ideal gs := by
  induction gs with
  | nil => simp [brickworkTileProduct]
  | cons g gs ih =>
    rw [show g :: gs = [g] ++ gs from rfl, chronologicalProduct_append, chronologicalProduct_append, ih]
    simp only [brickworkTileProduct, List.reverse_singleton, List.map_singleton, List.prod_singleton,
       brickworkPhysicalTile, BrickworkTileInstruction.tile_eq,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp [mul_comm]

/-- The full pair pattern computes the selected native instruction with a unit
global phase. This includes every gate in the published Clifford+T instruction type. -/
theorem brickworkNativeTileWord_exact (g : Instr 2) :
    let a := ((brickworkNativeTileWord g).map BrickworkTileInstruction.phase).prod
    ‖a‖ = 1 ∧
      brickworkTileProduct brickworkPhysicalTile (brickworkNativeTileWord g) = a • nativePairOperator g := by
  refine ⟨?_, ?_⟩
  · generalize brickworkNativeTileWord g = gs
    induction gs with
    | nil => simp
    | cons g gs ih => simp [g.phase_norm, ih]
  · exact (tileWord_phase _).trans (congrArg (fun A => _ • A) (nativeTileWord_ideal _))

/-- The upper row is wire zero and the lower row is wire one. -/
def brickworkPairBits (p : Pair) : Qubits 2 := ![p.1, p.2]

@[simp] private theorem pairBits_zero (p : Pair) : brickworkPairBits p 0 = p.1 := rfl

@[simp] private theorem pairBits_one (p : Pair) : brickworkPairBits p 1 = p.2 := rfl

private theorem pairBits_update_zero (p : Pair) (b : Bool) :
    Function.update (brickworkPairBits p) 0 b = brickworkPairBits (b, p.2) := by
  funext i
  fin_cases i <;> simp [brickworkPairBits]

private theorem pairBits_update_one (p : Pair) (b : Bool) :
    Function.update (brickworkPairBits p) 1 b = brickworkPairBits (p.1, b) := by
  funext i
  fin_cases i <;> simp [brickworkPairBits]

private theorem pairedWire_apply (U : Matrix Bool Bool ℂ) (i : Fin 2)
    (ψ : QState 2) (p : Pair) :
    (pairedWire (i == 0) U).mulVec (ψ ∘ brickworkPairBits) p = apply1 U i ψ (brickworkPairBits p) := by
  rcases p with ⟨a, b⟩
  fin_cases i
  · simp [pairedWire, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, apply1, pairBits_update_zero]
  · cases a <;> simp [pairedWire, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, apply1, pairBits_update_one]

/-- The pair matrix acts on amplitudes with the exact native instruction convention. -/
theorem nativePairOperator_apply (g : Instr 2) (ψ : QState 2) (p : Pair) :
    (nativePairOperator g).mulVec (ψ ∘ brickworkPairBits) p = g.apply ψ (brickworkPairBits p) := by
  cases g with
  | h i => exact pairedWire_apply _ i ψ p
  | s i => exact pairedWire_apply _ i ψ p
  | t i => exact pairedWire_apply _ i ψ p
  | x i => exact pairedWire_apply _ i ψ p
  | cnot i j hij =>
    rcases p with ⟨a, b⟩
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals
      cases a <;> cases b <;>
        simp [nativePairOperator, tileCNOT, BrickworkTileInstruction.ideal, QAlgorithms.cnot,
          Instr.apply, cnotState, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          pairBits_update_zero, pairBits_update_one]

end QSampVerif
