import Theorems.Lem_QSampVerif_HNMixedNormalSoundness

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def xyWord (useY : Bool) (d : Qubits 9) : ExtendedPauli 9 :=
  if useY then ExtendedPauli.yWord d else ExtendedPauli.xWord d

def xyAxis (useY : Bool) : Axis := if useY then Y else X

def xyRightMask (useY : Bool) (g d : Qubits 9) : Qubits 9 :=
  if useY then remainderMask g d else overlapMask g d

def xyRightSign (useY : Bool) (g z d : Qubits 9) : Bool :=
  xor (dotBits z d) (if useY then false else dotBits g d)

theorem rightMul_xyWord_word (h : ExtendedPauli 9) (useY : Bool) (d : Qubits 9) :
    let g := fun i => (h.word i).g
    let c := xyRightMask useY g d
    (h * xyWord useY d).word = fun i =>
      ⟨xor (h.word i).x (d i), g i, xor (c i) (h.word i).z⟩ := by
  dsimp only
  funext i
  rw [ExtendedPauli.mul_word]
  cases useY <;> cases hz : (h.word i).z <;> cases hg : (h.word i).g <;> cases hd : d i <;>
    simp [xyWord, xyRightMask, ExtendedPauli.xWord, ExtendedPauli.yWord, ExtendedPauliLetter.product,
      overlapMask, remainderMask, hz, hg, hd]

private theorem weight_overlap_toNat {k : ℕ} (a b : Qubits k) :
    (∑ i : Fin k, (a i && b i).toNat) = hammingWeight (overlapMask a b) := by
  calc
    _ = ∑ i : Fin k, if overlapMask a b i = true then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      unfold overlapMask
      cases a i <;> cases b i <;> rfl
    _ = _ := Finset.sum_boole _ _

private theorem weightOverlap_double (a b : Qubits 9) :
    2 * (hammingWeight (overlapMask a b) : ZMod 4) = if dotBits a b then 2 else 0 := by
  have h (t : ZMod 4) : 2 * t = if t.val.testBit 0 then 2 else 0 := by decide +revert
  rw [h, (weight_phase_bits (overlapMask a b)).1, overlap_parity]

private theorem centralSign_add (a b : Bool) :
    (if a then (2 : ZMod 4) else 0) + (if b then 2 else 0) = if xor a b then 2 else 0 := by
  cases a <;> cases b <;> decide

/-- Exact central exponent after multiplying the group word by X or Y. -/
theorem rightMul_xyWord_phase (h : ExtendedPauli 9) (useY : Bool) (d : Qubits 9) :
    let g := fun i => (h.word i).g
    let z := fun i => (h.word i).z
    let c := xyRightMask useY g d
    let sign := xyRightSign useY g z d
    (h * xyWord useY d).phase = h.phase + (hammingWeight c : ZMod 4) + (if sign then 2 else 0) := by
  let g := fun i => (h.word i).g
  let z := fun i => (h.word i).z
  let C := overlapMask g d
  let D := remainderMask g d
  let Z : ZMod 4 := if dotBits z d then 2 else 0
  have hTerm (i : Fin 9) : ExtendedPauliLetter.phaseTwist (h.word i) ((xyWord useY d).word i) =
      ((2 * (z i && d i).toNat : ℕ) : ZMod 4) + ((3 * (g i && d i).toNat : ℕ) : ZMod 4) := by
    cases useY <;> simp [xyWord, ExtendedPauli.xWord, ExtendedPauli.yWord, ExtendedPauliLetter.phaseTwist, z, g]
  have hSumZ : (∑ i : Fin 9, ((2 * (z i && d i).toNat : ℕ) : ZMod 4)) = Z := by
    rw [overlapCentralPhase]
    dsimp only [Z]
    cases dotBits z d <;> rfl
  have hSumG : (∑ i : Fin 9, ((3 * (g i && d i).toNat : ℕ) : ZMod 4)) = 3 * (hammingWeight C : ZMod 4) := by
    rw [← Nat.cast_sum, ← Finset.mul_sum, weight_overlap_toNat, Nat.cast_mul]
    rfl
  have hSumW : (hammingWeight d : ZMod 4) = (hammingWeight C : ZMod 4) + (hammingWeight D : ZMod 4) := by
    rw [← Nat.cast_add, hammingWeight_overlap_add_remainder]
  change (h * xyWord useY d).phase = h.phase + (hammingWeight (xyRightMask useY g d) : ZMod 4) +
    (if xyRightSign useY g z d then 2 else 0)
  rw [ExtendedPauli.mul_phase]
  simp_rw [hTerm]
  rw [Finset.sum_add_distrib, hSumZ, hSumG]
  cases useY
  · change h.phase + 0 + (Z + 3 * (hammingWeight C : ZMod 4)) =
      h.phase + (hammingWeight C : ZMod 4) + (if xor (dotBits z d) (dotBits g d) then 2 else 0)
    have hC : 2 * (hammingWeight C : ZMod 4) = if dotBits g d then 2 else 0 := weightOverlap_double g d
    rw [← centralSign_add, ← hC]
    change h.phase + 0 + (Z + 3 * (hammingWeight C : ZMod 4)) =
      h.phase + (hammingWeight C : ZMod 4) + (Z + 2 * (hammingWeight C : ZMod 4))
    ring
  · change h.phase + (hammingWeight d : ZMod 4) + (Z + 3 * (hammingWeight C : ZMod 4)) =
      h.phase + (hammingWeight D : ZMod 4) + (if xor (dotBits z d) false then 2 else 0)
    rw [Bool.xor_false, hSumW]
    change h.phase + ((hammingWeight C : ZMod 4) + (hammingWeight D : ZMod 4)) +
      (Z + 3 * (hammingWeight C : ZMod 4)) = h.phase + (hammingWeight D : ZMod 4) + Z
    calc
      _ = h.phase + (hammingWeight D : ZMod 4) + Z + 4 * (hammingWeight C : ZMod 4) := by ring
      _ = _ := by rw [show (4 : ZMod 4) = 0 from by decide, zero_mul, add_zero]

theorem compiledPauliMatrix_rightMul_xyWord {n : ℕ} (B : RoundStep n) (j : Fin 9) (h : ExtendedPauli 9)
    (useY : Bool) (d : Qubits 9) :
    let x := fun i => (h.word i).x
    let g := fun i => (h.word i).g
    let z := fun i => (h.word i).z
    let c := xyRightMask useY g d
    let sign := xyRightSign useY g z d
    compiledPauliMatrix B j (h * xyWord useY d) =
      answerSign sign • (pauliPhasePower B j (h.phase + (hammingWeight c : ZMod 4)) *
        pauliBasisMatrix B X (fun i => xor (x i) (d i)) * pauliBasisMatrix B G g *
        pauliBasisMatrix B Z (fun i => xor (c i) (z i))) := by
  dsimp only
  simp only [compiledPauliMatrix, pauliNormalMatrix, rightMul_xyWord_phase, rightMul_xyWord_word,
    pauliPhasePower_add_even, Matrix.smul_mul, Matrix.mul_assoc]

theorem compiledPauliMatrix_xWord {n k : ℕ} (B : RoundStep n) (j : Fin k) (a : Qubits k) :
    compiledPauliMatrix B j (ExtendedPauli.xWord a) = pauliBasisMatrix B X a := by
  simp [compiledPauliMatrix, pauliNormalMatrix, ExtendedPauli.xWord, pauliPhasePower_zero, pauliBasisMatrix_zero]

end QSampVerif.HNTest
