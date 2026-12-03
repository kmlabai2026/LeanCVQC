import Theorems.Lem_QSampVerif_HNGroupRigidity

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- The compiled normal form on the original prover wires. A native scalar
minus sign acts on any chosen wire independently of its state. -/
def compiledPauliCoreWord {n : ℕ} (B : RoundStep n) (j : Fin 9) (g : ExtendedPauli 9) (wire : Fin n) : Layered n :=
  pauliNormalWord B g.word ++ (if g.phase.val.testBit 0 then pauliPhaseWord B j else []) ++
    (if g.phase.val.testBit 1 then nativeNegation wire else [])

theorem compiledPauliCoreWord_run {n : ℕ} (B : RoundStep n) (j : Fin 9) (g : ExtendedPauli 9)
    (wire : Fin n) (z : QState n) :
    runLayered (compiledPauliCoreWord B j g wire) z = compiledPauliMatrix B j g *ᵥ z := by
  have hAppend (u v : Layered n) (ψ : QState n) : runLayered (u ++ v) ψ = runLayered v (runLayered u ψ) := List.foldl_append
  have hSign (b : Bool) (ψ : QState n) : runLayered (if b then nativeNegation wire else []) ψ = answerSign b • ψ := by
    cases b
    · simp [answerSign, runLayered]
    · simp [answerSign, nativeNegation_run]
  have hPower (b : Bool) (ψ : QState n) : runLayered (if b then pauliPhaseWord B j else []) ψ =
      (if b then pauliPhaseOperator B j else 1) *ᵥ ψ := by
    cases b
    · simp [runLayered]
    · simp [pauliPhaseWord_run]
  simp only [compiledPauliCoreWord, hAppend, hSign, hPower, pauliNormalWord_run, Matrix.mulVec_mulVec,
    compiledPauliMatrix, pauliPhasePower, Matrix.smul_mul, Matrix.smul_mulVec]

theorem compiledPauliCoreWord_size_le {n : ℕ} (B : RoundStep n) (j : Fin 9) (g : ExtendedPauli 9)
    (wire : Fin n) : numInstr (compiledPauliCoreWord B j g wire) ≤ 6 * parityFactorBudget B + 6 := by
  have hAppend (u v : Layered n) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
  have h (w : Axis) (a : Qubits 9) : numInstr (pauliBasisWord B w a) ≤ parityFactorBudget B :=
    pauliBasisWord_numInstr_le _ _ _
  have hNormal : numInstr (pauliNormalWord B g.word) ≤ 3 * parityFactorBudget B := by
    have h₁ := h Z (fun i => (g.word i).z)
    have h₂ := h G (fun i => (g.word i).g)
    have h₃ := h X (fun i => (g.word i).x)
    simp only [pauliNormalWord, hAppend]
    omega
  have hPhase : numInstr (if g.phase.val.testBit 0 then pauliPhaseWord B j else []) ≤ 3 * parityFactorBudget B := by
    split
    · have h₁ := h X (coordinateMask j)
      have h₂ := h Z (coordinateMask j)
      have h₃ := h Y (coordinateMask j)
      simp only [pauliPhaseWord, hAppend]
      omega
    · exact Nat.zero_le _
  have hNeg : numInstr (if g.phase.val.testBit 1 then nativeNegation wire else []) ≤ 6 := by
    split
    · change 6 ≤ 6
      decide
    · exact Nat.zero_le _
  simp only [compiledPauliCoreWord, hAppend]
  omega

theorem compiledPauliMatrix_one {n : ℕ} (B : RoundStep n) (j : Fin 9) :
    compiledPauliMatrix B j (1 : ExtendedPauli 9) = 1 := by
  change pauliPhasePower B j 0 *
    (pauliBasisMatrix B X (fun _ : Fin 9 => false) * pauliBasisMatrix B G (fun _ : Fin 9 => false) *
      pauliBasisMatrix B Z (fun _ : Fin 9 => false)) = 1
  simp [pauliPhasePower_zero, pauliBasisMatrix_zero]

end QSampVerif.HNTest
