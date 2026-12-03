import Theorems.Lem_QSampVerif_HNCompiledPauliWord

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

theorem pauliBasisMatrix_zero {n k : ℕ} (B : RoundStep n) (W : Axis) :
    pauliBasisMatrix B W (fun _ : Fin k => false) = 1 := by
  have hMask : reportMask (w := B.outW.length) (fun _ : Fin k => false) = [] := by
    unfold reportMask
    simp
  unfold pauliBasisMatrix
  rw [hMask]
  change B.responseSign (pureBasisCode k W) (fun _ => false) = 1
  simp [RoundStep.responseSign, RoundStep.responseEffect]

theorem pauliPhasePower_zero {n k : ℕ} (B : RoundStep n) (j : Fin k) :
    pauliPhasePower B j 0 = 1 := by
  have h₀ : (0 : ZMod 4).val.testBit 0 = false := by decide
  have h₁ : (0 : ZMod 4).val.testBit 1 = false := by decide
  simp [pauliPhasePower, h₀, h₁, answerSign]

theorem compiledPauliMatrix_zWord {n k : ℕ} (B : RoundStep n) (j : Fin k) (a : Qubits k) :
    compiledPauliMatrix B j (ExtendedPauli.zWord a) = pauliBasisMatrix B Z a := by
  simp [compiledPauliMatrix, pauliNormalMatrix, ExtendedPauli.zWord, pauliPhasePower_zero, pauliBasisMatrix_zero]

/-- Right multiplication by the exact linear Z family has zero
representation defect in the physical normal form. -/
theorem compiledPauliMatrix_mul_zWord {n k : ℕ} (B : RoundStep n) (j : Fin k) (g : ExtendedPauli k) (a : Qubits k) :
    compiledPauliMatrix B j g * compiledPauliMatrix B j (ExtendedPauli.zWord a) =
      compiledPauliMatrix B j (g * ExtendedPauli.zWord a) := by
  have hPhase : (g * ExtendedPauli.zWord a).phase = g.phase := by
    simp [ExtendedPauli.zWord, ExtendedPauliLetter.phaseTwist]
  have hX : (fun i => ((g * ExtendedPauli.zWord a).word i).x) = (fun i => (g.word i).x) := by
    funext i
    simp [ExtendedPauli.zWord, ExtendedPauliLetter.product]
  have hG : (fun i => ((g * ExtendedPauli.zWord a).word i).g) = (fun i => (g.word i).g) := by
    funext i
    simp [ExtendedPauli.zWord, ExtendedPauliLetter.product]
  have hZ : (fun i => ((g * ExtendedPauli.zWord a).word i).z) = (fun i => xor (g.word i).z (a i)) := by
    funext i
    simp [ExtendedPauli.zWord, ExtendedPauliLetter.product]
  rw [compiledPauliMatrix_zWord]
  simp only [compiledPauliMatrix, pauliNormalMatrix, hPhase, hX, hG, hZ, Matrix.mul_assoc, pauliBasisMatrix_xor]

end QSampVerif.HNTest
