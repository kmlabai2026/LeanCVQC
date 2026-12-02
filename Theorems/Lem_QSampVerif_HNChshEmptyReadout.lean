import Theorems.Lem_QSampVerif_HNChshCpaComparison

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private theorem emptyReadout_sign {n : ℕ} (s : RoundStep n) (h : s.outW = []) (m : Str) :
    s.responseSign m reportBit = 1 := by
  rcases s with ⟨u, g, w⟩
  change w = [] at h
  subst w
  simp [RoundStep.responseSign, RoundStep.responseEffect, reportBit]

/-- If the prover supplies an empty second report, both native observables
are the identity and their effect has exactly the incoming weight. -/
theorem cliffordChshHiding_emptyReadout {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (hOut : second.outW = []) (ψ : QState n) {η : ℝ} (hη : 0 ≤ η) :
    CliffordChshHiding S κ L first second ψ η := by
  have hEffect : chshEffect second = 1 := by
    simp only [chshEffect, emptyReadout_sign second hOut, Matrix.one_mul]
    module
  have hMass (b : Bool) : chshExperimentValue S κ L first second ψ b = bornWeight ψ := by
    rw [chshExperimentValue_eq_trace, hEffect, chshExpect_sum]
    rw [← compiledCHSHFirstState_sum S κ L (Question.frameWidth 9) first (chshFirstQuestion b) ψ]
    apply Finset.sum_congr rfl
    intro r _
    let φ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (chshFirstQuestion b) ψ r
    have h := refMass_ket φ (1 : Matrix (Qubits n) (Qubits n) ℂ)
    simpa only [chshExpect, refMass, bornWeight, Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one,
      Matrix.one_mulVec] using h
  rw [cliffordChshHiding_iff, hMass false, hMass true, sub_self, abs_zero]
  exact hη

end QSampVerif.HNTest
