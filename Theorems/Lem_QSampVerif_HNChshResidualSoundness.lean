import Theorems.Lem_QSampVerif_HNGroupRigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

theorem compiledCliffordChshScore_lower {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε : ℝ)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode) :
    1 / 2 + Real.sqrt 2 / 4 - 6 * (ε + ((2 : ℝ)^bits)⁻¹) ≤
      compiledCliffordChshScore S κ L first B (runLayered prep (zeroState n)) decode := by
  let ψ := runLayered prep (zeroState n)
  let s (i : Fin 6) := cliffordItemScore S κ L first B ψ i decode
  have hψ : bornWeight ψ = 1 := (runLayered_preserves_born_weight prep _).trans (bornWeight_zeroState n)
  have hMass (i : Fin 6) : s i ≤ 1 := (cliffordItemScore_le_mass S κ L first B ψ i decode).trans (le_of_eq hψ)
  have hSwitch := (abs_le.mp (sampledCliffordScore_precision_error S κ L bits first B ψ decode)).2
  rw [hψ, mul_one, idealCliffordScore_eq_items (decode := decode)] at hSwitch
  have hMain : (22 + Real.sqrt 2) / 24 - ε ≤ (1 / 6 : ℝ) * (∑ i, s i) + ((2 : ℝ)^bits)⁻¹ :=
    hScore.trans ((sub_le_iff_le_add.mp hSwitch).trans_eq (add_comm _ _))
  rw [Fin.sum_univ_six] at hMain
  have hTarget : s 4 = compiledCliffordChshScore S κ L first B ψ decode := cliffordItemScore_chsh (decode := decode) _ _ _ _ _ _
  rw [← hTarget]
  linarith only [hMain, hMass 0, hMass 1, hMass 2, hMass 3, hMass 5]

/-- The lower bound on the literal source score also bounds the measured
CHSH sum of squares on its encrypted X question. -/
theorem compiledCliffordChshX_residual_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode) :
    let ℓ := Question.frameWidth 9
    let F := B.responseSign (chshSecondQuestion false) reportBit
    let G := B.responseSign (chshSecondQuestion true) reportBit
    let q := chshFirstQuestion true
    let φ := compiledCHSHFirstState S κ L ℓ first q (runLayered prep (zeroState n))
    (∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length,
      bornWeight (chshResidual F G (-1) (if compiledCHSHFirstBit S κ L ℓ reportBit r q decode then -1 else 1) *ᵥ φ r)) ≤
        2 * η + 48 * Real.sqrt 2 * (ε + ((2 : ℝ)^bits)⁻¹) := by
  let ℓ := Question.frameWidth 9
  let F := B.responseSign (chshSecondQuestion false) reportBit
  let G := B.responseSign (chshSecondQuestion true) reportBit
  let ψ := runLayered prep (zeroState n)
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let φ (x : Bool) : R → QState n := compiledCHSHFirstState S κ L ℓ first (chshFirstQuestion x) ψ
  let lab (x : Bool) (r : R) := compiledCHSHFirstBit S κ L ℓ reportBit r (chshFirstQuestion x) decode
  let ρ (x : Bool) (r : R) := Matrix.vecMulVec (φ x r) (star (φ x r))
  let s (x : Bool) (r : R) : ℝ := if lab x r then -1 else 1
  let δ := ε + ((2 : ℝ)^bits)⁻¹
  let corr := (∑ i : R, s false i * chshExpect (G + F) (ρ false i)) +
    (∑ i : R, s true i * chshExpect (G - F) (ρ true i))
  have hψ : bornWeight ψ = 1 := (runLayered_preserves_born_weight prep _).trans (bornWeight_zeroState n)
  have hTotal (x : Bool) : (∑ r : R, bornWeight (φ x r)) = 1 :=
    (compiledCHSHFirstState_sum S κ L ℓ first (chshFirstQuestion x) ψ).trans hψ
  have hMass (x : Bool) (r : R) : (ρ x r).trace.re = bornWeight (φ x r) := by
    simpa only [ρ, refMass, Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one, Matrix.one_mulVec, bornWeight] using
      refMass_ket (φ x r) (1 : Matrix (Qubits n) (Qubits n) ℂ)
  have hTrace (x : Bool) : (∑ r : R, ρ x r).trace.re = 1 := by simp only [Matrix.trace_sum, Complex.re_sum, hMass, hTotal]
  have hSign (x : Bool) (r : R) : s x r * s x r = 1 := by
    unfold s
    cases lab x r <;> norm_num
  have hLow := compiledCliffordChshScore_lower S κ L bits first B prep decode ε hScore
  have hWin : compiledCliffordChshScore S κ L first B ψ decode ≤ compiledCHSHReportWin B chshSecondQuestion reportBit lab φ := by
    unfold compiledCliffordChshScore compiledCHSHReportWin
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      compiledChshTrial_le_parity S κ L first B ψ x y decode
  have hRep := (hLow.trans hWin)
  rw [compiledCHSHReportWin_eq B chshSecondQuestion reportBit lab φ hTotal] at hRep
  change 1 / 2 + Real.sqrt 2 / 4 - 6 * δ ≤ 1 / 2 + corr / 8 at hRep
  have hCorr : 2 * Real.sqrt 2 - 48 * δ ≤ corr := by linarith only [hRep]
  have hSq := compiledCHSH_sum_of_squares F G (B.responseSign_hermitian _ _) (B.responseSign_hermitian _ _)
    (B.responseSign_square _ _) (B.responseSign_square _ _) (ρ false) (ρ true) (s false) (s true)
    (hSign false) (hSign true) (hTrace false) (hTrace true)
  let D := chshExpect (G * F + F * G) (∑ r : R, ρ false r) -
    chshExpect (G * F + F * G) (∑ r : R, ρ true r)
  have hD : D / 2 ≤ 2 * η := by
    have h : |chshExpect ((1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) + (G * F + F * G))) (∑ r : R, ρ false r) -
        chshExpect ((1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) + (G * F + F * G))) (∑ r : R, ρ true r)| ≤ η := hChsh
    simp only [chshExpect, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul,
      Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, hTrace] at h
    unfold D
    simp only [chshExpect, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
    linarith only [(abs_le.mp h).2]
  have hGood : 0 ≤ ∑ r : R, refMass (ρ false r) (chshResidual F G 1 (s false r)) := by
    apply Finset.sum_nonneg
    intro r _
    unfold ρ
    rw [refMass_ket]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hBound := mul_le_mul_of_nonneg_left hCorr (Real.sqrt_nonneg 2)
  have hRoot : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hTotalResidual :
      (∑ r : R, refMass (ρ true r) (chshResidual F G (-1) (s true r))) ≤ 2 * η + 48 * Real.sqrt 2 * δ := by
    change _ + _ = 4 + D / 2 - Real.sqrt 2 * corr at hSq
    nlinarith only [hSq, hD, hGood, hBound, hRoot]
  have hEach (r : R) : refMass (ρ true r) (chshResidual F G (-1) (s true r)) =
      bornWeight (chshResidual F G (-1) (s true r) *ᵥ φ true r) := refMass_ket _ _
  simp only [hEach] at hTotalResidual
  exact hTotalResidual

end QSampVerif.HNTest
