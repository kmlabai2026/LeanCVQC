import Theorems.Lem_QSampVerif_CompiledCHSH
import Theorems.Lem_QSampVerif_RoundEffects

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private def bitSign (b : Bool) : ℝ := if b then -1 else 1

private noncomputable def selectedReportWeight {n : ℕ} (step : RoundStep n)
    (msg : Str) (select : Str → Bool) (ψ : QState n) : ℝ :=
  ∑ a : Qubits step.outW.length, if select (List.ofFn a) then
    bornWeight (project step.outW a (runLayered step.circ (loadX step.inW (padEnc msg) ψ))) else 0

private theorem selectedReportWeight_bit {n : ℕ} (step : RoundStep n) (msg : Str)
    (readBit : Str → Bool) (v : Bool) (ψ : QState n) :
    selectedReportWeight step msg (fun r => decide (readBit r = v)) ψ =
      (bornWeight ψ + bitSign v * chshExpect (step.responseSign msg readBit)
        (Matrix.vecMulVec ψ (star ψ))) / 2 := by
  let ρ := Matrix.vecMulVec ψ (star ψ)
  let φ := runLayered step.circ (loadX step.inW (padEnc msg) ψ)
  have hTrace : ρ.trace.re = bornWeight ψ := by
    have h := refMass_ket ψ (1 : Matrix (Qubits n) (Qubits n) ℂ)
    simpa only [ρ, refMass, bornWeight, Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one,
      Matrix.one_mulVec] using h
  have hTrue := step.responseEffect_trace msg readBit ψ
  change ((step.responseEffect msg readBit * ρ).trace).re = selectedReportWeight step msg readBit ψ at hTrue
  have hSign : chshExpect (step.responseSign msg readBit) ρ =
      bornWeight ψ - 2 * selectedReportWeight step msg readBit ψ := by
    unfold chshExpect RoundStep.responseSign
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
      Complex.sub_re, Complex.real_smul, Complex.re_ofReal_mul, hTrace, hTrue]
  rw [show Matrix.vecMulVec ψ (star ψ) = ρ from rfl, hSign]
  cases v
  · have hAll : (∑ a : Qubits step.outW.length, bornWeight (project step.outW a φ)) = bornWeight ψ := by
      rw [bornWeight_sum_project]
      change bornWeight (runLayered step.circ (loadX step.inW (padEnc msg) ψ)) = bornWeight ψ
      exact (runLayered_preserves_born_weight _ _).trans (bornWeight_loadX _ _ _)
    have hSplit : selectedReportWeight step msg (fun r => decide (readBit r = false)) ψ +
        selectedReportWeight step msg readBit ψ = bornWeight ψ := by
      refine Eq.trans ?_ hAll
      unfold selectedReportWeight
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      cases hb : readBit (List.ofFn a) <;> simp [hb, φ]
    simp only [bitSign, Bool.false_eq_true, if_false, one_mul]
    linarith
  · simp only [bitSign, if_true]
    have he : (fun r => decide (readBit r = true)) = readBit := by funext r; cases readBit r <;> rfl
    rw [he]
    ring

/-- The actual winning mass in Protocol 11's CHSH subtest. Each incoming vector
already carries its key, first-round coins, and answer branch normalization. Bob
is asked F on `false` and G on `true`. -/
noncomputable def compiledCHSHReportWin {n : ℕ} {I : Type*} [Fintype I]
    (second : RoundStep n) (q : Bool → Str) (readBit : Str → Bool)
    (alice : Bool → I → Bool) (ψ : Bool → I → QState n) : ℝ :=
  (1 / 4 : ℝ) * ∑ x : Bool, ∑ y : Bool, ∑ i,
    selectedReportWeight second (q y)
      (fun report => decide (readBit report = xor (alice x i) (x && !y))) (ψ x i)

/-- The CHSH correlator formula for the physical second-response circuit and its
recorded output. The two settings can act on different subnormalized ensembles. -/
theorem compiledCHSHReportWin_eq {n : ℕ} {I : Type*} [Fintype I]
    (second : RoundStep n) (q : Bool → Str) (readBit : Str → Bool)
    (alice : Bool → I → Bool) (ψ : Bool → I → QState n)
    (hTotal : ∀ x, (∑ i, bornWeight (ψ x i)) = 1) :
    let F := second.responseSign (q false) readBit
    let G := second.responseSign (q true) readBit
    let ρ (x : Bool) (i : I) := Matrix.vecMulVec (ψ x i) (star (ψ x i))
    compiledCHSHReportWin second q readBit alice ψ =
      compiledCHSHWin F G (ρ false) (ρ true) (fun i => bitSign (alice false i)) (fun i => bitSign (alice true i)) := by
  have hXor (b : Bool) : bitSign (xor b true) = -bitSign b := by cases b <;> simp [bitSign]
  have hPair (X Y : Matrix (Qubits n) (Qubits n) ℂ) (φ : QState n) :
      chshExpect (X + Y) (Matrix.vecMulVec φ (star φ)) =
        chshExpect X (Matrix.vecMulVec φ (star φ)) + chshExpect Y (Matrix.vecMulVec φ (star φ)) := by
    simp [chshExpect, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  have hSub (X Y : Matrix (Qubits n) (Qubits n) ℂ) (φ : QState n) :
      chshExpect (X - Y) (Matrix.vecMulVec φ (star φ)) =
        chshExpect X (Matrix.vecMulVec φ (star φ)) - chshExpect Y (Matrix.vecMulVec φ (star φ)) := by
    simp [chshExpect, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  simp only [compiledCHSHReportWin, compiledCHSHWin, selectedReportWeight_bit, Fintype.sum_bool,
    Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true, Bool.xor_false, hXor, hPair, hSub,
    mul_add, mul_sub, neg_mul, add_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, ← Finset.sum_div, hTotal]
  ring

open scoped MatrixOrder ComplexOrder in
/-- The compiled CHSH bound for the actual measured reports. The only security
premise is the outcome-forgotten indistinguishability of the two first questions
under the indicated anticommutator effect. -/
theorem compiledCHSHReportWin_le {n : ℕ} {I : Type*} [Fintype I]
    (second : RoundStep n) (q : Bool → Str) (readBit : Str → Bool)
    (alice : Bool → I → Bool) (ψ : Bool → I → QState n)
    (hTotal : ∀ x, (∑ i, bornWeight (ψ x i)) = 1) (η : ℝ)
    (hHide :
      let F := second.responseSign (q false) readBit
      let G := second.responseSign (q true) readBit
      let E := (1 / 4 : ℝ) • ((2 : ℝ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) + (G * F + F * G))
      let ρ (x : Bool) := ∑ i, Matrix.vecMulVec (ψ x i) (star (ψ x i))
      |chshExpect E (ρ false) - chshExpect E (ρ true)| ≤ η) :
    compiledCHSHReportWin second q readBit alice ψ ≤ 1 / 2 + Real.sqrt 2 / 4 + η / (4 * Real.sqrt 2) := by
  let F := second.responseSign (q false) readBit
  let G := second.responseSign (q true) readBit
  let ρ (x : Bool) (i : I) := Matrix.vecMulVec (ψ x i) (star (ψ x i))
  have hTrace (x : Bool) (i : I) : (ρ x i).trace.re = bornWeight (ψ x i) := by
    have h := refMass_ket (ψ x i) (1 : Matrix (Qubits n) (Qubits n) ℂ)
    simpa only [ρ, refMass, bornWeight, Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one,
      Matrix.one_mulVec] using h
  have hSum (x : Bool) : (∑ i, ρ x i).trace.re = 1 := by
    simp only [Matrix.trace_sum, Complex.re_sum, hTrace, hTotal]
  have hPos (x : Bool) (i : I) : (ρ x i).PosSemidef := Matrix.posSemidef_vecMulVec_self_star _
  have hS (b : Bool) : bitSign b * bitSign b = 1 := by cases b <;> norm_num [bitSign]
  rw [compiledCHSHReportWin_eq second q readBit alice ψ hTotal]
  exact compiledCHSH_win_le F G (second.responseSign_hermitian _ _) (second.responseSign_hermitian _ _)
    (second.responseSign_square _ _) (second.responseSign_square _ _) (ρ false) (ρ true) _ _
    (fun i => hS (alice false i)) (fun i => hS (alice true i)) (hSum false) (hSum true)
    (hPos false) (hPos true) η hHide

end QSampVerif
