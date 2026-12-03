import Theorems.Lem_QSampVerif_HNParityWordRigidity

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private theorem complex_sq_distance (x y : ℂ) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (x.re * y.re + x.im * y.im) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

private theorem sum_mul_weight {J : Type*} [Fintype J] (c f g : J → ℝ) :
    (∑ i, c i * f i) * (∑ j, c j * g j) = ∑ i, ∑ j, c i * c j * (f i * g j) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem realWeighted_scalar_energy {J : Type*} [Fintype J] (c : J → ℝ) (z : J → ℂ) :
    ‖∑ i, (c i : ℂ) * z i‖ ^ 2 +
      (1 / 2 : ℝ) * ∑ i, ∑ j, c i * c j * ‖z i - z j‖ ^ 2 =
    (∑ i, c i) * ∑ j, c j * ‖z j‖ ^ 2 := by
  let re (i : J) := (z i).re
  let im (i : J) := (z i).im
  let d (i : J) := ‖z i‖ ^ 2
  have hRe : (∑ i, (c i : ℂ) * z i).re = ∑ i, c i * re i := by
    simp [Complex.re_sum, re]
  have hIm : (∑ i, (c i : ℂ) * z i).im = ∑ i, c i * im i := by
    simp [Complex.im_sum, im]
  have hS : ‖∑ i, (c i : ℂ) * z i‖ ^ 2 =
      ∑ i, ∑ j, (c i * c j * (re i * re j) + c i * c j * (im i * im j)) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hRe, hIm, sum_mul_weight c re re, sum_mul_weight c im im]
    simp only [Finset.sum_add_distrib]
  have hA : (∑ i, ∑ j, c i * c j * d i) = (∑ i, c i) * ∑ j, c j * d j := by
    have h := (sum_mul_weight c d (fun _ => 1)).symm
    simp only [mul_one] at h
    exact h.trans (mul_comm _ _)
  have hB : (∑ i, ∑ j, c i * c j * d j) = (∑ i, c i) * ∑ j, c j * d j := by
    simpa only [mul_one, one_mul] using (sum_mul_weight c (fun _ => 1) d).symm
  rw [hS]
  calc
    _ = ∑ i, ∑ j, (c i * c j * (re i * re j) + c i * c j * (im i * im j) +
        (1 / 2 : ℝ) * (c i * c j * ‖z i - z j‖ ^ 2)) := by
      simp only [Finset.mul_sum, Finset.sum_add_distrib]
    _ = ∑ i, ∑ j, (1 / 2 : ℝ) * (c i * c j * d i + c i * c j * d j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [complex_sq_distance]
      change _ + (1 / 2 : ℝ) * (c i * c j * (d i + d j - 2 * (re i * re j + im i * im j))) = _
      ring
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, hA, hB]
      change (1 / 2 : ℝ) * ((∑ i, c i) * ∑ j, c j * d j + (∑ i, c i) * ∑ j, c j * d j) = _
      ring

/-- Real-weighted interference can be estimated using pairwise word
comparisons and the mass of the original vector. -/
theorem realWeighted_bornWeight_energy {I J : Type*} [Fintype I] [Fintype J]
    (c : J → ℝ) (z : J → I → ℂ) :
    bornWeight (∑ i, (c i : ℂ) • z i) + (1 / 2 : ℝ) * ∑ i, ∑ j, c i * c j * bornWeight (z i - z j) =
      (∑ i, c i) * ∑ j, c j * bornWeight (z j) := by
  unfold bornWeight
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  have hPairs : (∑ i, ∑ j, c i * c j * ∑ x : I, ‖z i x - z j x‖ ^ 2) =
      ∑ x : I, ∑ i, ∑ j, c i * c j * ‖z i x - z j x‖ ^ 2 := by
    calc
      _ = ∑ i, ∑ j, ∑ x : I, c i * c j * ‖z i x - z j x‖ ^ 2 := by simp only [Finset.mul_sum]
      _ = ∑ i, ∑ x : I, ∑ j, c i * c j * ‖z i x - z j x‖ ^ 2 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hLinear : (∑ j, c j * ∑ x : I, ‖z j x‖ ^ 2) = ∑ x : I, ∑ j, c j * ‖z j x‖ ^ 2 := by
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hPairs, hLinear, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => realWeighted_scalar_energy c (fun j => z j x)


theorem sourceRealWeighted_energy {n : ℕ} {J : Type*} [Fintype J]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (prep : Layered n) (q : Question 9)
    (c : J → ℝ) (M : J → Matrix (Qubits n) (Qubits n) ℂ)
    (hUnit : ∀ j z, bornWeight (M j *ᵥ z) = bornWeight z) :
    let E := sourceQuestionError S κ L first prep q
    E (∑ j, (c j : ℂ) • M j) + (1 / 2 : ℝ) * ∑ i, ∑ j, c i * c j * E (M i - M j) = (∑ j, c j) ^ 2 := by
  let ℓ := Question.frameWidth 9
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let ψ := runLayered prep (zeroState n)
  let φ := compiledCHSHFirstState S κ L ℓ first (q.fixedCode ℓ) ψ
  let D := ∑ j, (c j : ℂ) • M j
  let E := sourceQuestionError S κ L first prep q
  have hUnit' (r : R) : (∑ j, c j * bornWeight (M j *ᵥ φ r)) = (∑ j, c j) * bornWeight (φ r) := by
    simp only [hUnit, Finset.sum_mul]
  have hEach (r : R) : bornWeight (D *ᵥ φ r) + (1 / 2 : ℝ) * ∑ i, ∑ j,
      c i * c j * bornWeight ((M i - M j) *ᵥ φ r) = (∑ j, c j) ^ 2 * bornWeight (φ r) := by
    have h := realWeighted_bornWeight_energy c (fun j => M j *ᵥ φ r)
    rw [hUnit', ← mul_assoc, ← pow_two] at h
    simpa only [D, Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec] using h
  have hSum : (∑ r : R, (bornWeight (D *ᵥ φ r) + (1 / 2 : ℝ) * ∑ i, ∑ j,
      c i * c j * bornWeight ((M i - M j) *ᵥ φ r))) = (∑ r : R, (∑ j, c j) ^ 2 * bornWeight (φ r)) :=
    Finset.sum_congr rfl fun r _ => hEach r
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hSum
  have hCross : (∑ r : R, ∑ i, ∑ j, c i * c j * bornWeight ((M i - M j) *ᵥ φ r)) =
      ∑ i, ∑ j, c i * c j * ∑ r : R, bornWeight ((M i - M j) *ᵥ φ r) := by
    calc
      _ = ∑ i, ∑ r : R, ∑ j, c i * c j * bornWeight ((M i - M j) *ᵥ φ r) := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ r : R, c i * c j * bornWeight ((M i - M j) *ᵥ φ r) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by simp only [Finset.mul_sum]
  rw [hCross] at hSum
  have hNorm : (∑ r : R, bornWeight (φ r)) = 1 :=
    (compiledCHSHFirstState_sum S κ L ℓ first (q.fixedCode ℓ) ψ).trans
      ((runLayered_preserves_born_weight prep _).trans (bornWeight_zeroState n))
  rw [hNorm, mul_one] at hSum
  exact hSum

/-- A real-weighted operator defect hides across two questions via their
native difference experiments. The coefficients need no circuit rotations. -/
theorem sourceRealWeighted_hiding {n : ℕ} {J : Type*} [Fintype J]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (prep : Layered n)
    (q : Bool → Question 9) (hFit : ∀ b, (q b).jointSize ≤ 3) (η : ℝ) (gateBudget : ℕ)
    (hHide : SourceDifferenceHiding S κ L first prep gateBudget η)
    (c : J → ℝ) (words : J → Layered n) (M : J → Matrix (Qubits n) (Qubits n) ℂ)
    (hRun : ∀ j z, runLayered (words j) z = M j *ᵥ z)
    (hCap : ∀ i j, numInstr (words i) + numInstr (words j) ≤ gateBudget) :
    let D := ∑ j, (c j : ℂ) • M j
    |sourceQuestionError S κ L first prep (q false) D - sourceQuestionError S κ L first prep (q true) D| ≤
      2 * η * ∑ i, ∑ j, |c i * c j| := by
  let ℓ := Question.frameWidth 9
  let E (b : Bool) := sourceQuestionError S κ L first prep (q b)
  let D := ∑ j, (c j : ℂ) • M j
  let H (b : Bool) (i j : J) := E b (M i - M j)
  have hUnit (j : J) (z : QState n) : bornWeight (M j *ᵥ z) = bornWeight z := by
    rw [← hRun]
    exact runLayered_preserves_born_weight _ _
  have hE (b : Bool) : E b D + (1 / 2 : ℝ) * ∑ i, ∑ j, c i * c j * H b i j = (∑ j, c j) ^ 2 :=
    sourceRealWeighted_energy S κ L first prep (q b) c M hUnit
  have hEach (i j : J) : |H false i j - H true i j| ≤ 4 * η := by
    have h := hHide q hFit (words i) (words j) (hCap i j)
    change |encryptedDifferenceMass S κ L ℓ first prep (words i) (words j) ((q false).fixedCode ℓ) -
      encryptedDifferenceMass S κ L ℓ first prep (words i) (words j) ((q true).fixedCode ℓ)| ≤ 4 * η at h
    rw [framedDifferenceMass_eq, framedDifferenceMass_eq] at h
    simpa only [hRun, ← Matrix.sub_mulVec, E, H, sourceQuestionError] using h
  have hSub : (∑ i, ∑ j, c i * c j * (H false i j - H true i j)) =
      (∑ i, ∑ j, c i * c j * H false i j) - (∑ i, ∑ j, c i * c j * H true i j) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hDia : E false D - E true D = -(1 / 2 : ℝ) * ∑ i, ∑ j, c i * c j * (H false i j - H true i j) := by
    rw [hSub]
    linarith only [hE false, hE true]
  have hAbs : |∑ i, ∑ j, c i * c j * (H false i j - H true i j)| ≤ ∑ i, ∑ j, |c i * c j| * (4 * η) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro i _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hEach i j) (abs_nonneg _)
  change |E false D - E true D| ≤ _
  rw [hDia, abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
  refine (mul_le_mul_of_nonneg_left hAbs (by norm_num)).trans_eq ?_
  simp only [← Finset.sum_mul]
  ring

end QSampVerif.HNTest
