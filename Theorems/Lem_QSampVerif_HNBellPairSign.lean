import Theorems.Lem_QSampVerif_ExtendedPauliSignPhysicalAxes
import Theorems.Lem_QSampVerif_HNControlledCombination

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms ExtendedPauli
open scoped Matrix Kronecker

private abbrev PairBasis := Bool × Bool

/-- Bell label order is the XX report, then the ZZ report. -/
noncomputable def bellPairProjector (u v : Bool) : Matrix PairBasis PairBasis ℂ :=
  controlProjection (pauliX ⊗ₖ pauliX) u * controlProjection (pauliZ ⊗ₖ pauliZ) v

theorem bellPairProjector_entry (u v : Bool) (p q : PairBasis) :
    bellPairProjector u v p q =
      if xor p.1 p.2 = v ∧ xor q.1 q.2 = v then
        (1 / 2 : ℂ) * answerSign (u && xor p.1 q.1) else 0 := by
  obtain ⟨i, j⟩ := p
  obtain ⟨k, l⟩ := q
  cases u <;> cases v <;> cases i <;> cases j <;> cases k <;> cases l <;>
    norm_num [bellPairProjector, controlProjection, answerSign, pauliX, pauliZ, Matrix.mul_apply,
      Fintype.sum_prod_type, Matrix.one_apply]

/-- The physical G/F axis in the selected conjugation branch. -/
noncomputable def bellBranchAxis (b : Bool) (U : Matrix Bool Bool ℂ) : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => sourceBranchEntry b U i j

private noncomputable def unscaledG (b : Bool) : Matrix Bool Bool ℂ := answerSign b • pauliY + pauliX

private noncomputable def unscaledF (b : Bool) : Matrix Bool Bool ℂ := answerSign b • pauliY - pauliX

private noncomputable abbrev scale : ℂ := (Real.sqrt 2 : ℂ)⁻¹

private theorem branchG (b : Bool) : bellBranchAxis b sourceAxisG = scale • unscaledG b := by
  ext i j
  cases b <;> cases i <;> cases j <;>
    simp [bellBranchAxis, sourceBranchEntry, sourceAxisG, unscaledG, answerSign, pauliX, pauliY, Complex.real_smul,
      scale] <;> ring

private theorem branchF (b : Bool) : bellBranchAxis b sourceAxisF = scale • unscaledF b := by
  ext i j
  cases b <;> cases i <;> cases j <;>
    simp [bellBranchAxis, sourceBranchEntry, sourceAxisF, unscaledF, answerSign, pauliX, pauliY, Complex.real_smul,
      scale] <;> ring

private theorem scale_mul_scale : scale * scale = 1 / 2 := by
  have h : (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ = 1 / 2 := by
    rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), one_div]
  simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] using congrArg Complex.ofReal h

set_option maxHeartbeats 1200000 in
/-- The two pure-G cases of Eq. (4.44) hold in both conjugation branches. -/
theorem bellPair_GG_eigen (b u : Bool) :
    (bellBranchAxis b sourceAxisG ⊗ₖ bellBranchAxis b sourceAxisG) * bellPairProjector u true =
      answerSign u • bellPairProjector u true := by
  simp only [branchG, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, scale_mul_scale, Matrix.smul_mul]
  ext p q
  obtain ⟨i, j⟩ := p
  obtain ⟨k, l⟩ := q
  cases b <;> cases u <;> cases i <;> cases j <;> cases k <;> cases l <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, unscaledG, bellPairProjector_entry, answerSign,
      pauliX, pauliY] <;> ring_nf <;> norm_num [Complex.I_sq]

/-- The two possible orientations of the alternating mixed-axis report. -/
noncomputable def bellMixedAxis (swap : Bool) : Matrix Bool Bool ℂ × Matrix Bool Bool ℂ :=
  if swap then (sourceAxisF, sourceAxisG) else (sourceAxisG, sourceAxisF)

set_option maxHeartbeats 1800000 in
/-- The two mixed-G/F cases of Eq. (4.44) hold in both conjugation
branches and at either orientation of an edge in the alternating basis. -/
theorem bellPair_mixed_eigen (b u swap : Bool) :
    (bellBranchAxis b (bellMixedAxis swap).1 ⊗ₖ bellBranchAxis b (bellMixedAxis swap).2) * bellPairProjector u false =
      answerSign (!u) • bellPairProjector u false := by
  cases swap <;>
    simp only [bellMixedAxis, Bool.false_eq_true, if_false, if_true, branchG, branchF, Matrix.smul_kronecker,
      Matrix.kronecker_smul, smul_smul, scale_mul_scale, Matrix.smul_mul] <;>
    ext p q <;> obtain ⟨i, j⟩ := p <;> obtain ⟨k, l⟩ := q <;>
    cases b <;> cases u <;> cases i <;> cases j <;> cases k <;> cases l <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, unscaledG, unscaledF, bellPairProjector_entry, answerSign,
      pauliX, pauliY] <;> ring_nf <;> norm_num [Complex.I_sq]

/-- Sum the product outcome projectors that meet the local parity predicate,
including the two signs read from the extracted sector. -/
noncomputable def shiftedPairAccept (A B : Matrix Bool Bool ℂ) (checked parity leftSign rightSign : Bool) :
    Matrix PairBasis PairBasis ℂ :=
  ∑ u : Bool, ∑ v : Bool,
    if checked = true → xor u v = parity then
      controlProjection A (xor u leftSign) ⊗ₖ controlProjection B (xor v rightSign) else 0

private theorem neg_kronecker (A B : Matrix Bool Bool ℂ) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp

private theorem kronecker_neg (A B : Matrix Bool Bool ℂ) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp

/-- The two individual report signs combine into the expected product parity. -/
theorem shiftedPairAccept_eq (A B : Matrix Bool Bool ℂ) (checked parity leftSign rightSign : Bool) :
    shiftedPairAccept A B checked parity leftSign rightSign =
      if checked then controlProjection (A ⊗ₖ B) (xor parity (xor leftSign rightSign)) else 1 := by
  cases checked <;> cases parity <;> cases leftSign <;> cases rightSign <;>
    simp [shiftedPairAccept, controlProjection, answerSign, Matrix.kronecker_add,
      Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.kronecker_smul, neg_kronecker, kronecker_neg] <;> module

private theorem checkedPairAccept_mul_of_eigen (A B : Matrix Bool Bool ℂ) (P : Matrix PairBasis PairBasis ℂ)
    (parity leftSign rightSign : Bool) (h : (A ⊗ₖ B) * P = answerSign parity • P) :
    shiftedPairAccept A B true parity leftSign rightSign * P =
      if leftSign = rightSign then P else 0 := by
  simp only [shiftedPairAccept_eq, if_true, controlProjection, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, h,
    smul_smul]
  cases parity <;> cases leftSign <;> cases rightSign <;> simp [answerSign] <;> module

/-- One Bell edge of Lemma 4.24. Pure-G parity constrains the two signs
precisely on an odd ZZ report. -/
theorem bellPair_GG_sign_identity (branch u v leftSign rightSign : Bool) :
    shiftedPairAccept (bellBranchAxis branch sourceAxisG) (bellBranchAxis branch sourceAxisG) v u leftSign rightSign *
      bellPairProjector u v =
        if v && xor leftSign rightSign then 0 else bellPairProjector u v := by
  cases v
  · simp [shiftedPairAccept_eq]
  · rw [checkedPairAccept_mul_of_eigen _ _ _ u leftSign rightSign (bellPair_GG_eigen branch u)]
    cases leftSign <;> cases rightSign <;> rfl

/-- One mixed-basis Bell edge, in either orientation. The mixed parity
predicate from Definition 4.9 constrains signs on an even ZZ report. -/
theorem bellPair_mixed_sign_identity (branch swap u v leftSign rightSign : Bool) :
    shiftedPairAccept (bellBranchAxis branch (bellMixedAxis swap).1) (bellBranchAxis branch (bellMixedAxis swap).2)
      (!v) (!u) leftSign rightSign * bellPairProjector u v =
        if (!v) && xor leftSign rightSign then 0 else bellPairProjector u v := by
  cases v
  · change shiftedPairAccept _ _ true (!u) leftSign rightSign * bellPairProjector u false = _
    rw [checkedPairAccept_mul_of_eigen _ _ _ (!u) leftSign rightSign (bellPair_mixed_eigen branch u swap)]
    cases leftSign <;> cases rightSign <;> rfl
  · simp [shiftedPairAccept_eq]

theorem bellPairProjector_ne_zero (u v : Bool) : bellPairProjector u v ≠ 0 := by
  intro h
  have hEntry := congrArg (fun M : Matrix PairBasis PairBasis ℂ => M (false, v) (false, v)) h
  simp [bellPairProjector_entry, answerSign] at hEntry

/-- With an odd ZZ report, Definition 4.9's mixed acceptance sum is
unrestricted. Thus the odd-ZZ sign set printed in Lemma 4.25 cannot hold
for the mixed test. The even-ZZ version is `bellPair_mixed_sign_identity`. -/
theorem mixed_bellPair_odd_ZZ_sign_counterexample :
    shiftedPairAccept (bellBranchAxis false sourceAxisG) (bellBranchAxis false sourceAxisF)
      false true false true * bellPairProjector false true ≠
      (if true && xor false true then 0 else bellPairProjector false true) := by
  simp only [shiftedPairAccept_eq, Bool.false_eq_true, if_false, Matrix.one_mul, Bool.false_xor, Bool.and_self, if_true]
  exact bellPairProjector_ne_zero false true

end QSampVerif.HNTest
