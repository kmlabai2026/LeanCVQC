import Definitions.Def_QAlgorithms_Defs_Gates

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker ComplexOrder MatrixOrder

private abbrev Tag₂ := Bool × Bool

private def sign (b : Bool) : ℂ := if b then -1 else 1

/-- Columns, in order, are the unnormalized sum and difference of `00,11`, then of `01,10`.
The two column bits specify the signs of `Z⊗Z` and `X⊗X`, respectively. -/
private def bellBasis : Matrix Tag₂ Tag₂ ℂ :=
  Matrix.of fun p q => if xor p.1 p.2 = q.1 then sign (p.1 && q.2) else 0

private noncomputable def bellDiagonal (a x y z : ℂ) (p : Tag₂) : ℂ :=
  (a + x * sign p.2 - y * sign p.1 * sign p.2 + z * sign p.1) / 2

private theorem from_bell_diagonal (a x y z : ℂ) :
    bellBasis * Matrix.diagonal (bellDiagonal a x y z) * bellBasisᴴ =
      a • (1 : Matrix Tag₂ Tag₂ ℂ) + x • (pauliX ⊗ₖ pauliX) +
        y • (pauliY ⊗ₖ pauliY) + z • (pauliZ ⊗ₖ pauliZ) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [bellBasis, bellDiagonal, sign, pauliX, pauliY, pauliZ, Fintype.sum_prod_type,
      Complex.I_mul_I] <;> ring

/-- The edge payoff after averaging over the private one-qubit tags, using the three reported
Bell parities and the two endpoint conjugation flags. A report's `Y` parity is the negative
product of its `X` and `Z` parities. -/
noncomputable def tagEdgePayoff (b c reportX reportZ : Bool) : Matrix Tag₂ Tag₂ ℂ :=
  (47 / 200 : ℂ) • (1 : Matrix Tag₂ Tag₂ ℂ) +
    (sign reportX / 200) • (pauliX ⊗ₖ pauliX) +
    (-(sign reportX * sign reportZ * sign (b != c)) / 200) • (pauliY ⊗ₖ pauliY) +
    (sign reportZ / 200) • (pauliZ ⊗ₖ pauliZ)

private abbrev TagMatrix := Matrix Bool Bool ℂ

private def tagAxis (b : Bool) (F G : TagMatrix) (j : Fin 5) : TagMatrix :=
  ![pauliX, sign b • pauliY, pauliZ, F, G] j

def tagReport (reportX reportZ : Bool) (j : Fin 5) : Bool :=
  ![reportX, !(xor reportX reportZ), reportZ, false, false] j

private noncomputable def tagState (A : TagMatrix) (v : Bool) : TagMatrix :=
  (1 / 2 : ℂ) • (1 + sign v • A)

private theorem tagState_total (A : TagMatrix) : tagState A false + tagState A true = 1 := by
  simp only [tagState, sign, if_true, if_false, Bool.false_eq_true, one_smul, neg_one_smul]
  module

private theorem tag_pair_total (A B : TagMatrix) :
    (∑ u : Bool, ∑ v : Bool, tagState A u ⊗ₖ tagState B v) = 1 := by
  simp only [Fintype.sum_bool, ← Matrix.kronecker_add, ← Matrix.add_kronecker,
    show ∀ C : TagMatrix, tagState C true + tagState C false = 1 from
      fun C => (add_comm _ _).trans (tagState_total C), Matrix.one_kronecker_one]

private theorem neg_kronecker (A B : TagMatrix) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp

private theorem kronecker_neg (A B : TagMatrix) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp

private theorem tag_pair_parity (A B : TagMatrix) (p : Bool) :
    (∑ u : Bool, ∑ v : Bool, if xor u v = p then tagState A u ⊗ₖ tagState B v else 0) =
      (1 / 2 : ℂ) • (1 + sign p • (A ⊗ₖ B)) := by
  cases p <;> simp [tagState, sign, Matrix.kronecker_add, Matrix.add_kronecker,
    Matrix.smul_kronecker, Matrix.kronecker_smul, neg_kronecker, kronecker_neg] <;>
    module

/-- Two independent uniform labels have five choices of basis and two signs each. The first
three axes are the Pauli bases tested by the edge. The other two are unrestricted here because
neither triggers a parity check. -/
noncomputable def tagEdgeAverage (b c reportX reportZ : Bool) (leftF leftG rightF rightG : TagMatrix) :
    Matrix Tag₂ Tag₂ ℂ :=
  (1 / 100 : ℂ) • ∑ i : Fin 5, ∑ j : Fin 5, ∑ u : Bool, ∑ v : Bool,
    if i = j ∧ i.val < 3 → xor u v = tagReport reportX reportZ i then
      tagState (tagAxis b leftF leftG i) u ⊗ₖ tagState (tagAxis c rightF rightG j) v else 0

private theorem tagEdgeAverage_eq_payoff (b c reportX reportZ : Bool)
    (leftF leftG rightF rightG : TagMatrix) :
    tagEdgeAverage b c reportX reportZ leftF leftG rightF rightG = tagEdgePayoff b c reportX reportZ := by
  unfold tagEdgeAverage
  let A := tagAxis b leftF leftG
  let B := tagAxis c rightF rightG
  let missing (i : Fin 5) : Matrix Tag₂ Tag₂ ℂ :=
    if i.val < 3 then 1 - (1 / 2 : ℂ) • (1 + sign (tagReport reportX reportZ i) • (A i ⊗ₖ B i))
    else 0
  have hPair (i j : Fin 5) :
      (∑ u : Bool, ∑ v : Bool, if i = j ∧ i.val < 3 → xor u v = tagReport reportX reportZ i then
        tagState (A i) u ⊗ₖ tagState (B j) v else 0) = 1 - (if j = i then missing i else 0) := by
    by_cases h : j = i
    · subst j
      by_cases hi : i.val < 3
      · simp only [hi, and_true, true_implies, if_true, tag_pair_parity, missing, sub_sub_cancel]
      · simp only [hi, and_false, false_implies, if_true, if_false, missing, sub_zero, tag_pair_total]
    · simp only [h, Ne.symm h, false_and, false_implies, if_true, if_false, sub_zero, tag_pair_total]
  change (1 / 100 : ℂ) • (∑ i : Fin 5, ∑ j : Fin 5, ∑ u : Bool, ∑ v : Bool,
    if i = j ∧ i.val < 3 → xor u v = tagReport reportX reportZ i then
      tagState (A i) u ⊗ₖ tagState (B j) v else 0) = _
  simp only [hPair, Finset.sum_sub_distrib, Fintype.sum_ite_eq', Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  simp only [Fin.sum_univ_five]
  have hAxisA : A 0 = pauliX ∧ A 1 = sign b • pauliY ∧ A 2 = pauliZ := ⟨rfl, rfl, rfl⟩
  have hAxisB : B 0 = pauliX ∧ B 1 = sign c • pauliY ∧ B 2 = pauliZ := ⟨rfl, rfl, rfl⟩
  have hReport : tagReport reportX reportZ 0 = reportX ∧
      tagReport reportX reportZ 1 = !(xor reportX reportZ) ∧
      tagReport reportX reportZ 2 = reportZ := ⟨rfl, rfl, rfl⟩
  norm_num [missing, Fin.val_natCast, hAxisA.1, hAxisA.2.1, hAxisA.2.2,
    hAxisB.1, hAxisB.2.1, hAxisB.2.2, hReport.1, hReport.2.1, hReport.2.2]
  rw [show (25 : Matrix Tag₂ Tag₂ ℂ) = (25 : ℂ) • 1 by
    rw [Algebra.smul_def, mul_one, map_ofNat]]
  cases b <;> cases c <;> cases reportX <;> cases reportZ <;>
    simp [tagEdgePayoff, sign, neg_kronecker, kronecker_neg] <;> module

/-- The operator inequality for the explicit payoff in the one-edge tag bound of Section 12.
The payoff is at most `I/4`, and at most `(24/25)I/4` when the flags differ. -/
theorem tagEdgePayoff_le (b c reportX reportZ : Bool) :
    tagEdgePayoff b c reportX reportZ ≤
      (if b = c then (1 / 4 : ℂ) else 24 / 25 / 4) • (1 : Matrix Tag₂ Tag₂ ℂ) := by
  let bound : ℂ := if b = c then 1 / 4 else 24 / 25 / 4
  let x := sign reportX / 200
  let y := -(sign reportX * sign reportZ * sign (b != c)) / 200
  let z := sign reportZ / 200
  let d := bellDiagonal (bound - 47 / 200) (-x) (-y) (-z)
  have hDiag : (Matrix.diagonal d).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    rintro ⟨r, s⟩
    cases b <;> cases c <;> cases reportX <;> cases reportZ <;> cases r <;> cases s <;>
      norm_num [d, bound, x, y, z, bellDiagonal, sign, Complex.nonneg_iff,
        Complex.div_re, Complex.div_im, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
  apply Matrix.le_iff.mpr
  have hEq : bound • (1 : Matrix Tag₂ Tag₂ ℂ) - tagEdgePayoff b c reportX reportZ =
      bellBasis * Matrix.diagonal d * bellBasisᴴ := by
    rw [show bellBasis * Matrix.diagonal d * bellBasisᴴ =
      (bound - 47 / 200) • (1 : Matrix Tag₂ Tag₂ ℂ) + (-x) • (pauliX ⊗ₖ pauliX) +
        (-y) • (pauliY ⊗ₖ pauliY) + (-z) • (pauliZ ⊗ₖ pauliZ) from from_bell_diagonal ..]
    change bound • (1 : Matrix Tag₂ Tag₂ ℂ) -
      ((47 / 200 : ℂ) • (1 : Matrix Tag₂ Tag₂ ℂ) + x • (pauliX ⊗ₖ pauliX) +
        y • (pauliY ⊗ₖ pauliY) + z • (pauliZ ⊗ₖ pauliZ)) = _
    module
  rw [hEq]
  exact hDiag.mul_mul_conjTranspose_same bellBasis

/-- The one-edge tag bound of Section 12, for the accepted, unnormalized input average. -/
theorem tagEdgeAverage_le (b c reportX reportZ : Bool) (leftF leftG rightF rightG : TagMatrix) :
    tagEdgeAverage b c reportX reportZ leftF leftG rightF rightG ≤
      (if b = c then (1 / 4 : ℂ) else 24 / 25 / 4) • (1 : Matrix Tag₂ Tag₂ ℂ) := by
  rw [tagEdgeAverage_eq_payoff]
  exact tagEdgePayoff_le b c reportX reportZ

/-- The average of the accepted tag pairs is positive, as witnessed by its Bell spectrum. -/
theorem tagEdgeAverage_nonneg (b c reportX reportZ : Bool)
    (leftF leftG rightF rightG : TagMatrix) :
    0 ≤ tagEdgeAverage b c reportX reportZ leftF leftG rightF rightG := by
  rw [tagEdgeAverage_eq_payoff]
  let x := sign reportX / 200
  let y := -(sign reportX * sign reportZ * sign (b != c)) / 200
  let z := sign reportZ / 200
  have hDiag : (Matrix.diagonal (bellDiagonal (47 / 200) x y z)).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    rintro ⟨r, s⟩
    cases b <;> cases c <;> cases reportX <;> cases reportZ <;> cases r <;> cases s <;>
      norm_num [x, y, z, bellDiagonal, sign, Complex.nonneg_iff, Complex.div_re, Complex.div_im,
        Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im]
  change 0 ≤ (47 / 200 : ℂ) • (1 : Matrix Tag₂ Tag₂ ℂ) + x • (pauliX ⊗ₖ pauliX) +
    y • (pauliY ⊗ₖ pauliY) + z • (pauliZ ⊗ₖ pauliZ)
  rw [← from_bell_diagonal]
  exact (hDiag.mul_mul_conjTranspose_same bellBasis).nonneg

/-- The auxiliary axes of the paper, in the order following X, Y and Z. -/
noncomputable def sourceAxisF : Matrix Bool Bool ℂ :=
  ((Real.sqrt 2)⁻¹ : ℝ) • (pauliY - pauliX)

noncomputable def sourceAxisG : Matrix Bool Bool ℂ :=
  ((Real.sqrt 2)⁻¹ : ℝ) • (pauliY + pauliX)

/-- Conjugation fixes the X/Z labels, flips the Y sign, and exchanges F with G while
flipping their signs. The permutation concerns the private labels alone. -/
def conjugateSourceTagLabel (label : Fin 5 × Bool) : Fin 5 × Bool :=
  ![(0, label.2), (1, !label.2), (2, label.2), (4, !label.2), (3, !label.2)] label.1

theorem conjugateSourceTagLabel_involutive : Function.Involutive conjugateSourceTagLabel := by
  rintro ⟨a, v⟩
  fin_cases a <;> cases v <;> rfl

/-- The same uniform samples supply both orientations after a private relabeling. -/
def sourceTagConjugation : (Fin 5 × Bool) ≃ (Fin 5 × Bool) where
  toFun := conjugateSourceTagLabel
  invFun := conjugateSourceTagLabel
  left_inv := conjugateSourceTagLabel_involutive
  right_inv := conjugateSourceTagLabel_involutive

/-- The one-tag density matrix for the orientation-zero label. -/
noncomputable def sourceTagState (label : Fin 5 × Bool) : Matrix Bool Bool ℂ :=
  tagState (tagAxis false sourceAxisF sourceAxisG label.1) label.2

theorem sourceTagState_formula (w : Fin 5) (v : Bool) :
    sourceTagState (w, v) = (1 / 2 : ℂ) • (1 + (if v then (-1 : ℂ) else 1) •
      (![pauliX, pauliY, pauliZ, sourceAxisF, sourceAxisG] w)) := by
  fin_cases w <;> simp [sourceTagState, tagState, tagAxis, sign]

theorem sourceTagState_conj (label : Fin 5 × Bool) :
    (sourceTagState label).map star = sourceTagState (sourceTagConjugation label) := by
  rcases label with ⟨a, v⟩
  change (sourceTagState (a, v)).map star = sourceTagState (conjugateSourceTagLabel (a, v))
  ext i j
  fin_cases a <;> cases v <;> cases i <;> cases j <;>
    simp [sourceTagState, conjugateSourceTagLabel, tagState, tagAxis, sign,
      sourceAxisF, sourceAxisG, pauliX, pauliY, pauliZ, Complex.real_smul, map_ofNat] <;> ring

private theorem sourceAxis_square (i : Fin 5) :
    tagAxis false sourceAxisF sourceAxisG i * tagAxis false sourceAxisF sourceAxisG i = 1 := by
  have hX : pauliX * pauliX = 1 := by
    ext a b
    cases a <;> cases b <;> simp [pauliX, Matrix.mul_apply]
  have hY : pauliY * pauliY = 1 := by
    ext a b
    cases a <;> cases b <;> simp [pauliY, Matrix.mul_apply, Complex.I_mul_I]
  have hZ : pauliZ * pauliZ = 1 := by
    ext a b
    cases a <;> cases b <;> simp [pauliZ, Matrix.mul_apply]
  have hAnti : pauliY * pauliX = -(pauliX * pauliY) := by
    ext a b
    cases a <;> cases b <;> simp [pauliX, pauliY, Matrix.mul_apply]
  have hF : (pauliY - pauliX) * (pauliY - pauliX) = (1 : TagMatrix) + 1 := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, hX, hY, hAnti]
    abel
  have hG : (pauliY + pauliX) * (pauliY + pauliX) = (1 : TagMatrix) + 1 := by
    simp only [Matrix.mul_add, Matrix.add_mul, hX, hY, hAnti]
    abel
  have hScale : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), one_div]
  have hScaleOne : (1 / 2 : ℝ) • ((1 : TagMatrix) + 1) = 1 := by module
  have hSquare (A : TagMatrix) (hA : A * A = 1 + 1) :
      ((Real.sqrt 2)⁻¹ : ℝ) • A * (((Real.sqrt 2)⁻¹ : ℝ) • A) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hA, hScale, hScaleOne]
  fin_cases i
  · exact hX
  · simpa [tagAxis, sign] using hY
  · exact hZ
  · exact hSquare (pauliY - pauliX) hF
  · exact hSquare (pauliY + pauliX) hG

/-- Each source basis is a complete two-outcome projective measurement. -/
theorem sourceTagState_sum (i : Fin 5) : (∑ v : Bool, sourceTagState (i, v)) = 1 := by
  rw [Fintype.sum_bool, add_comm]
  exact tagState_total _

theorem sourceTagState_mul (i : Fin 5) (v w : Bool) :
    sourceTagState (i, v) * sourceTagState (i, w) = if v = w then sourceTagState (i, v) else 0 := by
  let A := tagAxis false sourceAxisF sourceAxisG i
  have h := sourceAxis_square i
  change A * A = (1 : TagMatrix) at h
  change tagState A v * tagState A w = if v = w then tagState A v else 0
  cases v <;> cases w <;>
    norm_num [tagState, sign, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, smul_smul, h] <;>
    module

theorem sourceTagState_hermitian (i : Fin 5) (v : Bool) : (sourceTagState (i, v))ᴴ = sourceTagState (i, v) := by
  ext a b
  fin_cases i <;> cases v <;> cases a <;> cases b <;>
    simp [sourceTagState, tagState, sign, tagAxis, sourceAxisF, sourceAxisG, pauliX, pauliY,
      pauliZ, Matrix.conjTranspose_apply, Complex.real_smul] <;> ring

theorem sourceTagState_trace (i : Fin 5) (v : Bool) : (sourceTagState (i, v)).trace = 1 := by
  fin_cases i <;> cases v <;>
    norm_num [Matrix.trace, Matrix.diag_apply, sourceTagState, tagState, sign, tagAxis, sourceAxisF, sourceAxisG,
      pauliX, pauliY, pauliZ]

/-- The physical one-tag input before the private conjugation relabeling. -/
noncomputable def orientedSourceTagState (b : Bool) (label : Fin 5 × Bool) : Matrix Bool Bool ℂ :=
  if b then (sourceTagState label).map star else sourceTagState label

private theorem orientedSourceTagState_eq_axis (b : Bool) (i : Fin 5) (v : Bool) :
    orientedSourceTagState b (i, v) = tagState (tagAxis b
      (if b then sourceAxisF.map star else sourceAxisF)
      (if b then sourceAxisG.map star else sourceAxisG) i) v := by
  ext x y
  cases b <;> fin_cases i <;> cases v <;> cases x <;> cases y <;>
    simp [orientedSourceTagState, sourceTagState, tagState, tagAxis, sign, sourceAxisF, sourceAxisG,
      pauliX, pauliY, pauliZ, Complex.real_smul, map_ofNat] <;> ring

theorem orientedSourceTagState_sum (b : Bool) (i : Fin 5) :
    (∑ v : Bool, orientedSourceTagState b (i, v)) = 1 := by
  simp only [orientedSourceTagState_eq_axis, Fintype.sum_bool, add_comm (tagState _ true)]
  exact tagState_total _

theorem orientedSourceTagState_nonneg (b : Bool) (label : Fin 5 × Bool) :
    0 ≤ orientedSourceTagState b label := by
  have h := sourceTagState_conj label
  cases b
  · change 0 ≤ sourceTagState label
    obtain ⟨i,v⟩ := label
    have hPSD := Matrix.posSemidef_conjTranspose_mul_self (sourceTagState (i,v))
    rwa [sourceTagState_hermitian, sourceTagState_mul, if_pos rfl, ← Matrix.nonneg_iff_posSemidef] at hPSD
  · change 0 ≤ (sourceTagState label).map star
    rw [h]
    obtain ⟨i,v⟩ := sourceTagConjugation label
    have hPSD := Matrix.posSemidef_conjTranspose_mul_self (sourceTagState (i,v))
    rwa [sourceTagState_hermitian, sourceTagState_mul, if_pos rfl, ← Matrix.nonneg_iff_posSemidef] at hPSD

/-- The payoff as an average over the original private labels, before any conjugation relabeling. -/
theorem tagEdgeAverage_eq_orientedSourceTags (b c reportX reportZ : Bool) :
    (∑ l : Fin 5 × Bool, ∑ r : Fin 5 × Bool,
      if l.1 = r.1 ∧ l.1.val < 3 → xor l.2 r.2 = tagReport reportX reportZ l.1 then
        (1 / 100 : ℂ) • (orientedSourceTagState b l ⊗ₖ orientedSourceTagState c r) else 0) =
      tagEdgeAverage b c reportX reportZ sourceAxisF sourceAxisG sourceAxisF sourceAxisG := by
  rw [tagEdgeAverage_eq_payoff]
  rw [← tagEdgeAverage_eq_payoff b c reportX reportZ
    (if b then sourceAxisF.map star else sourceAxisF) (if b then sourceAxisG.map star else sourceAxisG)
    (if c then sourceAxisF.map star else sourceAxisF) (if c then sourceAxisG.map star else sourceAxisG)]
  have hScale (p : Prop) [Decidable p] (X : Matrix Tag₂ Tag₂ ℂ) :
      (if p then (1 / 100 : ℂ) • X else 0) = (1 / 100 : ℂ) • (if p then X else 0) := by
    split <;> simp
  simp only [tagEdgeAverage, Fintype.sum_prod_type, orientedSourceTagState_eq_axis, hScale,
    ← Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

end QSampVerif
