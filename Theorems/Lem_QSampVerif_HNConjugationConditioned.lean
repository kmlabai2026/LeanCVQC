import Theorems.Lem_QSampVerif_HNConjugationExpansion

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open scoped Matrix

section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The sign observable of the first answer of the joint A/Z or B/Z PVM. -/
def conditionedLeftSign (E : Bool → Bool → Matrix I I ℂ) : Matrix I I ℂ :=
  (E false false + E false true) - (E true false + E true true)

/-- Keep the chosen value of the original joint control-Z report. -/
def conditionedRightProjection (E : Bool → Bool → Matrix I I ℂ) (z : Bool) : Matrix I I ℂ :=
  E false z + E true z

private theorem joint_left_sign_isometry (E : Bool → Bool → Matrix I I ℂ)
    (hSum : (E false false + E false true) + (E true false + E true true) = 1)
    (hSelf : ∀ a z, (E a z)ᴴ = E a z)
    (hMul : ∀ a z a' z', E a z * E a' z' = if a = a' ∧ z = z' then E a z else 0) :
    (conditionedLeftSign E)ᴴ * conditionedLeftSign E = 1 := by
  have hAdj : (conditionedLeftSign E)ᴴ = conditionedLeftSign E := by
    simp only [conditionedLeftSign,Matrix.conjTranspose_sub,Matrix.conjTranspose_add,hSelf]
  rw [hAdj, ← hSum]
  simp [conditionedLeftSign,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,hMul]; abel

omit [DecidableEq I] in
/-- On the selected control report, disagreement with the first signed
answer is exactly the single wrong joint cell, with its signed scalar. -/
theorem conditioned_wrong_cell_exact (E : Bool → Bool → Matrix I I ℂ)
    (hMul : ∀ a z a' z', E a z * E a' z' = if a = a' ∧ z = z' then E a z else 0)
    (answer z : Bool) :
    conditionedLeftSign E * conditionedRightProjection E z - answerSign answer • conditionedRightProjection E z =
      ((-2 : ℂ) * answerSign answer) • E (!answer) z := by
  cases answer <;> cases z <;>
    simp [conditionedLeftSign,conditionedRightProjection,Matrix.sub_mul,Matrix.mul_add,
      Matrix.add_mul,hMul,answerSign,neg_smul,two_smul] <;> abel

omit [DecidableEq I] in
private theorem bornWeight_double_sign (a : Bool) (x : I → ℂ) :
    bornWeight (((-2 : ℂ) * answerSign a) • x) = 4 * bornWeight x := by
  let z := (-2 : ℂ) * answerSign a
  have hh : ‖z‖ ^ 2 = (4 : ℝ) := by
    cases a <;> norm_num [z,answerSign,norm_mul]
  change bornWeight (z • x) = _
  simp only [bornWeight,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,hh,Finset.mul_sum]

/-- Transfer the literal conditioned wrong-cell loss, plus the two joint
marginal comparisons, to the signed control block in (4.8) or (4.9). The
A/B comparison is used after its right control projector; the Z comparison
is evaluated on the original C_AB report family. -/
theorem conjugation_conditioned_marginal_transfer {J : Type*} [Fintype J]
    (E : Bool → Bool → Matrix I I ℂ) (hSum : (E false false + E false true) + (E true false + E true true) = 1)
    (hSelf : ∀ a z, (E a z)ᴴ = E a z)
    (hMul : ∀ a z a' z', E a z * E a' z' = if a = a' ∧ z = z' then E a z else 0)
    (A P : Matrix I I ℂ) (flag : Bool) (answer : J → Bool) (ψ : J → I → ℂ) :
    (∑ j, bornWeight ((A * P) *ᵥ ψ j - answerSign (answer j) • (P *ᵥ ψ j))) ≤ 4 * (
      familyBornWeight ((A - conditionedLeftSign E) * P) ψ +
      4 * familyBornWeight (P - conditionedRightProjection E flag) ψ +
      4 * ∑ j, bornWeight (E (!(answer j)) flag *ᵥ ψ j)) := by
  let W := conditionedLeftSign E
  let Q := conditionedRightProjection E flag
  have hIso : Wᴴ * W = 1 := joint_left_sign_isometry E hSum hSelf hMul
  have h (j : J) : bornWeight ((A * P) *ᵥ ψ j - answerSign (answer j) • (P *ᵥ ψ j)) ≤ 4 * (
      bornWeight (((A-W) * P) *ᵥ ψ j) + 4 * bornWeight ((P-Q) *ᵥ ψ j) +
      4 * bornWeight (E (!(answer j)) flag *ᵥ ψ j)) := by
    let x := ψ j
    let a := answer j
    let σ := answerSign a
    let p := (P-Q) *ᵥ x
    let u := ((A-W) * P) *ᵥ x
    let w := (W * Q) *ᵥ x - σ • (Q *ᵥ x)
    have hExact : (A * P) *ᵥ x - σ • (P *ᵥ x) = u + (W *ᵥ p - σ • p) + w := by
      dsimp only [u,p,w]
      rw [Matrix.mulVec_mulVec]
      simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mulVec,smul_sub]
      abel
    have hWrong : bornWeight w = 4 * bornWeight (E (!a) flag *ᵥ x) := by
      have he := conditioned_wrong_cell_exact E hMul a flag
      change W * Q - σ • Q = ((-2 : ℂ) * σ) • E (!a) flag at he
      have hPoint := congrArg (fun (M : Matrix I I ℂ) => M *ᵥ x) he
      simp only [Matrix.sub_mulVec,Matrix.smul_mulVec] at hPoint
      change w = ((-2 : ℂ) * σ) • (E (!a) flag *ᵥ x) at hPoint
      exact (congrArg bornWeight hPoint).trans (bornWeight_double_sign a _)
    have hMarginal := bornWeight_sub_le (W *ᵥ p) (σ • p)
    rw [bornWeight_isometry W hIso, bornWeight_answerSign] at hMarginal
    have ht := bornWeight_add_three_le u (W *ᵥ p - σ • p) w
    rw [← hExact,hWrong] at ht
    change bornWeight ((A * P) *ᵥ x - σ • (P *ᵥ x)) ≤
      4 * (bornWeight u + 4 * bornWeight p + 4 * bornWeight (E (!a) flag *ᵥ x))
    linarith
  unfold familyBornWeight
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => h j

omit [DecidableEq I] in
private theorem familyBornWeight_two_smul {J : Type*} [Fintype J] (M : Matrix I I ℂ) (ψ : J → I → ℂ) :
    familyBornWeight ((2 : ℂ) • M) ψ = 4 * familyBornWeight M ψ := by
  have h (x : I → ℂ) : bornWeight ((2 : ℂ) • x) = 4 * bornWeight x := by
    simp [bornWeight,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
    norm_num
  simp only [familyBornWeight,Matrix.smul_mulVec,h,Finset.mul_sum]

omit [DecidableEq I] in
private theorem familyBornWeight_signal {J : Type*} [Fintype J] (a : Bool) (M : Matrix I I ℂ) (ψ : J → I → ℂ) :
    familyBornWeight (answerSign a • M) ψ = familyBornWeight M ψ := by
  simp only [familyBornWeight,Matrix.smul_mulVec,bornWeight_answerSign]

/-- A comparison switched by the Z reflection bounds the same comparison
on either of its two projected control blocks. -/
theorem conjugation_right_projection_switch {J : Type*} [Fintype J]
    (D P₀ P₁ : Matrix I I ℂ) (hSum : P₀ + P₁ = 1) (flag : Bool) (ψ : J → I → ℂ) :
    familyBornWeight (D * (if flag then P₁ else P₀)) ψ ≤
      (familyBornWeight D ψ + familyBornWeight (D * (P₀ - P₁)) ψ) / 2 := by
  let M := D * (if flag then P₁ else P₀)
  let N := D * (P₀ - P₁)
  have hD : D * P₀ + D * P₁ = D := by rw [← Matrix.mul_add,hSum,mul_one]
  have hExact : (2 : ℂ) • M = D + answerSign flag • N := by
    cases flag with
    | false =>
      change (2 : ℂ) • (D * P₀) = D + answerSign false • (D * (P₀-P₁))
      calc
        _ = (D*P₀+D*P₁) + (D*P₀-D*P₁) := by rw [two_smul]; abel
        _ = _ := by rw [hD,← Matrix.mul_sub]; simp [answerSign]
    | true =>
      change (2 : ℂ) • (D * P₁) = D + answerSign true • (D * (P₀-P₁))
      calc
        _ = (D*P₀+D*P₁) + (-(D*P₀-D*P₁)) := by rw [two_smul]; abel
        _ = _ := by rw [hD,← Matrix.mul_sub]; simp [answerSign]
  have hAdd : familyBornWeight (D + answerSign flag • N) ψ ≤
      2 * familyBornWeight D ψ + 2 * familyBornWeight N ψ := by
    rw [← familyBornWeight_signal flag N ψ] at ⊢
    unfold familyBornWeight
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [Matrix.add_mulVec]
    exact bornWeight_add_le _ _
  rw [← hExact,familyBornWeight_two_smul] at hAdd
  change familyBornWeight M ψ ≤ (familyBornWeight D ψ + familyBornWeight N ψ) / 2
  linarith

/-- The projected Z-marginal defect has exactly one quarter of the Born
weight of the corresponding signed Z-observable defect. -/
theorem conjugation_right_marginal_projection_mass {J : Type*} [Fintype J]
    (E : Bool → Bool → Matrix I I ℂ) (hSum : (E false false + E false true) + (E true false + E true true) = 1)
    (P₀ P₁ : Matrix I I ℂ) (hP : P₀ + P₁ = 1) (flag : Bool) (ψ : J → I → ℂ) :
    4 * familyBornWeight ((if flag then P₁ else P₀) - conditionedRightProjection E flag) ψ =
      familyBornWeight ((P₀ - P₁) - (conditionedRightProjection E false - conditionedRightProjection E true)) ψ := by
  let Q₀ := conditionedRightProjection E false
  let Q₁ := conditionedRightProjection E true
  have hQ : Q₀ + Q₁ = 1 := by rw [← hSum]; unfold Q₀ Q₁ conditionedRightProjection; abel
  have hCancel : (P₀+P₁) - (Q₀+Q₁) = 0 := by rw [hP,hQ,sub_self]
  let D := (if flag then P₁ else P₀) - conditionedRightProjection E flag
  let S := (P₀-P₁)-(Q₀-Q₁)
  have hExact : (2 : ℂ) • D = answerSign flag • S := by
    cases flag with
    | false =>
      change (2 : ℂ) • (P₀-Q₀) = answerSign false • S
      calc
        _ = S + ((P₀+P₁)-(Q₀+Q₁)) := by rw [two_smul]; unfold S; abel
        _ = _ := by rw [hCancel,add_zero]; simp [answerSign]
    | true =>
      change (2 : ℂ) • (P₁-Q₁) = answerSign true • S
      calc
        _ = -S + ((P₀+P₁)-(Q₀+Q₁)) := by rw [two_smul]; unfold S; abel
        _ = _ := by rw [hCancel,add_zero]; simp [answerSign]
  have h := congrArg (fun M => familyBornWeight M ψ) hExact
  simpa only [familyBornWeight_two_smul,familyBornWeight_signal] using h

end

end QSampVerif.HNTest

namespace QSampVerif.HNTest

open scoped Matrix

section

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem vector_neg_weight (a : I → ℂ) : bornWeight (-a) = bornWeight a := by
  simp [bornWeight,Pi.neg_apply,norm_neg]

/-- Characterization of the controlled diagonal question, with the two
projected signed-report defects and the whole signed consistency defect on
exactly the same family. This is the quantitative step from (4.8)–(4.9)
to (4.10) in HN Lemma 4.9. -/
theorem conjugation_controlled_characterization (C A B P₀ P₁ : Matrix I I ℂ)
    [DecidableEq I] (hSum : P₀ + P₁ = 1) (b : J → Bool) (ψ : J → I → ℂ) :
    familyBornWeight (C - (A * P₀ + B * P₁)) ψ ≤ 4 * (
      (∑ j, bornWeight (C *ᵥ ψ j - answerSign (b j) • ψ j)) +
      (∑ j, bornWeight ((A * P₀) *ᵥ ψ j - answerSign (b j) • (P₀ *ᵥ ψ j))) +
      (∑ j, bornWeight ((B * P₁) *ᵥ ψ j - answerSign (b j) • (P₁ *ᵥ ψ j)))) := by
  have h (j : J) : bornWeight ((C - (A * P₀ + B * P₁)) *ᵥ ψ j) ≤ 4 * (
      bornWeight (C *ᵥ ψ j - answerSign (b j) • ψ j) +
      bornWeight ((A * P₀) *ᵥ ψ j - answerSign (b j) • (P₀ *ᵥ ψ j)) +
      bornWeight ((B * P₁) *ᵥ ψ j - answerSign (b j) • (P₁ *ᵥ ψ j))) := by
    let x := ψ j
    let z := answerSign (b j)
    let u := C *ᵥ x - z • x
    let v := (A * P₀) *ᵥ x - z • (P₀ *ᵥ x)
    let w := (B * P₁) *ᵥ x - z • (P₁ *ᵥ x)
    have hP : P₀ *ᵥ x + P₁ *ᵥ x = x := by rw [← Matrix.add_mulVec,hSum,Matrix.one_mulVec]
    have hExact : (C - (A * P₀ + B * P₁)) *ᵥ x = u + (-v) + (-w) := by
      have hZ : z • (P₀ *ᵥ x + P₁ *ᵥ x) - z • x = 0 := by rw [hP,sub_self]
      calc
        _ = ((C - (A * P₀ + B * P₁)) *ᵥ x) + (z • (P₀ *ᵥ x + P₁ *ᵥ x) - z • x) := by rw [hZ,add_zero]
        _ = _ := by
          simp only [Matrix.sub_mulVec,Matrix.add_mulVec,smul_add,u,v,w]
          abel
    change bornWeight ((C - (A * P₀ + B * P₁)) *ᵥ x) ≤ 4 * (bornWeight u + bornWeight v + bornWeight w)
    rw [hExact]
    simpa only [vector_neg_weight] using bornWeight_add_three_le u (-v) (-w)
  unfold familyBornWeight
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => h j

private theorem familyBornWeight_add_four (U V W Y : Matrix I I ℂ) (ψ : J → I → ℂ) :
    familyBornWeight (U+V+W+Y) ψ ≤
      4 * (familyBornWeight U ψ + familyBornWeight V ψ + familyBornWeight W ψ + familyBornWeight Y ψ) := by
  unfold familyBornWeight
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Matrix.add_mulVec,Matrix.add_mulVec,Matrix.add_mulVec,add_assoc (U *ᵥ ψ j + V *ᵥ ψ j)]
  have h := bornWeight_add_le (U *ᵥ ψ j + V *ᵥ ψ j) (W *ᵥ ψ j + Y *ᵥ ψ j)
  have h₁ := bornWeight_add_le (U *ᵥ ψ j) (V *ᵥ ψ j)
  have h₂ := bornWeight_add_le (W *ᵥ ψ j) (Y *ᵥ ψ j)
  linarith

private theorem familyBornWeight_left_isometry [DecidableEq I] (R M : Matrix I I ℂ)
    (hR : Rᴴ * R = 1) (ψ : J → I → ℂ) : familyBornWeight (R*M) ψ = familyBornWeight M ψ := by
  unfold familyBornWeight
  apply Finset.sum_congr rfl
  intro j _
  rw [← Matrix.mulVec_mulVec,bornWeight_isometry R hR]

/-- Approximate marginals of one projective joint question commute up to the
four positioned defects. This applies to the A/Z, B/Z and R/X comparisons
used by the HN conjugation proof. -/
theorem conjugation_joint_marginals_commute [DecidableEq I] (A Z W_A W_Z : Matrix I I ℂ)
    (hWA : W_Aᴴ * W_A = 1) (hWZ : W_Zᴴ * W_Z = 1) (hComm : W_A * W_Z = W_Z * W_A) (ψ : J → I → ℂ) :
    familyBornWeight (A * Z - Z * A) ψ ≤ 4 * (
      familyBornWeight ((A - W_A) * Z) ψ + familyBornWeight (Z - W_Z) ψ +
        familyBornWeight ((W_Z - Z) * A) ψ + familyBornWeight (W_A - A) ψ) := by
  have hExact : A * Z - Z * A =
      ((A - W_A) * Z) + W_A * (Z - W_Z) + (W_Z - Z) * A + W_Z * (W_A - A) := by
    calc
      _ = ((A - W_A) * Z) + W_A * (Z - W_Z) + (W_Z - Z) * A + W_Z * (W_A - A) +
        (W_A * W_Z - W_Z * W_A) := by noncomm_ring
      _ = _ := by rw [hComm,sub_self,add_zero]
  rw [hExact]
  have h := familyBornWeight_add_four ((A - W_A) * Z) (W_A * (Z - W_Z)) ((W_Z - Z) * A) (W_Z * (W_A - A)) ψ
  rw [familyBornWeight_left_isometry W_A (Z - W_Z) hWA,
    familyBornWeight_left_isometry W_Z (W_A - A) hWZ] at h
  exact h

end

end QSampVerif.HNTest
