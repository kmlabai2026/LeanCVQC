import Theorems.Lem_QSampVerif_HNXYGeneratorNormal

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def xyExchangeSign (useY : Bool) (g d : Qubits 9) : Bool :=
  if useY then false else dotBits g d

noncomputable def xyExchangeDefect {n : ℕ} (B : RoundStep n) (j : Fin 9)
    (useY : Bool) (g d : Qubits 9) : Matrix (Qubits n) (Qubits n) ℂ :=
  let c := xyRightMask useY g d
  pauliBasisMatrix B G g * pauliBasisMatrix B (xyAxis useY) d -
    answerSign (xyExchangeSign useY g d) • (maskPhase B j c * pauliBasisMatrix B X d *
      pauliBasisMatrix B G g * pauliBasisMatrix B Z c)

private theorem xyAxis_source (useY : Bool) :
    sourceAxes false (if useY then 1 else 0) = xyAxis useY := by cases useY <;> rfl

/-- Both mixed exchange relations remain valid with one source Z parity
inserted at the right. -/
theorem xyExchange_insert_Z_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (groupProductGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (useY : Bool) (g d z : Qubits 9) :
    sourceQuestionError S κ L first prep q (xyExchangeDefect B j useY g d * pauliBasisMatrix B Z z) ≤
      213389547552 * sourceLocalLoss bits ε η + 51444115244 * η := by
  let c := xyRightMask useY g d
  let s := xyExchangeSign useY g d
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  have hMixed : E (xyExchangeDefect B j useY g d) ≤ 106694773760 * δ + 25722057616 * η := by
    obtain ⟨hx, hy⟩ :=
      mixedNormalForms_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore hHide hComb
        wire hOut q hFit j g d
    cases useY
    · change E (mixedGXNormalDefect B j g d) ≤ _
      have hδ : 0 ≤ δ := by dsimp [δ, sourceLocalLoss]; positivity
      linarith
    · simpa only [xyExchangeDefect, xyAxis, xyRightMask, xyExchangeSign, if_true, show answerSign false = 1 from rfl,
        one_smul, mixedGYNormalDefect, E, δ] using hy
  have h := largeParity_product_suffix_of_score S κ L bits first B prep decode ε η hChsh hScore
    (mixedNormalGateBudget B) (hHide.mono (mixedNormalGateBudget_le_groupProduct B)) wire hOut q hFit
    [(G, g), (xyAxis useY, d)] (maskPhaseFactors j c ++ [(X, d), (G, g), (Z, c)])
    (xor s (productSign c)) [(false, 2, z)] (by
      have hlen := Nat.mul_le_mul_right (parityFactorBudget B) (maskPhaseFactors_length j c)
      unfold mixedNormalGateBudget
      simp only [List.length_cons, List.length_nil, List.length_append, Nat.add_mul]
      omega)
  have hRight : answerSign (xor s (productSign c)) •
      largeParityProduct B (maskPhaseFactors j c ++ [(X, d), (G, g), (Z, c)]) =
      answerSign s • (maskPhase B j c * pauliBasisMatrix B X d * pauliBasisMatrix B G g * pauliBasisMatrix B Z c) := by
    rw [answerSign_xor, ← smul_smul, largeParityProduct_append, ← Matrix.smul_mul, product_maskPhaseFactors]
    simp only [largeParityProduct, Matrix.mul_one, Matrix.mul_assoc]
  dsimp only at h
  rw [hRight] at h
  simp only [List.map_cons, List.map_nil, show TestedParity.factor (false, 2, z) = (Z, z) from rfl,
    largeParityProduct, Matrix.mul_one, List.length_cons, List.length_nil] at h
  change E (xyExchangeDefect B j useY g d * pauliBasisMatrix B Z z) ≤
    (2 : ℝ)^1 * E (xyExchangeDefect B j useY g d) + ((2 : ℝ)^1 - 1) * (32 * δ + 12 * η) at h
  norm_num at h
  change E (xyExchangeDefect B j useY g d * pauliBasisMatrix B Z z) ≤ 213389547552 * δ + 51444115244 * η
  linarith

/-- Move the X prefix past a phase power before merging the two X masks,
with the three actual following parities retained on the right. -/
theorem maskPhase_X_suffix_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedNormalGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (x a d g z : Qubits 9) :
    let E := sourceQuestionError S κ L first prep q
    let Xx := pauliBasisMatrix B X x
    let P := maskPhase B j a
    let V := pauliBasisMatrix B X d * (pauliBasisMatrix B G g * pauliBasisMatrix B Z z)
    E ((Xx * P - P * Xx) * V) ≤ 9509088 * sourceLocalLoss bits ε η + 1327700 * η := by
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let Xx := pauliBasisMatrix B X x
  let V := pauliBasisMatrix B X d * (pauliBasisMatrix B G g * pauliBasisMatrix B Z z)
  let Δ := pauliPhaseOperator B j
  let R := Xx * Δ - Δ * Xx
  change E ((Xx * maskPhase B j a - maskPhase B j a * Xx) * V) ≤ 9509088 * δ + 1327700 * η
  rw [maskPhase_expand]
  by_cases hOdd : dotBits a a
  · simp only [hOdd, if_true, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
    rw [show E (answerSign (productSign a) • (R * V)) = E (R * V) from
      sourceQuestionError_sign S κ L first prep q _ _]
    have hR : E R ≤ 1188608 * δ + 165952 * η :=
      phaseTriple_commutation_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
        (hHide.mono (phaseTransferGateBudget_le_mixedNormal B)) wire hOut q hFit false (coordinateMask j) x 2
    have h := largeParity_product_suffix_of_score S κ L bits first B prep decode ε η hChsh hScore
      (mixedNormalGateBudget B) hHide wire hOut q hFit
      ([(X, x)] ++ anchorFactors j) (anchorFactors j ++ [(X, x)]) false
      [(false, 0, d), (true, 2, g), (false, 2, z)] (by
        change 14 * parityFactorBudget B + 6 ≤ 16 * parityFactorBudget B + 6
        omega)
    dsimp only at h
    simp only [largeParityProduct_append, product_anchorFactors, largeParityProduct, Matrix.mul_one,
      List.map_cons, List.map_nil, show TestedParity.factor (false, 0, d) = (X, d) from rfl,
      show TestedParity.factor (true, 2, g) = (G, g) from rfl, show TestedParity.factor (false, 2, z) = (Z, z) from rfl,
      show answerSign false = 1 from rfl, one_smul, List.length_cons, List.length_nil] at h
    change E (R * V) ≤ (2 : ℝ)^3 * E R + ((2 : ℝ)^3 - 1) * (32 * δ + 12 * η) at h
    norm_num at h
    linarith
  · simp only [Bool.not_eq_true] at hOdd
    simp only [hOdd, Bool.false_eq_true, if_false, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, sub_self, Matrix.zero_mul]
    have hZero : E 0 = 0 := by simp [E, sourceQuestionError, bornWeight]
    have hδ : 0 ≤ δ := by dsimp [δ, sourceLocalLoss]; positivity
    rw [hZero]
    positivity

private theorem sourceQuestionError_sum_five_le {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (prep : Layered n) (q : Question 9)
    (A B C D F : Matrix (Qubits n) (Qubits n) ℂ) :
    let E := sourceQuestionError S κ L first prep q
    E ((A + B) + ((C + D) + F)) ≤ 8 * (E A + E B + E C + E D + E F) := by
  let E := sourceQuestionError S κ L first prep q
  have h (P Q : Matrix (Qubits n) (Qubits n) ℂ) : E (P + Q) ≤ 2 * E P + 2 * E Q :=
    sourceQuestionError_add_le S κ L first prep q P Q
  have hn (P : Matrix (Qubits n) (Qubits n) ℂ) : 0 ≤ E P :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  change E ((A + B) + ((C + D) + F)) ≤ 8 * (E A + E B + E C + E D + E F)
  linarith only [h (A + B) ((C + D) + F), h A B, h (C + D) F, h C D, hn A, hn B, hn F]

set_option maxHeartbeats 1100000 in
/-- Lemma 4.20's X and Y right-generator estimates for the actual native
normal-form representation, pointwise over the group and all framed questions. -/
theorem compiledPauliMatrix_mul_xyWord_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (groupProductGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (h : ExtendedPauli 9) (useY : Bool) (d : Qubits 9) :
    sourceQuestionError S κ L first prep q
      (compiledPauliMatrix B j h * compiledPauliMatrix B j (xyWord useY d) -
        compiledPauliMatrix B j (h * xyWord useY d)) ≤
      1707237612032 * sourceLocalLoss bits ε η + 411569846432 * η := by
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let x := fun i => (h.word i).x
  let g := fun i => (h.word i).g
  let z := fun i => (h.word i).z
  let c := xyRightMask useY g d
  let x' := fun i => xor (x i) (d i)
  let z' := fun i => xor (c i) (z i)
  let p := dotBits z d
  let r := xyExchangeSign useY g d
  let t := xyRightSign useY g z d
  let P := pauliPhasePower B j h.phase
  let C := maskPhase B j c
  let A := pauliPhasePower B j (h.phase + (hammingWeight c : ZMod 4))
  let Xx := pauliBasisMatrix B X x
  let Xd := pauliBasisMatrix B X d
  let X' := pauliBasisMatrix B X x'
  let Gg := pauliBasisMatrix B G g
  let Zz := pauliBasisMatrix B Z z
  let Zc := pauliBasisMatrix B Z c
  let Z' := pauliBasisMatrix B Z z'
  let W := pauliBasisMatrix B (xyAxis useY) d
  let M := compiledPauliMatrix B j h
  let N := compiledPauliMatrix B j (xyWord useY d)
  let R := xyExchangeDefect B j useY g d
  let u₀ := M * (N - W)
  let u₁ := P * (Xx * (Gg * (Zz * W - answerSign p • (W * Zz))))
  let u₂ := answerSign p • (P * (Xx * (R * Zz)))
  let u₃ := answerSign t • (P * ((Xx * C - C * Xx) * (Xd * (Gg * Z'))))
  let u₄ := answerSign t • ((P * C - A) * (X' * (Gg * Z')))
  have hTarget : compiledPauliMatrix B j (h * xyWord useY d) = answerSign t • (A * (X' * (Gg * Z'))) := by
    rw [compiledPauliMatrix_rightMul_xyWord]
    simp only [Matrix.mul_assoc, t, A, X', Gg, Z', x', z', c, g, x, z]
  have hEq : M * N - compiledPauliMatrix B j (h * xyWord useY d) =
      (u₀ + u₁) + ((u₂ + u₃) + u₄) := by
    have hM : M = P * (Xx * (Gg * Zz)) := by
      simp only [M, compiledPauliMatrix, pauliNormalMatrix, Matrix.mul_assoc, P, Xx, Gg, Zz, x, g, z]
    have hZ : Zc * Zz = Z' := pauliBasisMatrix_xor B Z c z
    have hX : Xx * Xd = X' := pauliBasisMatrix_xor B X x d
    have ht : answerSign t = answerSign p * answerSign r := answerSign_xor p r
    have hXN : Xx * (Xd * (Gg * Z')) = X' * (Gg * Z') := by
      rw [← Matrix.mul_assoc, hX]
    have hR : R = Gg * W - answerSign r • (C * Xd * Gg * Zc) := rfl
    rw [hTarget]
    simp only [u₀, u₁, u₂, u₃, u₄, hR, hM, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul, Matrix.mul_assoc]
    rw [hZ, hXN, ht]
    abel
  have hδ : 0 ≤ δ := by dsimp [δ, sourceLocalLoss]; positivity
  have hP (D : Matrix (Qubits n) (Qubits n) ℂ) : E (P * D) = E D :=
    sourceQuestionError_left_iso S κ L first prep q P D (pauliPhasePower_isometry _ _ _)
  have hX (D : Matrix (Qubits n) (Qubits n) ℂ) : E (Xx * D) = E D :=
    sourceQuestionError_left_iso S κ L first prep q Xx D (pauliBasisMatrix_isometry _ _ _)
  have hG (D : Matrix (Qubits n) (Qubits n) ℂ) : E (Gg * D) = E D :=
    sourceQuestionError_left_iso S κ L first prep q Gg D (pauliBasisMatrix_isometry _ _ _)
  have hSign (b : Bool) (D : Matrix (Qubits n) (Qubits n) ℂ) : E (answerSign b • D) = E D :=
    sourceQuestionError_sign S κ L first prep q D b
  have h₀ : E u₀ ≤ 169888 * δ + 23712 * η := by
    change sourceQuestionError S κ L first prep q (M * (N - W)) ≤ _
    rw [sourceQuestionError_left_iso S κ L first prep q _ _ (compiledPauliMatrix_isometry _ _ _)]
    cases useY
    · change sourceQuestionError S κ L first prep q (compiledPauliMatrix B j (ExtendedPauli.xWord d) -
          pauliBasisMatrix B X d) ≤ _
      rw [compiledPauliMatrix_xWord, sub_self]
      have hz : sourceQuestionError S κ L first prep q (0 : Matrix (Qubits n) (Qubits n) ℂ) = 0 := by
        simp [sourceQuestionError, bornWeight]
      rw [hz]
      positivity
    · exact compiledPauliMatrix_yWord_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
        (hHide.mono ((phaseGateBudget_le_transfer B).trans
          ((phaseTransferGateBudget_le_mixedNormal B).trans (mixedNormalGateBudget_le_groupProduct B))))
        wire hOut q hFit j d
  have h₁ : E u₁ ≤ 42432 * δ + 5920 * η := by
    dsimp only [u₁]
    rw [hP, hX, hG]
    have hBudget := (largeParityGateBudget_le_transfer B hOut).trans
      ((phaseTransferGateBudget_le_mixedNormal B).trans (mixedNormalGateBudget_le_groupProduct B))
    have hNe : (if useY then 1 else 0 : Fin 3) ≠ 2 := by cases useY <;> decide
    have hRel := largeParity_relation_error S κ L bits first B prep decode ε η hη hChsh hScore
      (hHide.mono hBudget) wire hOut q hFit false 2 (if useY then 1 else 0) hNe z d
    rw [xyAxis_source] at hRel
    exact hRel
  have h₂ : E u₂ ≤ 213389547552 * δ + 51444115244 * η := by
    dsimp only [u₂]
    rw [hSign, hP, hX]
    exact xyExchange_insert_Z_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore hHide hComb
      wire hOut q hFit j useY g d z
  have h₃ : E u₃ ≤ 9509088 * δ + 1327700 * η := by
    dsimp only [u₃]
    rw [hSign, hP]
    exact maskPhase_X_suffix_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      (hHide.mono (mixedNormalGateBudget_le_groupProduct B)) wire hOut q hFit j x c d g z'
  have h₄ : E u₄ ≤ 5432544 * δ + 758228 * η := by
    dsimp only [u₄]
    rw [hSign]
    have hCarry := pauliPhasePower_mul_suffix_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      (mixedNormalGateBudget B) (hHide.mono (mixedNormalGateBudget_le_groupProduct B)) wire hOut q hFit
      j h.phase (hammingWeight c) [(false, 0, x'), (true, 2, g), (false, 2, z')] (by
        change 12 * parityFactorBudget B + 6 ≤ 16 * parityFactorBudget B + 6
        omega)
    dsimp only at hCarry
    simp only [List.map_cons, List.map_nil, show TestedParity.factor (false, 0, x') = (X, x') from rfl,
      show TestedParity.factor (true, 2, g) = (G, g) from rfl, show TestedParity.factor (false, 2, z') = (Z, z') from rfl,
      largeParityProduct, Matrix.mul_one, List.length_cons, List.length_nil] at hCarry
    change E ((P * C - A) * (X' * (Gg * Z'))) ≤
      (2 : ℝ)^3 * (679040 * δ + 94768 * η) + ((2 : ℝ)^3 - 1) * (32 * δ + 12 * η) at hCarry
    norm_num at hCarry
    linarith
  have hSum : E ((u₀ + u₁) + ((u₂ + u₃) + u₄)) ≤ 8 * (E u₀ + E u₁ + E u₂ + E u₃ + E u₄) :=
    sourceQuestionError_sum_five_le S κ L first prep q u₀ u₁ u₂ u₃ u₄
  change E (M * N - compiledPauliMatrix B j (h * xyWord useY d)) ≤ 1707237612032 * δ + 411569846432 * η
  rw [hEq]
  linarith

theorem compiledPauliMatrix_mul_xWord_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (groupProductGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (h : ExtendedPauli 9) (d : Qubits 9) :
    sourceQuestionError S κ L first prep q
      (compiledPauliMatrix B j h * compiledPauliMatrix B j (ExtendedPauli.xWord d) -
        compiledPauliMatrix B j (h * ExtendedPauli.xWord d)) ≤
      1707237612032 * sourceLocalLoss bits ε η + 411569846432 * η :=
  compiledPauliMatrix_mul_xyWord_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
    hHide hComb wire hOut q hFit j h false d

theorem compiledPauliMatrix_mul_yWord_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (groupProductGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (h : ExtendedPauli 9) (d : Qubits 9) :
    sourceQuestionError S κ L first prep q
      (compiledPauliMatrix B j h * compiledPauliMatrix B j (ExtendedPauli.yWord d) -
        compiledPauliMatrix B j (h * ExtendedPauli.yWord d)) ≤
      1707237612032 * sourceLocalLoss bits ε η + 411569846432 * η :=
  compiledPauliMatrix_mul_xyWord_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
    hHide hComb wire hOut q hFit j h true d

end QSampVerif.HNTest
