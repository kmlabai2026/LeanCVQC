import Theorems.Lem_QSampVerif_HNPhasePowerMultiply
import Theorems.Lem_QSampVerif_HNPhaseCommutation
import Theorems.Lem_QSampVerif_HNOddYSoundness
import Theorems.Lem_QSampVerif_HNPauliGMultiplication

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def overlapMask {k : ℕ} (a b : Qubits k) : Qubits k := fun i => a i && b i

def remainderMask {k : ℕ} (a b : Qubits k) : Qubits k := fun i => !(a i) && b i

theorem overlap_remainder_xor {k : ℕ} (a b : Qubits k) :
    (fun i => xor (overlapMask a b i) (remainderMask a b i)) = b := by
  funext i
  cases ha : a i <;> cases hb : b i <;> simp [overlapMask, remainderMask, ha, hb]

theorem remainder_overlap_xor {k : ℕ} (a b : Qubits k) :
    (fun i => xor (remainderMask a b i) (overlapMask a b i)) = b := by
  funext i
  rw [Bool.xor_comm]
  exact congrFun (overlap_remainder_xor a b) i

theorem overlap_self_dot {k : ℕ} (a b : Qubits k) :
    dotBits (overlapMask a b) a = dotBits a b := by
  unfold dotBits
  apply Finset.sum_congr rfl
  intro i _
  unfold overlapMask
  cases a i <;> cases b i <;> rfl

theorem overlap_parity {k : ℕ} (a b : Qubits k) :
    dotBits (overlapMask a b) (overlapMask a b) = dotBits a b := by
  unfold dotBits overlapMask
  simp only [Bool.and_self]

theorem hammingWeight_overlap_add_remainder {k : ℕ} (a b : Qubits k) :
    hammingWeight (overlapMask a b) + hammingWeight (remainderMask a b) = hammingWeight b := by
  have hWeight (u : Qubits k) :
      hammingWeight u = ∑ i : Fin k, if u i = true then (1 : ℕ) else 0 := by
    unfold hammingWeight
    exact (Finset.sum_boole (fun i : Fin k => u i = true) Finset.univ).symm
  rw [hWeight, hWeight, hWeight, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold overlapMask remainderMask
  cases a i <;> cases b i <;> simp

noncomputable abbrev maskPhase {n : ℕ} (B : RoundStep n) (j : Fin 9) (a : Qubits 9) :=
  pauliPhasePower B j (hammingWeight a : ZMod 4)

theorem maskPhase_expand {n : ℕ} (B : RoundStep n) (j : Fin 9) (a : Qubits 9) :
    maskPhase B j a = answerSign (productSign a) •
      (if dotBits a a then pauliPhaseOperator B j else 1) := by
  obtain ⟨hLow, hHigh⟩ := weight_phase_bits a
  simp only [maskPhase, pauliPhasePower, hLow, hHigh]

def maskPhaseFactors (j : Fin 9) (a : Qubits 9) : List ParityFactor :=
  if dotBits a a then anchorFactors j else []

theorem maskPhaseFactors_length (j : Fin 9) (a : Qubits 9) :
    (maskPhaseFactors j a).length ≤ 3 := by
  unfold maskPhaseFactors
  cases dotBits a a <;> simp [anchorFactors]

theorem product_maskPhaseFactors {n : ℕ} (B : RoundStep n) (j : Fin 9) (a : Qubits 9) :
    answerSign (productSign a) • largeParityProduct B (maskPhaseFactors j a) = maskPhase B j a := by
  rw [maskPhase_expand, maskPhaseFactors]
  cases dotBits a a <;> simp [largeParityProduct, product_anchorFactors]

def mixedNormalGateBudget {n : ℕ} (B : RoundStep n) : ℕ := 16 * parityFactorBudget B + 6

theorem phaseTransferGateBudget_le_mixedNormal {n : ℕ} (B : RoundStep n) :
    phaseTransferGateBudget B ≤ mixedNormalGateBudget B := by
  unfold phaseTransferGateBudget mixedNormalGateBudget
  omega

noncomputable def mixedGXDefect {n : ℕ} (B : RoundStep n) (a b : Qubits 9) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  pauliBasisMatrix B G a * pauliBasisMatrix B X b -
    pauliBasisMatrix B X (remainderMask a b) * pauliBasisMatrix B Y (overlapMask a b) * pauliBasisMatrix B G a

noncomputable def mixedGXNormalDefect {n : ℕ} (B : RoundStep n) (j : Fin 9) (a b : Qubits 9) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  pauliBasisMatrix B G a * pauliBasisMatrix B X b -
    answerSign (dotBits a b) • (maskPhase B j (overlapMask a b) * pauliBasisMatrix B X b *
      pauliBasisMatrix B G a * pauliBasisMatrix B Z (overlapMask a b))

private theorem sourceQuestionError_neg {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (prep : Layered n) (q : Question 9)
    (D : Matrix (Qubits n) (Qubits n) ℂ) :
    sourceQuestionError S κ L first prep q (-D) = sourceQuestionError S κ L first prep q D := by
  simpa only [answerSign, if_true, neg_one_smul] using sourceQuestionError_sign S κ L first prep q D true

private theorem sourceQuestionError_add_four_le {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (prep : Layered n) (q : Question 9)
    (D₁ D₂ D₃ D₄ : Matrix (Qubits n) (Qubits n) ℂ) :
    let E := sourceQuestionError S κ L first prep q
    E (D₁ + D₂ + (D₃ + D₄)) ≤ 4 * (E D₁ + E D₂ + E D₃ + E D₄) := by
  have h₁ := sourceQuestionError_add_le S κ L first prep q D₁ D₂
  have h₂ := sourceQuestionError_add_le S κ L first prep q D₃ D₄
  have h := sourceQuestionError_add_le S κ L first prep q (D₁ + D₂) (D₃ + D₄)
  dsimp only at h₁ h₂ h ⊢
  linarith

/-- A Y normal-form defect stays small after any single tested native
large-parity reflection is inserted to its right. -/
theorem yNormal_insert_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedNormalGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (a b : Qubits 9) (group : Bool) (i : Fin 3) :
    let E := sourceQuestionError S κ L first prep q
    let Yₐ := pauliBasisMatrix B Y a
    let Pₐ := maskPhase B j a * pauliBasisMatrix B X a * pauliBasisMatrix B Z a
    E ((Yₐ - Pₐ) * pauliBasisMatrix B (sourceAxes group i) b) ≤ 339808 * sourceLocalLoss bits ε η + 47436 * η := by
  let E := sourceQuestionError S κ L first prep q
  let Yₐ := pauliBasisMatrix B Y a
  let Pₐ := maskPhase B j a * pauliBasisMatrix B X a * pauliBasisMatrix B Z a
  have hDef : compiledPauliMatrix B j (ExtendedPauli.yWord a) = Pₐ := by
    rw [compiledPauliMatrix_yWord]
    simp only [Pₐ, maskPhase_expand, Matrix.smul_mul]
  have hY := compiledPauliMatrix_yWord_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
    (hHide.mono ((phaseGateBudget_le_transfer B).trans (phaseTransferGateBudget_le_mixedNormal B)))
    wire hOut q hFit j a
  rw [hDef, ← neg_sub Yₐ Pₐ, sourceQuestionError_neg] at hY
  have h := largeParity_product_suffix_of_score S κ L bits first B prep decode ε η hChsh hScore
    (mixedNormalGateBudget B) hHide wire hOut q hFit [(Y, a)]
    (maskPhaseFactors j a ++ [(X, a), (Z, a)]) (productSign a) [(group, i, b)] (by
      have hl := maskPhaseFactors_length j a
      have hm := Nat.mul_le_mul_right (parityFactorBudget B) (show (maskPhaseFactors j a).length ≤ 3 from hl)
      unfold mixedNormalGateBudget
      simp only [List.length_cons, List.length_nil, List.length_append, Nat.add_mul]
      omega)
  have hP : answerSign (productSign a) • largeParityProduct B (maskPhaseFactors j a ++ [(X, a), (Z, a)]) = Pₐ := by
    rw [largeParityProduct_append, ← Matrix.smul_mul, product_maskPhaseFactors B j a]
    simp only [Pₐ, largeParityProduct, Matrix.mul_one, Matrix.mul_assoc]
  dsimp only at h
  rw [hP] at h
  norm_num [TestedParity.factor, largeParityProduct, Matrix.mul_one] at h
  change E ((Yₐ - Pₐ) * pauliBasisMatrix B (sourceAxes group i) b) ≤ _
  linarith only [h, hY]

set_option maxHeartbeats 800000 in
/-- The first mixed normal form of Lemma 4.19. The right side isolates
the source conjugation defect for the mixed G/X pair. -/
theorem mixedGXNormal_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedNormalGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (a b : Qubits 9) :
    let E := sourceQuestionError S κ L first prep q
    let δ := sourceLocalLoss bits ε η
    E (mixedGXNormalDefect B j a b) ≤ 4 * E (mixedGXDefect B a b) + 39565312 * δ + 5524224 * η := by
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let c := overlapMask a b
  let d := remainderMask a b
  let X₀ := pauliBasisMatrix (k := 9) B X
  let Z₀ := pauliBasisMatrix (k := 9) B Z
  let Yc := pauliBasisMatrix B Y c
  let Ga := pauliBasisMatrix B G a
  let P := maskPhase B j c
  let Δ := pauliPhaseOperator B j
  let s := answerSign (dotBits a b)
  let D := mixedGXDefect B a b
  let U := (Yc - P * X₀ c * Z₀ c) * Ga
  let V := (X₀ d * P - P * X₀ d) * X₀ c * Z₀ c * Ga
  let W := Z₀ c * Ga - s • (Ga * Z₀ c)
  have hEq : mixedGXNormalDefect B j a b = D + X₀ d * U + (V + P * (X₀ b * W)) := by
    have hX : X₀ d * X₀ c = X₀ b := by
      dsimp only [X₀]
      rw [pauliBasisMatrix_xor, remainder_overlap_xor a b]
    have hAssoc : P * (X₀ d * (X₀ c * (Z₀ c * Ga))) = P * (X₀ b * (Z₀ c * Ga)) := by
      rw [← Matrix.mul_assoc (X₀ d) (X₀ c), hX]
    simp only [D, mixedGXDefect, mixedGXNormalDefect, U, V, W, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.mul_assoc]
    rw [hAssoc]
    abel
  have hU : E (X₀ d * U) ≤ 339808 * δ + 47436 * η := by
    change sourceQuestionError S κ L first prep q (X₀ d * U) ≤ _
    rw [sourceQuestionError_left_iso S κ L first prep q _ _ (pauliBasisMatrix_isometry B X d)]
    exact yNormal_insert_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore hHide
      wire hOut q hFit j c a true 2
  have hV : E V ≤ 9509088 * δ + 1327700 * η := by
    have hδ : 0 ≤ δ := by dsimp [δ, sourceLocalLoss]; positivity
    dsimp only [V, P]
    rw [maskPhase_expand]
    by_cases ho : dotBits c c
    · simp only [ho, if_true, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
      let R := X₀ d * Δ - Δ * X₀ d
      change E (answerSign (productSign c) • (R * X₀ c * Z₀ c * Ga)) ≤ _
      rw [show E (answerSign (productSign c) • (R * X₀ c * Z₀ c * Ga)) =
        E (R * X₀ c * Z₀ c * Ga) from sourceQuestionError_sign S κ L first prep q _ _]
      have hR : E R ≤ 1188608 * δ + 165952 * η :=
        phaseTriple_commutation_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
          (hHide.mono (phaseTransferGateBudget_le_mixedNormal B)) wire hOut q hFit false (coordinateMask j) d 2
      have h := largeParity_product_suffix_of_score S κ L bits first B prep decode ε η hChsh hScore
        (mixedNormalGateBudget B) hHide wire hOut q hFit
        ([(X, d)] ++ anchorFactors j) (anchorFactors j ++ [(X, d)]) false
        [(false, 0, c), (false, 2, c), (true, 2, a)] (by
          change 14 * parityFactorBudget B + 6 ≤ 16 * parityFactorBudget B + 6
          omega)
      have hSw : E (R * X₀ c * Z₀ c * Ga) ≤ 8 * E R + 224 * δ + 84 * η := by
        dsimp only at h
        simp only [largeParityProduct_append, product_anchorFactors, largeParityProduct, Matrix.mul_one,
          List.map_cons, List.map_nil, show TestedParity.factor (false, 0, c) = (X, c) from rfl,
          show TestedParity.factor (false, 2, c) = (Z, c) from rfl,
          show TestedParity.factor (true, 2, a) = (G, a) from rfl,
          show answerSign false = 1 from rfl, one_smul, List.length_cons, List.length_nil] at h
        change E (R * (X₀ c * (Z₀ c * Ga))) ≤ (2 : ℝ)^3 * E R + ((2 : ℝ)^3 - 1) * (32 * δ + 12 * η) at h
        norm_num at h
        simp only [Matrix.mul_assoc]
        linarith only [h]
      change E (R * X₀ c * Z₀ c * Ga) ≤ _
      linarith
    · simp only [Bool.not_eq_true] at ho
      simp only [ho, Bool.false_eq_true, if_false, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
        sub_self, Matrix.zero_mul]
      have hZero : sourceQuestionError S κ L first prep q (0 : Matrix (Qubits n) (Qubits n) ℂ) = 0 := by
        simp [sourceQuestionError, bornWeight]
      change sourceQuestionError S κ L first prep q 0 ≤ _
      rw [hZero]
      positivity
  have hW : E (P * (X₀ b * W)) ≤ 42432 * δ + 5920 * η := by
    change sourceQuestionError S κ L first prep q (P * (X₀ b * W)) ≤ _
    rw [sourceQuestionError_left_iso S κ L first prep q _ _
      (pauliPhasePower_isometry B j _), sourceQuestionError_left_iso S κ L first prep q _ _
      (pauliBasisMatrix_isometry B X b)]
    have h := largeParity_relation_error S κ L bits first B prep decode ε η hη hChsh hScore
      (hHide.mono ((largeParityGateBudget_le_transfer B hOut).trans (phaseTransferGateBudget_le_mixedNormal B)))
      wire hOut q hFit true 0 2 (by decide) c a
    simpa only [W, s, Z₀, Ga, show sourceAxes true 0 = Z from rfl, show sourceAxes true 2 = G from rfl,
      show dotBits c a = dotBits a b from overlap_self_dot a b] using h
  have hSum : E (D + X₀ d * U + (V + P * (X₀ b * W))) ≤
      4 * (E D + E (X₀ d * U) + E V + E (P * (X₀ b * W))) :=
    sourceQuestionError_add_four_le S κ L first prep q D (X₀ d * U) V (P * (X₀ b * W))
  change E (mixedGXNormalDefect B j a b) ≤ 4 * E D + 39565312 * δ + 5524224 * η
  rw [hEq]
  linarith

theorem overlap_mask_xor {k : ℕ} (a b : Qubits k) :
    (fun j => xor (overlapMask a b j) (b j)) = remainderMask a b := by
  funext j
  cases ha : a j <;> cases hb : b j <;> simp [overlapMask, remainderMask, ha, hb]

/-- The exact exponent arithmetic in the second mixed normal form, including
the signed interchange from the first mixed formula. -/
theorem maskPhase_remainder_add_even {n : ℕ} (B : RoundStep n) (j : Fin 9) (a b : Qubits 9) :
    let p := dotBits a b
    let c := overlapMask a b
    let d := remainderMask a b
    answerSign p • pauliPhasePower B j ((hammingWeight b : ZMod 4) + (hammingWeight c : ZMod 4)) =
      maskPhase B j d := by
  let p := dotBits a b
  let c := overlapMask a b
  let d := remainderMask a b
  have hTwice (t : ZMod 4) : t + t + (if t.val.testBit 0 then 2 else 0) = 0 := by decide +revert
  have hLow : (hammingWeight c : ZMod 4).val.testBit 0 = p :=
    (weight_phase_bits c).1.trans (overlap_parity a b)
  have hWeight : (hammingWeight b : ZMod 4) = (hammingWeight c : ZMod 4) + (hammingWeight d : ZMod 4) := by
    rw [← Nat.cast_add, hammingWeight_overlap_add_remainder]
  have hC : (hammingWeight c : ZMod 4) + (hammingWeight c : ZMod 4) + (if p then 2 else 0) = 0 := by
    rw [← hLow]
    exact hTwice _
  have hSum : (hammingWeight b : ZMod 4) + (hammingWeight c : ZMod 4) + (if p then 2 else 0) =
      (hammingWeight d : ZMod 4) := by
    rw [hWeight]
    calc
      _ = (hammingWeight d : ZMod 4) +
          ((hammingWeight c : ZMod 4) + (hammingWeight c : ZMod 4) + (if p then 2 else 0)) := by abel
      _ = _ := by rw [hC, add_zero]
  change answerSign p • pauliPhasePower B j ((hammingWeight b : ZMod 4) + (hammingWeight c : ZMod 4)) =
    maskPhase B j d
  rw [← pauliPhasePower_add_even, hSum]

noncomputable def mixedGYNormalDefect {n : ℕ} (B : RoundStep n) (j : Fin 9) (a b : Qubits 9) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  pauliBasisMatrix B G a * pauliBasisMatrix B Y b -
    maskPhase B j (remainderMask a b) * pauliBasisMatrix B X b *
      pauliBasisMatrix B G a * pauliBasisMatrix B Z (remainderMask a b)

set_option maxHeartbeats 800000 in
/-- The second mixed normal form of Lemma 4.19. Its two mixed source errors
are the independently tested G/X exchange and YX/FG comparison. -/
theorem mixedGYNormal_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedNormalGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (a b : Qubits 9) :
    let E := sourceQuestionError S κ L first prep q
    let δ := sourceLocalLoss bits ε η
    let e := coordinateMask j
    let C := pauliBasisMatrix B Y e * pauliBasisMatrix B X e - pauliBasisMatrix B F e * pauliBasisMatrix B G e
    E (mixedGYNormalDefect B j a b) ≤
      32 * E (mixedGXDefect B a b) + 1536 * E C + 480205824 * δ + 67045776 * η := by
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let e := coordinateMask j
  let C := pauliBasisMatrix B Y e * pauliBasisMatrix B X e - pauliBasisMatrix B F e * pauliBasisMatrix B G e
  let c := overlapMask a b
  let d := remainderMask a b
  let Δ := pauliPhaseOperator B j
  let Ga := pauliBasisMatrix B G a
  let Xb := pauliBasisMatrix B X b
  let Yb := pauliBasisMatrix B Y b
  let Zb := pauliBasisMatrix B Z b
  let Zc := pauliBasisMatrix B Z c
  let Zd := pauliBasisMatrix B Z d
  let Pb := maskPhase B j b
  let Pc := maskPhase B j c
  let Pd := maskPhase B j d
  let s := answerSign (dotBits a b)
  let R := mixedGXNormalDefect B j a b
  let U := Ga * (Yb - Pb * Xb * Zb)
  let V := (Ga * Pb - Pb * Ga) * Xb * Zb
  let W := Pb * (R * Zb)
  let T := (s • (Pb * Pc) - Pd) * (Xb * (Ga * Zd))
  have hEq : mixedGYNormalDefect B j a b = U + V + (W + T) := by
    have hZ : Zc * Zb = Zd := by
      dsimp only [Zc, Zb, Zd]
      rw [pauliBasisMatrix_xor, overlap_mask_xor]
    change Ga * Yb - Pd * Xb * Ga * Zd = _
    simp only [U, V, W, T, R, mixedGXNormalDefect, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [show pauliBasisMatrix B Z (overlapMask a b) * Zb = Zd from hZ]
    dsimp only [Ga, Xb, Pc, s, c]
    abel
  have hU : E U ≤ 169888 * δ + 23712 * η := by
    change sourceQuestionError S κ L first prep q (Ga * (Yb - Pb * Xb * Zb)) ≤ _
    rw [sourceQuestionError_left_iso S κ L first prep q _ _ (pauliBasisMatrix_isometry B G a),
      ← neg_sub (Pb * Xb * Zb) Yb, sourceQuestionError_neg]
    have hY := compiledPauliMatrix_yWord_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      (hHide.mono ((phaseGateBudget_le_transfer B).trans (phaseTransferGateBudget_le_mixedNormal B)))
      wire hOut q hFit j b
    rw [compiledPauliMatrix_yWord] at hY
    simpa only [Pb, maskPhase_expand, Matrix.smul_mul, Yb, Xb, Zb] using hY
  have hV : E V ≤ 384 * E C + 35318368 * δ + 4931044 * η := by
    dsimp only [V, Pb]
    rw [maskPhase_expand]
    by_cases ho : dotBits b b
    · let F := Ga * Δ - Δ * Ga
      simp only [ho, if_true, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
      change sourceQuestionError S κ L first prep q (answerSign (productSign b) • (F * Xb * Zb)) ≤ _
      rw [sourceQuestionError_sign]
      have hF : E F ≤ 96 * E C + 8829568 * δ + 1232752 * η :=
        phaseMask_commutation_other_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
          (hHide.mono (phaseTransferGateBudget_le_mixedNormal B)) wire hOut q hFit e a 2
      have h := largeParity_product_suffix_of_score S κ L bits first B prep decode ε η hChsh hScore
        (mixedNormalGateBudget B) hHide wire hOut q hFit
        ([(G, a)] ++ anchorFactors j) (anchorFactors j ++ [(G, a)]) false
        [(false, 0, b), (false, 2, b)] (by
          change 12 * parityFactorBudget B + 6 ≤ 16 * parityFactorBudget B + 6
          omega)
      have hSw : E (F * Xb * Zb) ≤ 4 * E F + 96 * δ + 36 * η := by
        dsimp only at h
        simp only [largeParityProduct_append, product_anchorFactors, largeParityProduct, Matrix.mul_one,
          List.map_cons, List.map_nil, show TestedParity.factor (false, 0, b) = (X, b) from rfl,
          show TestedParity.factor (false, 2, b) = (Z, b) from rfl,
          show answerSign false = 1 from rfl, one_smul, List.length_cons, List.length_nil] at h
        change E (F * (Xb * Zb)) ≤ (2 : ℝ)^2 * E F + ((2 : ℝ)^2 - 1) * (32 * δ + 12 * η) at h
        norm_num at h
        rw [Matrix.mul_assoc]
        linarith only [h]
      change E (F * Xb * Zb) ≤ _
      linarith
    · simp only [Bool.not_eq_true] at ho
      simp only [ho, Bool.false_eq_true, if_false, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, sub_self, Matrix.zero_mul]
      change E 0 ≤ _
      have hZero : E 0 = 0 := by simp [E, sourceQuestionError, bornWeight]
      have hC : 0 ≤ E C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hδ : 0 ≤ δ := by dsimp [δ, sourceLocalLoss]; positivity
      rw [hZero]
      positivity
  have hW : E W ≤ 8 * E (mixedGXDefect B a b) + 79130656 * δ + 11048460 * η := by
    change sourceQuestionError S κ L first prep q (Pb * (R * Zb)) ≤ _
    rw [sourceQuestionError_left_iso S κ L first prep q _ _ (pauliPhasePower_isometry B j _)]
    have hR : E R ≤ 4 * E (mixedGXDefect B a b) + 39565312 * δ + 5524224 * η :=
      mixedGXNormal_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore hHide
        wire hOut q hFit j a b
    have h := largeParity_product_suffix_of_score S κ L bits first B prep decode ε η hChsh hScore
      (mixedNormalGateBudget B) hHide wire hOut q hFit [(G, a), (X, b)]
      (maskPhaseFactors j c ++ [(X, b), (G, a), (Z, c)]) (xor (dotBits a b) (productSign c)) [(false, 2, b)] (by
        have hlen := Nat.mul_le_mul_right (parityFactorBudget B) (maskPhaseFactors_length j c)
        unfold mixedNormalGateBudget
        simp only [List.length_cons, List.length_nil, List.length_append, Nat.add_mul]
        omega)
    have hPart : answerSign (xor (dotBits a b) (productSign c)) •
        largeParityProduct B (maskPhaseFactors j c ++ [(X, b), (G, a), (Z, c)]) =
        s • (Pc * Xb * Ga * Zc) := by
      rw [answerSign_xor, ← smul_smul, largeParityProduct_append, ← Matrix.smul_mul, product_maskPhaseFactors]
      simp only [largeParityProduct, Matrix.mul_one, Matrix.mul_assoc, s, Pc, Xb, Ga, Zc]
    dsimp only at h
    rw [hPart] at h
    simp only [List.map_cons, List.map_nil, show TestedParity.factor (false, 2, b) = (Z, b) from rfl,
      largeParityProduct, Matrix.mul_one, List.length_cons, List.length_nil] at h
    change E (R * Zb) ≤ (2 : ℝ)^1 * E R + ((2 : ℝ)^1 - 1) * (32 * δ + 12 * η) at h
    norm_num at h
    change E (R * Zb) ≤ _
    linarith
  have hT : E T ≤ 5432544 * δ + 758228 * η := by
    have hExact : s • pauliPhasePower B j ((hammingWeight b : ZMod 4) + (hammingWeight c : ZMod 4)) = Pd :=
      maskPhase_remainder_add_even B j a b
    have h := pauliPhasePower_mul_suffix_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      (mixedNormalGateBudget B) hHide wire hOut q hFit j (hammingWeight b) (hammingWeight c)
      [(false, 0, b), (true, 2, a), (false, 2, d)] (by
        change 12 * parityFactorBudget B + 6 ≤ 16 * parityFactorBudget B + 6
        omega)
    dsimp only at h
    simp only [List.map_cons, List.map_nil, show TestedParity.factor (false, 0, b) = (X, b) from rfl,
      show TestedParity.factor (true, 2, a) = (G, a) from rfl,
      show TestedParity.factor (false, 2, d) = (Z, d) from rfl,
      largeParityProduct, Matrix.mul_one, List.length_cons, List.length_nil] at h
    let Pbc := pauliPhasePower B j ((hammingWeight b : ZMod 4) + (hammingWeight c : ZMod 4))
    change E ((Pb * Pc - Pbc) * (Xb * (Ga * Zd))) ≤
      (2 : ℝ)^3 * (679040 * δ + 94768 * η) + ((2 : ℝ)^3 - 1) * (32 * δ + 12 * η) at h
    change sourceQuestionError S κ L first prep q ((s • (Pb * Pc) - Pd) * (Xb * (Ga * Zd))) ≤ _
    rw [← hExact, ← smul_sub, Matrix.smul_mul, sourceQuestionError_sign]
    change E ((Pb * Pc - Pbc) * (Xb * (Ga * Zd))) ≤ _
    norm_num at h
    linarith
  have hSum : E (U + V + (W + T)) ≤ 4 * (E U + E V + E W + E T) :=
    sourceQuestionError_add_four_le S κ L first prep q U V W T
  change E (mixedGYNormalDefect B j a b) ≤
    32 * E (mixedGXDefect B a b) + 1536 * E C + 480205824 * δ + 67045776 * η
  rw [hEq]
  linarith

end QSampVerif.HNTest
