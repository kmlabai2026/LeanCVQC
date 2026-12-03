import Theorems.Lem_QSampVerif_HNEvenProductSoundness
import Theorems.Lem_QSampVerif_HNPhaseSoundness
import Theorems.Lem_QSampVerif_HNPauliGenerators

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- Flip just the distinguished coordinate in the parity mask. -/
def flipCoordinate {k : ℕ} (a : Qubits k) (j : Fin k) : Qubits k :=
  fun i => xor (a i) (coordinateMask j i)

theorem dotBits_coordinate_left {k : ℕ} (a : Qubits k) (j : Fin k) :
    dotBits (coordinateMask j) a = a j := by
  unfold dotBits
  rw [Finset.sum_eq_single j]
  · simp [coordinateMask]
  · intro i _ hi
    change (coordinateMask j i && a i) = false
    simp [coordinateMask, hi]
  · simp

theorem flipCoordinate_self {k : ℕ} (a : Qubits k) (j : Fin k) :
    flipCoordinate a j j = !(a j) := by
  cases h : a j <;> simp [flipCoordinate, coordinateMask, h]

theorem hammingWeight_flipCoordinate {k : ℕ} (a : Qubits k) (j : Fin k) :
    hammingWeight (flipCoordinate a j) + (a j).toNat =
      hammingWeight a + (!(a j)).toNat := by
  have hSum (u : Qubits k) : hammingWeight u = ∑ i : Fin k, (u i).toNat := by
    calc
      _ = ∑ i : Fin k, if u i = true then (1 : ℕ) else 0 := (Finset.sum_boole _ _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        cases u i <;> rfl
  rw [hSum, hSum,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ j), flipCoordinate_self]
  have hSame : ∑ i ∈ (Finset.univ : Finset (Fin k)).erase j, (flipCoordinate a j i).toNat =
      ∑ i ∈ (Finset.univ : Finset (Fin k)).erase j, (a i).toNat := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [flipCoordinate, coordinateMask, (Finset.mem_erase.mp hi).1]
  rw [hSame]
  omega

theorem flipCoordinate_even_of_odd {k : ℕ} (a : Qubits k) (j : Fin k)
    (hOdd : dotBits a a = true) :
    dotBits (flipCoordinate a j) (flipCoordinate a j) = false := by
  have h := hammingWeight_flipCoordinate a j
  have ha := dotBits_self_toNat a
  have hb := dotBits_self_toNat (flipCoordinate a j)
  rw [hOdd] at ha
  cases hj : a j <;> cases hb' : dotBits (flipCoordinate a j) (flipCoordinate a j) <;>
    simp only [hj, hb', Bool.toNat_false, Bool.toNat_true, Bool.not_true, Bool.not_false] at * <;> omega

/-- The half-weight sign of an odd mask changes by exactly the signed
Z/X interchange with the fixed anchor coordinate. -/
theorem productSign_flipCoordinate_of_odd (a : Qubits 9) (j : Fin 9) (hOdd : dotBits a a = true) :
    productSign (flipCoordinate a j) =
      xor (productSign a) (dotBits (coordinateMask j) (flipCoordinate a j)) := by
  rw [dotBits_coordinate_left, flipCoordinate_self]
  unfold productSign
  have h := hammingWeight_flipCoordinate a j
  have hh := dotBits_self_toNat a
  rw [hOdd] at hh
  simp only [Bool.toNat_true] at hh
  cases hj : a j
  · simp only [hj, Bool.not_false, Bool.toNat_false, Bool.toNat_true, add_zero] at h
    have hDiv : hammingWeight (flipCoordinate a j) / 2 = hammingWeight a / 2 + 1 := by omega
    rw [hDiv]
    by_cases hp : (hammingWeight a / 2) % 2 = 1
    · have hn : (hammingWeight a / 2 + 1) % 2 = 0 := by omega
      simp [hp, hn]
    · have hn : (hammingWeight a / 2 + 1) % 2 = 1 := by omega
      simp [hp, hn]
  · simp only [hj, Bool.not_true, Bool.toNat_false, Bool.toNat_true, add_zero] at h
    have hDiv : hammingWeight (flipCoordinate a j) / 2 = hammingWeight a / 2 := by omega
    simp [hDiv]

theorem pauliBasisMatrix_anchor_flip {n k : ℕ} (B : RoundStep n) (W : Axis)
    (a : Qubits k) (j : Fin k) :
    pauliBasisMatrix B W (coordinateMask j) * pauliBasisMatrix B W a =
      pauliBasisMatrix B W (flipCoordinate a j) := by
  rw [pauliBasisMatrix_xor]
  congr 1
  funext i
  exact Bool.xor_comm _ _

/-- The exact two-term odd Y telescoping identity on the actual full-report
matrices. Its signed interchange defect has a right-hand Z parity insertion. -/
theorem oddY_normalForm_expansion {n : ℕ} (B : RoundStep n) (j : Fin 9) (a : Qubits 9)
    (hOdd : dotBits a a = true) :
    let e := coordinateMask j
    let b := flipCoordinate a j
    let x := pauliBasisMatrix (k := 9) B X
    let y := pauliBasisMatrix (k := 9) B Y
    let z := pauliBasisMatrix (k := 9) B Z
    let s := answerSign (productSign a)
    let t := answerSign (productSign b)
    let c := answerSign (dotBits e b)
    s • (pauliPhaseOperator B j * x a * z a) - y a =
      y e * (s • ((z e * x b - c • (x b * z e)) * z a) + t • (x b * z b - t • y b)) := by
  dsimp only
  have hs : answerSign (productSign (flipCoordinate a j)) =
      answerSign (productSign a) * answerSign (dotBits (coordinateMask j) (flipCoordinate a j)) := by
    rw [productSign_flipCoordinate_of_odd a j hOdd, answerSign_xor]
  have ht : answerSign (productSign (flipCoordinate a j)) *
      answerSign (productSign (flipCoordinate a j)) = 1 := by
    cases productSign (flipCoordinate a j) <;> simp [answerSign]
  have hy : pauliBasisMatrix B Y a =
      pauliBasisMatrix B Y (coordinateMask j) * pauliBasisMatrix B Y (flipCoordinate a j) := by
    rw [pauliBasisMatrix_anchor_flip]
    congr 1
    funext i
    unfold flipCoordinate
    cases a i <;> cases coordinateMask j i <;> rfl
  conv_lhs => rw [pauliPhaseOperator, hy]
  simp only [Matrix.mul_assoc, pauliBasisMatrix_anchor_flip, Matrix.sub_mul, Matrix.mul_add,
    Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, ← hs, ht, one_smul]
  abel

/-- Right insertion of any tested large parity in a signed comparison of
two products of large parities, using the actual native words. -/
theorem largeParity_product_insert_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (phaseGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (U V : Axis) (a b c : Qubits 9) (sign group : Bool) (i : Fin 3) :
    let W := sourceAxes group i
    let u := pauliBasisMatrix B U a
    let v := pauliBasisMatrix B V b
    let d := u * v - answerSign sign • (v * u)
    let E := sourceQuestionError S κ L first prep q
    E (d * pauliBasisMatrix B W c) ≤ 2 * E d + 32 * sourceLocalLoss bits ε η + 12 * η := by
  let W := sourceAxes group i
  let ℓ := Question.frameWidth 9
  let ψ := runLayered prep (zeroState n)
  let δ := sourceLocalLoss bits ε η
  let u := pauliBasisWord B U a
  let v := pauliBasisWord B V b
  let w := pauliBasisWord B W c
  let p := v ++ u
  let r := u ++ v ++ if sign then nativeNegation wire else []
  let D := pauliBasisMatrix B U a * pauliBasisMatrix B V b -
    answerSign sign • (pauliBasisMatrix B V b * pauliBasisMatrix B U a)
  let Q : Question 9 := .basis (.pure W)
  let T := wrapConsistency (smallLarge (.pure W) c) true true
  have hApp (t₁ t₂ : Layered n) (x : QState n) :
      runLayered (t₁ ++ t₂) x = runLayered t₂ (runLayered t₁ x) :=
    List.foldl_append
  have hDiff (x : QState n) : runLayered p x - runLayered r x = D *ᵥ x := by
    simp only [p, r, D, u, v, hApp, pauliBasisWord_run, Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec]
    cases sign
    · simp [answerSign, runLayered]
    · simp [answerSign, nativeNegation_run]
  have hAppN (t₁ t₂ : Layered n) : numInstr (t₁ ++ t₂) = numInstr t₁ + numInstr t₂ := by simp [numInstr]
  have hu : numInstr u ≤ 8 * (n + numInstr B.circ) + 2 * B.outW.length := pauliBasisWord_numInstr_le _ _ _
  have hv : numInstr v ≤ 8 * (n + numInstr B.circ) + 2 * B.outW.length := pauliBasisWord_numInstr_le _ _ _
  have hw : numInstr w ≤ 8 * (n + numInstr B.circ) + 2 * B.outW.length := pauliBasisWord_numInstr_le _ _ _
  have hSize : numInstr p + numInstr r + 2 * numInstr w ≤ phaseGateBudget B := by
    have hn : numInstr (if sign then nativeNegation wire else []) ≤ 6 := by
      cases sign <;> simp [numInstr, nativeNegation]
    simp only [p, r, hAppN, phaseGateBudget]
    omega
  have hLoss : bornWeight ψ - (T.questionSet ℓ decode).testScore S κ L first B ψ ≤ δ := by
    apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
    obtain ⟨coins, hItem, hTrial⟩ :=
      sourceTrial_smallLarge (sampleSourceCoins 0 (fun j => j.elim0)) group i c true true
    exact ⟨coins, by rw [hItem]; decide, hTrial⟩
  let expected (record : CompiledCHSHRecord S κ L ℓ first.outW.length) :=
    dotBits (fun j => (decodedLabel S κ L ℓ record (Q.fixedCode ℓ) decode).getD j.val false) c
  have hm := (pureParity_marginal_loss S κ L first B prep decode W c hOut).trans hLoss
  exact sourceQuestionError_native_switching S κ L first B prep p r D hDiff
    q Q hFit (by change 0 ≤ 3; decide) Q.code (reportMask c) (phaseGateBudget B) δ η expected hm hSize hHide

/-- Lemma 4.17 for an odd-weight mask on any framed first question. The
constant is uniform in the mask and in the anchor coordinate. -/
theorem oddY_normalForm_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (phaseGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (a : Qubits 9) (hOdd : dotBits a a = true) :
    sourceQuestionError S κ L first prep q
      (answerSign (productSign a) • (pauliPhaseOperator B j * pauliBasisMatrix B X a * pauliBasisMatrix B Z a)
        - pauliBasisMatrix B Y a) ≤ 169888 * sourceLocalLoss bits ε η + 23712 * η := by
  let e := coordinateMask j
  let b := flipCoordinate a j
  let x := pauliBasisMatrix (k := 9) B X
  let y := pauliBasisMatrix (k := 9) B Y
  let z := pauliBasisMatrix (k := 9) B Z
  let E := sourceQuestionError S κ L first prep q
  let δ := sourceLocalLoss bits ε η
  let D := z e * x b - answerSign (dotBits e b) • (x b * z e)
  let V := x b * z b - answerSign (productSign b) • y b
  have hBudget : largeParityGateBudget B ≤ phaseGateBudget B := by
    unfold largeParityGateBudget magicSquareGateBudget phaseGateBudget
    omega
  have hD : E D ≤ 42432 * δ + 5920 * η :=
    largeParity_relation_error S κ L bits first B prep decode ε η hη hChsh hScore
      (hHide.mono hBudget) wire hOut q hFit false 2 0 (by decide) e b
  have hV : E V ≤ 48 * δ + 4 * η :=
    evenProduct_error_of_score S κ L bits first B prep decode ε η hChsh hScore
      (hHide.mono hBudget) wire hOut q hFit false b (flipCoordinate_even_of_odd a j hOdd)
  have hIns : E (D * z a) ≤ 2 * E D + 32 * δ + 12 * η :=
    largeParity_product_insert_of_score S κ L bits first B prep decode ε η hChsh hScore
      hHide wire hOut q hFit Z X e b a (dotBits e b) false 2
  have hAdd := sourceQuestionError_add_le S κ L first prep q
    (answerSign (productSign a) • (D * z a)) (answerSign (productSign b) • V)
  dsimp only at hAdd
  rw [sourceQuestionError_sign, sourceQuestionError_sign] at hAdd
  rw [oddY_normalForm_expansion B j a hOdd,
    sourceQuestionError_left_iso S κ L first prep q _ _ (pauliBasisMatrix_isometry B Y e)]
  change E (answerSign (productSign a) • (D * z a) + answerSign (productSign b) • V) ≤ _
  change E (answerSign (productSign a) • (D * z a) + answerSign (productSign b) • V) ≤
    2 * E (D * z a) + 2 * E V at hAdd
  linarith

/-- The normal form of the product of the Y generators on the selected
coordinates is `ω^|a| X(a) Z(a)`. -/
def _root_.QSampVerif.ExtendedPauli.yWord {k : ℕ} (a : Qubits k) : ExtendedPauli k :=
  ⟨(hammingWeight a : ZMod 4), fun i => ⟨a i, false, a i⟩⟩

theorem weight_phase_bits (a : Qubits 9) :
    ((hammingWeight a : ZMod 4).val.testBit 0 = dotBits a a) ∧
    ((hammingWeight a : ZMod 4).val.testBit 1 = productSign a) := by
  have h (i : ℕ) (hi : i < 2) :
      (hammingWeight a : ZMod 4).val.testBit i = (hammingWeight a).testBit i := by
    rw [ZMod.val_natCast]
    change (hammingWeight a % 2 ^ 2).testBit i = (hammingWeight a).testBit i
    rw [Nat.testBit_mod_two_pow]
    simp [hi]
  rw [h 0 (by decide), h 1 (by decide), Nat.testBit_zero]
  constructor
  · have hd := dotBits_self_toNat a
    cases ha : dotBits a a <;> simp [ha] at hd ⊢
    · omega
    · omega
  · simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, productSign]
    cases h : (hammingWeight a / 2) % 2 == 1 <;> simp_all

theorem compiledPauliMatrix_yWord {n : ℕ} (B : RoundStep n) (j : Fin 9) (a : Qubits 9) :
    compiledPauliMatrix B j (ExtendedPauli.yWord a) =
      answerSign (productSign a) • ((if dotBits a a then pauliPhaseOperator B j else 1) *
        pauliBasisMatrix B X a * pauliBasisMatrix B Z a) := by
  obtain ⟨hLow, hHigh⟩ := weight_phase_bits a
  simp only [compiledPauliMatrix, pauliPhasePower, pauliNormalMatrix, ExtendedPauli.yWord, hLow, hHigh,
    pauliBasisMatrix_zero, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_assoc]

/-- Lemma 4.17 for every individual mask, including the literal even-product
case. The bound is independent of the framed first question. -/
theorem compiledPauliMatrix_yWord_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (phaseGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (a : Qubits 9) :
    sourceQuestionError S κ L first prep q
      (compiledPauliMatrix B j (ExtendedPauli.yWord a) - pauliBasisMatrix B Y a) ≤
      169888 * sourceLocalLoss bits ε η + 23712 * η := by
  rw [compiledPauliMatrix_yWord]
  cases h : dotBits a a
  · let D := pauliBasisMatrix B X a * pauliBasisMatrix B Z a - answerSign (productSign a) • pauliBasisMatrix B Y a
    have hBudget : largeParityGateBudget B ≤ phaseGateBudget B := by
      unfold largeParityGateBudget magicSquareGateBudget phaseGateBudget
      omega
    have hD : sourceQuestionError S κ L first prep q D ≤ 48 * sourceLocalLoss bits ε η + 4 * η :=
      evenProduct_error_of_score S κ L bits first B prep decode ε η hChsh hScore
        (hHide.mono hBudget) wire hOut q hFit false a h
    have hEq : answerSign (productSign a) • (pauliBasisMatrix B X a * pauliBasisMatrix B Z a) -
        pauliBasisMatrix B Y a = answerSign (productSign a) • D := by
      dsimp only [D]
      rw [smul_sub, smul_smul]
      cases productSign a <;> simp [answerSign]
    simp only [Bool.false_eq_true, if_false, Matrix.one_mul, hEq, sourceQuestionError_sign]
    have hδ : 0 ≤ sourceLocalLoss bits ε η := by unfold sourceLocalLoss; positivity
    linarith
  · simpa only [h, if_true] using
      oddY_normalForm_error_of_score S κ L bits first B prep decode ε η hη hChsh hScore hHide wire hOut q hFit j a h

/-- The Y normal form estimate averaged over an arbitrary distribution on
masks, with the same uniform constants as the pointwise version. -/
theorem compiledPauliMatrix_yWord_average_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (phaseGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (μ : Qubits 9 → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hNorm : ∑ a, μ a = 1) :
    (∑ a, μ a * sourceQuestionError S κ L first prep q
      (compiledPauliMatrix B j (ExtendedPauli.yWord a) - pauliBasisMatrix B Y a)) ≤
      169888 * sourceLocalLoss bits ε η + 23712 * η := by
  calc
    _ ≤ ∑ a, μ a * (169888 * sourceLocalLoss bits ε η + 23712 * η) := by
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left (compiledPauliMatrix_yWord_error_of_score
        S κ L bits first B prep decode ε η hε hη hChsh hScore hHide wire hOut q hFit j a) (hμ a)
    _ = _ := by rw [← Finset.sum_mul, hNorm, one_mul]

end QSampVerif.HNTest
