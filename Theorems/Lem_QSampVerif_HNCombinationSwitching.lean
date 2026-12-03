import Theorems.Lem_QSampVerif_HNSourceCombinationHiding
import Theorems.Lem_QSampVerif_HNConjugationExpansion

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- Right insertion and removal use the same native combination experiment.
Each branch of the sum is a unitary circuit, so its norm bound follows from
the number of words in the experiment. -/
theorem sourceQuestionError_combination_switching {n k : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (words : Qubits k → Layered n) (D : Matrix (Qubits n) (Qubits n) ℂ)
    (hD : ∀ z, (∑ j, runLayered (words j) z) = D *ᵥ z)
    (q qMatch : Question 9) (hFit : q.jointSize ≤ 3) (hMatchFit : qMatch.jointSize ≤ 3)
    (msg : Str) (mask : List (Fin B.outW.length)) (gateCap : ℕ) (ε η : ℝ)
    (expected : CompiledCHSHRecord S κ L (Question.frameWidth 9) first.outW.length → Bool)
    (hDefect :
      let ℓ := Question.frameWidth 9
      let read := parityReport (mask.map Fin.val)
      (∑ r, bornWeight ((1 - B.responseEffect msg (fun z => decide (read z = expected r))) *ᵥ
        compiledCHSHFirstState S κ L ℓ first (qMatch.fixedCode ℓ) (runLayered prep (zeroState n)) r)) ≤ ε)
    (hSize : ∀ j, numInstr (B.nativeParityReflection msg mask) + numInstr (words j) ≤ gateCap)
    (hHide : SourceCombinationHiding S κ L first prep k gateCap η) :
    let U := B.responseSign msg (parityReport (mask.map Fin.val))
    let loss := ((2 : ℝ) ^ k)^2 * (8 * ε + 3 * η)
    sourceQuestionError S κ L first prep q (D * U) ≤ 2 * sourceQuestionError S κ L first prep q D + loss ∧
    sourceQuestionError S κ L first prep q D ≤ 2 * sourceQuestionError S κ L first prep q (D * U) + loss := by
  dsimp only
  let ℓ := Question.frameWidth 9
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let φ := compiledCHSHFirstState S κ L ℓ first (qMatch.fixedCode ℓ) (runLayered prep (zeroState n))
  let read := parityReport (mask.map Fin.val)
  let U := B.responseSign msg read
  let lift := B.nativeParityReflection msg mask
  let W : Qubits k → Layered n := fun j => lift ++ words j
  let M : ℝ := ((2 : ℝ) ^ k)^2
  have hNorm (z : QState n) : bornWeight (D.mulVecLin z) ≤ M * bornWeight z := by
    change bornWeight (D *ᵥ z) ≤ _
    rw [← hD]
    have h := bornWeight_sum_le_card fun j => runLayered (words j) z
    change _ ≤ (Fintype.card (Qubits k) : ℝ) * ∑ j, bornWeight (runLayered (words j) z) at h
    have hEach (j : Qubits k) : bornWeight (runLayered (words j) z) = bornWeight z :=
      runLayered_preserves_born_weight _ _
    simp only [hEach, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h
    simpa only [M, pow_two, mul_assoc] using h
  have hStep (j : Qubits k) (z : QState n) : runLayered (W j) z = runLayered (words j) (U *ᵥ z) := by
    change runLayered (lift ++ words j) z = _
    rw [show runLayered (lift ++ words j) z = runLayered (words j) (runLayered lift z) from List.foldl_append,
      show runLayered lift z = U *ᵥ z from B.nativeParityReflection_run _ _ _]
  have hW (z : QState n) : (∑ j, runLayered (W j) z) = (D * U) *ᵥ z := by
    simp only [hStep, hD, Matrix.mulVec_mulVec]
  have hSizeW (j : Qubits k) : numInstr (W j) ≤ gateCap := by simpa [W, lift, numInstr] using hSize j
  let pair : Bool → Question 9 := fun b => if b then qMatch else q
  have hPair (b : Bool) : (pair b).jointSize ≤ 3 := by cases b <;> assumption
  have hPlain := sourceError_combination_hiding S κ L first prep words gateCap D hD pair hPair η
    (fun j => (Nat.le_add_left _ _).trans (hSize j)) hHide
  have hMoved := sourceError_combination_hiding S κ L first prep W gateCap (D * U) hW pair hPair η hSizeW hHide
  let E (p : Question 9) := sourceQuestionError S κ L first prep p
  change |E q D - E qMatch D| ≤ M * η at hPlain
  change |E q (D * U) - E qMatch (D * U)| ≤ M * η at hMoved
  let defect (r : R) := bornWeight ((1 - B.responseEffect msg (fun z => decide (read z = expected r))) *ᵥ φ r)
  have hLocal (r : R) := switching_branch D.mulVecLin (fun z => U *ᵥ z) (φ r) (expected r) M hNorm
  have hMove (r : R) : bornWeight ((D * U) *ᵥ φ r) ≤ 2 * bornWeight (D *ᵥ φ r) + 8 * M * defect r := by
    have h := (hLocal r).1
    change bornWeight (D *ᵥ (U *ᵥ φ r)) ≤ 2 * bornWeight (D *ᵥ φ r) + 2 * M *
      bornWeight (U *ᵥ φ r - answerSign (expected r) • φ r) at h
    rw [Matrix.mulVec_mulVec, show bornWeight (U *ᵥ φ r - answerSign (expected r) • φ r) = 4 * defect r from
      B.responseSign_bit_branch_defect msg (expected r) read (φ r)] at h
    linarith only [h]
  have hStay (r : R) : bornWeight (D *ᵥ φ r) ≤ 2 * bornWeight ((D * U) *ᵥ φ r) + 8 * M * defect r := by
    have h := (hLocal r).2
    change bornWeight (D *ᵥ φ r) ≤ 2 * bornWeight (D *ᵥ (U *ᵥ φ r)) + 2 * M *
      bornWeight (U *ᵥ φ r - answerSign (expected r) • φ r) at h
    rw [Matrix.mulVec_mulVec, show bornWeight (U *ᵥ φ r - answerSign (expected r) • φ r) = 4 * defect r from
      B.responseSign_bit_branch_defect msg (expected r) read (φ r)] at h
    linarith only [h]
  have hm := Finset.sum_le_sum (s := Finset.univ (α := R)) fun r _ => hMove r
  have hs := Finset.sum_le_sum (s := Finset.univ (α := R)) fun r _ => hStay r
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hm hs
  change E qMatch (D * U) ≤ 2 * E qMatch D + 8 * M * ∑ r, defect r at hm
  change E qMatch D ≤ 2 * E qMatch (D * U) + 8 * M * ∑ r, defect r at hs
  have hMiss : (∑ r, defect r) ≤ ε := hDefect
  have hFact := mul_le_mul_of_nonneg_left hMiss (by positivity : 0 ≤ 8 * M)
  obtain ⟨hp₀, hp₁⟩ := abs_le.mp hPlain
  obtain ⟨hu₀, hu₁⟩ := abs_le.mp hMoved
  change E q (D * U) ≤ 2 * E q D + M * (8 * ε + 3 * η) ∧
    E q D ≤ 2 * E q (D * U) + M * (8 * ε + 3 * η)
  constructor <;> linarith only [hm, hs, hp₀, hp₁, hu₀, hu₁, hFact]

end QSampVerif.HNTest
