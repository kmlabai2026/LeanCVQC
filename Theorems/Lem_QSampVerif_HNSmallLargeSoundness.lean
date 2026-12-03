import Theorems.Lem_QSampVerif_HNSmallParitySoundness
import Theorems.Lem_QSampVerif_HNCompiledPauliWord

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def sourceParityGateBudget {n : ℕ} (B : RoundStep n) : ℕ :=
  magicSquareGateBudget B + 2 * B.outW.length

theorem SourceDifferenceHiding.mono {n : ℕ} {S : QFHEScheme} {κ L : ℕ} {first : RoundStep n}
    {prep : Layered n} {a b : ℕ} {η : ℝ} (h : SourceDifferenceHiding S κ L first prep b η)
    (hle : a ≤ b) : SourceDifferenceHiding S κ L first prep a η :=
  fun q hFit u v hu => h q hFit u v (hu.trans hle)

theorem smallLarge_report_check (basis : Basis 9) (a : Qubits 9) (lab raw : Str)
    (h : (smallLarge basis a).acceptsReport lab raw = true) :
    dotBits (fun i => raw.getD i.val false) a = reportBit lab := by
  unfold Trial.acceptsReport at h
  rw [Trial.accepts, Bool.and_eq_true] at h
  have hp := (beq_iff_eq.mp h.2).symm
  change dotBits (fun i : Fin 9 => (raw.take 9).getD i.val false) a = (lab.take 1).getD 0 false at hp
  rw [show (fun i : Fin 9 => (raw.take 9).getD i.val false) = (fun i => raw.getD i.val false) from
    funext (fun i => reportPrefix_getD raw i.val 9 i.isLt)] at hp
  rwa [reportPrefix_getD lab 0 1 (by decide)] at hp

private theorem smallLarge_self_report_check (W : Axis) (a : Qubits 9) (lab raw : Str)
    (h : (wrapConsistency (smallLarge (.pure W) a) true false).acceptsReport lab raw = true) :
    reportBit raw = reportBit lab := by
  unfold Trial.acceptsReport at h
  rw [wrapConsistency_check, Bool.and_eq_true] at h
  have hp : raw.take 1 = lab.take 1 := (beq_iff_eq.mp h.2).symm
  have hh := congrArg reportBit hp
  unfold reportBit at hh ⊢
  rwa [reportPrefix_getD raw 0 1 (by decide), reportPrefix_getD lab 0 1 (by decide)] at hh

/-- The small/large consistency leaf and its first marginal compare the
actual one-bit and nine-bit source observables under every hidden question. -/
theorem smallLarge_error_of_hiding {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3) (W : Axis) (a : Qubits 9)
    (hLoss : ∀ consistent : Bool, let T := wrapConsistency (smallLarge (.pure W) a) consistent false
      let ψ := runLayered prep (zeroState n)
      bornWeight ψ - (T.questionSet (Question.frameWidth 9) decode).testScore S κ L first B ψ ≤ ε)
    (hHide : SourceDifferenceHiding S κ L first prep (sourceParityGateBudget B) η) :
    let U := smallAnswerMatrix B (.small (.small (.parity (.pure W, a))))
    let V := pauliBasisMatrix B W a
    sourceQuestionError S κ L first prep q (U - V) ≤ 16 * ε + 4 * η := by
  let T := smallLarge (.pure W) a
  let C := wrapConsistency T true false
  let ℓ := Question.frameWidth 9
  let c := T.first
  let msg := c.fixedCode ℓ
  let ψ := runLayered prep (zeroState n)
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let φ : R → QState n := compiledCHSHFirstState S κ L ℓ first msg ψ
  let read := parityReport ((reportMask (w := B.outW.length) a).map Fin.val)
  let expected (r : R) := reportBit (decodedLabel S κ L ℓ r msg decode)
  let U := smallAnswerMatrix B c
  let V := pauliBasisMatrix B W a
  let misses (q' : Question 9) (pred : Str → Bool) (r : R) :=
    bornWeight ((1 - B.responseEffect q'.code (fun z => decide (pred z = expected r))) *ᵥ φ r)
  have hc : c.jointSize ≤ 3 := by change 0 ≤ 3; decide
  have hLen : msg.length = ℓ := sourceQuestion_frame_length c hc
  have hMissU : (∑ r, misses c reportBit r) ≤ ε := by
    have h := fixedTrial_mismatch_defect_le C S κ L ℓ first B ψ decode
      (fun u v => decide (reportBit v = reportBit u))
      (fun u v h => decide_eq_true (smallLarge_self_report_check W a u v h))
    change (∑ r : CompiledCHSHRecord S κ L msg.length first.outW.length,
      bornWeight ((1 - B.responseEffect c.code (fun v =>
        decide (reportBit v = reportBit (decodedLabel S κ L msg.length r msg decode)))) *ᵥ
        compiledCHSHFirstState S κ L msg.length first msg ψ r)) ≤ _ at h
    rw [hLen] at h
    exact h.trans (hLoss true)
  have hMissV : (∑ r, misses T.second read r) ≤ ε := by
    have h := fixedTrial_mismatch_defect_le T S κ L ℓ first B ψ decode
      (fun u v => decide (read v = reportBit u))
      (fun u v h => decide_eq_true ((reportMask_parity_eq_dot a v hOut).trans (smallLarge_report_check (.pure W) a u v h)))
    change (∑ r : CompiledCHSHRecord S κ L msg.length first.outW.length,
      bornWeight ((1 - B.responseEffect T.second.code (fun v =>
        decide (read v = reportBit (decodedLabel S κ L msg.length r msg decode)))) *ᵥ
        compiledCHSHFirstState S κ L msg.length first msg ψ r)) ≤ _ at h
    rw [hLen] at h
    exact h.trans (hLoss false)
  have hLocal (r : R) : bornWeight ((U - V) *ᵥ φ r) ≤ 8 * (misses c reportBit r + misses T.second read r) := by
    let s := answerSign (expected r) • φ r
    have hU : bornWeight (U *ᵥ φ r - s) = 4 * misses c reportBit r := B.responseSign_bit_branch_defect _ _ _ _
    have hV : bornWeight (V *ᵥ φ r - s) = 4 * misses T.second read r := B.responseSign_bit_branch_defect _ _ _ _
    have h := bornWeight_sub_le (U *ᵥ φ r - s) (V *ᵥ φ r - s)
    rw [sub_sub_sub_cancel_right, ← Matrix.sub_mulVec, hU, hV] at h
    linarith
  have hMatch : sourceQuestionError S κ L first prep c (U - V) ≤ 16 * ε := by
    have h := Finset.sum_le_sum (s := Finset.univ (α := R)) fun r _ => hLocal r
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
    change (∑ r, bornWeight ((U - V) *ᵥ φ r)) ≤ _
    linarith
  have hPos : 0 < B.outW.length := by omega
  let u := smallAnswerWord B c hPos
  let v := pauliBasisWord B W a
  have hSizeU : numInstr u ≤ 8 * (n + numInstr B.circ) + 2 := smallAnswerWord_numInstr_le _ _ _
  have hSizeV : numInstr v ≤ 8 * (n + numInstr B.circ) + 2 * B.outW.length := pauliBasisWord_numInstr_le _ _ _
  have hSize : numInstr u + numInstr v ≤ sourceParityGateBudget B := by
    unfold sourceParityGateBudget magicSquareGateBudget
    omega
  let pair : Bool → Question 9 := fun j => if j then c else q
  have hp (j : Bool) : (pair j).jointSize ≤ 3 := by cases j <;> assumption
  have hSwitch := hHide pair hp u v hSize
  have hEq (q' : Question 9) : encryptedDifferenceMass S κ L ℓ first prep u v (q'.fixedCode ℓ) =
      sourceQuestionError S κ L first prep q' (U - V) := by
    have hu (z : QState n) : runLayered u z = U *ᵥ z := smallAnswerWord_run _ _ _ _
    have hv (z : QState n) : runLayered v z = V *ᵥ z := pauliBasisWord_run _ _ _ _
    simp only [framedDifferenceMass_eq, hu, hv, ← Matrix.sub_mulVec, sourceQuestionError]
    rfl
  change |encryptedDifferenceMass S κ L ℓ first prep u v (q.fixedCode ℓ) -
    encryptedDifferenceMass S κ L ℓ first prep u v (c.fixedCode ℓ)| ≤ 4 * η at hSwitch
  rw [hEq, hEq] at hSwitch
  change sourceQuestionError S κ L first prep q (U - V) ≤ _
  linarith [(abs_le.mp hSwitch).2]

end QSampVerif.HNTest
