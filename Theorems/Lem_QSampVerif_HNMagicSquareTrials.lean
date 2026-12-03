import Theorems.Lem_QSampVerif_CompiledMagicSquareAlgebra
import Theorems.Lem_QSampVerif_HNCompiledConsistencyLoss
import Theorems.Lem_QSampVerif_CompiledNativeSwitching

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

def magicLineParity (r : Str) : Bool :=
  xor (xor (r.getD 0 false) (r.getD 1 false)) (r.getD 2 false)

noncomputable def smallAnswerMatrix {n : ℕ} (B : RoundStep n) (q : Question 9) :
    Matrix (Qubits n) (Qubits n) ℂ := B.responseSign q.code reportBit

theorem smallAnswerMatrix_isometry {n : ℕ} (B : RoundStep n) (q : Question 9) :
    (smallAnswerMatrix B q)ᴴ * smallAnswerMatrix B q = 1 := by
  unfold smallAnswerMatrix
  rw [B.responseSign_hermitian, B.responseSign_square]

def smallAnswerWord {n : ℕ} (B : RoundStep n) (q : Question 9) (h : 0 < B.outW.length) : Layered n :=
  B.nativeParityReflection q.code [⟨0, h⟩]

theorem parityReport_head {w : ℕ} (h : 0 < w) :
    parityReport (([⟨0, h⟩] : List (Fin w)).map Fin.val) = reportBit := by
  funext r
  simp [parityReport, reportBit]

theorem smallAnswerWord_run {n : ℕ} (B : RoundStep n) (q : Question 9) (h : 0 < B.outW.length) (ψ : QState n) :
    runLayered (smallAnswerWord B q h) ψ = smallAnswerMatrix B q *ᵥ ψ := by
  rw [smallAnswerWord, B.nativeParityReflection_run, smallAnswerMatrix, parityReport_head]

theorem smallAnswerWord_numInstr_le {n : ℕ} (B : RoundStep n) (q : Question 9) (h : 0 < B.outW.length) :
    numInstr (smallAnswerWord B q h) ≤ 8 * (n + numInstr B.circ) + 2 :=
  B.nativeParityReflection_numInstr_le q.code [⟨0, h⟩]

def magicConstraintWords {n : ℕ} (B : RoundStep n) (Q : Fin 3 → Question 9) (e : Equiv.Perm (Fin 3))
    (d : Bool) (i : Fin n) (h : 0 < B.outW.length) : Layered n × Layered n :=
  (smallAnswerWord B (Q (e 1)) h ++ smallAnswerWord B (Q (e 0)) h,
    smallAnswerWord B (Q (e 2)) h ++ if d then nativeNegation i else [])

theorem magicConstraintWords_run {n : ℕ} (B : RoundStep n) (Q : Fin 3 → Question 9) (e : Equiv.Perm (Fin 3))
    (d : Bool) (i : Fin n) (h : 0 < B.outW.length) (ψ : QState n) :
    let u := magicConstraintWords B Q e d i h
    runLayered u.1 ψ - runLayered u.2 ψ =
      (smallAnswerMatrix B (Q (e 0)) * smallAnswerMatrix B (Q (e 1)) -
        answerSign d • smallAnswerMatrix B (Q (e 2))) *ᵥ ψ := by
  have hApp (a b : Layered n) (φ : QState n) : runLayered (a ++ b) φ = runLayered b (runLayered a φ) :=
    List.foldl_append
  simp only [magicConstraintWords, hApp, smallAnswerWord_run, Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec]
  cases d
  · simp [answerSign, runLayered]
  · simp [nativeNegation_run, answerSign]

theorem magicConstraintWords_numInstr_le {n : ℕ} (B : RoundStep n) (Q : Fin 3 → Question 9)
    (e : Equiv.Perm (Fin 3)) (d : Bool) (i : Fin n) (h : 0 < B.outW.length) :
    let u := magicConstraintWords B Q e d i h
    numInstr u.1 + numInstr u.2 ≤ 3 * (8 * (n + numInstr B.circ) + 2) + 6 := by
  have hApp (a b : Layered n) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  have h0 := smallAnswerWord_numInstr_le B (Q (e 0)) h
  have h1 := smallAnswerWord_numInstr_le B (Q (e 1)) h
  have h2 := smallAnswerWord_numInstr_le B (Q (e 2)) h
  have hd : numInstr (if d then nativeNegation i else []) ≤ 6 := by
    cases d <;> simp [nativeNegation, numInstr]
  simp only [magicConstraintWords, hApp]
  omega

private theorem constant_mismatch {n : ℕ} (B : RoundStep n) (m : Str) (agrees : Bool) (ψ : QState n) :
    bornWeight ((1 - B.responseEffect m (fun _ => agrees)) *ᵥ ψ) =
      if agrees then 0 else bornWeight ψ := by
  rw [B.responseConsistency_sq]
  cases agrees
  · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]
    rw [bornWeight_sum_project]
    exact (runLayered_preserves_born_weight _ _).trans (bornWeight_loadX _ _ _)
  · simp

private theorem magicLineParity_perm (e : Equiv.Perm (Fin 3)) (x : Fin 3 → Bool) :
    xor (xor (x (e 0)) (x (e 1))) (x (e 2)) = xor (xor (x 0) (x 1)) (x 2) := by decide +revert

theorem magicLine_cell_mismatch_le {n : ℕ} (S : QFHEScheme) (κ L width : ℕ)
    (first second : RoundStep n) (ψ : QState n) (a b : Small 9) (column : Bool) (line slot : Fin 3) (decode : RSPFirstDecoder) :
    let T := magicLineTrial a b column line
    let ℓ := ((T 0).first.fixedCode width).length
    (∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length,
      bornWeight ((1 - second.responseEffect (T slot).second.code (fun v =>
        decide (reportBit v = (decodedLabel S κ L ℓ r ((T 0).first.fixedCode width) decode).getD slot.val false))) *ᵥ
        fixedFirstState (T 0) S κ L width first ψ r)) ≤
      bornWeight ψ - ((T slot).questionSet width decode).testScore S κ L first second ψ := by
  let T := magicLineTrial a b column line
  let err (q : Question 9) : ℝ :=
    let ℓ := (q.fixedCode width).length
    ∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length,
      bornWeight ((1 - second.responseEffect (T slot).second.code
        (fun v => decide (reportBit v = (decodedLabel S κ L ℓ r (q.fixedCode width) decode).getD slot.val false))) *ᵥ
        compiledCHSHFirstState S κ L ℓ first (q.fixedCode width) ψ r)
  have h := fixedTrial_mismatch_defect_le (T slot) S κ L width first second ψ decode
    (fun u v => decide (reportBit v = u.getD slot.val false))
    (fun u v h => decide_eq_true (magicLineTrial_reportChecks a b column line slot u v h).1)
  change err (T slot).first ≤ _ at h
  rw [show (T slot).first = (T 0).first from magicLineTrial_first a b column line slot] at h
  exact h

/-- All three literal comparisons on one encrypted line bound the signed
word constraint in every order, with the original decrypted report weights. -/
theorem magicLine_constraint_le {n : ℕ} (S : QFHEScheme) (κ L width : ℕ)
    (first second : RoundStep n) (ψ : QState n) (a b : Small 9) (column : Bool) (line : Fin 3)
    (e : Equiv.Perm (Fin 3)) (decode : RSPFirstDecoder) :
    let T := magicLineTrial a b column line
    let d := column && (line == 2)
    let U (j : Fin 3) := smallAnswerMatrix second (T j).second
    let φ := fixedFirstState (T 0) S κ L width first ψ
    (∑ r, bornWeight ((U (e 0) * U (e 1) - answerSign d • U (e 2)) *ᵥ φ r)) ≤
      16 * (∑ j, (bornWeight ψ - ((T j).questionSet width decode).testScore S κ L first second ψ)) +
      4 * (bornWeight ψ - ((T 0).questionSet width decode).testScore S κ L first second ψ) := by
  let T := magicLineTrial a b column line
  let d := column && (line == 2)
  let U (j : Fin 3) := smallAnswerMatrix second (T j).second
  let ℓ := ((T 0).first.fixedCode width).length
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let φ : R → QState n := fixedFirstState (T 0) S κ L width first ψ
  let lab (r : R) : Str := decodedLabel S κ L ℓ r ((T 0).first.fixedCode width) decode
  let bit (r : R) (j : Fin 3) := (lab r).getD j.val false
  let miss (j : Fin 3) (r : R) := bornWeight ((1 - second.responseEffect (T j).second.code
    (fun out => decide (reportBit out = bit r j))) *ᵥ φ r)
  let loss (j : Fin 3) := bornWeight ψ - ((T j).questionSet width decode).testScore S κ L first second ψ
  let wrong (r : R) := if magicLineParity (lab r) = d then 0 else bornWeight (φ r)
  have hMiss (j : Fin 3) : (∑ r, miss j r) ≤ loss j :=
    magicLine_cell_mismatch_le S κ L width first second ψ a b column line j decode
  have hWrong : (∑ r, wrong r) ≤ loss 0 := by
    have h := fixedTrial_mismatch_defect_le (T 0) S κ L width first second ψ decode
      (fun u _ => decide (magicLineParity u = d))
      (fun u v h => decide_eq_true (magicLineTrial_reportChecks a b column line 0 u v h).2)
    simpa only [constant_mismatch, decide_eq_true_eq] using h
  have hIso (j : Fin 3) : (U j)ᴴ * U j = 1 := smallAnswerMatrix_isometry _ _
  have hEigen (j : Fin 3) (r : R) : bornWeight (U j *ᵥ φ r - answerSign (bit r j) • φ r) =
      4 * miss j r := second.responseSign_bit_branch_defect _ _ _ _
  have hLocal (r : R) :
      bornWeight ((U (e 0) * U (e 1) - answerSign d • U (e 2)) *ᵥ φ r) ≤
      16 * (∑ j, miss j r) + 4 * wrong r := by
    by_cases hr : magicLineParity (lab r) = d
    · have hp : xor (xor (bit r (e 0)) (bit r (e 1))) (bit r (e 2)) = d :=
        (magicLineParity_perm e (bit r)).trans hr
      have h := signedConstraint_branch (U (e 0)) (U (e 1)) (U (e 2)) (hIso (e 0)) _ _ _ _ hp (φ r)
      rw [hEigen, hEigen, hEigen] at h
      have hs : (∑ j, miss j r) = miss (e 0) r + miss (e 1) r + miss (e 2) r := by
        rw [← Equiv.sum_comp e (fun j => miss j r), Fin.sum_univ_three]
      simp only [wrong, hr, if_true, mul_zero, add_zero, hs]
      linarith
    · have h := bornWeight_sub_le ((U (e 0) * U (e 1)) *ᵥ φ r) ((answerSign d • U (e 2)) *ᵥ φ r)
      rw [← Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, bornWeight_isometry _ (hIso (e 0)),
        bornWeight_isometry _ (hIso (e 1)), Matrix.smul_mulVec, bornWeight_answerSign,
        bornWeight_isometry _ (hIso (e 2))] at h
      have hNonneg : 0 ≤ ∑ j, miss j r := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      simp only [wrong, hr, if_false]
      linarith
  calc
    _ ≤ ∑ r, (16 * (∑ j, miss j r) + 4 * wrong r) := Finset.sum_le_sum fun r _ => hLocal r
    _ = 16 * (∑ j, ∑ r, miss j r) + 4 * ∑ r, wrong r := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ (α := R))]
    _ ≤ 16 * (∑ j, loss j) + 4 * loss 0 :=
      add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hMiss j) (by norm_num))
        (mul_le_mul_of_nonneg_left hWrong (by norm_num))

theorem magicLine_native_constraint_le {n : ℕ} (S : QFHEScheme) (κ L width : ℕ)
    (first second : RoundStep n) (prep : Layered n) (a b : Small 9) (column : Bool) (line : Fin 3)
    (e : Equiv.Perm (Fin 3)) (i : Fin n) (h : 0 < second.outW.length) (decode : RSPFirstDecoder) :
    let T := magicLineTrial a b column line
    let d := column && (line == 2)
    let u := magicConstraintWords second (fun j => (T j).second) e d i h
    let q := (T 0).first.fixedCode width
    let ψ := runLayered prep (zeroState n)
    encryptedDifferenceMass S κ L q.length first prep u.1 u.2 q ≤
      16 * (∑ j, (bornWeight ψ - ((T j).questionSet width decode).testScore S κ L first second ψ)) +
      4 * (bornWeight ψ - ((T 0).questionSet width decode).testScore S κ L first second ψ) := by
  simp only [framedDifferenceMass_eq, magicConstraintWords_run]
  exact magicLine_constraint_le S κ L width first second _ a b column line e decode

end QSampVerif.HNTest
