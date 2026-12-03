import Theorems.Lem_QSampVerif_HNSmallParitySoundness

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- A literal parity comparison and its first-marginal consistency check
compare the same two physical observables after any framed source question. -/
theorem sourceCrossConsistency_of_hiding {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (T : Trial 9) (ε η : ℝ) (budget : ℕ)
    (q : Question 9) (hFit : q.jointSize ≤ 3) (hFirst : T.first.jointSize ≤ 3)
    (mask₁ mask₂ : List (Fin B.outW.length)) :
    let C := wrapConsistency T true false
    let ℓ := Question.frameWidth 9
    let ψ := runLayered prep (zeroState n)
    let read₁ := parityReport (mask₁.map Fin.val)
    let read₂ := parityReport (mask₂.map Fin.val)
    let U := B.responseSign T.first.code read₁
    let V := B.responseSign T.second.code read₂
    (∀ lab r, C.acceptsReport lab r = true → read₁ r = read₁ lab) →
    (∀ lab r, T.acceptsReport lab r = true → read₂ r = read₁ lab) →
    bornWeight ψ - (C.questionSet ℓ decode).testScore S κ L first B ψ ≤ ε →
    bornWeight ψ - (T.questionSet ℓ decode).testScore S κ L first B ψ ≤ ε →
    numInstr (B.nativeParityReflection T.first.code mask₁) + numInstr (B.nativeParityReflection T.second.code mask₂) ≤ budget →
    SourceDifferenceHiding S κ L first prep budget η →
    sourceQuestionError S κ L first prep q (U - V) ≤ 16 * ε + 4 * η := by
  dsimp only
  let C := wrapConsistency T true false
  let ℓ := Question.frameWidth 9
  let ψ := runLayered prep (zeroState n)
  let msg := T.first.fixedCode ℓ
  let read₁ := parityReport (mask₁.map Fin.val)
  let read₂ := parityReport (mask₂.map Fin.val)
  let U := B.responseSign T.first.code read₁
  let V := B.responseSign T.second.code read₂
  let R := CompiledCHSHRecord S κ L ℓ first.outW.length
  let φ : R → QState n := compiledCHSHFirstState S κ L ℓ first msg ψ
  let lab (r : R) := decodedLabel S κ L ℓ r msg decode
  let err (w : Str) (pred : Str → Bool) (r : R) := bornWeight
    ((1 - B.responseEffect w (fun z => decide (pred z = read₁ (lab r)))) *ᵥ φ r)
  intro hCheck₁ hCheck₂ hLoss₁ hLoss₂ hSize hHide
  have hLen : (T.first.fixedCode ℓ).length = ℓ := sourceQuestion_frame_length T.first hFirst
  have hErr (P : Trial 9) (hP : P.first = T.first) (read : Str → Bool)
      (hCheck : ∀ a b, P.acceptsReport a b = true → read b = read₁ a) :
      (∑ r, err P.second.code read r) ≤ bornWeight ψ - (P.questionSet ℓ decode).testScore S κ L first B ψ := by
    let loss (q' : Question 9) :=
      let p := q'.fixedCode ℓ
      ∑ r : CompiledCHSHRecord S κ L p.length first.outW.length,
        bornWeight ((1 - B.responseEffect P.second.code (fun z =>
          decide (read z = read₁ (decodedLabel S κ L p.length r p decode)))) *ᵥ
          compiledCHSHFirstState S κ L p.length first p ψ r)
    have h := fixedTrial_mismatch_defect_le P S κ L ℓ first B ψ decode (fun a b => decide (read b = read₁ a))
      (fun a b h => decide_eq_true (hCheck a b h))
    change loss P.first ≤ _ at h
    rw [hP] at h
    unfold loss at h
    dsimp only at h
    rw [hLen] at h
    exact h
  have h₁ : (∑ r, err T.first.code read₁ r) ≤ ε := (hErr C rfl read₁ hCheck₁).trans hLoss₁
  have h₂ : (∑ r, err T.second.code read₂ r) ≤ ε := (hErr T rfl read₂ hCheck₂).trans hLoss₂
  have hPoint (r : R) : bornWeight ((U - V) *ᵥ φ r) ≤
      8 * (err T.first.code read₁ r + err T.second.code read₂ r) := by
    let v := answerSign (read₁ (lab r)) • φ r
    have hu : bornWeight (U *ᵥ φ r - v) = 4 * err T.first.code read₁ r := B.responseSign_bit_branch_defect _ _ _ _
    have hv : bornWeight (V *ᵥ φ r - v) = 4 * err T.second.code read₂ r := B.responseSign_bit_branch_defect _ _ _ _
    have h := bornWeight_sub_le (U *ᵥ φ r - v) (V *ᵥ φ r - v)
    rw [sub_sub_sub_cancel_right, ← Matrix.sub_mulVec, hu, hv] at h
    linarith
  have hLocal : sourceQuestionError S κ L first prep T.first (U - V) ≤ 16 * ε := by
    have h := Finset.sum_le_sum (s := Finset.univ (α := R)) fun r _ => hPoint r
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
    change (∑ r, bornWeight ((U - V) *ᵥ φ r)) ≤ _
    linarith
  let u := B.nativeParityReflection T.first.code mask₁
  let v := B.nativeParityReflection T.second.code mask₂
  let pair : Bool → Question 9 := fun b => if b then T.first else q
  have hp (b : Bool) : (pair b).jointSize ≤ 3 := by cases b <;> assumption
  have hEq (p : Question 9) : encryptedDifferenceMass S κ L ℓ first prep u v (p.fixedCode ℓ) =
      sourceQuestionError S κ L first prep p (U - V) := by
    have hu (x : QState n) : runLayered u x = U *ᵥ x := B.nativeParityReflection_run _ _ _
    have hv (x : QState n) : runLayered v x = V *ᵥ x := B.nativeParityReflection_run _ _ _
    simp only [framedDifferenceMass_eq, hu, hv, ← Matrix.sub_mulVec, sourceQuestionError]
    rfl
  have h := hHide pair hp u v hSize
  change |encryptedDifferenceMass S κ L ℓ first prep u v (q.fixedCode ℓ) -
    encryptedDifferenceMass S κ L ℓ first prep u v msg| ≤ 4 * η at h
  rw [hEq, hEq] at h
  change sourceQuestionError S κ L first prep q (U - V) ≤ _
  linarith [(abs_le.mp h).2]

end QSampVerif.HNTest
