import Theorems.Lem_QSampVerif_HNCliffordCHSH

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

noncomputable abbrev fixedFirstState {n : ℕ} (T : Trial 9) (S : QFHEScheme) (κ L width : ℕ)
    (first : RoundStep n) (ψ : QState n) :=
  compiledCHSHFirstState S κ L (T.first.fixedCode width).length first (T.first.fixedCode width) ψ

def decodedLabel {answers : ℕ} (S : QFHEScheme) (κ L ℓ : ℕ)
    (r : CompiledCHSHRecord S κ L ℓ answers) (question : Str) (decode : RSPFirstDecoder) : Str :=
  compiledCHSHFirstLabel S κ L ℓ r question decode

theorem fixedTrial_score_records {n : ℕ} (T : Trial 9) (S : QFHEScheme) (κ L width : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder) :
    (T.questionSet width decode).testScore S κ L first second ψ =
      ∑ r : CompiledCHSHRecord S κ L (T.first.fixedCode width).length first.outW.length,
        selectedReportWeight second T.second.code
          (T.acceptsReport (decodedLabel S κ L (T.first.fixedCode width).length r (T.first.fixedCode width) decode))
          (fixedFirstState T S κ L width first ψ r) := by
  let c : ℝ := ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ (T.first.fixedCode width).length)⁻¹
  have hc : 0 ≤ c := by positivity
  rw [fixedTrial_score_expand (decode := decode)]
  simp only [fixedTrialBranchScore, selectedReportWeight, decodedLabel, compiledCHSHFirstLabel, fixedFirstState, compiledCHSHFirstState,
    Fintype.sum_prod_type, Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun α _ =>
    Finset.sum_congr rfl fun β _ => ?_
  let keys := S.gen κ L (List.ofFn g)
  let ct := S.enc κ keys.1 (T.first.fixedCode width) (List.ofFn e)
  let φ := project first.outW α (runLayered first.circ (loadX first.inW (padEnc (tup [keys.2, ct])) ψ))
  let valid := T.acceptsReport (decode S keys.1 (T.first.fixedCode width) (tup [keys.2, ct]) (List.ofFn α)) (List.ofFn β)
  let mass (v : QState n) := bornWeight (project second.outW β
    (runLayered second.circ (loadX second.inW (padEnc T.second.code) v)))
  change c * (if valid then mass φ else 0) = if valid then mass (Complex.ofReal (Real.sqrt c) • φ) else 0
  cases valid
  · simp
  · exact (secondReport_smulSqrt second T.second.code φ β c hc).symm

/-- Every coarsening of the literal accepting predicate has disagreement mass
at most the loss of the original test. This includes malformed reports. -/
theorem fixedTrial_mismatch_defect_le {n : ℕ} (T : Trial 9) (S : QFHEScheme) (κ L width : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder) (agrees : Str → Str → Bool)
    (hCheck : ∀ a b, T.acceptsReport a b = true → agrees a b = true) :
    (∑ r : CompiledCHSHRecord S κ L (T.first.fixedCode width).length first.outW.length,
      let label := decodedLabel S κ L (T.first.fixedCode width).length r (T.first.fixedCode width) decode
      bornWeight ((1 - second.responseEffect T.second.code (agrees label)) *ᵥ
        fixedFirstState T S κ L width first ψ r)) ≤
      bornWeight ψ - (T.questionSet width decode).testScore S κ L first second ψ := by
  rw [fixedTrial_score_records, le_sub_iff_add_le]
  let ℓ := (T.first.fixedCode width).length
  let f (r : CompiledCHSHRecord S κ L ℓ first.outW.length) := fixedFirstState T S κ L width first ψ r
  let lab (r : CompiledCHSHRecord S κ L ℓ first.outW.length) := decodedLabel S κ L ℓ r (T.first.fixedCode width) decode
  have hTotal : (∑ r, bornWeight (f r)) = bornWeight ψ :=
    compiledCHSHFirstState_sum S κ L ℓ first (T.first.fixedCode width) ψ
  rw [← hTotal, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  change bornWeight ((1 - second.responseEffect T.second.code (agrees (lab r))) *ᵥ f r) +
    selectedReportWeight second T.second.code (T.acceptsReport (lab r)) (f r) ≤ bornWeight (f r)
  let φ := runLayered second.circ (loadX second.inW (padEnc T.second.code) (f r))
  have hBorn : bornWeight φ = bornWeight (f r) :=
    (runLayered_preserves_born_weight _ _).trans (bornWeight_loadX _ _ _)
  rw [← hBorn, ← bornWeight_sum_project second.outW φ, second.responseConsistency_sq]
  unfold selectedReportWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro β _
  by_cases he : agrees (lab r) (List.ofFn β) = true
  · simp only [he, Bool.not_true, Bool.false_eq_true, if_false, zero_add]
    split
    · exact le_rfl
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · have he' := Bool.eq_false_of_not_eq_true he
    have hn := Bool.eq_false_of_not_eq_true fun h => he (hCheck _ _ h)
    simp [he', hn, φ]

/-- An accepting literal equality check forces agreement with the decrypted
first report, including when malformed strings are rejected by the length checks. -/
theorem fixedTrial_consistency_defect_le {n : ℕ} (T : Trial 9) (S : QFHEScheme) (κ L width : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder)
    (hCheck : ∀ a b, T.acceptsReport a b = true → b.take T.second.answerBits = a.take T.first.answerBits) :
    (∑ r : CompiledCHSHRecord S κ L (T.first.fixedCode width).length first.outW.length,
      let label := decodedLabel S κ L (T.first.fixedCode width).length r (T.first.fixedCode width) decode
      bornWeight ((1 - second.responseEffect T.second.code
        (fun b => decide (b.take T.second.answerBits = label.take T.first.answerBits))) *ᵥ
        fixedFirstState T S κ L width first ψ r)) ≤
      bornWeight ψ - (T.questionSet width decode).testScore S κ L first second ψ := by
  exact fixedTrial_mismatch_defect_le T S κ L width first second ψ decode
    (fun a b => decide (b.take T.second.answerBits = a.take T.first.answerBits))
    (fun a b h => decide_eq_true (hCheck a b h))

/-- The literal Protocol 1 wrapper supplies the matching-answer defect used
in the compiled parity switching bound. -/
theorem wrappedConsistency_defect_le {n : ℕ} (T : Trial 9) (takeSecond : Bool) (S : QFHEScheme) (κ L width : ℕ)
    (first second : RoundStep n) (ψ : QState n) (decode : RSPFirstDecoder) :
    let C := wrapConsistency T true takeSecond
    (∑ r : CompiledCHSHRecord S κ L (C.first.fixedCode width).length first.outW.length,
      let label := decodedLabel S κ L (C.first.fixedCode width).length r (C.first.fixedCode width) decode
      bornWeight ((1 - second.responseEffect C.second.code
        (fun b => decide (b.take C.second.answerBits = label.take C.first.answerBits))) *ᵥ
        fixedFirstState C S κ L width first ψ r)) ≤ bornWeight ψ - (C.questionSet width decode).testScore S κ L first second ψ := by
  apply fixedTrial_consistency_defect_le
  intro a b h
  unfold Trial.acceptsReport at h
  rw [wrapConsistency_check, Bool.and_eq_true] at h
  exact (beq_iff_eq.mp h.2).symm

end QSampVerif.HNTest
