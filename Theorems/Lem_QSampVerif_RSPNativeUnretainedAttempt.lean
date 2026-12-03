import Theorems.Lem_QSampVerif_HNNativeSourceChronology
import Theorems.Lem_QSampVerif_NativeAdaptiveEffect
import Theorems.Lem_QSampVerif_RSPIndexedReplay

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 750000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix MatrixOrder

/-- The original first and second responses provide the complete records
of a test or surplus preparation attempt. Generation and encryption
coins refine this branch and remain private to the verifier. -/
abbrev NativeUnretainedAttemptRecord {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) := SourceRecord S κ L first × Qubits second.outW.length

/-- The scalar includes exactly the fair randomness of the native
challenge generation. It is common to the two reply operators. -/
private noncomputable def sourceQuestionCoinWeight (S : QFHEScheme) (κ L : ℕ) : ℝ :=
  ((2 : ℝ)^S.genCoins κ L)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹

private theorem sourceQuestionCoinWeight_nonneg (S : QFHEScheme) (κ L : ℕ) :
    0 ≤ sourceQuestionCoinWeight S κ L := by unfold sourceQuestionCoinWeight; positivity

private theorem compiledFirstOperator_gram {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (q : Question 9) :
    (∑ r : SourceRecord S κ L first,
      (compiledFirstOperator S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9)) r)ᴴ *
       compiledFirstOperator S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9)) r) = 1 := by
  let c := sourceQuestionCoinWeight S κ L
  let packet (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) :=
    let keys := S.gen κ L (List.ofFn g)
    tup [keys.2, S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn e)]
  have hOp (r : SourceRecord S κ L first) :
      compiledFirstOperator S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9)) r =
        (Real.sqrt c : ℂ) • answerOperator first (packet r.1 r.2.1) r.2.2 := by
    change (Real.sqrt c : ℂ) • ((Matrix.diagonal (fun x : Qubits n =>
      if ∀ j : Fin first.outW.length, x (first.outW.get j) = r.2.2 j then (1 : ℂ) else 0)) *
      first.responseMatrix (packet r.1 r.2.1)) = (Real.sqrt c : ℂ) • answerOperator first (packet r.1 r.2.1) r.2.2
    apply congrArg (fun M : Matrix (Qubits n) (Qubits n) ℂ => (Real.sqrt c : ℂ) • M)
    ext x y
    simp only [Matrix.diagonal_mul, answerOperator, HNTest.NativeMeasurement.reportRows, Matrix.of_apply, decide_eq_true_eq]
    by_cases h : (fun j => x (first.outW.get j)) = r.2.2
    · simp only [if_pos h, if_pos (fun j => congrFun h j), one_mul]
    · simp only [if_neg h, if_neg (fun he => h (funext he)), zero_mul]
  have hScalar : star (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = (c : ℂ) := by
    rw [show star (Real.sqrt c : ℂ) = (Real.sqrt c : ℂ) by simp, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (sourceQuestionCoinWeight_nonneg S κ L)]
  simp_rw [hOp,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hScalar,
    Fintype.sum_prod_type,← Finset.smul_sum,answerOperator_gram]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, Nat.cast_ofNat, smul_smul]
  have hG : (2 : ℂ) ^ S.genCoins κ L ≠ 0 := pow_ne_zero _ (by norm_num)
  have hE : (2 : ℂ) ^ S.encCoins κ (Question.frameWidth 9) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hC : (c : ℂ) * ((2 : ℂ)^S.genCoins κ L * (2 : ℂ)^S.encCoins κ (Question.frameWidth 9)) = 1 := by
    simp only [c,sourceQuestionCoinWeight,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    field_simp
  rw [hC,one_smul]

/-- The literal test instrument. The same definition covers surplus
preparations, where the second message is the reserved empty packet. -/
noncomputable def nativeUnretainedAttempt {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (A : RSPAttemptRequest) :
    SourceBranchInstrument (Qubits n) (Qubits n) (NativeUnretainedAttemptRecord S κ L first second) :=
  (⟨compiledFirstOperator S κ L (Question.frameWidth 9) first (A.first.fixedCode (Question.frameWidth 9)),
     (compiledFirstOperator_gram S κ L first A.first).le⟩ :
     SourceBranchInstrument (Qubits n) (Qubits n) (SourceRecord S κ L first)).thenBranch
    (fun _ => ⟨answerOperator second A.secondMessage, (answerOperator_gram second A.secondMessage).le⟩)

/-- The two original raw report projections act on the entire input
state. The witness for keeping this attempt fixed is its own tape. -/
theorem nativeUnretainedAttempt_mulVec {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (A : RSPAttemptRequest) (r : NativeUnretainedAttemptRecord S κ L first second)
    (ψ : QState n) :
    (nativeUnretainedAttempt S κ L first second A).op r *ᵥ ψ =
      response (some second) A.secondMessage
        (compiledCHSHFirstState S κ L (Question.frameWidth 9) first (A.first.fixedCode (Question.frameWidth 9)) ψ r.1) r.2 := by
  change (answerOperator second A.secondMessage r.2 *
    compiledFirstOperator S κ L (Question.frameWidth 9) first (A.first.fixedCode (Question.frameWidth 9)) r.1) *ᵥ ψ = _
  rw [← Matrix.mulVec_mulVec,compiledFirstOperator_mulVec,answerOperator_apply]
  rfl

/-- With every original raw response retained, these intermediate
attempts preserve total mass for arbitrary entangled incoming data. -/
theorem nativeUnretainedAttempt_krausFamily {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (A : RSPAttemptRequest) :
    IsKrausFamily (nativeUnretainedAttempt S κ L first second A).op := by
  unfold IsKrausFamily
  rw [Fintype.sum_prod_type,← compiledFirstOperator_gram S κ L first A.first]
  congr 1
  funext r
  let C := compiledFirstOperator S κ L (Question.frameWidth 9) first (A.first.fixedCode (Question.frameWidth 9)) r
  let K := answerOperator second A.secondMessage
  change (∑ a, (K a * C)ᴴ * (K a * C)) = Cᴴ * C
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc, ← Matrix.mul_sum]
  simp_rw [← Matrix.mul_assoc (K _)ᴴ (K _) C]
  rw [← Matrix.sum_mul,answerOperator_gram,Matrix.one_mul]

end QSampVerif.HNTest.NativeLabel
