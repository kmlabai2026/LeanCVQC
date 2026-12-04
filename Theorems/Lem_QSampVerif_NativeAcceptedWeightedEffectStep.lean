import Theorems.Lem_QSampVerif_NativeQPIPWeightedEffect
import Theorems.Lem_QSampVerif_NativeAdaptiveResponseKraus

set_option autoImplicit false
set_option maxRecDepth 7200
set_option maxHeartbeats 1900000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid
open scoped Classical Matrix MatrixOrder ComplexOrder BigOperators

/-- Resolve the first raw instrument in a weighted accepted suffix.
Each outcome uses the original continuation at the appended raw row. -/
theorem nativeAcceptedWeightedEffect_succ {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start rounds : ℕ) (history : Transcript) (weight : O → ℝ) :
    let msg := next history
    nativeAcceptedWeightedEffect P next output start (rounds+1) history weight =
      match P.steps[start]? with
      | none => nativeAcceptedWeightedEffect P next output (start+1) rounds (history++[(msg,[])]) weight
      | some step => ∑ a : Qubits step.outW.length,
          let op := answerOperator step msg a
          opᴴ * nativeAcceptedWeightedEffect P next output (start+1) rounds
            (history++[(msg,List.ofFn a)]) weight * op := by
  intro msg
  cases h : P.steps[start]? with
  | none => simp only [nativeAcceptedWeightedEffect,adaptiveEffect,h,msg]
  | some step =>
    simp only [nativeAcceptedWeightedEffect,adaptiveEffect,h,msg,Finset.smul_sum,Matrix.mul_sum,Matrix.sum_mul,
      Matrix.mul_smul,Matrix.smul_mul]
    exact Finset.sum_comm

/-- A complete raw instrument with any bounded continuation at each
outcome is a positive contraction on the incoming physical state. -/
theorem answerOperator_weightedContinuation_isEffect {n : ℕ} (step : RoundStep n) (msg : Str)
    (E : Qubits step.outW.length → Matrix (Qubits n) (Qubits n) ℂ)
    (hE : ∀ a, (E a).PosSemidef ∧ (1-E a).PosSemidef) :
    let M a := answerOperator step msg a
    let Q := ∑ a, (M a)ᴴ * E a * M a
    Q.PosSemidef ∧ (1-Q).PosSemidef := by
  intro M Q
  refine ⟨Matrix.posSemidef_sum _ (fun a _ => (hE a).1.conjTranspose_mul_mul_same _),?_⟩
  have he : 1-Q = ∑ a, (M a)ᴴ * (1-E a) * M a := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Finset.sum_sub_distrib]
    exact congrArg (fun X => X-Q) (answerOperator_gram step msg).symm
  rw [he]
  exact Matrix.posSemidef_sum _ fun a _ => (hE a).2.conjTranspose_mul_mul_same _

/-- Use the native outcome type even when the selected round of the
original prover is absent and has only the empty reply. -/
theorem nativeAcceptedWeightedEffect_succ_response {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start rounds : ℕ) (history : Transcript) (weight : O → ℝ) :
    let s := P.steps[start]?
    let msg := next history
    nativeAcceptedWeightedEffect P next output start (rounds+1) history weight =
      ∑ a : Outcome s, let K := responseKraus s msg a
        Kᴴ * nativeAcceptedWeightedEffect P next output (start+1) rounds
          (history++[(msg,reply s a)]) weight * K := by
  intro s msg
  rw [nativeAcceptedWeightedEffect_succ]
  change (match s with
    | none => nativeAcceptedWeightedEffect P next output (start+1) rounds (history++[(msg,[])]) weight
    | some t => ∑ a : Qubits t.outW.length,
        (answerOperator t msg a)ᴴ * nativeAcceptedWeightedEffect P next output (start+1) rounds
          (history++[(msg,List.ofFn a)]) weight * answerOperator t msg a) = _
  revert s
  intro s
  cases s with
  | none =>
    let M := nativeAcceptedWeightedEffect P next output (start+1) rounds (history++[(msg,[])]) weight
    change M = ∑ _ : Unit, (1 : Matrix (Qubits P.n) (Qubits P.n) ℂ)ᴴ * M * 1
    simp only [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,Finset.sum_const,Finset.card_univ,
      Fintype.card_unit,one_nsmul]
  | some t => rfl

/-- All raw replies of the common Bell round, with one physical effect
after each reply, have total pullback bounded by the identity. -/
theorem responseKraus_weightedContinuation_isEffect {n : ℕ} (s : Option (RoundStep n)) (msg : Str)
    (E : Outcome s → Matrix (Qubits n) (Qubits n) ℂ) (hE : ∀ a, IndependentEnsembleHybrid.IsEffect (E a)) :
    IndependentEnsembleHybrid.IsEffect (∑ a : Outcome s, let K := responseKraus s msg a; Kᴴ * E a * K) := by
  let _ : DecidableEq (Qubits n) := Classical.decEq _
  let M := responseKraus s msg
  let Q := ∑ a, (M a)ᴴ * E a * M a
  change Q.PosSemidef ∧ (1-Q).PosSemidef
  refine ⟨Matrix.posSemidef_sum _ (fun a _ => (hE a).1.conjTranspose_mul_mul_same _),?_⟩
  have hGram : (∑ a, (M a)ᴴ * M a) = (1 : Matrix (Qubits n) (Qubits n) ℂ) := by
    unfold M
    rw [responseKraus_gram]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply,h]
  have he : 1-Q = ∑ a, (M a)ᴴ * (1-E a) * M a := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Finset.sum_sub_distrib]
    exact congrArg (fun X => X-Q) hGram.symm
  rw [he]
  exact Matrix.posSemidef_sum _ fun a _ => (hE a).2.conjTranspose_mul_mul_same _

end QSampVerif.NativeFixedTranscript
