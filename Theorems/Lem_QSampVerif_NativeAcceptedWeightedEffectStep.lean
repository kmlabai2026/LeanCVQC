import Theorems.Lem_QSampVerif_NativeQPIPWeightedEffect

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

end QSampVerif.NativeFixedTranscript
