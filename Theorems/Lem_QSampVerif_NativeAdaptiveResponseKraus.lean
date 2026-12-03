import Theorems.Lem_QSampVerif_NativeAdaptiveEffect
import Theorems.Lem_QSampVerif_NativeAdaptiveTranscript
import Theorems.Lem_QSampVerif_FactorizableAttack

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix MatrixOrder ComplexOrder Classical

noncomputable section

/-- Each literal selected prover reply is a single contraction, even
when the round is measured on an entangled state. -/
theorem answerOperator_isKrausContraction {n : ℕ} (s : RoundStep n) (msg : Str) (a : Qubits s.outW.length) :
    IsKrausContraction (answerOperator s msg a) := by
  apply Matrix.le_iff.mpr
  let K := answerOperator s msg
  let gram (w : Qubits s.outW.length) := (K w)ᴴ * K w
  have hTotal : ∑ w, gram w = 1 := answerOperator_gram s msg
  have hSplit := Finset.sum_erase_add (s := Finset.univ) (a := a) gram (Finset.mem_univ a)
  change ((1 : Matrix (Qubits n) (Qubits n) ℂ) - gram a).PosSemidef
  rw [← hTotal,← hSplit,add_sub_cancel_right]
  exact Matrix.posSemidef_sum _ (fun w _ => Matrix.posSemidef_conjTranspose_mul_self (K w))

/-- The Kraus step of the same literal interaction, including an absent
prover round with its sole empty reply. -/
def responseKraus {n : ℕ} : (s : Option (RoundStep n)) → Str → Outcome s → Matrix (Qubits n) (Qubits n) ℂ
  | none, _, _ => 1
  | some s, msg, a => answerOperator s msg a

theorem responseKraus_apply {n : ℕ} (s : Option (RoundStep n)) (msg : Str) (a : Outcome s) (ψ : QState n) :
    responseKraus s msg a *ᵥ ψ = response s msg ψ a := by
  cases s with
  | none => exact Matrix.one_mulVec ψ
  | some s => exact answerOperator_apply s msg a ψ

theorem responseKraus_isKrausContraction {n : ℕ} (s : Option (RoundStep n)) (msg : Str) (a : Outcome s) :
    IsKrausContraction (responseKraus s msg a) := by
  cases s with
  | none => simp [responseKraus,IsKrausContraction]
  | some s => exact answerOperator_isKrausContraction s msg a

/-- Insert a public unitary layer before an arbitrary prover response.
The compensating contraction depends on the public command and actual
response. The literal Kraus operator, including its report, is unchanged. -/
theorem responseKraus_factorPublicUnitary {n : ℕ} (s : Option (RoundStep n)) (msg : Str) (a : Outcome s)
    (U : Matrix (Qubits n) (Qubits n) ℂ) (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1) :
    let K := responseKraus s msg a * Uᴴ
    IsKrausContraction K ∧ K * U = responseKraus s msg a := by
  intro K
  have hAdj : IsKrausContraction Uᴴ := by
    unfold IsKrausContraction
    rw [Matrix.conjTranspose_conjTranspose,hU]
  refine ⟨IsKrausContraction.mul _ _ (responseKraus_isKrausContraction s msg a) hAdj,?_⟩
  change (responseKraus s msg a * Uᴴ) * U = _
  rw [Matrix.mul_assoc,hU',Matrix.mul_one]

/-- The adaptive Kraus product uses the same clipped message policy and
chronological raw report cells as the original projected path. -/
def adaptivePathKraus (P : Prover) (next : Transcript → Str) :
    (start count : ℕ) → Path P start count → Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ
  | _, 0, _, _ => 1
  | start, k+1, (a, tail), history =>
    let s := P.steps[start]?
    let msg := next history
    adaptivePathKraus P next (start+1) k tail (history++[(msg,reply s a)]) * responseKraus s msg a

theorem adaptivePathKraus_apply (P : Prover) (next : Transcript → Str) (start count : ℕ)
    (path : Path P start count) (history : Transcript) (ψ : QState P.n) :
    adaptivePathKraus P next start count path history *ᵥ ψ = (adaptivePath P next start count path history ψ).2 := by
  induction count generalizing start history ψ with
  | zero => exact Matrix.one_mulVec ψ
  | succ k ih =>
    obtain ⟨a,tail⟩ := path
    simp only [adaptivePathKraus,adaptivePath,← Matrix.mulVec_mulVec,responseKraus_apply,ih]

theorem adaptivePathKraus_isKrausContraction (P : Prover) (next : Transcript → Str) (start count : ℕ)
    (path : Path P start count) (history : Transcript) : IsKrausContraction (adaptivePathKraus P next start count path history) := by
  induction count generalizing start history with
  | zero => simp [adaptivePathKraus,IsKrausContraction]
  | succ k ih =>
    obtain ⟨a,tail⟩ := path
    exact IsKrausContraction.mul _ _ (ih _ tail _) (responseKraus_isKrausContraction _ _ a)

end

end QSampVerif.NativeFixedTranscript
