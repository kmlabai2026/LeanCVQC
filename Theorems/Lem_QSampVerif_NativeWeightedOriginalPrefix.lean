import Theorems.Lem_QSampVerif_NativeQPIPWeightedEffect
import Theorems.Lem_QSampVerif_NativeAdaptiveResponseKraus
import Theorems.Lem_QSampVerif_NativeAdaptiveRecordedPath

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 12200

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

private theorem adaptiveEffect_oneRound (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool)
    (start rounds : ℕ) (history : Transcript) :
    adaptiveEffect P next accept start (rounds+1) history =
      ∑ a : Outcome P.steps[start]?,
        let K := responseKraus P.steps[start]? (next history) a
        let tr := history ++ [(next history,reply P.steps[start]? a)]
        Kᴴ * adaptiveEffect P next accept (start+1) rounds tr * K := by
  rw [adaptiveEffect]
  cases hs : P.steps[start]? with
  | none =>
    simp only [responseKraus,reply,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
    change _ = ∑ _ : Unit, _
    rw [Fintype.sum_unique]
  | some s => rfl

/-- Split an original accepted event at an arbitrary native clock.
Every original raw front induces its actual Kraus operator and gives
the same operator-valued residual effect on the original suffix. -/
theorem adaptiveEffect_originalPrefix (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool)
    (start front tail : ℕ) (past : Transcript) :
    adaptiveEffect P next accept start (front+tail) past =
      ∑ p : Path P start front,
        let K := adaptivePathKraus P next start front p past
        let h := (adaptivePath P next start front p past (zeroState P.n)).1
        Kᴴ * adaptiveEffect P next accept (start+front) tail h * K := by
  induction front generalizing start past with
  | zero =>
    simp only [Nat.zero_add,Nat.add_zero,adaptivePathKraus,adaptivePath,
      Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
    change _ = ∑ _ : Unit, _
    rw [Fintype.sum_unique]
  | succ front ih =>
    rw [show (front+1)+tail = (front+tail)+1 by omega,adaptiveEffect_oneRound]
    change _ = ∑ p : Outcome P.steps[start]? × Path P (start+1) front, _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    let tr := past ++ [(next past,reply P.steps[start]? a)]
    let A := responseKraus P.steps[start]? (next past) a
    change Aᴴ * adaptiveEffect P next accept (start+1) (front+tail) tr * A = _
    rw [ih (start+1) tr,Matrix.mul_sum,Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    let K := adaptivePathKraus P next (start+1) front p tr
    let h₀ := (adaptivePath P next (start+1) front p tr (zeroState P.n)).1
    let h₁ := (adaptivePath P next (start+1) front p tr (response P.steps[start]? (next past) (zeroState P.n) a)).1
    have hTr : h₀ = h₁ := by
      unfold h₀ h₁
      rw [adaptivePath_eq_replay,adaptivePath_eq_replay]
    have hClock : start+(front+1) = start+1+front := by omega
    change Aᴴ * (Kᴴ * adaptiveEffect P next accept (start+1+front) tail h₀ * K) * A =
      (K*A)ᴴ * adaptiveEffect P next accept (start+(front+1)) tail h₁ * (K*A)
    rw [hTr,hClock]
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- An arbitrary real output weight, on a possibly signed incoming
density, can be evaluated after any original front using its exact
retained operator and actual emitted transcript. -/
theorem nativeAcceptedWeightedEffect_originalPrefix {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start front tail : ℕ) (past : Transcript) (weight : O → ℝ)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    (nativeAcceptedWeightedEffect P next output start (front+tail) past weight * ρ).trace =
      ∑ p : Path P start front,
        let K := adaptivePathKraus P next start front p past
        let h := (adaptivePath P next start front p past (zeroState P.n)).1
        (nativeAcceptedWeightedEffect P next output (start+front) tail h weight * (K * ρ * Kᴴ)).trace := by
  simp only [nativeAcceptedWeightedEffect,adaptiveEffect_originalPrefix,Matrix.sum_mul,Matrix.trace_sum,
    Matrix.smul_mul,Matrix.trace_smul,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro o _
  congr 1
  let K := adaptivePathKraus P next start front p past
  let E := adaptiveEffect P next (fun h => decide (output h = some o)) (start+front) tail
    (adaptivePath P next start front p past (zeroState P.n)).1
  change ((Kᴴ*E*K)*ρ).trace = (E*(K*ρ*Kᴴ)).trace
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Kᴴ]
  simp only [Matrix.mul_assoc]

end

end QSampVerif.NativeFixedTranscript
