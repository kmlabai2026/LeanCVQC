import Theorems.Lem_QSampVerif_NativeAdaptiveResourceCut
import Theorems.Lem_QSampVerif_NativeAdaptivePrefixCongruence

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8300

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- Equal original messages up to a cut and equal effects at the cut
give the same accepted output on an arbitrary incoming density.
The suffix may depend on the complete appended raw transcript. -/
theorem nativeAcceptedOutput_eq_of_sharedPrefix {O : Type*} [DecidableEq O] (P : Prover)
    (nextL nextR : Transcript → Str) (outL outR : Transcript → Option O)
    (start count remaining : ℕ) (left right : Transcript) (o : O)
    (hNext : ∀ tail : Transcript, tail.length < count → nextL (left++tail) = nextR (right++tail))
    (hSuffix : ∀ (tail : Transcript), tail.length = count → ∀ ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ,
      nativeAcceptedOutput P nextL outL (start+count) remaining (left++tail) ρ o =
        nativeAcceptedOutput P nextR outR (start+count) remaining (right++tail) ρ o)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    nativeAcceptedOutput P nextL outL start (count+remaining) left ρ o =
      nativeAcceptedOutput P nextR outR start (count+remaining) right ρ o := by
  induction count generalizing start left right ρ with
  | zero => simpa only [List.append_nil,Nat.add_zero,Nat.zero_add] using hSuffix [] rfl ρ
  | succ n ih =>
    let acceptL (tr : Transcript) := decide (outL tr = some o)
    let acceptR (tr : Transcript) := decide (outR tr = some o)
    have hMsg : nextL left = nextR right := by simpa only [List.append_nil] using hNext [] (Nat.zero_lt_succ n)
    have hTail (raw : Str) (τ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
        nativeAcceptedOutput P nextL outL (start+1) (n+remaining) (left++[(nextL left,raw)]) τ o =
        nativeAcceptedOutput P nextR outR (start+1) (n+remaining) (right++[(nextL left,raw)]) τ o := by
      apply ih (start+1) _ _
      · intro tail ht
        simpa only [List.append_assoc] using hNext ([(nextL left,raw)] ++ tail) (by simp; omega)
      · intro tail ht σ
        have he : start+(n+1) = start+1+n := by omega
        simpa only [List.append_assoc,he] using hSuffix ([(nextL left,raw)] ++ tail) (by simp [ht]) σ
    change (adaptiveEffect P nextL acceptL start (n+1+remaining) left * ρ).trace =
      (adaptiveEffect P nextR acceptR start (n+1+remaining) right * ρ).trace
    rw [Nat.succ_add,adaptiveEffect,adaptiveEffect]
    cases hStep : P.steps[start]? with
    | none => rw [← hMsg]; exact hTail [] ρ
    | some step =>
      rw [← hMsg,Matrix.sum_mul,Matrix.sum_mul,Matrix.trace_sum,Matrix.trace_sum]
      apply Finset.sum_congr rfl
      intro a _
      let K := answerOperator step (nextL left) a
      let A := adaptiveEffect P nextL acceptL (start+1) (n+remaining) (left++[(nextL left,List.ofFn a)])
      let B := adaptiveEffect P nextR acceptR (start+1) (n+remaining) (right++[(nextL left,List.ofFn a)])
      have hTrace (E : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
          ((Kᴴ * E * K) * ρ).trace = (E * (K * ρ * Kᴴ)).trace := by
        calc
          _ = (Kᴴ * (E * (K * ρ))).trace := by simp only [Matrix.mul_assoc]
          _ = ((E * (K * ρ)) * Kᴴ).trace := Matrix.trace_mul_comm _ _
          _ = _ := by simp only [Matrix.mul_assoc]
      change ((Kᴴ * A * K) * ρ).trace = ((Kᴴ * B * K) * ρ).trace
      rw [hTrace A,hTrace B]
      exact hTail (List.ofFn a) (K * ρ * Kᴴ)

/-- Once the original prior verifier rejects, every terminal extension
has zero accepted mass, with no condition on the incoming density. -/
theorem nativeAcceptedOutput_zero_of_prior_reject {O : Type*} [DecidableEq O] (P : Prover)
    (next : Transcript → Str) (output : Transcript → Option O) (V : ClassicalVerifier)
    (x tape : Str) (start count : ℕ) (past : Transcript) (hLength : past.length = start)
    (hReject : V.output (V.view x tape past) = none)
    (hPrior : ∀ tr, (output tr).isSome = true →
      (V.output (V.view x tape (tr.take start))).isSome = true) :
    nativeAcceptedOutput P next output start count past = 0 := by
  ext ρ o
  let agree (tr : Transcript) := decide (output tr = some o)
  have hNo (tr : Transcript) (h : past <+: tr) : agree tr = false := by
    have hTake : tr.take start = past := by
      rw [← hLength]
      exact (List.prefix_iff_eq_take.mp h).symm
    have hNot : ¬output tr = some o := by
      intro hs
      have ha := hPrior tr (by rw [hs]; rfl)
      rw [hTake,hReject] at ha
      cases ha
    exact decide_eq_false hNot
  change (adaptiveEffect P next agree start count past * ρ).trace = 0
  rw [adaptiveEffect_zero_of_no_extension P next agree start count past hNo,Matrix.zero_mul,Matrix.trace_zero]

end QSampVerif.NativeFixedTranscript
