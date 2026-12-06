import Theorems.Lem_QSampVerif_ProtocolNativeTargetCutPolarization
import Theorems.Lem_QSampVerif_NativeAcceptedWeightedEffectStep

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

private theorem transfer_trace {A : Type*} [Fintype A] (K E ρ : Matrix A A ℂ) :
    ((Kᴴ * E * K) * ρ).trace = (E * (K * ρ * Kᴴ)).trace := by
  calc
    _ = (Kᴴ * (E * (K * ρ))).trace := by simp only [Matrix.mul_assoc]
    _ = ((E * (K * ρ)) * Kᴴ).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Peel the first actual response from the guarded source continuation.
For the source cut this is the original Bell report and its literal
physical Kraus operator, before graph traps or authentication. -/
theorem protocolNativeTargetCutOutput_firstResponse {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (start : ℕ) (history : Transcript) (decode : Str → Option O)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (o : O) :
    let x := commonInput lam C
    let s := P.steps[start]?
    let msg := (V.next (V.view x tape history)).take (V.msgBound x)
    history.length = start → start+1 ≤ front.rounds x → front.rounds x ≤ prior.rounds x →
    V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tr, (V.output (V.view x tape tr)).isSome = true →
      (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true) →
    (∀ tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    protocolNativeTargetCutOutput front prior V P lam C tape start history decode ρ o =
      ∑ a : Outcome s,
        let H := responseKraus s msg a
        protocolNativeTargetCutOutput front prior V P lam C tape (start+1) (history++[(msg,reply s a)]) decode (H * ρ * Hᴴ) o := by
  intro x s msg hLen hStart hFront hClock hFirst hLast
  let next tr := (V.next (V.view x tape tr)).take (V.msgBound x)
  let output tr := (V.output (V.view x tape tr)).bind decode
  let weight (i : O) : ℝ := if i = o then 1 else 0
  have hDuration : V.rounds x-start = (V.rounds x-(start+1))+1 := by omega
  change (protocolNativeWeightedTargetCuts front prior V P lam C tape start history decode weight * ρ).trace = _
  have hLe : start ≤ front.rounds x := (Nat.le_succ start).trans hStart
  rw [← protocolNativeWeightedTargetCuts_eq_literal front prior V P lam C tape start history decode weight
    hLen hLe hFront hClock hFirst hLast, hDuration,nativeAcceptedWeightedEffect_succ_response,Matrix.sum_mul,Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  let H := responseKraus s msg a
  let tr := history++[(msg,reply s a)]
  have hAfter : tr.length = start+1 := by simp only [tr,List.length_append,List.length_singleton,hLen]
  have hEnd := protocolNativeWeightedTargetCuts_eq_literal front prior V P lam C tape (start+1)
    tr decode weight hAfter hStart hFront hClock hFirst hLast
  change ((Hᴴ * nativeAcceptedWeightedEffect P next output (start+1) (V.rounds x-(start+1)) tr weight * H) * ρ).trace =
    (protocolNativeWeightedTargetCuts front prior V P lam C tape (start+1) tr decode weight * (H * ρ * Hᴴ)).trace
  rw [← hEnd]
  exact transfer_trace H _ ρ

end

end QSampVerif.HNTest.NativeMeasurement
