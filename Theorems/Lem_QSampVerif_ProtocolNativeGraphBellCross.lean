import Theorems.Lem_QSampVerif_ProtocolNativeTargetCutFirstResponse
import Theorems.Lem_QSampVerif_NativeSourceCoherentPathOperators

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 10000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open scoped Matrix Classical

noncomputable section

/-- The original Bell response composes with both source Kraus arms
on the same physical workspace and shared raw reply. The graph and
later literal cuts read the resulting cross density unchanged. -/
theorem protocolNativeTargetCutOutput_firstResponse_cross {O A I : Type*}
    [Fintype O] [DecidableEq O] [Fintype A] [Fintype I]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (start : ℕ) (history : Transcript) (decode : Str → Option O)
    (ρ : Matrix A A ℂ) (K L : I → Matrix (Qubits P.n) A ℂ) (o : O) :
    let x := commonInput lam C
    let s := P.steps[start]?
    let msg := (V.next (V.view x tape history)).take (V.msgBound x)
    history.length = start → start+1 ≤ front.rounds x → front.rounds x ≤ prior.rounds x →
    V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tr, (V.output (V.view x tape tr)).isSome = true →
      (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true) →
    (∀ tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    protocolNativeTargetCutOutput front prior V P lam C tape start history decode (nativeSourceCrossLinear K L ρ) o =
      ∑ a : Outcome s,
        let H := responseKraus s msg a
        protocolNativeTargetCutOutput front prior V P lam C tape (start+1) (history++[(msg,reply s a)]) decode
          (nativeSourceCrossLinear (fun i => H * K i) (fun i => H * L i) ρ) o := by
  intro x s msg hLen hStart hFront hClock hFirst hLast
  rw [protocolNativeTargetCutOutput_firstResponse front prior V P lam C tape start history decode
    (nativeSourceCrossLinear K L ρ) o hLen hStart hFront hClock hFirst hLast]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  let H := responseKraus s msg a
  have h := nativeSourceCrossLinear_postcompose (id : Qubits P.n → Qubits P.n) H K L ρ
  simp only [Matrix.submatrix_id_id] at h
  exact congrArg (fun Z => protocolNativeTargetCutOutput front prior V P lam C tape (start+1)
    (history++[(msg,reply s a)]) decode Z o) h

end

end QSampVerif.HNTest.NativeMeasurement
