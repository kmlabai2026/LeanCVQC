import Theorems.Lem_QSampVerif_ProtocolHonestOutput
import Theorems.Lem_QSampVerif_RSPPhysicalFairCompleteness

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout
open scoped Classical

noncomputable section

/-- The fixed-tape event mass uses the literal sampled strings of the
original verifier. -/
def protocolTapeEvent (V : ClassicalVerifier) (P : Prover) (x tape : Str) (event : Finset Str) : ℝ :=
  ∑ s ∈ event, runParty (V.party x tape) P (V.rounds x) (some s)

theorem outDist_event_eq_fairTape (V : ClassicalVerifier) (P : Prover)
    (lam : ℕ) (C : TargetCircuit) (event : Finset Str) :
    let x := commonInput lam C
    (∑ s ∈ event, outDist V P lam C (some s)) =
      rspFairAverage (fun tape : Qubits (V.coinLen x) => protocolTapeEvent V P x (List.ofFn tape) event) := by
  intro x
  unfold outDist rspFairAverage protocolTapeEvent
  rw [← Finset.mul_sum,Finset.sum_comm]

/-- A uniform event lower bound conditional on the later private coins
gives the same bound on the actual verifier's complete private tape. -/
theorem honest_output_bounds_of_tape_events (V : ClassicalVerifier) (P : Prover)
    (lam : ℕ) (C : TargetCircuit) (ε : ℝ) (source later : ℕ)
    (hCoin : V.coinLen (commonInput lam C) = source+later)
    (hConditional : ∀ (event : Finset Str) (tail : Qubits later),
      (∑ s ∈ event, compiledTargetLaw lam C (some s))-ε ≤
        rspFairAverage (fun seed : Qubits source =>
          protocolTapeEvent V P (commonInput lam C) (List.ofFn seed++List.ofFn tail) event)) :
    outDist V P lam C none ≤ ε ∧
      tvDist (outDist V P lam C) (compiledTargetCircuit lam C).pushSome ≤ ε := by
  apply honest_output_bounds_of_events
  intro event
  let x := commonInput lam C
  let f (tape : Str) := protocolTapeEvent V P x tape event
  let lower := (∑ s ∈ event, compiledTargetLaw lam C (some s))-ε
  have hAvg : lower ≤ rspFairAverage (fun tape : Qubits (source+later) => f (List.ofFn tape)) := by
    apply rspFairAverage_append_lower
    intro tail
    simpa only [List.ofFn_fin_append] using hConditional event tail
  rw [outDist_event_eq_fairTape]
  exact (congrArg (fun n => lower ≤ rspFairAverage (fun tape : Qubits n => f (List.ofFn tape))) hCoin).mpr hAvg

end

end QSampVerif.HNTest.NativeMeasurement
