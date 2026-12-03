import Theorems.Lem_QSampVerif_ProtocolHonestOutput
import Theorems.Lem_QSampVerif_NativeSharedHonestEvents
import Theorems.Lem_QSampVerif_ProtocolTargetCompiledContinuation

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HonestSourceEval RealCompilerLayout IndependentEnsembleHybrid NativeEvalProgram
open scoped Classical

/-- The exact target law implies its finite accepted-event law on the
literal adaptive continuation from the same unnormalized branch. -/
theorem runFrom_compiledTargetEvent_of_law
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option Str)
    (lam : ℕ) (C : TargetCircuit) (start tail : ℕ) (history : Transcript)
    (ψ : QState P.n) (event : Finset Str)
    (hLaw : ∀ sample : Option Str, runFrom (adaptiveParty next output) P sample start tail history ψ =
      bornWeight ψ * compiledTargetLaw lam C sample) :
    runFrom (party next (fun tr => acceptedEvent (output tr) event)) P (some [true]) start tail history ψ =
      bornWeight ψ * ∑ s ∈ event, compiledTargetLaw lam C (some s) := by
  unfold acceptedEvent
  rw [runFrom_event_eq_sum]
  simp only [hLaw,Finset.mul_sum]

/-- Any family of genuine accepted prefixes with the complete target
law contributes its physical mass times the ideal finite event law.
Other transcripts contribute nonnegative mass. -/
theorem runFrom_compiledTargetEvent_lower
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option Str)
    (lam : ℕ) (C : TargetCircuit) (first count tail : ℕ) (history : Transcript)
    (ψ : QState P.n) (event : Finset Str) (good : Transcript → QState P.n → Prop)
    (hLaw : ∀ tr ξ, good tr ξ → ∀ sample : Option Str,
      runFrom (adaptiveParty next output) P sample (first+count) tail tr ξ =
        bornWeight ξ * compiledTargetLaw lam C sample) :
    (∑ path : Path P first count,
      let branch := adaptivePath P next first count path history ψ
      if good branch.1 branch.2 then bornWeight branch.2 else 0) *
        (∑ s ∈ event, compiledTargetLaw lam C (some s)) ≤
      runFrom (party next (fun tr => acceptedEvent (output tr) event)) P (some [true]) first (count+tail) history ψ := by
  let accepts (tr : Transcript) := acceptedEvent (output tr) event
  let p := ∑ s ∈ event, compiledTargetLaw lam C (some s)
  change _ ≤ runFrom (adaptiveParty next (fun tr => some [accepts tr])) P (some [true]) first (count+tail) history ψ
  rw [runFrom_adaptive_splice,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro path _
  let branch := adaptivePath P next first count path history ψ
  change (if good branch.1 branch.2 then bornWeight branch.2 else 0)*p ≤
    runFrom (party next accepts) P (some [true]) (first+count) tail branch.1 branch.2
  by_cases h : good branch.1 branch.2
  · rw [if_pos h]
    exact (runFrom_compiledTargetEvent_of_law P next output lam C (first+count) tail branch.1 branch.2 event
      (hLaw branch.1 branch.2 h)).ge
  · rw [if_neg h,zero_mul]
    exact runFrom_nonneg _ _ _ _ _ _ _

end QSampVerif.HNTest.NativeMeasurement
