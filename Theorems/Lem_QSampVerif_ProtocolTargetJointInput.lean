import Theorems.Lem_QSampVerif_ProtocolTargetLiteralGateState

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript
open RealCompilerLayout TrapCode TriorthogonalCCZ NativeEvalProgram HNTest.NativeMeasurement
open scoped BigOperators

/-- A genuine original Section 10 output branch carries the exact
keyed target resource amplitudes and its retired report coefficients. -/
def TargetInitializedJoint {v depth ambient lam : ℕ} {C : TargetCircuit}
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (resource : Fin (compiledTargetWord lam C).length → QState ambient)
    (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient))
    (π : Equiv.Perm (Positions v))
    (pads : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
    (φ : QState ambient) : Prop :=
  let place := (targetInitialLiveGeometry v depth lam C).place.trans global
  ∃ history : AmbientPacketReference place → ℂ,
    (∀ r s : AmbientPacketReference place, (∀ j : {j : Fin ambient // j ∉ Set.range place},
      j.val ∉ targetActiveFutureWires support 0 → r j = s j) → history r = history s) ∧
    ∀ x : Qubits ambient, φ x = targetRemainingResources resource 0 x *
      (∏ q, cipherBasis v π (pads q) false ((ambientPacketBasis place x).1 q)) *
      history (ambientPacketBasis place x).2

/-- An ambient residue with dependence only on retired coordinates
gives the same joint handoff while preserving every physical amplitude. -/
theorem targetInitializedJoint_of_residue {v depth ambient lam : ℕ} {C : TargetCircuit}
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (resource : Fin (compiledTargetWord lam C).length → QState ambient)
    (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient))
    (π : Equiv.Perm (Positions v))
    (pads : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))) (φ residue : QState ambient) :
    let place := (targetInitialLiveGeometry v depth lam C).place.trans global
    (∀ x y, (∀ w ∉ Set.range place ∪ targetActiveFutureWires support 0, x w = y w) → residue x = residue y) →
    (∀ x, φ x = targetRemainingResources resource 0 x *
      (∏ q, cipherBasis v π (pads q) false ((ambientPacketBasis place x).1 q)) * residue x) →
    TargetInitializedJoint global resource support π pads φ := by
  intro place hAway hFactor
  let needed := {w : Fin ambient | w ∉ Set.range place ∪ targetActiveFutureWires support 0}
  obtain ⟨f,hf⟩ := targetHistory_restrict needed residue hAway
  let history (r : AmbientPacketReference place) := f (fun w => r ⟨w.val,fun hw => w.2 (Or.inl hw)⟩)
  refine ⟨history,?_,?_⟩
  · intro r s h
    apply congrArg f
    funext w
    exact h ⟨w.val,fun hw => w.2 (Or.inl hw)⟩ (fun hw => w.2 (Or.inr hw))
  · intro x
    rw [hFactor x,hf x]
    congr 1

/-- The original typed seed and the original joint prepared state
supply the first literal target invariant. Earlier shared interpreter
workspaces retain their actual basis reports. -/
theorem targetLiteralGateState_initial_fromJoint {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (P : Prover) (gates reports rounds : ℕ) {v depth lam : ℕ} {C : TargetCircuit}
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin P.n)
    (resource : Fin (compiledTargetWord lam C).length → QState P.n)
    (support : Fin (compiledTargetWord lam C).length → Set (Fin P.n))
    (π : Equiv.Perm (Positions v))
    (context retained seed hStep cStep : Str → Str) (V : ClassicalVerifier) (tape : Str)
    (base : Transcript) (pads : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))) (φ : QState P.n)
    (hSeed : seed (V.view (commonInput lam C) tape base) =
      tup ((targetInitialLiveGeometry v depth lam C).rows global pads))
    (hJoint : TargetInitializedJoint global resource support π pads φ)
    (carried : Qubits (sharedEvalWidth M P gates reports rounds))
    (hCore : ∀ j : Fin (sharedEvalWidth M P gates reports rounds), j.val < P.n → carried j = false) :
    let work := rounds*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)
    TargetLiteralGateState M P gates reports rounds global resource support π
      (targetLiteralLive context retained seed hStep cStep V lam C tape)
      base 0 base (appendZeroState φ work ∘ xorBits carried) := by
  intro work
  obtain ⟨history,hSupport,hInput⟩ := hJoint
  have h := targetInitialPhysical_ofJoint global resource support π pads φ history hSupport hInput
  refine ⟨⟨[],by simp⟩,(Nat.add_zero base.length).symm,targetInitialLiveGeometry v depth lam C,pads,φ,carried,?_,h,hCore,rfl⟩
  exact congrArg some hSeed

end QSampVerif
