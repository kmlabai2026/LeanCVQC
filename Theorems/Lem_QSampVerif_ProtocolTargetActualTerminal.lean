import Theorems.Lem_QSampVerif_ProtocolTargetPhysicalInvariant
import Theorems.Lem_QSampVerif_ProtocolTargetTerminalContinuation

set_option autoImplicit false
set_option maxHeartbeats 2050000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open RealCompilerLayout TrapCode TriorthogonalCCZ NativeEvalProgram HNTest.NativeMeasurement
open scoped Classical BigOperators

/-- The final honest physical invariant produces the compiled Born law
on the exact original continuation, weighted by the incoming branch
mass. This includes the rejection atom. -/
theorem targetActualTerminal_compiledLaw {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (P : Prover) (gates reports rounds start : ℕ) (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (past : Transcript) {v depth : ℕ} (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
    (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C (compiledTargetWord lam C).length) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin P.n)
    (resource : Fin (compiledTargetWord lam C).length → QState P.n)
    (support : Fin (compiledTargetWord lam C).length → Set (Fin P.n)) (φ : QState P.n)
    (hPhysical : TargetPhysicalBoundary global resource support π (compiledTargetWord lam C).length chart keys φ)
    (carried : Qubits (sharedEvalWidth M P gates reports rounds))
    (hCore : ∀ j : Fin (sharedEvalWidth M P gates reports rounds), j.val < P.n → carried j = false)
    (hCount : 3*7^v ≤ reports) (hFit : start+(targetTerminalWires lam C).length ≤ rounds)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n),
      decode (evalProgram n g r E h) = rawEvalProgram n g r E h) :
    let wires := targetTerminalWires lam C
    let x := commonInput lam C
    let Q := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let answer (tr : Transcript) := V.output (V.view x tape tr)
    let work := rounds*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)
    let place := chart.place.trans global
    let actual : QState Q.n := appendZeroState φ work ∘ xorBits carried
    reports ≤ V.msgBound x →
    (∀ j : Fin rounds, start ≤ j.val → (sharedEvalPlacement M P gates reports rounds j).WorkspaceZero M.toTM2ComputableAux actual) →
    (∀ (tr : Transcript) (j : Fin wires.length), past <+: tr → tr.length = past.length+j.val →
      next tr = evalProgram P.n gates reports (nativePacketReadEval .z (targetTerminalPacketPlace place wires[j])) le_rfl) →
    (∀ (tr : Transcript) (h : past.length+wires.length ≤ tr.length), past <+: tr →
      tr.length = past.length+wires.length → answer tr = targetTerminalOutput (List.ofFn fun j : Fin wires.length =>
        let word := (tr[past.length+j.val]'(by have := j.isLt; omega)).2.take (V.msgBound x)
        if 3*7^v ≤ word.length then MeasurementBasis.z.decode v π (keys wires[j])
          (nativeRawPacket (reports := 1) (fun k => word.getD k.val false) 0) else none)) →
    ∀ sample : Option Str,
      runFrom (adaptiveParty next answer) Q sample (P.steps.length+start) wires.length past actual =
        bornWeight actual * compiledTargetLaw lam C sample := by
  intro wires x Q next answer work place actual hCap hClean hNext hOutput
  obtain ⟨ξ,hInput⟩ := targetPhysicalBoundary_terminal global resource support π chart keys φ hPhysical
  have hEq : ∀ sample : Option Str,
      runFrom (adaptiveParty next answer) Q sample (P.steps.length+start) wires.length past actual =
        (∑ ref : AmbientPacketReference place, ‖ξ ref‖ ^ 2) * compiledTargetLaw lam C sample := by
    have hActual : actual = appendZeroState (ambientPacketState place (encodeRegister v _ π keys (fun b r =>
        (RealInstr.run (compiledTargetWord lam C) (fun _ => false) b : ℂ) * ξ r))) work ∘ xorBits carried := by
      unfold actual
      rw [hInput]
      rfl
    rw [hActual] at hClean ⊢
    exact targetTerminalContinuation_ofView M P gates reports rounds start V lam C tape past v π keys place ξ carried hCore
      hCount hFit hDecoder hCap hClean hNext hOutput
  have hExpected : HasSum (fun sample => (∑ ref : AmbientPacketReference place, ‖ξ ref‖ ^ 2) * compiledTargetLaw lam C sample)
      (∑ ref : AmbientPacketReference place, ‖ξ ref‖ ^ 2) := by
    have h := hasSum_option_real (compiledTargetLaw lam C) (compiledTargetLaw_hasSum_some lam C)
    rw [compiledTargetLaw_none,add_zero] at h
    simpa only [mul_one] using h.mul_left (∑ ref : AmbientPacketReference place, ‖ξ ref‖ ^ 2)
  have hActual := runFrom_hasSum (adaptiveParty next answer) Q (P.steps.length+start) wires.length past actual
  rw [show (fun sample => runFrom (adaptiveParty next answer) Q sample (P.steps.length+start) wires.length past actual) =
    _ from funext hEq] at hActual
  rw [hActual.unique hExpected]
  exact hEq

end QSampVerif
