import Theorems.Lem_QSampVerif_ProtocolGadgetTerminalCNOT
import Theorems.Lem_QSampVerif_NativeSharedPipelineLiteral

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeProgramEncoding NativeEvalProgram
open Turing PauliBinary
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- Widening the honest prover moves the native decoration along exactly
the original first leaf's physical addresses. -/
theorem gadgetTerminalCircuit_embed {n m : ℕ} (v : ℕ)
    (place : Fin (PreparationTreeKind.cnotPair.resourceRows v) ↪ Fin n) (e : Fin n ↪ Fin m) :
    Steane.embedCircuit e (gadgetTerminalCircuit v place) = gadgetTerminalCircuit v (place.trans e) := by
  simp only [gadgetTerminalCircuit_members,Steane.embedCircuit,List.map_append,List.map_ofFn]
  rfl

/-- On the literal terminal command, the only possible raw report is the
public zero padding. The selected root ciphertext is transformed by the
two prescribed CNOTs with every other original core wire as spectator. -/
theorem _root_.QSampVerif.NativeEvalProgram.SharedPipelinePlacement.gadgetTerminal_response {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (R : SharedPipelinePlacement M.toTM2ComputableAux) (v : ℕ)
    (place : Fin (PreparationTreeKind.cnotPair.resourceRows v) ↪ Fin R.bounds.data)
    (hGates : 2*(3*7^v) ≤ R.bounds.gates)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit)
    (hBounds : R.bounds = sharedEvalBounds M R.bounds.data R.bounds.gates R.bounds.reports)
    (reply : Qubits R.bounds.reports) :
    let A := M.toTM2ComputableAux
    let msg := gadgetTerminalProgram v place R.bounds.gates R.bounds.reports
    let e := place.trans (R.core A)
    ∃ mask : Qubits R.ambient,
      (∀ j, j.val < R.fresh ∨ R.fresh+(R.bounds.width A-R.bounds.data) ≤ j.val → mask j = false) ∧
      ∀ ψ, R.WorkspaceZero A ψ → ∀ x,
        rawResponse (some (R.step A)) msg (List.ofFn reply) ψ (fun j => xor (x j) (mask j)) =
          if reply = (fun _ => false) then
            ψ (Steane.replaceBits e x ((bitsEquiv _) ((gadgetTerminalLayer v).pullback
              ((bitsEquiv _).symm (x ∘ e))))) else 0 := by
  intro A msg e
  let E := gadgetTerminalEval v place
  have hRows : E.circ.flatten.length ≤ R.bounds.gates :=
    (gadgetTerminalCircuit_gateCount v place).trans_le hGates
  obtain ⟨mask,hMask,hRun⟩ := R.rawResponse_literal_eval_xor M E le_rfl hRows hDecoder hBounds reply
  refine ⟨mask,hMask,?_⟩
  intro ψ hClean x
  have h := hRun ψ hClean x
  have hE : (Fin.castLEEmb (le_rfl : E.N ≤ R.bounds.data)).trans (R.core A) = R.core A := by
    apply Function.Embedding.ext
    intro i
    rfl
  have hDesired : desiredReport (reports := R.bounds.reports) E.outW (x ∘ R.core A) = (fun _ => false) := rfl
  unfold SharedPipelinePlacement.evalCircuitBranch at h
  erw [hE,hDesired] at h
  change rawResponse (some (R.step A)) msg (List.ofFn reply) ψ (fun j => xor (x j) (mask j)) =
    (if (fun _ => false) = reply then runLayered (Steane.embedCircuit (R.core A) (gadgetTerminalCircuit v place)) ψ x else 0) at h
  rw [h]
  by_cases hReply : reply = (fun _ => false)
  · rw [if_pos hReply,if_pos hReply.symm,gadgetTerminalCircuit_embed]
    exact gadgetTerminalCircuit_run v e ψ x
  · rw [if_neg hReply,if_neg (fun he => hReply he.symm)]

end QSampVerif
