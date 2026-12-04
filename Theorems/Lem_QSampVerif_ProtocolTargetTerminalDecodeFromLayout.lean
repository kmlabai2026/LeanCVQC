import Theorems.Lem_QSampVerif_ProtocolTargetNativeGuard
import Theorems.Lem_QSampVerif_ProtocolTargetGoodTerminalTranscript

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open NativeFixedTranscript

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- Actual accepted terminal samples require the complete original
clipped Z replies, and fix the decoded bits on the final carried keys. -/
theorem targetTerminalDecode_onSuccessfulLayout {v depth ambient lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (chart : LivePreparedRoster v depth (Width lam C) (targetInstructionRosterBase lam C (Last lam C)) (protocolPreparationJobs lam C))
    (pads : RegisterKeys v (Width lam C))
    (V : ClassicalVerifier) (tape : Str) (start : ℕ) (tr : Transcript) (current : Option Str)
    (output : Qubits C.outW.length) :
    let x := commonInput lam C
    let cap := V.msgBound x
    let clock := targetReadGateStart lam C (Last lam C)
    let reply := fun j : Fin C.outW.length => (tr.getD (start+clock+j.val) ([],[])).2.take cap
    TargetFinalOutputOnLiveTable (ambient := ambient) V lam C start tape tr π current →
    current = some (tup (chart.rows global pads)) →
    V.output (V.view x tape tr) = some (List.ofFn output) →
    ∀ j : Fin C.outW.length, 3*7^v ≤ (reply j).length ∧
      MeasurementBasis.z.decode v π (pads (targetOutputSelection lam C hOut j))
        (nativeRawPacket (reports := 1) (fun r => (reply j).getD r.val false) 0) = some (output j) := by
  intro x cap clock reply hOutput hTable hAccept j
  let wires := targetTerminalWires lam C
  let live := chart.rows global pads
  let place (i : Fin wires.length) (w : Fin (3*7^v)) := global (chart.place (wires[i],w))
  let key (i : Fin wires.length) := pads wires[i]
  have hLive (i : Fin wires.length) : wires[i].val < live.length := by
    simpa only [live,LivePreparedRoster.rows,targetLiveRecords_length] using wires[i].isLt
  have hRows (i : Fin wires.length) : live[wires[i].val]'(hLive i) = targetLivePacket (place i) (key i) := targetLiveRecords_at _ _ _
  let E : Fin wires.length ≃ Fin C.outW.length := finCongr (targetTerminalWires_length lam C)
  have hReply (i : Fin wires.length) : (tr.getD (protocolTargetTerminalStart start lam C+i.val) ([],[])).2.take cap = reply (E i) := rfl
  have h := (targetFinalOutputOnLiveTable_literalGuard V lam C start tape tr π current hOutput
    live place key hLive hRows (Or.inr hTable) (fun i => reply (E i)) hReply output).mp hAccept
  let i := E.symm j
  have he : E i = j := E.apply_symm_apply j
  have hKey : key i = pads (targetOutputSelection lam C hOut (E i)) := congrArg pads (targetOutputSelection_get lam C hOut i)
  have hRead := h.2 i
  change (if 3*7^v ≤ (reply (E i)).length then
    MeasurementBasis.z.decode v π (key i) (nativeRawPacket (reports := 1) (fun r => (reply (E i)).getD r.val false) 0)
    else none) = some (output (E i)) at hRead
  rw [hKey,he] at hRead
  split at hRead
  · exact ⟨by assumption,hRead⟩
  · contradiction

end QSampVerif
