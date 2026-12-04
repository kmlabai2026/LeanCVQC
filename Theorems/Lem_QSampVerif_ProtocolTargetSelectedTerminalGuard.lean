import Theorems.Lem_QSampVerif_ProtocolTargetSelectedReplay
import Theorems.Lem_QSampVerif_ProtocolTargetNativeGuard
import Theorems.Lem_QSampVerif_ProtocolTargetGoodTerminalTranscript

set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 10000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open NativeFixedTranscript

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length

/-- The terminal guard on the original pad tape is exactly the original
verifier output after the certified final live replay. -/
theorem targetSelectedTerminalOutput_iff {v depth ambient lam proverWidth : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (p : OriginalTargetPadTape π split tracks b)
    (input : TargetSelectedPhysicalInput v lam C ambient)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool)
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (V : ClassicalVerifier) (tape : Str) (start : ℕ) (tr : Transcript) (current : Option Str)
    (native : ℕ → RoundStep proverWidth) (raw : ∀ k, Qubits (native k).outW.length)
    (output : Qubits C.outW.length) :
    let x := commonInput lam C
    let cap := V.msgBound x
    let clock := targetReadGateStart lam C (Last lam C)
    let final := targetGatePadStateAt π split tracks b p (Last lam C) le_rfl
    let reply := fun j : Fin C.outW.length => (List.ofFn (raw (clock+j.val))).take cap
    TargetFinalOutputOnLiveTable (ambient := ambient) V lam C start tape tr π current →
    TargetSelectedReplayBoundary input selected global final current →
    (∀ j : Fin C.outW.length, (tr.getD (start+clock+j.val) ([],[])).2.take cap = reply j) →
    (∀ j : Fin C.outW.length, 3*7^v ≤ (reply j).length) →
    (V.output (V.view x tape tr) = some (List.ofFn output) ↔
      ∀ j : Fin C.outW.length,
        MeasurementBasis.z.decode v π (padComponents _ (final.remaining.1 (targetOutputSelection lam C hOut j)))
          (nativeRawPacket (reports := 1) (fun r => (reply j).getD r.val false) 0) = some (output j)) := by
  intro x cap clock final reply hOutput hFinal hRaw hFits
  obtain ⟨chart,hTable,_⟩ := hFinal
  let wires := targetTerminalWires lam C
  let pads := padComponents (Positions v) ∘ final.live
  let live := chart.rows global pads
  let place (i : Fin wires.length) (w : Fin (3*7^v)) := global (chart.place (wires[i],w))
  let key (i : Fin wires.length) := pads wires[i]
  have hLive (i : Fin wires.length) : wires[i].val < live.length := by
    simpa only [live,LivePreparedRoster.rows,targetLiveRecords_length] using wires[i].isLt
  have hRows (i : Fin wires.length) : live[wires[i].val]'(hLive i) = targetLivePacket (place i) (key i) :=
    targetLiveRecords_at _ _ _
  let E : Fin wires.length ≃ Fin C.outW.length := finCongr (targetTerminalWires_length lam C)
  have hReply (i : Fin wires.length) : (tr.getD (protocolTargetTerminalStart start lam C+i.val) ([],[])).2.take cap = reply (E i) :=
    hRaw (E i)
  have h := targetFinalOutputOnLiveTable_literalGuard V lam C start tape tr π current hOutput
    live place key hLive hRows (Or.inr hTable) (fun i => reply (E i)) hReply output
  refine h.trans ?_
  rw [hTable]
  have hKey (i : Fin wires.length) : key i = padComponents _ (final.remaining.1 (targetOutputSelection lam C hOut (E i))) := by
    rw [TargetGatePadState.remaining_live_final]
    exact congrArg pads (targetOutputSelection_get lam C hOut i)
  have hPred (i : Fin wires.length) : (if 3*7^v ≤ (reply (E i)).length then
      MeasurementBasis.z.decode v π (key i) (nativeRawPacket (reports := 1) (fun r => (reply (E i)).getD r.val false) 0)
      else none) = some (output (Fin.cast (targetTerminalWires_length lam C) i)) ↔
      MeasurementBasis.z.decode v π (padComponents _ (final.remaining.1 (targetOutputSelection lam C hOut (E i))))
        (nativeRawPacket (reports := 1) (fun r => (reply (E i)).getD r.val false) 0) = some (output (E i)) := by
    rw [if_pos (hFits _),hKey]
    rfl
  rw [forall_congr' hPred]
  exact ⟨fun h j => by simpa only [E.apply_symm_apply] using h.2 (E.symm j),fun h => ⟨rfl,fun i => h (E i)⟩⟩

end QSampVerif
