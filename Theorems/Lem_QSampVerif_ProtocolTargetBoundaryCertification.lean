import Theorems.Lem_QSampVerif_ProtocolTargetBoundaryPrograms

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout TrapCode Distillation
open NativeProgramEncoding

/-- The actual view callback emits the physical Bell read on the
current data packet and the first endpoint of the original H job. -/
def TargetHadamardSendSpec (context bounds send : Str → Str) : Prop :=
  ∀ {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
    (V : ClassicalVerifier) lam C tape (tr : List (Str × Str))
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (place : Fin 2 × Fin (3*7^v) ↪ Fin ambient) (dataKey : Pad (Positions v))
    (L : PreparationLeafPlacement .hadamard v base ambient sourceRounds plans)
    (keys roster live : List Str) (height start gates reports : ℕ) (perm : Str)
    (hLeaf : 0 < L.selected.length) (hLive : q.val < live.length),
    (compiledTargetWord lam C)[i] = .h q →
    live[q.val] = targetLivePacket (fun j => place (0,j)) dataKey →
    (∀ j, preparationLeafPacket L ⟨0,hLeaf⟩ ⟨0,by decide⟩ j = place (1,j)) →
    4^height ≤ L.selected.length →
    (∀ j : Fin L.selected.length, mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans)
      (L.copyIndex j).val 0+PreparationTreeKind.hadamard.resourceRows v ≤ keys.length) →
    (∀ w ∈ keys, w.length ≤ 2) →
    roster[targetInstructionRosterBase lam C i.val]? = some (distillationKeyRecords (L.distillationBank keys)) →
    2*(3*7^v) ≤ gates → 2*(3*7^v) ≤ reports →
    let x := commonInput lam C
    let view := V.view x tape tr
    context view = tup [view,unary (7^v),unary (3*7^v),unary (4^height),perm,tup roster,unary start] →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    send (TargetReadRound.callbackInput (.hadamard i.val) (tup [view,tup live])) =
      evalProgram ambient gates reports (nativeBellReadEval (pairs := 1) place) le_rfl

/-- The terminal callback reads just the live packet of the designated
output wire, in the original output sequence. -/
def TargetTerminalSendSpec (context bounds send : Str → Str) : Prop :=
  ∀ {v ambient : ℕ} (V : ClassicalVerifier) lam C tape (tr : List (Str × Str))
    (i : Fin (targetTerminalWires lam C).length) (place : Fin 1 × Fin (3*7^v) ↪ Fin ambient)
    (key : Pad (Positions v)) (live roster : List Str) (height start gates reports : ℕ) (perm : Str)
    (hLive : ((targetTerminalWires lam C)[i]).val < live.length),
    live[((targetTerminalWires lam C)[i]).val] = targetLivePacket (fun j => place (0,j)) key →
    3*7^v ≤ reports →
    let x := commonInput lam C
    let view := V.view x tape tr
    context view = tup [view,unary (7^v),unary (3*7^v),unary (4^height),perm,tup roster,unary start] →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    send (TargetReadRound.callbackInput (.terminalZ i.val) (tup [view,tup live])) =
      evalProgram ambient gates reports (nativePacketReadEval .z place) le_rfl

/-- Bind both uniform view callbacks to their original native quantum
commands whenever the accepted live geometry supplies the typed rows. -/
theorem targetBoundaryPrograms_polytime {context bounds : Str → Str}
    (hContext : PolyTimeComputable context) (hBounds : PolyTimeComputable bounds) :
    ∃ hadamard terminal : Str → Str,
      PolyTimeComputable hadamard ∧ PolyTimeComputable terminal ∧
      TargetHadamardSendSpec context bounds hadamard ∧ TargetTerminalSendSpec context bounds terminal := by
  obtain ⟨prepare,hPrepare,hPrep⟩ := targetHadamardPreparedPackets_polytime
  obtain ⟨directH,hDirectH,hH⟩ := targetHadamardLiveCommand_polytime
  obtain ⟨directZ,hDirectZ,hZ⟩ := targetTerminalLiveCommand_polytime
  obtain ⟨emitH,emitZ,hEmitH,hEmitZ,hAt⟩ := targetHZProgramsFromView_polytime hContext hBounds hPrepare hDirectH hDirectZ
  refine ⟨emitH,emitZ,hEmitH,hEmitZ,?_,?_⟩
  · intro v base ambient sourceRounds plans V lam C tape tr i q place dataKey L keys roster live height start gates reports perm hLeaf hLive
      hInstr hData hResource hFit hWidths hDigits hRoster hGates hReports x view hCtx hBounds
    have hModel := (hAt V lam C tape tr i.val (tup live) perm (7^v) (3*7^v) (4^height) start ambient gates reports roster hCtx hBounds).1
    let firstKey := distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
      (L.distillationBank keys) 0 height ⟨0,by decide⟩
    let second := targetPreparedPacketRecord L keys height hLeaf ⟨1,by decide⟩
    have hPrepared : prepare (tup [x,unary i.val,unary (3*7^v),unary (4^height),tup roster]) =
        tup [targetLivePacket (fun j => place (1,j)) firstKey,second] := by
      rw [hPrep lam C i q L keys roster height hLeaf hInstr hFit hWidths hDigits hRoster]
      have hFirst : targetPreparedPacketRecord L keys height hLeaf ⟨0,by decide⟩ =
          targetLivePacket (fun j => place (1,j)) firstKey := by
        unfold targetPreparedPacketRecord targetLivePacket
        have hAt : (⇑(preparationLeafPacket L ⟨0,hLeaf⟩ ⟨0,by decide⟩)) = fun j => place (1,j) :=
          funext hResource
        rw [hAt]
      change tup [targetPreparedPacketRecord L keys height hLeaf ⟨0,by decide⟩,second] = _
      rw [hFirst]
    change emitH (tup [unary i.val,unary 0,tup [view,tup live]]) = _
    rw [hModel,hPrepared]
    exact hH lam C i q place dataKey firstKey second gates reports live hLive hInstr hData hGates hReports
  · intro v ambient V lam C tape tr i place key live roster height start gates reports perm hLive hRow hFit x view hCtx hBounds
    have hModel := (hAt V lam C tape tr i.val (tup live) perm (7^v) (3*7^v) (4^height) start ambient gates reports roster hCtx hBounds).2
    change emitZ (tup [unary i.val,unary 0,tup [view,tup live]]) = _
    rw [hModel]
    exact hZ lam C i place key gates reports live hLive hRow hFit

end QSampVerif
