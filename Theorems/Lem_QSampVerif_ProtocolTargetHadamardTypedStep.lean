import Theorems.Lem_QSampVerif_ProtocolTargetHadamardGeometry
import Theorems.Lem_QSampVerif_ProtocolTargetHadamardTranscript
import Theorems.Lem_QSampVerif_ProtocolTargetViewCallbacks

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ CCZInjection

/-- A successful literal H feedback step yields the typed next live
chart with the exact teleportation frame from the clipped Bell report. -/
theorem targetHadamardStep_preservesTypedChart {step feedback context : Str → Str}
    (hStep : ∀ ctx retained i live, step (tup [tup [tup [ctx,retained],unary i],live]) =
      feedback (tup [tup [ctx,unary i],live]))
    (hFeedback : TargetHadamardTranscriptAdvanceSpec feedback)
    {v depth ambient lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q)
    (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (old : Fin (ambientWidth C.n (targetTicketBits lam C)) → Pad (Positions v))
    {base sourceRounds : ℕ} {plans : List MBQCCopyPlan}
    (L : PreparationLeafPlacement .hadamard v base ambient sourceRounds plans)
    (keys roster : List Str) (hLeaf : 0 < L.selected.length)
    (hFit : 4^depth ≤ L.selected.length)
    (hWidths : ∀ j : Fin L.selected.length, mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans)
      (L.copyIndex j).val 0+PreparationTreeKind.hadamard.resourceRows v ≤ keys.length)
    (hDigits : ∀ w ∈ keys, w.length ≤ 2)
    (hRoster : roster[targetInstructionRosterBase lam C i.val]? = some (distillationKeyRecords (L.distillationBank keys)))
    (hWire : ∀ j, preparationLeafPacket L ⟨0,hLeaf⟩ ⟨1,by decide⟩ j =
      global (targetHadamardResourceAddress v depth lam C i q hGate (1,j)))
    (V : ClassicalVerifier) tape (tr : List (Str × Str)) (start : ℕ) (π : Equiv.Perm (Positions v)) (retained state : Str)
    (hRound : start+targetReadGateStart lam C i.val < tr.length) :
    let x := commonInput lam C
    let view := V.view x tape tr
    let live := chart.rows global old
    context view = tup [view,unary (7^v),unary (3*7^v),unary (4^depth),wireList (List.ofFn (flatTrapPermutation π)),
      tup roster,unary start] →
    targetVerifierOption (step (tup [tup [tup [context view,retained],unary i.val],tup live])) = some state →
    ∃ (next : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C (i.val+1)) (protocolPreparationJobs lam C))
      (pads : Fin (ambientWidth C.n (targetTicketBits lam C)) → Pad (Positions v)),
      state = tup (next.rows global pads) := by
  intro x view live hContext hReply
  let data (j : Fin (3*7^v)) := global (chart.place (q,j))
  have hLive : q.val < live.length := by simpa only [live,LivePreparedRoster.rows,targetLiveRecords_length] using q.isLt
  have hAt : live[q.val] = targetLivePacket data (old q) := targetLiveRecords_at _ _ _
  have hF := hFeedback V lam C tape i q L keys roster live depth hLeaf data π (old q) tr start hLive hRound
    hGate hAt hFit hWidths hDigits hRoster
  rw [hStep,hContext,hF] at hReply
  let raw := (tr[start+targetReadGateStart lam C i.val]'hRound).2.take (V.msgBound x)
  let firstKey := distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
    (L.distillationBank keys) 0 depth ⟨0,by decide⟩
  let secondKey := distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
    (L.distillationBank keys) 0 depth ⟨1,by decide⟩
  let b := decodeBell v π (old q) firstKey (nativeBellRawPair (pairs := 1) (fun j => raw.getD j.val false) 0)
  let output (pair : Bool × Bool) := targetLivePacket (preparationLeafPacket L ⟨0,hLeaf⟩ ⟨1,by decide⟩)
    (absorbLogicalFrame π secondKey pair.1 pair.2)
  change targetVerifierOption (if 2*(3*7^v) ≤ raw.length then encOpt (b.map fun p => tup (live.set q.val (output p)))
    else [false]) = some state at hReply
  split at hReply
  · rw [targetVerifierOption_encOpt] at hReply
    cases hB : b with
    | none => rw [hB] at hReply; contradiction
    | some pair =>
      rw [hB,Option.map_some,Option.some.injEq] at hReply
      have hCut : targetInstructionRosterBase lam C i.val < targetInstructionRosterBase lam C (i.val+1) := by
        rw [targetInstructionRosterBase_succ]
        have he : PhysicalEmitter.gateTag (compiledTargetWord lam C)[i] = false := by rw [hGate]; rfl
        rw [he]
        simp [gatePreparationJobs]
      obtain ⟨next,hNext⟩ := targetHadamardLiveGeometry_update i q hGate chart global old
        (absorbLogicalFrame π secondKey pair.1 pair.2) hCut
      have hEndpoint : preparationLeafPacket L ⟨0,hLeaf⟩ ⟨1,by decide⟩ = fun j =>
          global (targetHadamardResourceAddress v depth lam C i q hGate (1,j)) := funext hWire
      let operand : Fin 1 ↪ Fin (ambientWidth C.n (targetTicketBits lam C)) := ⟨fun _ => q,fun _ _ _ => Subsingleton.elim _ _⟩
      let pads := LivePreparedRoster.replaceKeys operand old (fun _ => absorbLogicalFrame π secondKey pair.1 pair.2)
      refine ⟨next,pads,hReply.symm.trans (congrArg tup ?_)⟩
      unfold output
      rw [hEndpoint]
      exact hNext
  · contradiction

end QSampVerif
