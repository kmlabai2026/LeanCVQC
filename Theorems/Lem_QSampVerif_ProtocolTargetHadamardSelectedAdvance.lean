import Theorems.Lem_QSampVerif_ProtocolTargetHadamardTypedStep

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ CCZInjection

/-- On the specified strict Bell row, the original H feedback installs
its actual second resource endpoint with the decoded outgoing pad. -/
theorem targetHadamardAdvance_clipped_onDecoded {step feedback context : Str → Str}
    (hStep : ∀ ctx retained i live, step (tup [tup [tup [ctx,retained],unary i],live]) =
      feedback (tup [tup [ctx,unary i],live]))
    (hFeedback : TargetHadamardTranscriptAdvanceSpec feedback)
    {v depth ambient lam : ℕ} {C : TargetCircuit}
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q)
    {base sourceRounds : ℕ} {plans : List MBQCCopyPlan}
    (L : PreparationLeafPlacement .hadamard v base ambient sourceRounds plans)
    (keys roster live : List Str) (hLeaf : 0 < L.selected.length) (hFit : 4^depth ≤ L.selected.length)
    (hWidths : ∀ j : Fin L.selected.length, mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans)
      (L.copyIndex j).val 0+PreparationTreeKind.hadamard.resourceRows v ≤ keys.length)
    (hDigits : ∀ w ∈ keys, w.length ≤ 2)
    (hRoster : roster[targetInstructionRosterBase lam C i.val]? = some (distillationKeyRecords (L.distillationBank keys)))
    (data : Fin (3*7^v) → Fin ambient) (input : Pad (Positions v))
    (hLive : q.val < live.length) (hAt : live[q.val] = targetLivePacket data input)
    (V : ClassicalVerifier) tape (tr : List (Str × Str)) (start : ℕ) (π : Equiv.Perm (Positions v)) (retained : Str)
    (hRound : start+targetReadGateStart lam C i.val < tr.length) (b : BellLabel) :
    let x := commonInput lam C
    let view := V.view x tape tr
    let raw := (tr[start+targetReadGateStart lam C i.val]'hRound).2.take (V.msgBound x)
    let first := distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
      (L.distillationBank keys) 0 depth ⟨0,by decide⟩
    let second := distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
      (L.distillationBank keys) 0 depth ⟨1,by decide⟩
    context view = tup [view,unary (7^v),unary (3*7^v),unary (4^depth),wireList (List.ofFn (flatTrapPermutation π)),
      tup roster,unary start] →
    2*(3*7^v) ≤ raw.length →
    decodeBell v π input first (nativeBellRawPair (pairs := 1) (fun j => raw.getD j.val false) 0) = some b →
    step (tup [tup [tup [context view,retained],unary i.val],tup live]) =
      encOpt (some (tup (live.set q.val (targetLivePacket (preparationLeafPacket L ⟨0,hLeaf⟩ ⟨1,by decide⟩)
        (absorbLogicalFrame π second b.1 b.2))))) := by
  intro x view raw first second hContext hWidth hDecode
  have h := hFeedback V lam C tape i q L keys roster live depth hLeaf data π input tr start hLive hRound
    hGate hAt hFit hWidths hDigits hRoster
  rw [hStep,hContext,h,if_pos hWidth,hDecode,Option.map_some]

end QSampVerif
