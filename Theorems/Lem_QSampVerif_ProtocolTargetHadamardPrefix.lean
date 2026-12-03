import Theorems.Lem_QSampVerif_ProtocolTargetHadamardTypedStep

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ CCZInjection

/-- Extending a view beyond the H Bell read does not change its
authenticated live-table transition. Both views use the original H
packet records and the same clipped report coordinate. -/
theorem targetHadamardStep_take_completed {step feedback context : Str → Str}
    (hStep : ∀ ctx retained i live, step (tup [tup [tup [ctx,retained],unary i],live]) =
      feedback (tup [tup [ctx,unary i],live]))
    (hFeedback : TargetHadamardTranscriptAdvanceSpec feedback)
    {v depth ambient lam base sourceRounds : ℕ} {C : TargetCircuit} {plans : List MBQCCopyPlan}
    (V : ClassicalVerifier) (tape : Str) (tr : List (Str × Str)) (start cut : ℕ)
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q) (L : PreparationLeafPlacement .hadamard v base ambient sourceRounds plans)
    (keys roster live : List Str) (hLeaf : 0 < L.selected.length) (hLive : q.val < live.length)
    (hFit : 4^depth ≤ L.selected.length)
    (hWidths : ∀ j : Fin L.selected.length, mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans)
      (L.copyIndex j).val 0+PreparationTreeKind.hadamard.resourceRows v ≤ keys.length)
    (hDigits : ∀ w ∈ keys, w.length ≤ 2)
    (hRoster : roster[targetInstructionRosterBase lam C i.val]? = some (distillationKeyRecords (L.distillationBank keys)))
    (data : Fin (3*7^v) → Fin ambient) (π : Equiv.Perm (Positions v)) (key : Pad (Positions v))
    (hData : live[q.val] = targetLivePacket data key)
    (retained₁ retained₂ : Str)
    (hClock : start+targetReadGateStart lam C i.val < cut) (hCut : cut ≤ tr.length) :
    let x := commonInput lam C
    let full := V.view x tape tr
    let past := V.view x tape (tr.take cut)
    let code (view : Str) := tup [view,unary (7^v),unary (3*7^v),unary (4^depth),wireList (List.ofFn (flatTrapPermutation π)),
      tup roster,unary start]
    context full = code full →
    context past = code past →
    step (tup [tup [tup [context full,retained₁],unary i.val],tup live]) =
      step (tup [tup [tup [context past,retained₂],unary i.val],tup live]) := by
  intro x full past code hFull hPast
  let slot := start+targetReadGateStart lam C i.val
  have hFullFit : slot < tr.length := hClock.trans_le hCut
  have hPastFit : slot < (tr.take cut).length := by rw [List.length_take,Nat.min_eq_left hCut]; exact hClock
  have hFirst := hFeedback V lam C tape i q L keys roster live depth hLeaf data π key tr start hLive hFullFit hGate hData hFit hWidths hDigits hRoster
  have hSecond := hFeedback V lam C tape i q L keys roster live depth hLeaf data π key (tr.take cut) start hLive hPastFit
    hGate hData hFit hWidths hDigits hRoster
  rw [hStep,hStep,hFull,hPast]
  change feedback (tup [tup [code full,unary i.val],tup live]) = feedback (tup [tup [code past,unary i.val],tup live])
  rw [hFirst,hSecond]
  have hRaw : ((tr.take cut)[slot]'hPastFit).2.take (V.msgBound x) = (tr[slot]'hFullFit).2.take (V.msgBound x) := by
    rw [List.getElem_take]
  change (let raw := (tr[slot]'hFullFit).2.take (V.msgBound x); _) =
    (let raw := ((tr.take cut)[slot]'hPastFit).2.take (V.msgBound x); _)
  rw [hRaw]

end QSampVerif
