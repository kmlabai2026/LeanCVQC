import Theorems.Lem_QSampVerif_ProtocolTargetHadamardPrefix
import Theorems.Lem_QSampVerif_ProtocolTargetCCZAcceptedCut

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ CCZInjection

/-- The two H feedback calls agree when they read the same physical
packet keys, live table and clipped original Bell report. -/
theorem targetHadamardStep_eq_of_report {step feedback context : Str → Str}
    (hStep : ∀ ctx retained i live, step (tup [tup [tup [ctx,retained],unary i],live]) =
      feedback (tup [tup [ctx,unary i],live]))
    (hFeedback : TargetHadamardTranscriptAdvanceSpec feedback)
    {v depth ambient lam base sourceRounds : ℕ} {C : TargetCircuit} {plans : List MBQCCopyPlan}
    (V : ClassicalVerifier) (leftTape rightTape : Str) (left right : List (Str × Str)) (start : ℕ)
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q) (L : PreparationLeafPlacement .hadamard v base ambient sourceRounds plans)
    (keys roster live : List Str) (hLeaf : 0 < L.selected.length) (hLive : q.val < live.length)
    (hFit : 4^depth ≤ L.selected.length)
    (hWidths : ∀ j : Fin L.selected.length, mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans)
      (L.copyIndex j).val 0+PreparationTreeKind.hadamard.resourceRows v ≤ keys.length)
    (hDigits : ∀ w ∈ keys, w.length ≤ 2)
    (hRoster : roster[targetInstructionRosterBase lam C i.val]? = some (distillationKeyRecords (L.distillationBank keys)))
    (data : Fin (3*7^v) → Fin ambient) (π : Equiv.Perm (Positions v)) (key : Pad (Positions v))
    (hData : live[q.val] = targetLivePacket data key) (retainedL retainedR : Str) :
    let x := commonInput lam C
    let slot := start+targetReadGateStart lam C i.val
    let viewL := V.view x leftTape left
    let viewR := V.view x rightTape right
    let code (view : Str) := tup [view,unary (7^v),unary (3*7^v),unary (4^depth),wireList (List.ofFn (flatTrapPermutation π)),
      tup roster,unary start]
    context viewL = code viewL → context viewR = code viewR →
    ∀ (hL : slot < left.length) (hR : slot < right.length),
    (left[slot]'hL).2.take (V.msgBound x) = (right[slot]'hR).2.take (V.msgBound x) →
    step (tup [tup [tup [context viewL,retainedL],unary i.val],tup live]) =
      step (tup [tup [tup [context viewR,retainedR],unary i.val],tup live]) := by
  intro x slot viewL viewR code hContextL hContextR hL hR hRaw
  have hFirst := hFeedback V lam C leftTape i q L keys roster live depth hLeaf data π key left start hLive hL
    hGate hData hFit hWidths hDigits hRoster
  have hSecond := hFeedback V lam C rightTape i q L keys roster live depth hLeaf data π key right start hLive hR
    hGate hData hFit hWidths hDigits hRoster
  rw [hStep,hStep,hContextL,hContextR]
  change feedback (tup [tup [code viewL,unary i.val],tup live]) =
    feedback (tup [tup [code viewR,unary i.val],tup live])
  rw [hFirst,hSecond]
  change (let raw := (left[slot]'hL).2.take (V.msgBound x); _) =
    (let raw := (right[slot]'hR).2.take (V.msgBound x); _)
  rw [hRaw]

/-- Two views realize the same completed target CCZ update when they
prepare the same typed injection geometry and read the same ten raw
measurements. Their earlier report words are immaterial. -/
theorem targetCCZAdvance_eq_of_reports {prepare finish bounds step : Str → Str}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hFinish : TargetCCZTranscriptAdvanceSpec split tracks finish)
    (hStep : TargetCCZAdvanceFromViewSpec prepare finish bounds step)
    {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
    (incoming : Fin 6 → Str) (G : TargetCCZInjectionGeometry R incoming ambient)
    (fallback : Fin 6 → NativeRosterKeyOrigin v roster) (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
    (keys : RegisterKeys v 6) (hIncoming : ∀ r, incoming r = targetLivePacket (fun j => G.incomingPlace (r,j)) (keys r))
    (V : ClassicalVerifier) lam C (leftTape rightTape : Str) (left right : List (Str × Str)) (prefixStart gates reports : ℕ)
    (i : Fin (compiledTargetWord lam C).length) (operands : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C)))
    (live : List Str) (hLive : ∀ r, (operands r).val < live.length) (contextL contextR retainedL retainedR : Str)
    (hGate : (compiledTargetWord lam C)[i] = .ccz (operands 0) (operands 1) (operands 2))
    (hData : ∀ r : Fin 3, incoming ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (.inr r)) = live[(operands r).val]'(hLive r)) :
    let x := commonInput lam C
    let start := prefixStart+targetReadGateStart lam C i.val
    start+10 ≤ left.length → start+10 ≤ right.length →
    let header := tup [unary (3*7^v),unary (4^height),unary base,tup roster]
    let rows := tup (List.ofFn incoming)
    let origins := tup (List.ofFn fun r => (fallback r).code)
    let replay := targetCCZReplayRequestContext header rows origins (unary (7^v))
      (wireList (List.ofFn (flatTrapPermutation π))) (tup (List.ofFn fun g => [order g]))
    let complete := tup [header,rows,origins,wireList (List.ofFn operands),tup live]
    let viewL := V.view x leftTape left
    let viewR := V.view x rightTape right
    prepare (tup [contextL,unary i.val,retainedL,tup live]) =
      encOpt (some (tup [viewL,unary i.val,unary (3*7^v),rows,replay,complete,unary prefixStart])) →
    prepare (tup [contextR,unary i.val,retainedR,tup live]) =
      encOpt (some (tup [viewR,unary i.val,unary (3*7^v),rows,replay,complete,unary prefixStart])) →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    (∀ r < 10, (left.getD (start+r) ([],[])).2.take (V.msgBound x) =
      (right.getD (start+r) ([],[])).2.take (V.msgBound x)) →
    step (tup [tup [tup [contextL,retainedL],unary i.val],tup live]) =
      step (tup [tup [tup [contextR,retainedR],unary i.val],tup live]) := by
  intro x start hFitL hFitR header rows origins replay complete viewL viewR hL hR hBounds hRaw
  have hFirst := targetCCZAdvance_onTypedView split tracks hFinish hStep R incoming G fallback π order keys hIncoming
    V lam C leftTape left prefixStart gates reports i operands live hLive contextL retainedL hGate hData hFitL hL hBounds
  have hSecond := targetCCZAdvance_onTypedView split tracks hFinish hStep R incoming G fallback π order keys hIncoming
    V lam C rightTape right prefixStart gates reports i operands live hLive contextR retainedR hGate hData hFitR hR hBounds
  let advance := targetCCZNativeAdvance G fallback split tracks π order
  let seed := some (targetCCZInitialKeyState G.incomingPlace keys)
  let raw (tr : List (Str × Str)) (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take (V.msgBound x))
  let state (tr : List (Str × Str)) := (List.range 10).foldl (fun s r => s.bind (advance r (raw tr r))) seed
  let result (s : NativeCCZKeyState v) :=
    let member := s.verifierState.member 0 0
    let place := targetCCZSurvivorPlacement G member
    let origin (r : Fin 3) := targetCCZUseKeyOrigin R fallback member (targetCCZSurvivorChoice r)
    tup (targetCCZLiveUpdate operands (fun r => targetLivePacket (fun j => place (r,j)) (s.live place origin r)) live)
  have hAt (tr : List (Str × Str)) (r : ℕ) : raw tr r = (tr.getD (start+r) ([],[])).2.take (V.msgBound x) := by
    unfold raw
    rw [List.getD_eq_getElem?_getD]
    cases tr[start+r]? <;> rfl
  have hState : state left = state right := by
    have hf (rs : List ℕ) (s : Option (NativeCCZKeyState v)) (h : ∀ r ∈ rs, r < 10) :
        rs.foldl (fun s r => s.bind (advance r (raw left r))) s = rs.foldl (fun s r => s.bind (advance r (raw right r))) s := by
      induction rs generalizing s with
      | nil => rfl
      | cons r rs ih =>
        have hValue : raw left r = raw right r := by
          rw [hAt,hAt,hRaw r (h r List.mem_cons_self)]
        rw [List.foldl_cons,List.foldl_cons,hValue]
        exact ih _ (fun j hj => h j (List.mem_cons_of_mem _ hj))
    exact hf (List.range 10) seed (fun r hr => List.mem_range.mp hr)
  change step _ = encOpt ((state left).map result) at hFirst
  change step _ = encOpt ((state right).map result) at hSecond
  rw [hFirst,hSecond,hState]

end QSampVerif
