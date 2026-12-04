import Theorems.Lem_QSampVerif_ProtocolTargetSelectedBoundaryCommand
import Theorems.Lem_QSampVerif_ProtocolTargetSelectedCCZKeys
import Theorems.Lem_QSampVerif_ProtocolTargetCCZSelectedAdvance

set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 13500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- An arbitrary strict CCZ gate uses the common original selected
physical commands at all ten cuts. The actual advance installs the
original pad-cut keys on the same three physical survivors. -/
theorem targetCCZSelectedStep_onRootedChart {context prepare bounds feedback step command send : Str → Str}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hFeedback : TargetCCZTranscriptAdvanceSpec split tracks feedback)
    (hStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds step)
    (hCommand : TargetCCZTranscriptCommandSpec split tracks command)
    (hSend : TargetCCZSendFromViewSpec context prepare command bounds send)
    {v depth ambient lam : ℕ} {C : TargetCircuit} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (chart : LivePreparedRoster v depth (Width lam C) before.length (cczGlobalJobs depth before after))
    (A : TargetCCZAuxiliaryBank v before.length depth P.roster) (incoming : Fin 6 → Str)
    (G : TargetCCZInjectionGeometry A incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v P.roster)
    (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool) (keys : RegisterKeys v 6)
    (hIncoming : ∀ r, incoming r = targetLivePacket (fun j => G.incomingPlace (r,j)) (keys r))
    (hFreshPlace : ∀ p j, G.place (.inr p,j) = P.targetUseFreshPlacement (p,j))
    (V : ClassicalVerifier) (tape : Str) (tr : List (Str × Str)) (start gates reports : ℕ)
    (i : TargetCCZIndex lam C) (operand : Fin 3 ↪ Fin (Width lam C))
    (hGate : (compiledTargetWord lam C)[i.val] = .ccz (operand 0) (operand 1) (operand 2))
    (old : Fin (Width lam C) → Report v × Report v) (fresh : TargetCCZPhysicalFreshPads v)
    (hKey : targetCCZBankKey G fallback (targetCCZInitialKeyState G.incomingPlace keys) =
      targetCCZSelectedGateKeys operand (padComponents _ ∘ old) fresh)
    (decoded : UseDecodedRecord) (input : TargetSelectedPhysicalInput v lam C ambient)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool) (retained : Str) :
    let x := commonInput lam C
    let view := V.view x tape tr
    let k := start+targetReadGateStart lam C i.val.val
    let member := orderedNativeUseMembers (useDecodedBit decoded.2.2) order
    let global := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
      (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit
    let liveKeys := padComponents (Positions v) ∘ old
    let live := chart.rows global liveKeys
    let localKey := targetCCZOriginalUsePads tracks member (targetCCZSelectedGateKeys operand liveKeys fresh)
    let raw (j : ℕ) := ((((tr[k+j]?).map Prod.snd).getD []).take (V.msgBound x))
    let liveCount (r : Fin 3) : (operand r).val < live.length := by simpa only [live,LivePreparedRoster.rows,targetLiveRecords_length] using (operand r).isLt
    let header := tup [unary (3*7^v),unary (4^depth),unary before.length,tup P.roster]
    let rows := tup (List.ofFn incoming)
    let origins := tup (List.ofFn fun r => (fallback r).code)
    let replay := targetCCZReplayRequestContext header rows origins (unary (7^v))
      (wireList (List.ofFn (flatTrapPermutation π))) (tup (List.ofFn fun g => [order g]))
    let complete := tup [header,rows,origins,wireList (List.ofFn operand),tup live]
    let cut := targetInstructionRosterBase lam C (i.val.val+1)
    before.length+cczEvaluationJobs.length ≤ cut → k+10 ≤ tr.length →
    (∀ r : Fin 3, incoming ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (.inr r)) = live[(operand r).val]'(liveCount r)) →
    (∀ j ∈ view :: List.ofFn (fun s : Fin 10 => V.view x tape (tr.take (k+s.val))),
      prepare (tup [context j,unary i.val.val,retained,tup live]) =
        encOpt (some (tup [j,unary i.val.val,unary (3*7^v),rows,replay,complete,unary start]))) →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
    (∀ s : Fin 10, (cczUseReadWord s).length*(3*7^v) ≤ (raw s).length) →
    decodeNativeUse split tracks π (originalNativeUseAux localKey) (originalNativeUseKeys localKey)
      (useBankRawRecord (targetCCZClippedBankReports v (fun s => raw s))) = some decoded →
    (∀ g, member g = selected (i,g)) →
    input.bank i operand (input.liveAt selected i.val.val) = G.place →
    (∀ j w, global (chart.place (j,w)) = input.liveAt selected i.val.val (j,w)) →
    (∀ s : Fin 10, let past := V.view x tape (tr.take (k+s.val))
      send (tup [TargetReadRound.callbackInput (.ccz i.val.val s) (tup [past,tup live]),retained]) =
        input.command split tracks selected gates reports (targetReadGateStart lam C i.val.val+s.val)) ∧
    ∃ next : LivePreparedRoster v depth (Width lam C) cut (cczGlobalJobs depth before after),
      let p := (targetCCZCompletePadCut operand split tracks π order decoded).reindex (old,fresh)
      step (tup [tup [tup [context view,retained],unary i.val.val],tup live]) =
        encOpt (some (tup (next.rows global (padComponents _ ∘ p.1)))) ∧
      ∀ j w, global (next.place (j,w)) = input.liveAt selected (i.val.val+1) (j,w) := by
  intro x view k member global liveKeys live localKey raw liveCount header rows origins replay complete cut
    hCut hTime hData hPrepare hBounds hGates hReports hWidth hDecode hMember hBank hChart
  let selectedKey := targetCCZSelectedOriginalPads G fallback tracks member keys
  obtain ⟨hSelectedKey,hNewKeys⟩ := targetCCZSelectedOriginalPads_eq_gate G fallback split tracks π order decoded keys operand old fresh hKey
  have hDecoded : decodeNativeUse split tracks π (originalNativeUseAux selectedKey) (originalNativeUseKeys selectedKey)
      (useBankRawRecord (targetCCZClippedBankReports v (fun s => raw s))) = some decoded := by
    change targetCCZSelectedOriginalPads G fallback tracks member keys = localKey at hSelectedKey
    rw [show selectedKey = localKey from hSelectedKey]
    exact hDecode
  constructor
  · intro stage past
    have hRequest : past ∈ view :: List.ofFn (fun s : Fin 10 => V.view x tape (tr.take (k+s.val))) :=
      List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨stage,rfl⟩)
    have hCmd := targetCCZSend_clipped_onSelectedView split tracks hCommand hSend A incoming G fallback π order keys hIncoming
      V lam C tape tr start gates reports i.val stage (tup live) retained complete hGates hReports decoded G.place
      (fun g => selected (i,g)) rfl hTime (hPrepare past hRequest) hBounds hWidth hDecoded (fun g _ => hMember g)
    exact hCmd.trans (input.command_ccz split tracks selected gates reports i operand hGate stage G.place hBank).symm
  · have hAdvance := targetCCZAdvance_clipped_onDecoded split tracks hFeedback hStep A incoming G fallback π order keys
      hIncoming V lam C tape tr start gates reports i.val operand live liveCount (context view) retained
      hGate hData hGates hReports decoded hTime (hPrepare view (List.mem_cons_self ..)) hBounds hWidth hDecoded
    obtain ⟨next,hWritten,hKept,hRows⟩ := targetCCZSurvivorLiveChart P chart operand A incoming G hFreshPlace member cut hCut
    let survivor := nativeUseBoundaryWorkingKeys split tracks π selectedKey decoded 10
    change step (tup [tup [tup [context view,retained],unary i.val.val],tup live]) =
      encOpt (some (tup (targetCCZLiveUpdate operand (fun r => targetLivePacket
        (fun w => targetCCZSurvivorPlacement G member (r,w)) (survivor r)) live))) at hAdvance
    rw [hRows liveKeys survivor,← hNewKeys] at hAdvance
    refine ⟨next,hAdvance,?_⟩
    intro j w
    rw [input.liveAt_ccz selected i operand hGate]
    by_cases h : ∃ r, operand r = j
    · obtain ⟨r,rfl⟩ := h
      rw [TargetSelectedPhysicalInput.writeCCZ_written operand,hWritten]
      have hChosen : member = fun g => selected (i,g) := funext hMember
      rw [← hChosen]
      change G.place (.inr (TargetCCZAuxPacket.fromUseAddress (CCZNodeAuxPacket.useOutput member 0 r)),w) = _
      let p := TargetCCZAuxPacket.fromUseAddress (CCZNodeAuxPacket.useOutput member 0 r)
      have h := congrFun hBank (.inr p,w)
      exact h.symm
    · rw [TargetSelectedPhysicalInput.writeCCZ,dif_neg h,hKept j (fun ⟨r,hr⟩ => h ⟨r,hr⟩)]
      exact hChart j w

end QSampVerif
