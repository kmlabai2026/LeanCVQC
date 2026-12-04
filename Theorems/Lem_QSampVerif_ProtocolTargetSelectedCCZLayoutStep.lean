import Theorems.Lem_QSampVerif_ProtocolTargetSelectedCCZStep
import Theorems.Lem_QSampVerif_ProtocolTargetSelectedPadTrace

set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 15500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical
attribute [local irreducible] protocolScale

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- The actual complete strict CCZ record on an original accepted
layout uses the selected physical commands and installs the pad-tape
successor on the original global live chart. -/
theorem targetCCZSelectedStep_onLayout
    {context sendContext bank roots offset prepare feedback bounds step command send : Str → Str} {clock : Str → ℕ} {proverWidth : ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSendContext : TargetFrontContextSpec clock bank sendContext)
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hFeedback : TargetCCZTranscriptAdvanceSpec split tracks feedback)
    (hStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds step)
    (hCommand : TargetCCZTranscriptCommandSpec split tracks command)
    (hSend : TargetCCZSendFromViewSpec sendContext prepare command bounds send)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str))
    (ambient first offsetBits gates reports : ℕ) (i : TargetCCZIndex lam C) (a d e : Fin (Width lam C))
    (hGate : (compiledTargetWord lam C)[i.val] = .ccz a d e) (b : TargetPadRefinement lam C)
    (native : ℕ → RoundStep proverWidth) (raw : ∀ k, Qubits (native k).outW.length)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let view := V.view x tape tr
    let j := targetReadGateStart lam C i.val.val
    let k := clock x+j
    let op : Fin 3 → Fin (Width lam C) := ![a,d,e]
    let operand := targetCCZOperandEmbedding lam C i.val op hGate
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (chart : LivePreparedRoster v depth (Width lam C) (targetInstructionRosterBase lam C i.val.val) (protocolPreparationJobs lam C))
      (s : TargetGatePadState R.π split tracks b i.val.val),
      let input := B.selectedPhysicalInput R hJobs hDepth state
      let r := targetCCZRootOrdinal lam C i.val.val
      let hr := (List.getElem?_eq_some_iff.mp (hJobs.symm ▸ targetCCZRootIndex_at i)).choose
      let root := R.rootAt ⟨r,hr⟩
      let P := root.layout
      let node := r*cczDistillationNodes depth
      let fresh : TargetCCZPhysicalFreshPads v := cast (congrArg TargetGatePadCut.Fresh
        (targetCompiledGatePadCut_ccz R.π split tracks b i.val op hGate)) (s.openFuture i.val).1
      let retained := encOpt (some state.verifierState.code)
      let live := chart.rows B.place (padComponents _ ∘ s.live)
      let reply (s : ℕ) := ((((tr[k+s]?).map Prod.snd).getD []).take (V.msgBound x))
      R.roster = B.roster →
      (∀ past ∈ tr :: List.ofFn (fun u : Fin 10 => tr.take (k+u.val)),
        R.stateAt split tracks first (V.msgBound x) past = some state ∧
        bank (V.view x tape past) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster]) →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      k+10 ≤ tr.length → 16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
      (∀ s : Fin 10, reply s = (List.ofFn (raw (j+s.val))).take (V.msgBound x)) →
      (∀ s : Fin 10, (cczUseReadWord s).length*(3*7^v) ≤ (reply s).length) →
      (∀ q, state.live (targetCCZRootPlacement P hDepth node state) (targetCCZRootOrigin P hDepth node state root.keyDigits) q =
        padComponents _ (fresh.1 q)) →
      (∀ (A : TargetCCZAuxiliaryBank v root.before.length depth P.roster) (q : TargetCCZAuxPacket),
        let origin := A.keyOrigin q
        nativePreparedPacketKeys origin.kind v origin.bank origin.first origin.height origin.row = padComponents _ (fresh.2 q)) →
      targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (protocolDistillationOrderTable lam C offsetBits tape) = b.order i.val →
      (∀ g, targetRefinedCCZMember b i.val g = selected (i,g)) →
      (∀ q w, B.place (chart.place (q,w)) = input.liveAt selected i.val.val (q,w)) →
      targetCompiledLiteralGateCheck R.π split tracks (V.msgBound x) b native raw i.val.val s.live (s.openFuture i.val).1 →
      (∀ u : Fin 10, let past := V.view x tape (tr.take (k+u.val))
        send (tup [TargetReadRound.callbackInput (.ccz i.val.val u) (tup [past,tup live]),retained]) =
          input.command split tracks selected gates reports (j+u.val)) ∧
      ∃ next : LivePreparedRoster v depth (Width lam C) (targetInstructionRosterBase lam C (i.val.val+1)) (protocolPreparationJobs lam C),
        step (tup [tup [tup [context view,retained],unary i.val.val],tup live]) =
          encOpt (some (tup (next.rows B.place (padComponents _ ∘ (s.advance i.val).live)))) ∧
        ∀ q w, B.place (next.place (q,w)) = input.liveAt selected (i.val.val+1) (q,w) := by
  intro x μ v depth view j k op operand B R hJobs hDepth state chart s input r hr root P node fresh retained live reply
    hRoster hAt hOffset hBounds hTime hGates hReports hRaw hWidth hMagicPads hAuxPads hOrder hMember hChart hCheck
  let hOperand : (compiledTargetWord lam C)[i.val] = .ccz (operand 0) (operand 1) (operand 2) := hGate
  let old := padComponents (Positions v) ∘ s.live
  let global := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
    (cczGlobalJobs depth root.before root.after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit
  let order := targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (protocolDistillationOrderTable lam C offsetBits tape)
  change order = b.order i.val at hOrder
  obtain ⟨rooted,hRows,hPlace⟩ := targetRootedLiveChart i.val operand hOperand B R hJobs hRoster chart old
  obtain ⟨A,incoming,G,fallback,keys,hIncoming,hData,hFreshPlace,hRequest,_,hMagic,hDataPlace,hMagicKey,hDataKey⟩ :=
    targetCCZRootedRequest_geometry hSendContext hRoots hPrepare V lam C tape first offsetBits split tracks i.val operand hOperand
      R hJobs hDepth state rooted old hOffset
  let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  have hBankKey := targetCCZBankKey_selectedGateKeys G fallback keys operand old fresh
    (fun q => (hMagicKey q).trans (hMagicPads q)) (fun q => hDataKey q) (hAuxPads A)
  have hBefore : root.before.length = targetInstructionRosterBase lam C i.val.val := by
    have h := hJobs.symm ▸ targetCCZRootIndex_at i
    change (cczRootJobIndices R.jobs)[r]? = _ at h
    rw [List.getElem?_eq_getElem hr,Option.some.injEq] at h
    exact root.prefixLength.trans h
  have hCut : root.before.length+cczEvaluationJobs.length ≤ targetInstructionRosterBase lam C (i.val.val+1) := by
    rw [targetInstructionRosterBase_succ,hGate,PhysicalEmitter.gateTag,gatePreparationJobs,List.length_append,← hBefore]
    exact Nat.add_le_add_left (Nat.le_add_right ..) _
  let liveR := rooted.rows global old
  have hLiveCount (q : Fin 3) : (operand q).val < liveR.length := by
    simpa only [liveR,LivePreparedRoster.rows,targetLiveRecords_length] using (operand q).isLt
  have hData' (q : Fin 3) : incoming (E (.inr q)) = liveR[(operand q).val]'(hLiveCount q) :=
    (hData q).trans (targetLiveRecords_at (rooted.place.trans global) old (operand q)).symm
  have hRooted (q w) : global (rooted.place (q,w)) = input.liveAt selected i.val.val (q,w) :=
    (congrArg (fun e : _ ↪ Fin ambient => e (q,w)) hPlace).trans (hChart q w)
  have hGeom := B.selectedPhysicalInput_ccz R hJobs hDepth state i
  have hRoot : input.root i = targetCCZRootPlacement P hDepth node state := by
    exact hGeom.1
  have hAux : input.auxiliary i = P.targetUseFreshPlacement := by exact hGeom.2
  have hBank : input.bank i operand (input.liveAt selected i.val.val) = G.place :=
    input.bank_eq_geometry i operand _ G (fun q w => (hMagic q w).trans (congrFun hRoot (q,w)).symm)
      (fun q w => (hDataPlace q w).trans (hRooted (operand q) w))
      (fun q w => (hFreshPlace q w).trans (congrFun hAux (q,w)).symm)
  obtain ⟨hDecode,hNextPads⟩ := targetGatePadState_ccz R.π split tracks (V.msgBound x) b native raw i.val a d e hGate s hCheck
  let d₀ := b.ccz i.val
  let key := targetCCZOriginalUsePads tracks (orderedNativeUseMembers (useDecodedBit d₀.2.2) order)
    (targetCCZSelectedGateKeys operand old fresh)
  have hDecode' : decodeNativeUse split tracks R.π (originalNativeUseAux key) (originalNativeUseKeys key)
      (useBankRawRecord (targetCCZClippedBankReports v (fun s => reply s))) = some d₀ := by
    have he : (fun s : Fin 10 => reply s) = fun s => (List.ofFn (raw (j+s.val))).take (V.msgBound x) := funext hRaw
    rw [he,targetCCZClippedBankReports_decode]
    change decodeNativeUse split tracks R.π (originalNativeUseAux key) (originalNativeUseKeys key)
      (targetCCZNativeRawTape v (V.msgBound x) (fun s => (native (j+s.val)).outW.length) (fun s => raw (j+s.val))) = _
    dsimp only [key]
    rw [hOrder]
    exact hDecode
  have hChosen (q : Fin 3) : orderedNativeUseMembers (useDecodedBit d₀.2.2) order q = selected (i,q) := by
    rw [hOrder]
    exact hMember q
  have hRequests := hRequest tape rfl
  dsimp only [TargetCCZFixedRequest] at hRequests
  obtain ⟨hCommands,next,hAdvance,hNext⟩ := targetCCZSelectedStep_onRootedChart split tracks hFeedback hStep hCommand hSend
    P rooted A incoming G fallback R.π order keys hIncoming hFreshPlace V tape tr (clock x) gates reports i operand hOperand
    s.live fresh hBankKey d₀ input selected retained hCut hTime hData' (by
      intro view hSeen
      rcases List.mem_cons.mp hSeen with rfl | hSeen
      · have h := hAt tr (List.mem_cons_self ..)
        exact hRequests tr h.1 h.2
      · obtain ⟨u,he⟩ := List.mem_ofFn.mp hSeen
        subst view
        have h := hAt (tr.take (k+u.val)) (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨u,rfl⟩))
        exact hRequests _ h.1 h.2) hBounds hGates hReports hWidth hDecode' hChosen hBank hRooted
  constructor
  · intro u past
    have h := hCommands u
    change send (tup [TargetReadRound.callbackInput (.ccz i.val.val u) (tup [past,tup liveR]),retained]) =
      input.command split tracks selected gates reports (j+u.val) at h
    rw [show liveR = live from hRows] at h
    exact h
  · obtain ⟨nextGlobal,hNextPlace,hNextRows⟩ := targetRootedChart_toLayout i.val operand hOperand B R hJobs hRoster _ next
    have hContextFull : sendContext view = context view := by
      have h := (hAt tr (List.mem_cons_self ..)).2
      exact (hSendContext V lam C tape tr _ _ h).trans (hContext V lam C tape tr _ _ h).symm
    change step (tup [tup [tup [sendContext view,retained],unary i.val.val],tup liveR]) =
      encOpt (some (tup (next.rows global (padComponents _ ∘ ((targetCCZCompletePadCut operand split tracks R.π order d₀).reindex
        (s.live,fresh)).1)))) at hAdvance
    have hRows' : liveR = live := hRows
    have hNextRows' (keys : RegisterKeys v (Width lam C)) : next.rows global keys = nextGlobal.rows B.place keys :=
      (hNextRows keys).symm
    change (s.advance i.val).live = ((targetCCZCompletePadCut operand split tracks R.π (b.order i.val) d₀).reindex (s.live,fresh)).1 at hNextPads
    rw [hContextFull,hRows',hNextRows',hOrder,← hNextPads] at hAdvance
    refine ⟨nextGlobal,hAdvance,?_⟩
    intro q w
    exact (congrArg (fun e : _ ↪ Fin ambient => e (q,w)) hNextPlace).trans (hNext q w)

end QSampVerif
