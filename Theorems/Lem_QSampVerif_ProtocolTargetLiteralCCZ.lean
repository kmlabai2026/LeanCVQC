import Theorems.Lem_QSampVerif_ProtocolTargetLiteralGateState
import Theorems.Lem_QSampVerif_ProtocolTargetActualCCZ
import Theorems.Lem_QSampVerif_ProtocolTargetCCZHonestBoundary
import Theorems.Lem_QSampVerif_ProtocolTargetCCZContinuation
import Theorems.Lem_QSampVerif_ProtocolTargetCCZBoundaryGeometry
import Theorems.Lem_QSampVerif_ProtocolTargetFrozenResources

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 512

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open RealCompilerLayout TrapCode TriorthogonalCCZ CCZInjection Distillation NativeEvalProgram HNTest.NativeMeasurement
open scoped Classical BigOperators
attribute [local irreducible] protocolScale

/-- Each strict original ten-cut CCZ transcript preserves the literal
physical and classical invariant. The complete adaptive gate transfers
all the incoming weight to those transcripts. -/
theorem targetLiteralCCZ_full_mass
    {context bank seed retained roots offset prepare feedback bounds hStep cStep hFeedback : Str → Str}
    {command send sendContext hadamard ccz terminal : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx state i live, hStep (tup [tup [tup [ctx,state],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback)
    (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (hCommand : TargetCCZTranscriptCommandSpec split tracks command)
    (hSendContext : TargetFrontContextSpec clock bank sendContext)
    (hSend : TargetCCZSendFromViewSpec sendContext prepare command bounds send)
    (hWrap : ∀ (view table : Str) (j : ℕ) (stage : Fin 10),
      ccz (TargetReadRound.callbackInput (.ccz j stage) (tup [view,table])) =
        send (tup [TargetReadRound.callbackInput (.ccz j stage) (tup [view,table]),retained view]))
    {decode : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (V : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover) (hCap : ProtocolSharedEvalFits V Pprep)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (base past : Transcript)
    (i : Fin (compiledTargetWord lam C).length)
    (operand : Fin 3 ↪ Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .ccz (operand 0) (operand 1) (operand 2))
    (first offsetBits rounds startOfTarget : ℕ)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n), decode (evalProgram n g r E h) = rawEvalProgram n g r E h) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let P := (Pprep lam C).appendDisclosure
    let ambient := P.n
    let start := startOfTarget+targetReadGateStart lam C i.val
    let Q := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M ambient gates reports) rfl rounds
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let live := targetLiteralLive context retained seed hStep cStep V lam C tape
    base.length = clock x → base.length = P.steps.length+startOfTarget → ∀ (hFit : start+10 ≤ rounds),
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient) (state : NativeCCZKeyState v)
      (hPerm : B.perm = flatTrapPermutation R.π) (hRoster : R.roster = B.roster)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth),
      (∀ tr, base <+: tr →
        R.stateAt split tracks first (V.msgBound x) tr = some state ∧
        retained (V.view x tape tr) = encOpt (some state.verifierState.code) ∧
        bank (V.view x tape tr) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster]) →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      (∀ tr, base <+: tr → ∀ (stage : Fin 10) (table : Str), live tr i.val = some table →
        tr.length = clock x+targetReadGateStart lam C i.val+stage.val →
        ∀ r : Fin (targetReadRounds lam C).length, r.val = targetReadGateStart lam C i.val+stage.val →
          V.next (V.view x tape tr) =
            TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r]
              (tup [V.view x tape tr,table])) →
      ∀ (resource : Fin (compiledTargetWord lam C).length → QState ambient)
        (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)),
        TargetResourceWithin B.place support →
        (∀ g (x y : Qubits ambient), (∀ w ∈ support g, x w = y w) → resource g x = resource g y) →
        let k := targetCCZRootOrdinal lam C i.val
        let hk : k < (cczRootJobIndices R.jobs).length := (List.getElem?_eq_some_iff.mp
          (hJobs.symm ▸ targetCCZRootOrdinal_at lam C i operand hGate)).choose
        let root := R.rootAt ⟨k,hk⟩
        let order := targetCCZSecretOrder (targetInstructionRosterBase lam C i.val)
          (protocolDistillationOrderTable lam C offsetBits tape)
        ∀ frozen : TargetCCZAuxiliaryBank v root.before.length depth root.layout.roster,
        resource i = targetFrozenCCZResource root.layout hDepth root.keyDigits (k*cczDistillationNodes depth)
          state R.π order frozen →
        support i = targetFrozenCCZWires root.layout hDepth (k*cczDistillationNodes depth) state →
        ∀ ψ : QState Q.n,
        TargetLiteralGateState M P gates reports rounds B.place resource support R.π live base i.val past ψ →
        (∀ j : Fin 10, (sharedEvalPlacement M P gates reports rounds
          ⟨start+j.val,(Nat.add_lt_add_left j.isLt _).trans_le hFit⟩).WorkspaceZero M.toTM2ComputableAux ψ) →
        bornWeight ψ ≤ ∑ path : Path Q (P.steps.length+start) 10,
          let leaf := adaptivePath Q next (P.steps.length+start) 10 path past ψ
          if TargetLiteralGateState M P gates reports rounds B.place resource support R.π live base (i.val+1) leaf.1 leaf.2
          then bornWeight leaf.2 else 0 := by
  intro x μ v depth gates reports P ambient start Q next live hBase hAbsolute hFit B R state hPerm hRoster hJobs hDepth
    hAt hOffset hBounds hDispatch resource support hWithin hSupport k hk root order frozen hResource hActive ψ hReady hClean
  obtain ⟨hPrefix,hPast,chart,old,φ,mask,hLive,hPhysical,hCore,hψ⟩ := hReady
  let L := root.layout
  let jobs := cczGlobalJobs depth root.before root.after
  let global := preparationRosterWirePlacement v depth L.bits L.base ambient L.sourceRounds L.π
    jobs L.tapes L.keys L.tapes_length L.dataFits L.keysFit
  obtain ⟨rooted,hOldRows,hOldPlace⟩ := targetRootedLiveChart i operand hGate B R hJobs hRoster chart old
  obtain ⟨A,incoming,G,fallback,keys,hIncoming,hRight,hFresh,hRequest,_,hMagic,hData,hMagicKey,hDataKey⟩ :=
    targetCCZRootedRequest_geometry hContext hRoots hPrepare V lam C tape first offsetBits split tracks
      i operand hGate R hJobs hDepth state rooted old hOffset
  let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  let magic := targetCCZRootPlacement L hDepth (k*cczDistillationNodes depth) state
  let magicKeys := state.live magic (targetCCZRootOrigin L hDepth (k*cczDistillationNodes depth) state root.keyDigits)
  have hData' (r : Fin 3) j : G.incomingPlace (E (.inr r),j) = (chart.place.trans B.place) (operand r,j) :=
    (hData r j).trans (congrArg (fun e => e (operand r,j)) hOldPlace)
  have hStart : root.before.length = targetInstructionRosterBase lam C i.val := by
    have hIdx : (cczRootJobIndices R.jobs)[k]? = some (targetInstructionRosterBase lam C i.val) := by
      rw [hJobs]
      exact targetCCZRootOrdinal_at lam C i operand hGate
    rw [List.getElem?_eq_getElem hk,Option.some.injEq] at hIdx
    exact root.prefixLength.trans hIdx
  obtain ⟨_,hBeforeLater,hOutside⟩ := targetCCZBoundaryGeometry L hDepth B rfl (root.jobsEq.symm.trans hJobs)
    (root.rosterEq.trans hRoster) i operand hGate hStart chart rooted
    (cczStateMembers (depth := depth) (k*cczDistillationNodes depth) state.verifierState) order G
    hOldPlace hMagic hData hFresh
  have hCurrent (p) : G.place p ∈ Set.range (chart.place.trans B.place) ∨
      G.place p ∈ targetActiveFutureWires support i.val := by
    rcases p with ⟨r,j⟩
    rcases r with r | r
    · obtain ⟨r,rfl⟩ := E.surjective r
      rcases r with r | r
      · exact Or.inr ⟨i,le_rfl,hActive.symm ▸ Or.inl ⟨(r,j),(hMagic r j).symm⟩⟩
      · exact Or.inl ⟨(operand r,j),(hData' r j).symm⟩
    · exact Or.inr ⟨i,le_rfl,hActive.symm ▸ Or.inr ⟨(r,j),(hFresh r j).symm⟩⟩
  have hNoLater (p) : G.place p ∉ targetActiveFutureWires support (i.val+1) :=
    fun h => hBeforeLater p (targetActiveFutureWires_subset B.place support hWithin (i.val+1) h)
  let hCount (s : Fin 10) := (Nat.mul_le_mul_right (3*7^v) (cczUseReadWord_bound s)).trans (protocolTargetSlots_fit lam C).2
  let hGates (s : Fin 10) := (Nat.mul_le_mul_right (3*7^v) (cczUseReadGateWord_bound s)).trans (protocolTargetSlots_fit lam C).1
  have hFactor (x : Qubits ambient) := (congrFun hResource x).trans
    (targetFrozenCCZResource_load L hDepth root.keyDigits (k*cczDistillationNodes depth) state R.π order frozen A G fallback keys hFresh x)
  obtain ⟨history,hLoaded,hOut⟩ := targetCCZBoundary_step G fallback split tracks R.π order keys i operand hGate
    chart B.place old magic magicKeys resource support hWithin hSupport φ hPhysical hCount hGates
    hMagic hData' hMagicKey hDataKey hCurrent hNoLater hFactor hOutside
  have hMass := targetCCZLoadedPadded_mass G fallback split tracks R.π order keys
    (chart.place.trans B.place) operand old (targetLogicalStateAt lam C i.val) magic magicKeys hCount hGates
    hMagic hData' hMagicKey hDataKey hOutside history φ hLoaded
  have hPastAt : past.length = clock x+targetReadGateStart lam C i.val :=
    hPast.trans (congrArg (·+targetReadGateStart lam C i.val) hBase)
  have hGateClock : targetReadGateStart lam C (i.val+1) = targetReadGateStart lam C i.val+10 := by
    rw [targetReadGateStart_succ lam C i,hGate]
    rfl
  let startClock := clock x+targetReadGateStart lam C i.val
  let rows := chart.rows B.place old
  let header := tup [unary (3*7^v),unary (4^depth),unary root.before.length,tup L.roster]
  let inRows := tup (List.ofFn incoming)
  let origins := tup (List.ofFn fun r => (fallback r).code)
  let replay := targetCCZReplayRequestContext header inRows origins (unary (7^v))
    (wireList (List.ofFn (flatTrapPermutation R.π))) (tup (List.ofFn fun g => [order g]))
  let complete := tup [header,inRows,origins,wireList (List.ofFn operand),tup rows]
  have hReq (tr : Transcript) (hPre : base <+: tr) :
      let view := V.view x tape tr
      prepare (tup [context view,unary i.val,retained view,tup rows]) =
        encOpt (some (tup [view,unary i.val,unary (3*7^v),inRows,replay,complete,unary (clock x)])) := by
    obtain ⟨hState,hRetained,hBank⟩ := hAt tr hPre
    dsimp only
    rw [hRetained]
    have h := hRequest tape rfl tr hState hBank
    change prepare (tup [context (V.view x tape tr),unary i.val,encOpt (some state.verifierState.code),
      tup (rooted.rows global old)]) =
      encOpt (some (tup [V.view x tape tr,unary i.val,unary (3*7^v),inRows,replay,
        tup [header,inRows,origins,wireList (List.ofFn operand),tup (rooted.rows global old)],unary (clock x)])) at h
    rw [hOldRows] at h
    exact h
  let select (d : UseDecodedRecord) := orderedNativeUseMembers (useDecodedBit d.2.2) order
  let original (d : UseDecodedRecord) := targetCCZSelectedOriginalPads G fallback tracks (select d) keys
  let finalState (d : UseDecodedRecord) (raw : CCZGlobalPreparationLayout.UseBankReports v) :=
    targetCCZSharedUsePrefix G.place split tracks (fun _ => select d) raw hCount hGates φ (Fin.last 10)
  let work := rounds*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)
  let good := fun tr ψ => TargetLiteralGateState M P gates reports rounds B.place resource support R.π live base (i.val+1) tr ψ
  have hBranch (raw : CCZGlobalPreparationLayout.UseBankReports v) (d : UseDecodedRecord)
      (hDecode : decodeNativeUse split tracks R.π (originalNativeUseAux (original d)) (originalNativeUseKeys (original d))
        (useBankRawRecord raw) = some d)
      (tr : Transcript) (hForward : past <+: tr) (hLength : tr.length = past.length+10)
      (hRaw : ∀ j : Fin 10, (tr[past.length+j.val]?).map Prod.snd = some (List.ofFn (targetCCZPaddedReplies hCount raw j))) :
      (∀ j : Fin 10, live (tr.take (startClock+j.val)) i.val = some (tup rows)) ∧
      ∀ (outMask : Qubits Q.n), (∀ j, j.val < P.n → outMask j = false) →
        good tr (appendZeroState (finalState d raw) work ∘ xorBits outMask) := by
    have hCut : root.before.length+cczEvaluationJobs.length ≤ targetInstructionRosterBase lam C (i.val+1) := by
      rw [targetInstructionRosterBase_succ,hGate,PhysicalEmitter.gateTag,← hStart,gatePreparationJobs,List.length_append]
      exact Nat.add_le_add_left (Nat.le_add_right ..) _
    obtain ⟨nextRoot,hRootOut,hRootKeep,hRootRows⟩ := targetCCZSurvivorLiveChart L rooted operand A incoming G hFresh
      (select d) (targetInstructionRosterBase lam C (i.val+1)) hCut
    obtain ⟨newChart,hNewPlace,hNewRows⟩ := targetRootedChart_toLayout i operand hGate B R hJobs hRoster _ nextRoot
    let outKeys : RegisterKeys v 3 := nativeUseBoundaryWorkingKeys split tracks R.π (original d) d 10
    have hKeep (u : OutsideSelection operand) j :
        (newChart.place.trans B.place) (u.val,j) = (chart.place.trans B.place) (u.val,j) := by
      rw [hNewPlace]
      change global (nextRoot.place (u.val,j)) = _
      rw [hRootKeep _ u.2,← hOldPlace]
      rfl
    have hOutPlace (r : Fin 3) j : targetCCZSurvivorPlacement G (select d) (r,j) =
        (newChart.place.trans B.place) (operand r,j) := by
      rw [hNewPlace]
      exact (hRootOut r j).symm
    have hRows : targetCCZLiveUpdate operand (fun r => targetLivePacket
        (fun j => targetCCZSurvivorPlacement G (select d) (r,j)) (outKeys r)) rows =
        newChart.rows B.place (LivePreparedRoster.replaceKeys operand old outKeys) := by
      dsimp only [rows]
      rw [hNewRows,← hOldRows]
      exact hRootRows old outKeys
    have hRow (r : Fin 3) : (operand r).val < rows.length := by
      simpa only [rows,LivePreparedRoster.rows,targetLiveRecords_length] using (operand r).isLt
    have hRight' (r : Fin 3) : incoming (E (.inr r)) = rows[(operand r).val]'(hRow r) := by
      rw [hRight r]
      have hWire (j : Fin (3*7^v)) :
          global (rooted.place (operand r,j)) = B.place (chart.place (operand r,j)) :=
        congrArg (fun e : _ ↪ Fin ambient => e (operand r,j)) hOldPlace
      rw [show (fun j => global (rooted.place (operand r,j))) =
        (fun j => B.place (chart.place (operand r,j))) from funext hWire]
      exact (targetLiveRecords_at (chart.place.trans B.place) old (operand r)).symm
    have hPhysical' := hOut raw d hDecode newChart hOutPlace hKeep
    obtain ⟨hUpdated,hState,hOld⟩ := targetActualCCZ_successor (retained := retained) hContext hSeed
      hHadamard hHStep hRoots hPrepare split tracks hCCZ hCStep V Pprep hCap lam C tape past tr i operand hGate first offsetBits
      root.before.length depth L.roster incoming B R state hPerm hRoster hJobs hDepth
      (fun tr h => hAt tr (hPrefix.trans h)) hOffset hBounds hPastAt hForward
      (hLength.trans (congrArg (·+10) hPastAt)) chart old resource support A G fallback order keys raw d φ
      hLive (hReq tr (hPrefix.trans hForward)) hIncoming hRow hRight' (fun j => by have h := hRaw j; rw [hPastAt] at h; exact h)
      hDecode newChart hRows hPhysical'
    refine ⟨hOld,?_⟩
    intro outMask hMask
    have hNewLength : tr.length = base.length+targetReadGateStart lam C (i.val+1) := by rw [hLength,hPast,hGateClock,Nat.add_assoc]
    exact ⟨hPrefix.trans hForward,hNewLength,newChart,_,_,outMask,hUpdated,hState,hMask,rfl⟩
  rw [hψ] at hClean ⊢
  apply targetCCZAdaptive_full_mass M P gates reports rounds start hFit next past G fallback split tracks R.π order keys φ mask
    hCore good hCount hGates hDecoder hClean
  · intro bits raw d hDecode hBits tr hForward hLength hRaw stage
    have hDecode' : decodeNativeUse split tracks R.π (originalNativeUseAux (original d)) (originalNativeUseKeys (original d))
        (useBankRawRecord raw) = some d := by
      simpa only [original,select,hBits] using hDecode
    obtain ⟨hAtCut,_⟩ := hBranch raw d hDecode' tr hForward hLength hRaw
    let cut := startClock+stage.val
    have hCutLe : cut ≤ tr.length := by rw [hLength,hPastAt]; exact Nat.add_le_add_left stage.isLt.le _
    have hCutPrefix : base <+: tr.take cut := by
      have hPastCut : past <+: tr.take cut := by
        rw [List.prefix_iff_eq_take,List.take_take,Nat.min_eq_left]
        · exact List.prefix_iff_eq_take.mp hForward
        · rw [hPastAt]; exact Nat.le_add_right ..
      exact hPrefix.trans hPastCut
    have hCutLength : (tr.take cut).length = clock x+targetReadGateStart lam C i.val+stage.val := by
      rw [List.length_take,Nat.min_eq_left hCutLe]
    have hCtx : sendContext (V.view x tape (tr.take cut)) = context (V.view x tape (tr.take cut)) := by
      have hBank := (hAt _ hCutPrefix).2.2
      exact (hSendContext V lam C tape (tr.take cut) _ _ hBank).trans (hContext V lam C tape (tr.take cut) _ _ hBank).symm
    have hSendProgram := targetCCZHonestBoundary_next split tracks hCommand hSend V Pprep hCap lam C tape tr
      (clock x) i stage (operand 0) (operand 1) (operand 2) hGate (tup rows)
      (retained (V.view x tape (tr.take cut))) complete root.before.length depth L.roster incoming
      (by rw [← hPastAt,hLength]) A G fallback R.π order keys raw d hIncoming (by rw [hCtx]; exact hReq _ hCutPrefix) hBounds
      (fun j => by have h := hRaw j; rw [hPastAt] at h; exact h) hDecode'
      (hDispatch _ hCutPrefix stage _ (hAtCut stage) hCutLength) (hWrap _ _ _ _)
    dsimp only [next]
    rw [hPastAt]
    rw [hBits] at hSendProgram
    exact hSendProgram
  · intro bits raw d hDecode hBits tr hForward hLength hRaw outMask hMask
    have hDecode' : decodeNativeUse split tracks R.π (originalNativeUseAux (original d)) (originalNativeUseKeys (original d))
        (useBankRawRecord raw) = some d := by
      simpa only [original,select,hBits] using hDecode
    simpa only [finalState,select,hBits] using (hBranch raw d hDecode' tr hForward hLength hRaw).2 outMask hMask
  · exact hMass

end QSampVerif
