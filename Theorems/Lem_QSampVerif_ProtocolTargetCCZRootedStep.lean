import Theorems.Lem_QSampVerif_ProtocolTargetCCZTypedStep

set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option maxRecDepth 11500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TriorthogonalCCZ TrapCode
attribute [local irreducible] protocolScale

private theorem finAppendFromSum {A : Type} (a b : Fin 3 → A) (r : Fin 6) :
    Fin.append a b r = Sum.elim a b ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm r) := by
  let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  obtain ⟨q,rfl⟩ := E.surjective r
  rw [Equiv.symm_apply_apply]
  cases q with
  | inl q => exact Fin.append_left a b q
  | inr q => exact Fin.append_right a b q

/-- The actual gate preparation and ordinary logical feedback stay on
the typed live chart when the original Section 10 root is supplied. -/
theorem targetCCZRootedStep_preservesTypedChart {context bank roots offset prepare feedback bounds step : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hRoots : TargetCCZRootFromViewSpec roots)
    (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    {ambient : ℕ} (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (first offsetBits gates reports cut : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hFeedback : TargetCCZTranscriptAdvanceSpec split tracks feedback)
    (hStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds step)
    (i : Fin (compiledTargetWord lam C).length)
    (operand : Fin 3 ↪ Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .ccz (operand 0) (operand 1) (operand 2)) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let view := V.view x tape tr
    ∀ (R : NativeCCZRun v depth ambient) (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth)
      (s : NativeCCZKeyState v),
      let k := targetCCZRootOrdinal lam C i.val
      let hk : k < (cczRootJobIndices R.jobs).length := (List.getElem?_eq_some_iff.mp
        (hJobs.symm ▸ targetCCZRootOrdinal_at lam C i operand hGate)).choose
      let root := R.rootAt ⟨k,hk⟩
      let P := root.layout
      let jobs := cczGlobalJobs depth root.before root.after
      let global := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
        jobs P.tapes P.keys P.tapes_length P.dataFits P.keysFit
      ∀ (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C)) root.before.length jobs)
        (old : Fin (ambientWidth C.n (targetTicketBits lam C)) → Pad (Positions v)) (state : Str),
        R.stateAt split tracks first (V.msgBound x) tr = some s →
        offset x = unary offsetBits →
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] →
        root.before.length+cczEvaluationJobs.length ≤ cut →
        clock x+targetReadGateStart lam C i.val+10 ≤ tr.length →
        bounds x = tup [unary ambient,unary gates,unary reports] →
        let retained := encOpt (some s.verifierState.code)
        let live := chart.rows global old
        targetVerifierOption (step (tup [tup [tup [context view,retained],unary i.val],tup live])) = some state →
        ∃ (next : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C)) cut jobs)
          (pads : Fin (ambientWidth C.n (targetTicketBits lam C)) → Pad (Positions v)),
          state = tup (next.rows global pads) := by
  intro x μ v depth view R hJobs hDepth s k hk root P jobs global chart old state hs hOffset hBank hCut hRound hBounds retained live hResult
  let firstNode := k*cczDistillationNodes depth
  let magic := targetCCZRootPlacement P hDepth firstNode s
  let origin := targetCCZRootOrigin P hDepth firstNode s root.keyDigits
  let magicKeys := s.live magic origin
  have hLive (r : Fin 3) : (operand r).val < live.length := by
    simpa only [live,LivePreparedRoster.rows,targetLiveRecords_length] using (operand r).isLt
  have hAt (r : Fin 3) : live[(operand r).val]'(hLive r) = targetLivePacket (fun j => global (chart.place (operand r,j))) (old (operand r)) :=
    targetLiveRecords_at _ _ _
  have hRootJob : root.before.length = targetInstructionRosterBase lam C i.val := by
    have hIdx : (cczRootJobIndices R.jobs)[k]? = some (targetInstructionRosterBase lam C i.val) := by
      rw [hJobs]
      exact targetCCZRootOrdinal_at lam C i operand hGate
    rw [List.getElem?_eq_getElem hk,Option.some.injEq] at hIdx
    exact root.prefixLength.trans hIdx
  let E : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  let left (r : Fin 3) := targetLivePacket (fun j => magic (r,j)) (magicKeys r)
  let right (r : Fin 3) := targetLivePacket (fun j => global (chart.place (operand r,j))) (old (operand r))
  let incoming (r : Fin 6) := match E.symm r with
    | .inl r => left r
    | .inr r => right r
  let keys (r : Fin 6) := Sum.elim magicKeys (old ∘ operand) (E.symm r)
  let fallback (r : Fin 6) := Sum.elim origin origin (E.symm r)
  let order := targetCCZSecretOrder (targetInstructionRosterBase lam C i.val) (protocolDistillationOrderTable lam C offsetBits tape)
  obtain ⟨A,G,hMagic,hData,hFresh⟩ := targetCCZLiveGeometry_exists P hDepth chart operand firstNode s root.keyDigits old
  have hIncoming (r : Fin 6) : incoming r = targetLivePacket (fun j => G.incomingPlace (r,j)) (keys r) := by
    obtain ⟨q,rfl⟩ := E.surjective r
    cases q with
    | inl q =>
      change (match E.symm (E (.inl q)) with | .inl r => left r | .inr r => right r) =
        targetLivePacket (fun j => G.place (.inl (E (.inl q)),j)) (Sum.elim magicKeys (old ∘ operand) (E.symm (E (.inl q))))
      rw [Equiv.symm_apply_apply]
      exact congrArg (fun f => targetLivePacket f (magicKeys q)) (funext (hMagic q)).symm
    | inr q =>
      change (match E.symm (E (.inr q)) with | .inl r => left r | .inr r => right r) =
        targetLivePacket (fun j => G.place (.inl (E (.inr q)),j)) (Sum.elim magicKeys (old ∘ operand) (E.symm (E (.inr q))))
      rw [Equiv.symm_apply_apply]
      exact congrArg (fun f => targetLivePacket f (old (operand q))) (funext (hData q)).symm
  have hRight (r : Fin 3) : incoming (E (.inr r)) = live[(operand r).val]'(hLive r) := by
    change (match E.symm (E (.inr r)) with | .inl r => left r | .inr r => right r) = _
    rw [Equiv.symm_apply_apply]
    exact (hAt r).symm
  have hCode : tup (List.ofFn incoming) =
      tup (targetRetainedPackets magic origin s ++ List.ofFn fun r => live[(operand r).val]'(hLive r)) := by
    have h : incoming = Fin.append left right := by
      funext r
      rw [finAppendFromSum]
      change (match E.symm r with | .inl i => left i | .inr i => right i) = _
      cases E.symm r <;> rfl
    rw [h,List.ofFn_fin_append]
    apply congrArg tup
    congr 1
    exact congrArg List.ofFn (funext fun r => (hAt r).symm)
  have hOriginCode : tup (List.ofFn fun r => (fallback r).code) =
      tup (List.ofFn fun r => (origin r).code) ++ tup (List.ofFn fun r => (origin r).code) := by
    let code := fun r : Fin 3 => (origin r).code
    have h : (fun r => (fallback r).code) = Fin.append code code := by
      funext r
      rw [finAppendFromSum]
      change (Sum.elim origin origin (E.symm r)).code = _
      cases E.symm r <;> rfl
    rw [h,List.ofFn_fin_append]
    exact List.flatMap_append
  have hPrepared := targetCCZPrepareOnTypedView hContext hRoots hPrepare V lam C tape tr first offsetBits split tracks i operand
    hGate live hLive R hJobs hDepth s hs hOffset hBank
  let header := tup [unary (3*7^v),unary (4^depth),unary root.before.length,tup P.roster]
  let rows := tup (List.ofFn incoming)
  let origins := tup (List.ofFn fun r => (fallback r).code)
  let replay := targetCCZReplayRequestContext header rows origins (unary (7^v))
    (wireList (List.ofFn (flatTrapPermutation R.π))) (tup (List.ofFn fun g => [order g]))
  let complete := tup [header,rows,origins,wireList (List.ofFn operand),tup live]
  have hRequest : prepare (tup [context view,unary i.val,retained,tup live]) =
      encOpt (some (tup [view,unary i.val,unary (3*7^v),rows,replay,complete,unary (clock x)])) := by
    unfold replay complete origins rows header
    rw [hRootJob,hCode,hOriginCode]
    exact hPrepared
  exact (targetCCZStep_preservesTypedChart split tracks hFeedback hStep P lam C chart old A incoming G fallback R.π order keys
    hIncoming hFresh V tape tr (clock x) gates reports cut i operand hGate (context view) retained state hCut
    hRound hRight hRequest hBounds hResult).2

end QSampVerif
