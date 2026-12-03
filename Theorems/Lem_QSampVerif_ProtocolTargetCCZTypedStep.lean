import Theorems.Lem_QSampVerif_ProtocolTargetCCZAcceptedCut
import Theorems.Lem_QSampVerif_ProtocolTargetCCZSurvivorGeometry

set_option autoImplicit false
set_option maxHeartbeats 1830000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TriorthogonalCCZ TrapCode

/-- Successful literal feedback provides the new physical live table
and a successful complete ten-stage state for every earlier read cut. -/
theorem targetCCZStep_preservesTypedChart {prepare finish bounds step : Str → Str}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hFinish : TargetCCZTranscriptAdvanceSpec split tracks finish)
    (hStep : TargetCCZAdvanceFromViewSpec prepare finish bounds step)
    {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (lam : ℕ) (C : TargetCircuit)
    (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C)) before.length (cczGlobalJobs depth before after))
    (old : Fin (ambientWidth C.n (targetTicketBits lam C)) → Pad (Positions v))
    (R : TargetCCZAuxiliaryBank v before.length depth P.roster) (incoming : Fin 6 → Str)
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v P.roster)
    (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool) (keys : RegisterKeys v 6)
    (hIncoming : ∀ r, incoming r = targetLivePacket (fun j => G.incomingPlace (r,j)) (keys r))
    (hFresh : ∀ p j, G.place (.inr p,j) = P.targetUseFreshPlacement (p,j))
    (V : ClassicalVerifier) (tape : Str) (tr : List (Str × Str)) (prefixStart gates reports cut : ℕ)
    (i : Fin (compiledTargetWord lam C).length) (operand : Fin 3 ↪ Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .ccz (operand 0) (operand 1) (operand 2))
    (ctx retained state : Str) (hCut : before.length+cczEvaluationJobs.length ≤ cut) :
    let x := commonInput lam C
    let start := prefixStart+targetReadGateStart lam C i.val
    start+10 ≤ tr.length →
    let header := tup [unary (3*7^v),unary (4^depth),unary before.length,tup P.roster]
    let rows := tup (List.ofFn incoming)
    let origins := tup (List.ofFn fun r => (fallback r).code)
    let replay := targetCCZReplayRequestContext header rows origins (unary (7^v))
      (wireList (List.ofFn (flatTrapPermutation π))) (tup (List.ofFn fun g => [order g]))
    let global := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
      (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit
    let live := chart.rows global old
    let complete := tup [header,rows,origins,wireList (List.ofFn operand),tup live]
    let view := V.view x tape tr
    (∀ r : Fin 3, incoming ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (.inr r)) =
      live[(operand r).val]'(by simpa only [live,LivePreparedRoster.rows,targetLiveRecords_length] using (operand r).isLt)) →
    prepare (tup [ctx,unary i.val,retained,tup live]) =
      encOpt (some (tup [view,unary i.val,unary (3*7^v),rows,replay,complete,unary prefixStart])) →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    targetVerifierOption (step (tup [tup [tup [ctx,retained],unary i.val],tup live])) = some state →
    let raw (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take (V.msgBound x))
    let advance := targetCCZNativeAdvance G fallback split tracks π order
    let outcome := (List.range 10).foldl (fun s r => s.bind (advance r (raw r)))
      (some (targetCCZInitialKeyState G.incomingPlace keys))
    outcome.isSome = true ∧
    ∃ (next : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C)) cut (cczGlobalJobs depth before after))
      (pads : Fin (ambientWidth C.n (targetTicketBits lam C)) → Pad (Positions v)), state = tup (next.rows global pads) := by
  intro x start hFit header rows origins replay global live complete view hData hPrepare hBounds hState raw advance outcome
  have hLive (r : Fin 3) : (operand r).val < live.length := by
    simpa only [live,LivePreparedRoster.rows,targetLiveRecords_length] using (operand r).isLt
  have hExact := targetCCZAdvance_onTypedView split tracks hFinish hStep R incoming G fallback π order keys hIncoming
    V lam C tape tr prefixStart gates reports i operand live hLive ctx retained hGate hData hFit hPrepare hBounds
  rw [hExact,targetVerifierOption_encOpt] at hState
  let result (s : NativeCCZKeyState v) :=
    let member := s.verifierState.member 0 0
    let place := targetCCZSurvivorPlacement G member
    let origin (r : Fin 3) := targetCCZUseKeyOrigin R fallback member (targetCCZSurvivorChoice r)
    tup (targetCCZLiveUpdate operand (fun r => targetLivePacket (fun j => place (r,j)) (s.live place origin r)) live)
  change outcome.map result = some state at hState
  cases hOut : outcome with
  | none => rw [hOut] at hState; contradiction
  | some s =>
    rw [hOut,Option.map_some,Option.some.injEq] at hState
    refine ⟨rfl,?_⟩
    obtain ⟨next,hNext⟩ := targetCCZSurvivorLiveUpdate P chart operand R incoming G hFresh s fallback old cut hCut
    let member := s.verifierState.member 0 0
    let place := targetCCZSurvivorPlacement G member
    let origin (r : Fin 3) := targetCCZUseKeyOrigin R fallback member (targetCCZSurvivorChoice r)
    let pads := LivePreparedRoster.replaceKeys operand old (s.live place origin)
    exact ⟨next,pads,hState.symm.trans (congrArg tup hNext)⟩

end QSampVerif
