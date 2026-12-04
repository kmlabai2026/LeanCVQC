import Theorems.Lem_QSampVerif_ProtocolTargetSelectedReplay
import Theorems.Lem_QSampVerif_ProtocolTargetSelectedBoundaryCommand
import Theorems.Lem_QSampVerif_ProtocolTargetActualPrefix
import Theorems.Lem_QSampVerif_ProtocolTargetLiteralGateState
import Theorems.Lem_QSampVerif_ProtocolTargetHonestClock

set_option autoImplicit false
set_option maxHeartbeats 3950000
set_option maxRecDepth 13500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open NativeFixedTranscript
open scoped Classical
attribute [local irreducible] protocolScale

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length

/-- The clipped callback on every strict chronological prefix is the
common physical command determined by the chosen original members. -/
theorem targetSelectedPathCommand_of_replay
    {context bank retained seed roots offset prepare feedback bounds hStep cStep hFeedback : Str → Str}
    {hadamard ccz terminal send : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx saved i live, hStep (tup [tup [tup [ctx,saved],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback) (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (hSendH : TargetHadamardSendSpec context bounds hadamard) (hSendZ : TargetTerminalSendSpec context bounds terminal)
    (hWrap : ∀ (view table : Str) (j : ℕ) (stage : Fin 10),
      ccz (TargetReadRound.callbackInput (.ccz j stage) (tup [view,table])) =
        send (tup [TargetReadRound.callbackInput (.ccz j stage) (tup [view,table]),retained view]))
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript)
    (ambient first offsetBits gates reports : ℕ)
    (b : TargetPadRefinement lam C) (selected : (TargetCCZIndex lam C × Fin 3) → Bool) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let view := V.view x tape tr
    let start := clock x
    let cap := V.msgBound x
    let count := (targetReadRounds lam C).length
    let ctx := tup [context view,retained view]
    let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
    let replay (j : ℕ) := ((targetLiveCompiledInstructions lam C (Last lam C) ctx).take j).foldl (targetLiveAdvance advance) (some (seed view))
    let live := targetLiteralLive context retained seed hStep cStep V lam C tape
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (p : OriginalTargetPadTape R.π split tracks b),
      let input := B.selectedPhysicalInput R hJobs hDepth state
      B.perm = flatTrapPermutation R.π → R.roster = B.roster →
      (∀ past, start ≤ past.length → past <+: tr →
        R.stateAt split tracks first cap past = some state ∧
        retained (V.view x tape past) = encOpt (some state.verifierState.code) ∧
        bank (V.view x tape past) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster]) →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      tr.length = start+count → 16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
      (∀ (r : Fin count) (table : Str), let past := tr.take (start+r.val)
        live past (targetCompletedLogicalGates lam C r.val) = some table →
        V.next (V.view x tape past) =
          TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r] (tup [V.view x tape past,table])) →
      (∀ j (hj : j ≤ Last lam C),
        TargetSelectedReplayBoundary input selected B.place (targetGatePadStateAt R.π split tracks b p j hj) (replay j)) →
      (∀ (i : TargetCCZIndex lam C) (table : Str), replay i.val.val = some table → ∀ u : Fin 10,
        let k := targetReadGateStart lam C i.val.val+u.val
        let past := V.view x tape (tr.take (start+targetReadGateStart lam C i.val.val+u.val))
        send (tup [TargetReadRound.callbackInput (.ccz i.val.val u) (tup [past,table]),encOpt (some state.verifierState.code)]) =
          input.command split tracks selected gates reports k) →
      ∀ r : Fin count,
        V.next (V.view x tape (tr.take (start+r.val))) = input.command split tracks selected gates reports r.val := by
  intro x μ v depth view start cap count ctx advance replay live B R hJobs hDepth state p input
    hPerm hRoster hAt hOffset hBounds hLength hGates hReports hDispatch hReplay hCCZSends r
  let past := tr.take (start+r.val)
  let earlier := targetCompletedLogicalGates lam C r.val
  have hClock : start+r.val ≤ tr.length := by rw [hLength]; exact Nat.add_le_add_left r.isLt.le _
  have hPastLength : past.length = start+r.val := List.length_take_of_le hClock
  have hSaved := hAt past (by rw [hPastLength]; exact Nat.le_add_right ..) (List.take_prefix _ _)
  have hFull := hAt tr (by rw [hLength]; exact Nat.le_add_right ..) (List.prefix_refl tr)
  have hWhole : targetCompletedLogicalGates lam C (tr.length-start) = Last lam C := by
    rw [hLength,Nat.add_sub_cancel_left]
    apply targetCompletedLogicalGates_after
    exact le_rfl
  have hPartial : targetCompletedLogicalGates lam C (start+r.val-start) = earlier := by
    rw [Nat.add_sub_cancel_left]
  have hEarlier : earlier ≤ Last lam C := targetCompletedLogicalGates_le lam C _
  have hCurrent := targetActualTypedReplay_take (retained := retained) hContext hSeed hHadamard hHStep hRoots hPrepare
    split tracks hCCZ hCStep V lam C tape tr ambient first offsetBits gates reports (start+r.val)
    B R state hPerm hRoster hJobs hDepth
    (fun history hh => by
      rcases List.mem_cons.mp hh with rfl | h
      · exact hFull
      · rw [List.mem_singleton] at h
        rw [h]
        exact hSaved)
    hOffset hBounds (Nat.le_add_right ..) hClock (by change _ ≤ targetCompletedLogicalGates lam C (tr.length-start); rw [hPartial,hWhole]; exact hEarlier)
  change live past (targetCompletedLogicalGates lam C (start+r.val-start)) =
    ((targetLiveCompiledInstructions lam C (targetCompletedLogicalGates lam C (tr.length-start)) ctx).take
      (targetCompletedLogicalGates lam C (start+r.val-start))).foldl (targetLiveAdvance advance) (some (seed view)) at hCurrent
  rw [hPartial,hWhole] at hCurrent
  have hMatch : live past earlier = replay earlier := hCurrent
  have hBank : bank (V.view x tape past) = tup [wireList (List.ofFn B.perm),tup B.roster] := by
    rw [hPerm,← hRoster]
    exact hSaved.2.2
  have hDesc {d : TargetReadRound} (hd : (targetReadRounds lam C)[r] = d) :
      (targetReadRounds lam C)[r.val]? = some d := List.getElem?_eq_some_iff.mpr ⟨r.isLt,hd⟩
  rcases targetReadRound_cases_at lam C r with ⟨i,q,hGate,hr,hd⟩ | ⟨i,a,d,e,u,hGate,hr,hd⟩ | ⟨i,hr,hd⟩
  · have hI : earlier = i.val := by
      change targetCompletedLogicalGates lam C r.val = i.val
      rw [targetCompletedLogicalGates,hDesc hd]
    obtain ⟨chart,hTable,hPlace⟩ := hReplay i.val i.isLt.le
    let pad := targetGatePadStateAt R.π split tracks b p i.val i.isLt.le
    let keys := padComponents (Positions v) ∘ pad.live
    let table := tup (chart.rows B.place keys)
    have hRead : live past earlier = some table := hMatch.trans ((congrArg replay hI).trans hTable)
    have h := hDispatch r table hRead
    rw [hd] at h
    change V.next (V.view x tape past) = hadamard (TargetReadRound.callbackInput (.hadamard i.val) (tup [V.view x tape past,table])) at h
    change V.next (V.view x tape past) = input.command split tracks selected gates reports r.val
    rw [hr]
    exact h.trans (targetHadamardSend_onSelectedSchedule hContext hSendH V lam C tape past ambient gates reports split tracks
      selected i q hGate B R hJobs hDepth state chart keys hBank hBounds
      ((Nat.mul_le_mul_right _ (by decide : 2 ≤ 16)).trans hGates) ((Nat.mul_le_mul_right _ (by decide : 2 ≤ 16)).trans hReports) hPlace)
  · have hI : earlier = i.val := by
      change targetCompletedLogicalGates lam C r.val = i.val
      rw [targetCompletedLogicalGates,hDesc hd]
    let j : TargetCCZIndex lam C := ⟨i,by simp [hGate,PhysicalEmitter.gateTag]⟩
    obtain ⟨chart,hTable,_⟩ := hReplay i.val i.isLt.le
    let pad := targetGatePadStateAt R.π split tracks b p i.val i.isLt.le
    let table := tup (chart.rows B.place (padComponents _ ∘ pad.live))
    have hRead : live past earlier = some table := hMatch.trans ((congrArg replay hI).trans hTable)
    have h := hDispatch r table hRead
    rw [hd] at h
    change V.next (V.view x tape past) = ccz (TargetReadRound.callbackInput (.ccz i.val u) (tup [V.view x tape past,table])) at h
    have hCmd := hCCZSends j table hTable u
    have hCut : start+targetReadGateStart lam C i.val+u.val = start+r.val := by rw [hr,Nat.add_assoc]
    change send (tup [TargetReadRound.callbackInput (.ccz i.val u)
      (tup [V.view x tape (tr.take (start+targetReadGateStart lam C i.val+u.val)),table]),encOpt (some state.verifierState.code)]) =
      input.command split tracks selected gates reports (targetReadGateStart lam C i.val+u.val) at hCmd
    rw [hCut,← hr] at hCmd
    exact h.trans ((hWrap (V.view x tape past) table i.val u).trans (hSaved.2.1 ▸ hCmd))
  · have hI : earlier = Last lam C := by
      apply targetCompletedLogicalGates_terminal
      rw [hr]
      exact Nat.le_add_right ..
    obtain ⟨chart,hTable,hPlace⟩ := hReplay (Last lam C) le_rfl
    let pad := targetGatePadStateAt R.π split tracks b p (Last lam C) le_rfl
    let keys := padComponents (Positions v) ∘ pad.live
    let table := tup (chart.rows B.place keys)
    have hRead : live past earlier = some table := hMatch.trans ((congrArg replay hI).trans hTable)
    have h := hDispatch r table hRead
    rw [hd] at h
    change V.next (V.view x tape past) = terminal (TargetReadRound.callbackInput (.terminalZ i.val) (tup [V.view x tape past,table])) at h
    change V.next (V.view x tape past) = input.command split tracks selected gates reports r.val
    rw [hr]
    exact h.trans (targetTerminalSend_onSelectedSchedule hContext hSendZ V lam C tape past ambient gates reports
      split tracks selected i B R hJobs hDepth state chart keys hBank hBounds
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans hReports) hPlace)

end QSampVerif
