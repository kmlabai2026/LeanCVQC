import Theorems.Lem_QSampVerif_ProtocolTargetActualLayoutReplay
import Theorems.Lem_QSampVerif_ProtocolTargetRootedChart
import Theorems.Lem_QSampVerif_ProtocolTargetHadamardPrefix

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 12000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TriorthogonalCCZ TrapCode
attribute [local irreducible] protocolScale

/-- A target view clipped before a later physical report reconstructs exactly
its completed initial logical table from the same original replies. -/
theorem targetActualTypedReplay_take {context bank seed retained roots offset prepare feedback bounds hStep cStep hFeedback : Str → Str}
    {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx state i live, hStep (tup [tup [tup [ctx,state],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback) (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str))
    (ambient first offsetBits gates reports cut : ℕ) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let full := V.view x tape tr
    let past := V.view x tape (tr.take cut)
    let total := targetCompletedLogicalGates lam C (tr.length-clock x)
    let earlier := targetCompletedLogicalGates lam C (cut-clock x)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient) (s : NativeCCZKeyState v),
      B.perm = flatTrapPermutation R.π → R.roster = B.roster → R.jobs = protocolPreparationJobs lam C → 0 < depth →
      (∀ history ∈ [tr,tr.take cut],
        R.stateAt split tracks first (V.msgBound x) history = some s ∧
        retained (V.view x tape history) = encOpt (some s.verifierState.code) ∧
        bank (V.view x tape history) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster]) →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      clock x ≤ cut → cut ≤ tr.length → earlier ≤ total →
      let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
      let instructions (view : Str) (n : ℕ) := targetLiveCompiledInstructions lam C n (tup [context view,retained view])
      ((instructions past earlier).foldl (targetLiveAdvance advance) (some (seed past))) =
        ((instructions full total).take earlier).foldl (targetLiveAdvance advance) (some (seed full)) := by
  intro x μ v depth full past total earlier B R s hPerm hRoster hJobs hDepth hAt hOffset hBounds hClock hCut hEarlier
    advance instructions
  obtain ⟨hFull,hFullRetained,hFullBank⟩ := hAt tr (by simp)
  obtain ⟨hPast,hPastRetained,hPastBank⟩ := hAt (tr.take cut) (by simp)
  have hKnown (history : List (Str × Str)) (h : history ∈ [tr,tr.take cut]) :
      bank (V.view x tape history) = tup [wireList (List.ofFn B.perm),tup B.roster] := by
    rw [hPerm,← hRoster]
    exact (hAt history h).2.2
  have hFullCtx := hContext V lam C tape tr _ _ (hKnown tr (by simp))
  have hPastCtx := hContext V lam C tape (tr.take cut) _ _ (hKnown _ (by simp))
  obtain ⟨seedKeys,hSeeds⟩ := targetSeedFromAcceptedRoster_stable hSeed v depth B.bits B.base ambient B.sourceRounds lam C V tape
    (clock x) B.perm B.tapes B.keys B.tapesLength B.dataFits B.keysFit B.keyDigits
  have hSeedEq : seed past = seed full := (hSeeds (tr.take cut) hPastCtx).trans (hSeeds tr hFullCtx).symm
  obtain ⟨hTyped,_,_⟩ := targetActualTypedReplay_layout (retained := retained) hContext hSeed hHadamard hHStep hRoots hPrepare
    split tracks hCCZ hCStep V lam C tape tr ambient first offsetBits gates reports B R s hPerm hRoster hJobs hDepth
    hFull hFullRetained hFullBank hOffset hBounds (hClock.trans hCut)
  rw [hSeedEq]
  apply targetLiveCompiledTrajectory_samePrefix lam C (tup [context full,retained full]) (tup [context past,retained past])
    (seed full) total earlier (targetCompletedLogicalGates_le lam C _) hEarlier
  intro i hi state hm
  obtain ⟨chart,keys,hState⟩ := hTyped i.val (hi.le.trans hEarlier) state hm
  let live := chart.rows B.place keys
  have hWindow := targetReadWindow_complete lam C (cut-clock x) i hi
  cases hGate : (compiledTargetWord lam C)[i] with
  | h q =>
    have hRead : clock x+targetReadGateStart lam C i.val < cut := by
      rw [hGate,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_hadamard,List.length_singleton] at hWindow
      omega
    obtain ⟨L,hLeaf,hFit,hWidths,hWord,_⟩ := targetHadamardFromAcceptedRoster v depth B.bits B.base ambient B.sourceRounds
      lam C B.perm B.tapes B.keys B.tapesLength B.dataFits B.keysFit i q hGate
    have hLive : q.val < live.length := by simpa only [live,LivePreparedRoster.rows,targetLiveRecords_length] using q.isLt
    have hRow : live[q.val]'hLive = targetLivePacket (fun j => B.place (chart.place (q,j))) (keys q) :=
      targetLiveRecords_at _ _ _
    have hCtx (history : List (Str × Str)) (h : history ∈ [tr,tr.take cut]) := hContext V lam C tape history _ _ (hKnown history h)
    have hFirst := hCtx tr (by simp)
    have hSecond := hCtx (tr.take cut) (by simp)
    rw [hPerm] at hFirst hSecond
    have he := targetHadamardStep_take_completed hHStep hHadamard V tape tr (clock x) cut i q hGate L B.keys B.roster live
      hLeaf hLive hFit hWidths B.keyDigits hWord _ R.π (keys q) hRow (retained full) (retained past) hRead hCut hFirst hSecond
    rw [PhysicalEmitter.gateTag,hState]
    exact congrArg targetVerifierOption he
  | ccz a b c =>
    let operands : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C)) := ![a,b,c]
    let operand := targetCCZOperandEmbedding lam C i operands hGate
    have hOperand : (compiledTargetWord lam C)[i] = .ccz (operand 0) (operand 1) (operand 2) := hGate
    have hRead : clock x+targetReadGateStart lam C i.val+10 ≤ cut := by
      rw [hGate,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_ccz,List.length_ofFn] at hWindow
      omega
    obtain ⟨rooted,hRows,_⟩ := targetRootedLiveChart i operand hOperand B R hJobs hRoster chart keys
    obtain ⟨A,incoming,G,fallback,initial,hIncoming,hRight,_,hRequest,_⟩ := targetCCZRootedRequest_geometry hContext hRoots hPrepare V lam C tape first
      offsetBits split tracks i operand hOperand R hJobs hDepth s rooted keys hOffset
    let hRequest := hRequest tape rfl
    dsimp only [TargetCCZFixedRequest] at hRequest
    have hRequestFull := hRequest tr hFull hFullBank
    have hRequestPast := hRequest (tr.take cut) hPast hPastBank
    rw [hRows] at hRequestFull hRequestPast
    have hLive (r : Fin 3) : (operand r).val < live.length := by
      simpa only [live,LivePreparedRoster.rows,targetLiveRecords_length] using (operand r).isLt
    have hRight' (r : Fin 3) : incoming ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (.inr r)) = live[(operand r).val]'(hLive r) := by
      rw [hRight r]
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem (hLive r)]
      change some _ = (chart.rows B.place keys)[(operand r).val]?
      rw [← hRows]
      symm
      exact List.getElem?_eq_some_iff.mpr ⟨by simp only [LivePreparedRoster.rows,targetLiveRecords_length,Fin.isLt],
        targetLiveRecords_at _ keys (operand r)⟩
    let order := targetCCZSecretOrder (targetInstructionRosterBase lam C i.val) (protocolDistillationOrderTable lam C offsetBits tape)
    have he := targetCCZAdvance_take_completed split tracks hCCZ hCStep A incoming G fallback R.π order initial hIncoming
      V lam C tape tr (clock x) gates reports cut i operand live hLive (context full) (context past)
      (encOpt (some s.verifierState.code)) (encOpt (some s.verifierState.code)) hOperand hRight'
      hRead hCut hRequestFull hRequestPast hBounds
    rw [PhysicalEmitter.gateTag,hState]
    simp only [advance,if_pos,show retained full = _ from hFullRetained,show retained past = _ from hPastRetained]
    exact congrArg targetVerifierOption he

end QSampVerif
