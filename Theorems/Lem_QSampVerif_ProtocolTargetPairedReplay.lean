import Theorems.Lem_QSampVerif_ProtocolTargetActualLayoutReplay
import Theorems.Lem_QSampVerif_ProtocolTargetRootedChart
import Theorems.Lem_QSampVerif_ProtocolTargetPairedFeedback

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 12000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TriorthogonalCCZ TrapCode
attribute [local irreducible] protocolScale

/-- Target replay on two original views uses the same live table when
the accepted Section 10 state, private orders and later raw reports agree. -/
theorem targetActualTypedReplay_paired {context bank seed retained roots offset prepare feedback bounds hStep cStep hFeedback : Str → Str}
    {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx state i live, hStep (tup [tup [tup [ctx,state],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback) (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : List (Str × Str))
    (ambient first offsetBits gates reports : ℕ) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let viewL := V.view x leftTape left
    let viewR := V.view x rightTape right
    let total := targetCompletedLogicalGates lam C (left.length-clock x)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient) (s : NativeCCZKeyState v),
      B.perm = flatTrapPermutation R.π → R.roster = B.roster → R.jobs = protocolPreparationJobs lam C → 0 < depth →
      R.stateAt split tracks first (V.msgBound x) left = some s →
      R.stateAt split tracks first (V.msgBound x) right = some s →
      retained viewL = encOpt (some s.verifierState.code) → retained viewR = encOpt (some s.verifierState.code) →
      bank viewL = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] →
      bank viewR = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      clock x ≤ left.length → left.length = right.length →
      protocolDistillationOrderTable lam C offsetBits leftTape = protocolDistillationOrderTable lam C offsetBits rightTape →
      (∀ j, clock x ≤ j → (left.getD j ([],[])).2.take (V.msgBound x) = (right.getD j ([],[])).2.take (V.msgBound x)) →
      let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
      let instructions (view : Str) := targetLiveCompiledInstructions lam C total (tup [context view,retained view])
      (instructions viewR).foldl (targetLiveAdvance advance) (some (seed viewR)) =
        (instructions viewL).foldl (targetLiveAdvance advance) (some (seed viewL)) := by
  intro x μ v depth viewL viewR total B R s hPerm hRoster hJobs hDepth hLeft hRight hLeftRetained hRightRetained hLeftBank
    hRightBank hOffset hBounds hClock hLen hOrder hRaw advance instructions
  have hBankL : bank viewL = tup [wireList (List.ofFn B.perm),tup B.roster] := by
    rw [hPerm,← hRoster]
    exact hLeftBank
  have hBankR : bank viewR = tup [wireList (List.ofFn B.perm),tup B.roster] := by
    rw [hPerm,← hRoster]
    exact hRightBank
  have hCtxL := hContext V lam C leftTape left _ _ hBankL
  have hCtxR := hContext V lam C rightTape right _ _ hBankR
  obtain ⟨_,hSeeds,_⟩ := targetSeedFromAcceptedRoster_forTapes hSeed v depth B.bits B.base ambient B.sourceRounds lam C V
    (clock x) B.perm B.tapes B.keys B.tapesLength B.dataFits B.keysFit B.keyDigits
  have hSeedEq : seed viewR = seed viewL := (hSeeds rightTape right hCtxR).trans ((hSeeds leftTape left hCtxL).symm)
  obtain ⟨hTyped,_,_⟩ := targetActualTypedReplay_layout (retained := retained) hContext hSeed hHadamard hHStep hRoots hPrepare
    split tracks hCCZ hCStep V lam C leftTape left ambient first offsetBits gates reports B R s hPerm hRoster hJobs hDepth
    hLeft hLeftRetained hLeftBank hOffset hBounds hClock
  have hTotal : (instructions viewL).length = total := by simp [instructions,targetLiveCompiledInstructions]
  rw [← List.take_of_length_le hTotal.le]
  rw [hSeedEq]
  apply targetLiveCompiledTrajectory_samePrefix lam C (tup [context viewL,retained viewL]) (tup [context viewR,retained viewR])
    (seed viewL) total total (targetCompletedLogicalGates_le lam C _) le_rfl
  intro i hi state hm
  obtain ⟨chart,keys,hState⟩ := hTyped i.val hi.le state hm
  let live := chart.rows B.place keys
  have hWindow := targetReadWindow_complete lam C (left.length-clock x) i hi
  cases hGate : (compiledTargetWord lam C)[i] with
  | h q =>
    let slot := clock x+targetReadGateStart lam C i.val
    have hReadL : slot < left.length := by
      rw [hGate,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_hadamard,List.length_singleton] at hWindow
      dsimp only [slot]
      omega
    have hReadR : slot < right.length := hLen ▸ hReadL
    have hReport := hRaw slot (Nat.le_add_right ..)
    rw [List.getD_eq_getElem _ _ hReadL,List.getD_eq_getElem _ _ hReadR] at hReport
    obtain ⟨L,hLeaf,hFit,hWidths,hWord,_⟩ := targetHadamardFromAcceptedRoster v depth B.bits B.base ambient B.sourceRounds
      lam C B.perm B.tapes B.keys B.tapesLength B.dataFits B.keysFit i q hGate
    have hLive : q.val < live.length := by simpa only [live,LivePreparedRoster.rows,targetLiveRecords_length] using q.isLt
    have hRow : live[q.val]'hLive = targetLivePacket (fun j => B.place (chart.place (q,j))) (keys q) :=
      targetLiveRecords_at _ _ _
    rw [hPerm] at hCtxL hCtxR
    have he := targetHadamardStep_eq_of_report hHStep hHadamard V leftTape rightTape left right (clock x) i q hGate L B.keys B.roster live
      hLeaf hLive hFit hWidths B.keyDigits hWord _ R.π (keys q) hRow (retained viewL) (retained viewR) hCtxL hCtxR hReadL hReadR hReport
    rw [PhysicalEmitter.gateTag,hState]
    exact congrArg targetVerifierOption he
  | ccz a b c =>
    let operands : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C)) := ![a,b,c]
    let operand := targetCCZOperandEmbedding lam C i operands hGate
    have hOperand : (compiledTargetWord lam C)[i] = .ccz (operand 0) (operand 1) (operand 2) := hGate
    have hReadL : clock x+targetReadGateStart lam C i.val+10 ≤ left.length := by
      rw [hGate,PhysicalEmitter.gateTag,TargetReadRound.gateRounds_ccz,List.length_ofFn] at hWindow
      omega
    have hReadR : clock x+targetReadGateStart lam C i.val+10 ≤ right.length := hLen ▸ hReadL
    obtain ⟨rooted,hRows,_⟩ := targetRootedLiveChart i operand hOperand B R hJobs hRoster chart keys
    obtain ⟨A,incoming,G,fallback,initial,hIncoming,hRightData,_,hRequest,_⟩ := targetCCZRootedRequest_geometry hContext hRoots hPrepare V lam C leftTape first
      offsetBits split tracks i operand hOperand R hJobs hDepth s rooted keys hOffset
    have hRequestL := hRequest leftTape rfl left hLeft hLeftBank
    have hRequestR := hRequest rightTape hOrder.symm right hRight hRightBank
    dsimp only [TargetCCZFixedRequest] at hRequestL hRequestR
    rw [hRows] at hRequestL hRequestR
    have hLive (r : Fin 3) : (operand r).val < live.length := by
      simpa only [live,LivePreparedRoster.rows,targetLiveRecords_length] using (operand r).isLt
    have hRight' (r : Fin 3) : incoming ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (.inr r)) = live[(operand r).val]'(hLive r) := by
      rw [hRightData r]
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem (hLive r)]
      change some _ = (chart.rows B.place keys)[(operand r).val]?
      rw [← hRows]
      symm
      exact List.getElem?_eq_some_iff.mpr ⟨by simp only [LivePreparedRoster.rows,targetLiveRecords_length,Fin.isLt],
        targetLiveRecords_at _ keys (operand r)⟩
    let order := targetCCZSecretOrder (targetInstructionRosterBase lam C i.val) (protocolDistillationOrderTable lam C offsetBits leftTape)
    have he := targetCCZAdvance_eq_of_reports split tracks hCCZ hCStep A incoming G fallback R.π order initial hIncoming
      V lam C leftTape rightTape left right (clock x) gates reports i operand live hLive (context viewL) (context viewR)
      (encOpt (some s.verifierState.code)) (encOpt (some s.verifierState.code)) hOperand hRight'
      hReadL hReadR hRequestL hRequestR hBounds (fun r _ => hRaw _ (by omega))
    rw [PhysicalEmitter.gateTag,hState]
    simp only [advance,if_pos,show retained viewL = _ from hLeftRetained,show retained viewR = _ from hRightRetained]
    exact congrArg targetVerifierOption he

end QSampVerif
