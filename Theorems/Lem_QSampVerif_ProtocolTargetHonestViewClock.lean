import Theorems.Lem_QSampVerif_ProtocolTargetHonestClock
import Theorems.Lem_QSampVerif_ProtocolTargetActualPrefix

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode TriorthogonalCCZ
attribute [local irreducible] protocolScale

/-- A later transcript with a complete strict gate report keeps the
previous authenticated live rows on all earlier cuts of that same gate.
Its final callback is exactly the next bounded replay step. -/
theorem targetActualTypedReplay_honestStep
    {context bank seed retained roots offset prepare feedback bounds hStep cStep hFeedback : Str → Str}
    {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx state i live, hStep (tup [tup [tup [ctx,state],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback)
    (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str))
    (i : Fin (compiledTargetWord lam C).length) (ambient first offsetBits gates reports : ℕ) :
    let x := commonInput lam C
    let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
    let depth := Nat.clog 2 ((protocolScale lam C.encode.length)^3+2*(8*protocolScale lam C.encode.length)+1)
    let start := clock x+targetReadGateStart lam C i.val
    let block := (TargetReadRound.gateRounds (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) i.val).length
    let full := V.view x tape tr
    let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
    let instructions (view : Str) (n : ℕ) := targetLiveCompiledInstructions lam C n (tup [context view,retained view])
    let current (view : Str) (n : ℕ) := (instructions view n).foldl (targetLiveAdvance advance) (some (seed view))
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient) (s : NativeCCZKeyState v),
      B.perm = flatTrapPermutation R.π → R.roster = B.roster → R.jobs = protocolPreparationJobs lam C → 0 < depth →
      (∀ history, (history = tr ∨ ∃ k, k ≤ tr.length ∧ start ≤ k ∧ history = tr.take k) →
        R.stateAt split tracks first (V.msgBound x) history = some s ∧
        retained (V.view x tape history) = encOpt (some s.verifierState.code) ∧
        bank (V.view x tape history) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster]) →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      tr.length = start+block →
      ∀ before after : Str, current (V.view x tape (tr.take start)) i.val = some before →
        advance (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i])
          (tup [tup [context full,retained full],unary i.val]) before = some after →
        (∀ j : Fin block, current (V.view x tape (tr.take (start+j.val))) i.val = some before) ∧
        current full (i.val+1) = some after := by
  intro x v depth start block full advance instructions current B R s hPerm hRoster hJobs hDepth hAt
    hOffset hBounds hLength before after hBefore hAdvance
  have hEnd : tr.length = clock x+targetReadGateStart lam C (i.val+1) := by
    rw [targetReadGateStart_succ lam C i,← Nat.add_assoc]
    exact hLength
  have hTotal : targetCompletedLogicalGates lam C (tr.length-clock x) = i.val+1 := by
    rw [hEnd,Nat.add_sub_cancel_left]
    exact targetCompletedLogicalGates_atBoundary lam C i.succ
  have hBlock : 0 < block := by
    unfold block
    cases (compiledTargetWord lam C)[i] <;>
      simp only [PhysicalEmitter.gateTag,TargetReadRound.gateRounds_hadamard,TargetReadRound.gateRounds_ccz,
        List.length_singleton,List.length_ofFn] <;> decide
  have hAtCut (j : Fin block) :
      current (V.view x tape (tr.take (start+j.val))) i.val =
        ((instructions full (i.val+1)).take i.val).foldl (targetLiveAdvance advance) (some (seed full)) := by
    let k := start+j.val
    have hk : k ≤ tr.length := by rw [hLength]; exact Nat.add_le_add_left j.isLt.le _
    have hClock : clock x ≤ k := by unfold k start; omega
    have hCount : targetCompletedLogicalGates lam C (k-clock x) = i.val := by
      change targetCompletedLogicalGates lam C (clock x+targetReadGateStart lam C i.val+j.val-clock x) = _
      rw [Nat.add_assoc,Nat.add_sub_cancel_left]
      exact targetCompletedLogicalGates_atRead lam C i j.val j.isLt
    have hReplay := targetActualTypedReplay_take (retained := retained) hContext hSeed hHadamard hHStep hRoots hPrepare
      split tracks hCCZ hCStep V lam C tape tr ambient first offsetBits gates reports k B R s hPerm hRoster hJobs hDepth
      (fun history hHist => by
        rcases List.mem_cons.mp hHist with h | h
        · exact hAt history (Or.inl h)
        · rw [List.mem_singleton] at h
          exact hAt history (Or.inr ⟨k,hk,Nat.le_add_right ..,h⟩))
      hOffset hBounds hClock hk (by rw [hCount,hTotal]; omega)
    change current (V.view x tape (tr.take k)) (targetCompletedLogicalGates lam C (k-clock x)) = _ at hReplay
    rw [hCount,hTotal] at hReplay
    exact hReplay
  have hPrior : ((instructions full (i.val+1)).take i.val).foldl (targetLiveAdvance advance) (some (seed full)) = some before :=
    (hAtCut ⟨0,hBlock⟩).symm.trans (by simpa only [Nat.add_zero] using hBefore)
  refine ⟨fun j => (hAtCut j).trans hPrior,?_⟩
  have hSucc := targetLiveCompiledTrajectory_step_accepts lam C (tup [context full,retained full]) (seed full)
    (advance := advance) (i.val+1) i (Nat.lt_succ_self _) before after hPrior hAdvance
  change (((instructions full (i.val+1)).take (i.val+1)).foldl (targetLiveAdvance advance) (some (seed full))) = _ at hSucc
  rw [List.take_of_length_le] at hSucc
  · exact hSucc
  · simp only [instructions,targetLiveCompiledInstructions,List.length_map,List.length_range,le_rfl]

/-- After the last compiled gate, every extension through terminal
readout retains the live table from the exact terminal boundary. -/
theorem targetActualTypedReplay_terminalFixed
    {context bank seed retained roots offset prepare feedback bounds hStep cStep hFeedback : Str → Str}
    {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx state i live, hStep (tup [tup [tup [ctx,state],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback)
    (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (past tr : List (Str × Str))
    (ambient first offsetBits gates reports : ℕ) :
    let x := commonInput lam C
    let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
    let depth := Nat.clog 2 ((protocolScale lam C.encode.length)^3+2*(8*protocolScale lam C.encode.length)+1)
    let n := (compiledTargetWord lam C).length
    let start := clock x+targetReadGateStart lam C n
    let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
    let instructions (view : Str) (n : ℕ) := targetLiveCompiledInstructions lam C n (tup [context view,retained view])
    let current (view : Str) := (instructions view n).foldl (targetLiveAdvance advance) (some (seed view))
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient) (s : NativeCCZKeyState v),
      B.perm = flatTrapPermutation R.π → R.roster = B.roster → R.jobs = protocolPreparationJobs lam C → 0 < depth →
      (∀ history, past <+: history →
        R.stateAt split tracks first (V.msgBound x) history = some s ∧
        retained (V.view x tape history) = encOpt (some s.verifierState.code) ∧
        bank (V.view x tape history) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster]) →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      past.length = start → past <+: tr →
      current (V.view x tape tr) = current (V.view x tape past) := by
  intro x v depth n start advance instructions current B R s hPerm hRoster hJobs hDepth hAt hOffset hBounds hLen hPrefix
  have hTrim : tr.take start = past := by
    rw [← hLen]
    exact (List.prefix_iff_eq_take.mp hPrefix).symm
  have hCut : start ≤ tr.length := hLen ▸ hPrefix.length_le
  have hClock : clock x ≤ start := Nat.le_add_right ..
  have hPast : targetCompletedLogicalGates lam C (start-clock x) = n := by
    change targetCompletedLogicalGates lam C (clock x+targetReadGateStart lam C n-clock x) = n
    rw [Nat.add_sub_cancel_left]
    exact targetCompletedLogicalGates_terminal lam C _ le_rfl
  have hFull : targetCompletedLogicalGates lam C (tr.length-clock x) = n := by
    apply targetCompletedLogicalGates_terminal
    change targetReadGateStart lam C n ≤ tr.length-clock x
    dsimp only [start] at hCut
    omega
  have hReplay := targetActualTypedReplay_take (retained := retained) hContext hSeed hHadamard hHStep hRoots hPrepare
    split tracks hCCZ hCStep V lam C tape tr ambient first offsetBits gates reports start B R s hPerm hRoster hJobs hDepth
    (fun history h => by
      rcases List.mem_cons.mp h with he | he
      · exact hAt history (he ▸ hPrefix)
      · have he' := List.mem_singleton.mp he
        rw [he',hTrim]
        exact hAt past ⟨[],by simp⟩)
    hOffset hBounds hClock hCut (by rw [hPast,hFull])
  change (instructions (V.view x tape (tr.take start)) (targetCompletedLogicalGates lam C (start-clock x))).foldl
      (targetLiveAdvance advance) (some (seed (V.view x tape (tr.take start)))) =
    ((instructions (V.view x tape tr) (targetCompletedLogicalGates lam C (tr.length-clock x))).take
      (targetCompletedLogicalGates lam C (start-clock x))).foldl (targetLiveAdvance advance) (some (seed (V.view x tape tr))) at hReplay
  rw [hPast,hFull,hTrim,List.take_of_length_le] at hReplay
  · exact hReplay.symm
  · simp only [instructions,targetLiveCompiledInstructions,List.length_map,List.length_range,le_refl]

end QSampVerif
