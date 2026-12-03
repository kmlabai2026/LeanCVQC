import Theorems.Lem_QSampVerif_ProtocolTargetActualTypedReplay
import Theorems.Lem_QSampVerif_ProtocolTargetAcceptedLayout

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TriorthogonalCCZ TrapCode
attribute [local irreducible] protocolScale

/-- The original target's live replay is typed and bounded in the common
public layout from its accepted preparation transcript. -/
theorem targetActualTypedReplay_layout {context bank seed retained roots offset prepare feedback bounds hStep cStep hFeedback : Str → Str}
    {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx state i live, hStep (tup [tup [tup [ctx,state],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback) (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str))
    (ambient first offsetBits gates reports : ℕ) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let view := V.view x tape tr
    let complete := targetCompletedLogicalGates lam C (tr.length-clock x)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient) (s : NativeCCZKeyState v),
      B.perm = flatTrapPermutation R.π → R.roster = B.roster → R.jobs = protocolPreparationJobs lam C → 0 < depth →
      R.stateAt split tracks first (V.msgBound x) tr = some s →
      retained view = encOpt (some s.verifierState.code) →
      bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] → clock x ≤ tr.length →
      let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
      let instructions := targetLiveCompiledInstructions lam C complete (tup [context view,retained view])
      let current (i : ℕ) := (instructions.take i).foldl (targetLiveAdvance advance) (some (seed view))
      (∀ i ≤ complete, ∀ state ∈ current i,
        ∃ (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
          (targetInstructionRosterBase lam C i) (protocolPreparationJobs lam C))
          (pads : Fin (ambientWidth C.n (targetTicketBits lam C)) → Pad (Positions v)),
            state = tup (chart.rows B.place pads)) ∧
      (∀ pre : List (Bool × Str), pre <+: instructions →
        (encOpt (pre.foldl (targetLiveAdvance advance) (some (seed view)))).length ≤
          targetLiveTableCapacity (ambientWidth C.n (targetTicketBits lam C)) (3*7^v) ambient) ∧
      ((current complete).isSome = true → ∀ i ≤ complete, (current i).isSome = true) := by
  intro x μ v depth view complete B R s hPerm hRoster hJobs hDepth hState hRetained hBank hOffset hBounds hClock
  rcases B with ⟨bits,base,sourceRounds,perm,tapes,keys,hLen,hData,hKeys,hDigits⟩
  change perm = flatTrapPermutation R.π at hPerm
  subst perm
  have hActual := targetActualTypedReplay (retained := retained) hContext hSeed hHadamard hHStep hRoots hPrepare split tracks
    hCCZ hCStep V lam C tape tr ambient bits base sourceRounds first offsetBits gates reports tapes keys R s hLen hData hKeys
    hDigits hJobs hRoster hDepth hState hRetained (by rw [hRoster] at hBank; exact hBank) hOffset hBounds hClock
  exact hActual

end QSampVerif
