import Theorems.Lem_QSampVerif_ProtocolTargetActualLayoutReplay
import Theorems.Lem_QSampVerif_ProtocolTargetInitializedBank

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode TriorthogonalCCZ
open CCZInjection
attribute [local irreducible] protocolScale

/-- On a known live chart extending the passing Section 10 record, the
actual bounded table fits and the original verifier dispatches on that
table immediately. No later acceptance premise is used. -/
theorem targetHonestRuntime_dispatch {context bank seed retained roots offset prepare feedback bounds hStep cStep hFeedback : Str → Str}
    {hadamard ccz terminal capacityWord : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx state i live, hStep (tup [tup [tup [ctx,state],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback)
    (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str))
    (ambient first offsetBits gates reports : ℕ) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let view := V.view x tape tr
    let completed := targetCompletedLogicalGates lam C (tr.length-clock x)
    let logical := ambientWidth C.n (targetTicketBits lam C)
    let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
    let instructions := targetLiveCompiledInstructions lam C completed (tup [context view,retained view])
    let live := instructions.foldl (targetLiveAdvance advance) (some (seed view))
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient) (state : NativeCCZKeyState v),
      B.perm = flatTrapPermutation R.π → R.roster = B.roster → R.jobs = protocolPreparationJobs lam C → 0 < depth →
      R.stateAt split tracks first (V.msgBound x) tr = some state →
      retained view = encOpt (some state.verifierState.code) →
      bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] → clock x ≤ tr.length →
      (capacityWord view).length = targetLiveTableCapacity logical (3*7^v) ambient →
      ((∀ pre : List (Bool × Str), pre <+: instructions →
          (encOpt (pre.foldl (targetLiveAdvance advance) (some (seed view)))).length ≤ (capacityWord view).length) →
        ∀ r : Fin (targetReadRounds lam C).length, clock x+r.val = tr.length →
          V.next view = (live.map fun s =>
            TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r] (tup [view,s])).getD []) →
      ∀ table : Str, live = some table →
      ∀ r : Fin (targetReadRounds lam C).length, clock x+r.val = tr.length →
        V.next view = TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r] (tup [view,table]) := by
  intro x μ v depth view completed logical advance instructions live B R state hPerm hRoster hJobs hDepth
    hState hRetained hBank hOffset hBounds hClock hCapacity hDispatch table hLive r hRound
  have hFit := (targetActualTypedReplay_layout (retained := retained) hContext hSeed hHadamard hHStep hRoots hPrepare split tracks
    hCCZ hCStep V lam C tape tr ambient first offsetBits gates reports B R state hPerm hRoster hJobs hDepth
    hState hRetained hBank hOffset hBounds hClock).2.1
  have hCap (pre : List (Bool × Str)) (hpre : pre <+: instructions) :
      (encOpt (pre.foldl (targetLiveAdvance advance) (some (seed view)))).length ≤ (capacityWord view).length := by
    rw [hCapacity]
    exact hFit pre hpre
  rw [hDispatch hCap r hRound,hLive,Option.map_some,Option.getD_some]

end QSampVerif
