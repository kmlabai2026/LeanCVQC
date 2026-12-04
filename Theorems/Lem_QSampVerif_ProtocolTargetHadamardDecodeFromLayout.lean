import Theorems.Lem_QSampVerif_ProtocolTargetSelectedPadInput
import Theorems.Lem_QSampVerif_ProtocolTargetHadamardTypedStep

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
attribute [local irreducible] protocolScale

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- A successful literal H gate contains the full clipped Bell reply
and its unique analytical label from the original fresh key. -/
theorem targetHadamardDecode_onSuccessfulLayout
    {context bank step feedback : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context)
    (hFeedback : TargetHadamardTranscriptAdvanceSpec feedback)
    (hStep : ∀ ctx saved i live, step (tup [tup [tup [ctx,saved],unary i],live]) = feedback (tup [tup [ctx,unary i],live]))
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str))
    (ambient : ℕ) (i : TargetHadamardIndex lam C) (q : Fin (Width lam C))
    (hGate : (compiledTargetWord lam C)[i.val] = .h q) (retained : Str) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let view := V.view x tape tr
    let k := clock x+targetReadGateStart lam C i.val.val
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial old : RegisterKeys v (Width lam C))
      (chart : LivePreparedRoster v depth (Width lam C) (targetInstructionRosterBase lam C i.val.val) (protocolPreparationJobs lam C)),
      let fresh := (B.selectedPadInput R hJobs hDepth state initial).hadamard i
      let live := chart.rows B.place old
      bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup B.roster] →
      ∀ (hRound : k < tr.length),
        let reply := (tr[k]'hRound).2.take (V.msgBound x)
        (targetVerifierOption (step (tup [tup [tup [context view,retained],unary i.val.val],tup live]))).isSome = true →
        2*(3*7^v) ≤ reply.length ∧
          (decodeBell v R.π (old q) (padComponents _ fresh.1)
            (nativeBellRawPair (pairs := 1) (fun j => reply.getD j.val false) 0)).isSome = true := by
  intro x μ v depth view k B R hJobs hDepth state initial old chart fresh live hBank hRound reply hSuccess
  let data (j : Fin (3*7^v)) := B.place (chart.place (q,j))
  have hLive : q.val < live.length := by simpa only [live,LivePreparedRoster.rows,targetLiveRecords_length] using q.isLt
  have hRow : live[q.val]'hLive = targetLivePacket data (old q) := targetLiveRecords_at _ _ _
  obtain ⟨L,hLeaf,hFit,hWidths,hRoster,_⟩ := targetHadamardFromAcceptedRoster v depth B.bits B.base ambient B.sourceRounds
    lam C B.perm B.tapes B.keys B.tapesLength B.dataFits B.keysFit i.val q hGate
  have hCtx := hContext V lam C tape tr _ _ hBank
  have hActual := hFeedback V lam C tape i.val q L B.keys B.roster live depth hLeaf data R.π (old q) tr (clock x) hLive hRound
    hGate hRow hFit hWidths B.keyDigits hRoster
  rw [hStep,hCtx,hActual] at hSuccess
  let firstKey := distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
    (L.distillationBank B.keys) 0 depth ⟨0,by decide⟩
  let secondKey := distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
    (L.distillationBank B.keys) 0 depth ⟨1,by decide⟩
  let decoded := decodeBell v R.π (old q) firstKey (nativeBellRawPair (pairs := 1) (fun j => reply.getD j.val false) 0)
  let output (label : BellLabel) := targetLivePacket (preparationLeafPacket L ⟨0,hLeaf⟩ ⟨1,by decide⟩)
    (absorbLogicalFrame R.π secondKey label.1 label.2)
  change (targetVerifierOption (if 2*(3*7^v) ≤ reply.length then encOpt (decoded.map fun p => tup (live.set q.val (output p)))
    else [false])).isSome = true at hSuccess
  split at hSuccess
  · rename_i hFitReply
    rw [targetVerifierOption_encOpt,Option.isSome_map] at hSuccess
    have hFresh : padComponents _ fresh.1 = firstKey :=
      (B.selectedPadInput_hadamard R hJobs hDepth state initial i L hRoster).1
    rw [hFresh]
    exact ⟨hFitReply,hSuccess⟩
  · contradiction

end QSampVerif
