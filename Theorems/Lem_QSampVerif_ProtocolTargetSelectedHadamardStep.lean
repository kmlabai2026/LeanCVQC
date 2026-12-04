import Theorems.Lem_QSampVerif_ProtocolTargetSelectedBoundaryCommand
import Theorems.Lem_QSampVerif_ProtocolTargetSelectedPadTrace
import Theorems.Lem_QSampVerif_ProtocolTargetHadamardSelectedAdvance

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical
attribute [local irreducible] protocolScale

/-- A passing Hadamard row of the original strict tape advances the
actual live table with precisely the tape successor keys on the common
physical chart, even on an arbitrary clipped native transcript. -/
theorem targetHadamardStep_fromSelectedTape {context bank feedback step : Str → Str} {clock : Str → ℕ} {proverWidth : ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hFeedback : TargetHadamardTranscriptAdvanceSpec feedback)
    (hStep : ∀ ctx retained i live, step (tup [tup [tup [ctx,retained],unary i],live]) = feedback (tup [tup [ctx,unary i],live]))
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)) (ambient : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : (TargetCCZIndex lam C × Fin 3) → Bool)
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q) (b : TargetPadRefinement lam C)
    (native : ℕ → RoundStep proverWidth) (raw : ∀ k, Qubits (native k).outW.length) (retained : Str) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let logical := ambientWidth C.n (targetTicketBits lam C)
    let start := clock x
    let j := targetReadGateStart lam C i.val
    let view := V.view x tape tr
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (chart : LivePreparedRoster v depth logical (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
      (s : TargetGatePadState R.π split tracks b i.val),
      let input := B.selectedPhysicalInput R hJobs hDepth state
      let plans := preparationRosterPlans v depth B.bits B.perm (protocolPreparationJobs lam C) B.tapes
      let fresh : (Report v × Report v) × (Report v × Report v) := cast (congrArg TargetGatePadCut.Fresh
        (targetCompiledGatePadCut_hadamard R.π split tracks b i q hGate)) (s.openFuture i).1
      bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup B.roster] →
      B.perm = flatTrapPermutation R.π →
      (∀ r w, B.place (chart.place (r,w)) = input.liveAt selected i.val (r,w)) →
      ∀ (hRound : start+j < tr.length),
      let reply := (tr[start+j]'hRound).2.take (V.msgBound x)
      reply = (List.ofFn (raw j)).take (V.msgBound x) → 2*(3*7^v) ≤ reply.length →
      (∀ (L : PreparationLeafPlacement .hadamard v B.base ambient B.sourceRounds plans),
        B.roster[targetInstructionRosterBase lam C i.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) →
        padComponents _ fresh.1 = distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
          (L.distillationBank B.keys) 0 depth ⟨0,by decide⟩ ∧
        padComponents _ fresh.2 = distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
          (L.distillationBank B.keys) 0 depth ⟨1,by decide⟩) →
      targetCompiledLiteralGateCheck R.π split tracks (V.msgBound x) b native raw i.val s.live (s.openFuture i).1 →
      ∃ next : LivePreparedRoster v depth logical (targetInstructionRosterBase lam C (i.val+1)) (protocolPreparationJobs lam C),
        step (tup [tup [tup [context view,retained],unary i.val],tup (chart.rows B.place (padComponents _ ∘ s.live))]) =
          encOpt (some (tup (next.rows B.place (padComponents _ ∘ (s.advance i).live)))) ∧
        ∀ r w, B.place (next.place (r,w)) = input.liveAt selected (i.val+1) (r,w) := by
  intro x μ v depth logical start j view B R hJobs hDepth state chart s input plans fresh hBank hPerm hChart hRound reply
    hRaw hWidth hFresh hCheck
  let old := padComponents (Positions v) ∘ s.live
  let live := chart.rows B.place old
  let data (w : Fin (3*7^v)) := B.place (chart.place (q,w))
  have hLive : q.val < live.length := by simpa only [live,LivePreparedRoster.rows,targetLiveRecords_length] using q.isLt
  have hAt : live[q.val] = targetLivePacket data (old q) := targetLiveRecords_at _ _ _
  obtain ⟨L,hLeaf,hFit,hWidths,hRoster,hWires⟩ := targetHadamardFromAcceptedRoster v depth B.bits B.base ambient B.sourceRounds
    lam C B.perm B.tapes B.keys B.tapesLength B.dataFits B.keysFit i q hGate
  obtain ⟨hFirst,hSecond⟩ := hFresh L hRoster
  obtain ⟨hDecode,hKeys⟩ := targetGatePadState_hadamard R.π split tracks (V.msgBound x) b native raw i q hGate s hCheck
  have hCtx := hContext V lam C tape tr _ _ hBank
  have hDecode' : decodeBell v R.π (old q) (distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
      (L.distillationBank B.keys) 0 depth ⟨0,by decide⟩) (nativeBellRawPair (pairs := 1) (fun j => reply.getD j.val false) 0) =
      some (b.hadamard i) := by
    rw [← hFirst,hRaw]
    exact hDecode
  have hActual := targetHadamardAdvance_clipped_onDecoded hStep hFeedback i q hGate L B.keys B.roster live hLeaf hFit hWidths
    B.keyDigits hRoster data (old q) hLive hAt V tape tr start R.π retained hRound (b.hadamard i) hCtx hWidth hDecode'
  let key := absorbLogicalFrame R.π (padComponents _ fresh.2) (b.hadamard i).1 (b.hadamard i).2
  have hNew (w : Fin (3*7^v)) : B.place (targetHadamardResourceAddress v depth lam C i q hGate (1,w)) =
      input.hadamard ⟨i,by rw [hGate]; rfl⟩ (1,w) :=
    (congrFun (B.selectedPhysicalInput_hadamard R hJobs hDepth state i q hGate) (1,w)).symm
  obtain ⟨next,hRows,hPhysical⟩ := targetSelectedLiveChart_hadamard input selected i q hGate chart B.place old key hChart hNew
  have hWire : preparationLeafPacket L ⟨0,hLeaf⟩ ⟨1,by decide⟩ =
      fun w => B.place (targetHadamardResourceAddress v depth lam C i q hGate (1,w)) := funext (hWires ⟨1,by decide⟩)
  rw [← hSecond,hWire,hRows] at hActual
  rw [hKeys]
  exact ⟨next,hActual,hPhysical⟩

end QSampVerif
