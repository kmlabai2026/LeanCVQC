import Theorems.Lem_QSampVerif_ProtocolTargetHonestReadout
import Theorems.Lem_QSampVerif_ProtocolTargetBoundaryFromLayout
import Theorems.Lem_QSampVerif_ProtocolTargetHadamardTypedStep

set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 9900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ CCZInjection
attribute [local irreducible] protocolScale

/-- The H feedback on a complete honest padded report applies exactly the
same Bell label and frame update as its physical command. Both original
resource pads are the actual replayed pads of the accepted roster leaf. -/
theorem targetHadamardStep_onNativeReport {context bank feedback step : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hFeedback : TargetHadamardTranscriptAdvanceSpec feedback)
    (hStep : ∀ ctx retained i live, step (tup [tup [tup [ctx,retained],unary i],live]) =
      feedback (tup [tup [ctx,unary i],live]))
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str))
    (ambient reports : ℕ) (i : Fin (compiledTargetWord lam C).length)
    (q : Fin (ambientWidth C.n (targetTicketBits lam C))) (hGate : (compiledTargetWord lam C)[i] = .h q) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let view := V.view x tape tr
    let logical := ambientWidth C.n (targetTicketBits lam C)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (π : Equiv.Perm (Positions v))
      (chart : LivePreparedRoster v depth logical (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
      (old : RegisterKeys v logical) (retained : Str),
      B.perm = flatTrapPermutation π → bank view = tup [wireList (List.ofFn B.perm),tup B.roster] →
      let plans := preparationRosterPlans v depth B.bits B.perm (protocolPreparationJobs lam C) B.tapes
      let place := (targetHadamardLiveAddress i q hGate chart).trans B.place
      let E := nativeBellReadEval (pairs := 1) place
      let live := chart.rows B.place old
      ∃ (L : PreparationLeafPlacement .hadamard v B.base ambient B.sourceRounds plans) (hLeaf : 0 < L.selected.length),
        (∀ (r : Fin 2) (j : Fin (3*7^v)), preparationLeafPacket L ⟨0,hLeaf⟩ r j =
          B.place (targetHadamardResourceAddress v depth lam C i q hGate (r,j))) ∧
        B.roster[targetInstructionRosterBase lam C i.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
        ∀ (hRound : clock x+targetReadGateStart lam C i.val < tr.length) (_hCount : 2*(3*7^v) ≤ reports)
          (y : Qubits ambient),
          let padded := List.ofFn (evalReport E reports y)
          let first := distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
            (L.distillationBank B.keys) 0 depth ⟨0,by decide⟩
          let second := distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
            (L.distillationBank B.keys) 0 depth ⟨1,by decide⟩
          let physical := (ambientPacketBasis place y).1
          let label := decodeBell v π (old q) first (physical 0,physical 1)
          let update := targetVerifierOption (step (tup [tup [tup [context view,retained],unary i.val],tup live]))
          (tr[clock x+targetReadGateStart lam C i.val]'hRound).2.take (V.msgBound x) = padded →
          update = label.map (fun p => tup (live.set q.val
            (targetLivePacket (preparationLeafPacket L ⟨0,hLeaf⟩ ⟨1,by decide⟩)
              (absorbLogicalFrame π second p.1 p.2)))) := by
  intro x μ v depth view logical B π chart old retained hPerm hBank plans place E live
  obtain ⟨L,hLeaf,hFit,hWidths,hRoster,hResource⟩ := targetHadamardFromAcceptedRoster v depth B.bits B.base ambient B.sourceRounds
    lam C B.perm B.tapes B.keys B.tapesLength B.dataFits B.keysFit i q hGate
  refine ⟨L,hLeaf,hResource,hRoster,?_⟩
  intro hRound hCount y padded first second physical label update hReport
  let data (j : Fin (3*7^v)) := B.place (chart.place (q,j))
  have hLive : q.val < live.length := by simpa only [live,LivePreparedRoster.rows,targetLiveRecords_length] using q.isLt
  have hAt : live[q.val] = targetLivePacket data (old q) := targetLiveRecords_at _ _ _
  have hCtx := hContext V lam C tape tr _ _ hBank
  rw [hPerm] at hCtx
  have hReply := hFeedback V lam C tape i q L B.keys B.roster live depth hLeaf data π (old q) tr (clock x) hLive hRound
    hGate hAt hFit hWidths B.keyDigits hRoster
  change targetVerifierOption (step (tup [tup [tup [context view,retained],unary i.val],tup live])) = _
  rw [hStep,hCtx,hReply]
  rw [hReport]
  have hLen : 2*(3*7^v) ≤ padded.length := by
    change 2*(3*7^v) ≤ (List.ofFn (evalReport E reports y)).length
    rwa [List.length_ofFn]
  rw [if_pos hLen,targetVerifierOption_encOpt,targetNativeHadamardReport place hCount y]

end QSampVerif
