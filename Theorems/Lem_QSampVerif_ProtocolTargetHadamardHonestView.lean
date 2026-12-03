import Theorems.Lem_QSampVerif_ProtocolTargetHonestHadamard
import Theorems.Lem_QSampVerif_ProtocolTargetHadamardAcceptedWeight

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 9400

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout TrapCode Distillation TriorthogonalCCZ CCZInjection
attribute [local irreducible] protocolScale

/-- A strict padded Bell report advances the actual target Hadamard view
to the next authenticated logical chart. The original resource endpoint
and literal feedback agree on every accepted report, including masks. -/
theorem targetHadamardAdvance_honest_successor {context bank feedback step : Str → Str} {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hFeedback : TargetHadamardTranscriptAdvanceSpec feedback)
    (hStep : ∀ ctx retained i live, step (tup [tup [tup [ctx,retained],unary i],live]) =
      feedback (tup [tup [ctx,unary i],live]))
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : Transcript)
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
      ∃ (L : PreparationLeafPlacement .hadamard v B.base ambient B.sourceRounds plans) (hLeaf : 0 < L.selected.length),
      ∃ next : LivePreparedRoster v depth logical (targetInstructionRosterBase lam C (i.val+1)) (protocolPreparationJobs lam C),
        (∀ (r : Fin 2) (j : Fin (3*7^v)), preparationLeafPacket L ⟨0,hLeaf⟩ r j =
          B.place (targetHadamardResourceAddress v depth lam C i q hGate (r,j))) ∧
        B.roster[targetInstructionRosterBase lam C i.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
        (∀ (j : Fin (3*7^v)), next.place (q,j) = targetHadamardResourceAddress v depth lam C i q hGate (1,j)) ∧
        (∀ (a : Fin logical), a ≠ q → ∀ (j : Fin (3*7^v)), next.place (a,j) = chart.place (a,j)) ∧
        ∀ (hRound : clock x+targetReadGateStart lam C i.val < tr.length) (hCount : 2*(3*7^v) ≤ reports) (raw : BellRecord v) (label : BellLabel),
          let first : Pad (Positions v) := distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
            (L.distillationBank B.keys) 0 depth (0 : Fin 2)
          let second : Pad (Positions v) := distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
            (L.distillationBank B.keys) 0 depth (1 : Fin 2)
          let outputKeys : RegisterKeys v logical := Function.update old q (absorbLogicalFrame π second label.1 label.2)
          (tr[clock x+targetReadGateStart lam C i.val]'hRound).2.take (V.msgBound x) = List.ofFn (targetHadamardPaddedReply hCount raw) →
          decodeBell v π (old q) first raw = some label →
          targetVerifierOption (step (tup [tup [tup [context view,retained],unary i.val],tup (chart.rows B.place old)])) =
            some (tup (next.rows B.place outputKeys)) := by
  intro x μ v depth view logical B π chart old retained hPerm hBank plans
  obtain ⟨L,hLeaf,hResource,hRoster,hAt⟩ := targetHadamardStep_onNativeReport hContext hFeedback hStep
    V lam C tape tr ambient reports i q hGate B π chart old retained hPerm hBank
  obtain ⟨next,hNext,hKeep,hRows⟩ := targetHadamardLiveSuccessor i q hGate chart B.place
  refine ⟨L,hLeaf,next,hResource,hRoster,hNext,hKeep,?_⟩
  intro hRound hCount raw label first second outputKeys hRaw hDecode
  let place := (targetHadamardLiveAddress i q hGate chart).trans B.place
  let frame := (finTwoArrowEquiv (Report v)).symm raw
  let y := (ambientPacketBasis place).symm (frame,fun _ => false)
  have hBasis : ambientPacketBasis place y = (frame,fun _ => false) := (ambientPacketBasis place).apply_symm_apply _
  have hFrame : (frame 0,frame 1) = raw := (finTwoArrowEquiv (Report v)).apply_symm_apply _
  have hNative := targetHadamardPaddedReply_native hCount place y
  rw [hBasis,hFrame] at hNative
  have hUpdate := hAt hRound hCount y (hRaw.trans (congrArg List.ofFn hNative).symm)
  rw [show ambientPacketBasis ((targetHadamardLiveAddress i q hGate chart).trans B.place) y = _ from hBasis,hFrame] at hUpdate
  change _ = (decodeBell v π (old q) first raw).map (fun p =>
    tup ((chart.rows B.place old).set q.val
      (targetLivePacket (preparationLeafPacket L ⟨0,hLeaf⟩ (1 : Fin 2)) (absorbLogicalFrame π second p.1 p.2)))) at hUpdate
  rw [hDecode,Option.map_some] at hUpdate
  refine hUpdate.trans (congrArg some (congrArg tup ?_))
  let rowKey := absorbLogicalFrame π second label.1 label.2
  have hLocation : preparationLeafPacket L ⟨0,hLeaf⟩ (1 : Fin 2) =
      (fun j => B.place (targetHadamardResourceAddress v depth lam C i q hGate (1,j))) :=
    funext (hResource 1)
  change (chart.rows B.place old).set q.val (targetLivePacket (preparationLeafPacket L ⟨0,hLeaf⟩ (1 : Fin 2)) rowKey) = _
  rw [hLocation]
  exact hRows old rowKey

end QSampVerif
