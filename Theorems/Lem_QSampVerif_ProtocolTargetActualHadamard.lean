import Theorems.Lem_QSampVerif_ProtocolTargetHadamardContinuation
import Theorems.Lem_QSampVerif_ProtocolTargetHadamardBoundaryState
import Theorems.Lem_QSampVerif_ProtocolTargetHadamardHonestView
import Theorems.Lem_QSampVerif_ProtocolTargetHonestBoundaryCommands
import Theorems.Lem_QSampVerif_ProtocolTargetHonestViewClock
import Theorems.Lem_QSampVerif_ProtocolTargetFrozenResources

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 13500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open RealCompilerLayout TrapCode TriorthogonalCCZ CCZInjection Distillation NativeEvalProgram HNTest.NativeMeasurement
open scoped BigOperators Classical
attribute [local irreducible] protocolScale

/-- The physical H boundary and the actual verifier feedback agree on
the same successful successor record. The earlier table is recovered from
the original bounded fold, using no future acceptance premise. -/
theorem targetActualHadamard_successor
    {context bank seed retained roots offset prepare feedback bounds hStep cStep hFeedback : Str → Str}
    {clock : Str → ℕ}
    (hContext : TargetFrontContextSpec clock bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hHadamard : TargetHadamardTranscriptAdvanceSpec hFeedback)
    (hHStep : ∀ ctx state i live, hStep (tup [tup [tup [ctx,state],unary i],live]) = hFeedback (tup [tup [ctx,unary i],live]))
    (hRoots : TargetCCZRootFromViewSpec roots) (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hCCZ : TargetCCZTranscriptAdvanceSpec split tracks feedback)
    (hCStep : TargetCCZAdvanceFromViewSpec prepare feedback bounds cStep)
    (V : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover) (hCap : ProtocolSharedEvalFits V Pprep)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (past tr : Transcript)
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .h q) (first offsetBits : ℕ) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let ambient := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let start := clock x+targetReadGateStart lam C i.val
    let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
    let current (history : Transcript) (n : ℕ) :=
      let view := V.view x tape history
      (targetLiveCompiledInstructions lam C n (tup [context view,retained view])).foldl (targetLiveAdvance advance) (some (seed view))
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient) (state : NativeCCZKeyState v),
      B.perm = flatTrapPermutation R.π → R.roster = B.roster → R.jobs = protocolPreparationJobs lam C → 0 < depth →
      (∀ history, past <+: history →
        R.stateAt split tracks first (V.msgBound x) history = some state ∧
        retained (V.view x tape history) = encOpt (some state.verifierState.code) ∧
        bank (V.view x tape history) = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster]) →
      offset x = unary offsetBits → bounds x = tup [unary ambient,unary gates,unary reports] →
      past.length = start → past <+: tr → tr.length = start+1 →
      ∀ (chart : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
        (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
        (old : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))) (pads : RegisterKeys v 2)
        (resource : Fin (compiledTargetWord lam C).length → QState ambient)
        (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient))
        (φ : QState ambient),
        let before := chart.rows B.place old
        let plans := preparationRosterPlans v depth B.bits B.perm (protocolPreparationJobs lam C) B.tapes
        let pair := (targetHadamardResourceAddress v depth lam C i q hGate).trans B.place
        let E := nativeBellReadEval (pairs := 1) ((targetHadamardLiveAddress i q hGate chart).trans B.place)
        let hCount : 2*(3*7^v) ≤ reports := (Nat.mul_le_mul_right _ (by decide : 2 ≤ 16)).trans (protocolTargetSlots_fit lam C).2
        let _hSlots : 2*(3*7^v) ≤ gates := (Nat.mul_le_mul_right _ (by decide : 2 ≤ 16)).trans (protocolTargetSlots_fit lam C).1
        current past i.val = some (tup before) →
        TargetPhysicalBoundary B.place resource support R.π i.val chart old φ →
        TargetResourceWithin B.place support →
        (∀ g (x y : Qubits ambient), (∀ w ∈ support g, x w = y w) → resource g x = resource g y) →
        support i = Set.range pair →
        (∀ x, resource i x = encryptedHadamardResource v R.π (pads 0) (pads 1)
          ((ambientPacketBasis pair x).1 0) ((ambientPacketBasis pair x).1 1)) →
        (∀ (L : PreparationLeafPlacement .hadamard v B.base ambient B.sourceRounds plans),
          B.roster[targetInstructionRosterBase lam C i.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) →
          ∀ r : Fin 2, pads r = distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
            (L.distillationBank B.keys) 0 depth r) →
        ∀ (raw : BellRecord v) (label : BellLabel), decodeBell v R.π (old q) (pads 0) raw = some label →
        (tr[start]?).map Prod.snd = some (List.ofFn (targetHadamardPaddedReply hCount raw)) →
        ∀ hGates : E.circ.flatten.length ≤ gates,
        let outKeys := Function.update old q (absorbLogicalFrame R.π (pads 1) label.1 label.2)
        let result : SharedEvalRecord ambient gates reports := ⟨E,le_rfl,hGates,targetHadamardPaddedReply hCount raw⟩
        ∃ (next : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
          (targetInstructionRosterBase lam C (i.val+1)) (protocolPreparationJobs lam C)),
          current tr (i.val+1) = some (tup (next.rows B.place outKeys)) ∧
          TargetPhysicalBoundary B.place resource support R.π (i.val+1) next outKeys (sharedEvalCoreStep φ result) := by
  intro x μ v depth ambient gates reports start advance current B R state hPerm hRoster hJobs hDepth hAt
    hOffset hBounds hPast hPrefix hTr chart old pads resource support φ before plans pair E hCount hSlots hBefore hState hWithin hResource
    hSupport hCurrent hPad raw label hDecode hRaw hGates outKeys result
  have hKnown := hAt tr hPrefix
  have hBank : bank (V.view x tape tr) = tup [wireList (List.ofFn B.perm),tup B.roster] := by
    rw [hPerm,← hRoster]
    exact hKnown.2.2
  obtain ⟨L,hLeaf,next,_,hBankRecord,hNext,hKeep,hUpdate⟩ := targetHadamardAdvance_honest_successor hContext hHadamard hHStep
    V lam C tape tr ambient reports i q hGate B R.π chart old (retained (V.view x tape tr)) hPerm hBank
  have hRound : start < tr.length := by omega
  have hBits : (tr[start]'hRound).2.take (V.msgBound x) = List.ofFn (targetHadamardPaddedReply hCount raw) := by
    rw [List.getElem?_eq_getElem hRound,Option.map_some] at hRaw
    rw [Option.some.inj hRaw]
    exact hCap.takeReport lam C _ (by rw [List.length_ofFn])
  have h0 := hPad L hBankRecord 0
  have h1 := hPad L hBankRecord 1
  have hStepEq := hUpdate hRound hCount raw label hBits (h0 ▸ hDecode)
  have hSucc : advance (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i])
      (tup [tup [context (V.view x tape tr),retained (V.view x tape tr)],unary i.val]) (tup before) =
      some (tup (next.rows B.place outKeys)) := by
    rw [hGate]
    change targetVerifierOption (hStep (tup [tup [tup [context (V.view x tape tr),retained (V.view x tape tr)],
      unary i.val],tup before])) = _
    change _ = some (tup (next.rows B.place (Function.update old q
      (absorbLogicalFrame R.π (distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
        (L.distillationBank B.keys) 0 depth (1 : Fin 2)) label.1 label.2)))) at hStepEq
    rw [← h1] at hStepEq
    exact hStepEq
  have hClip : tr.take start = past := by rw [← hPast]; exact (List.prefix_iff_eq_take.mp hPrefix).symm
  have hTrBlock : tr.length = start+
      (TargetReadRound.gateRounds (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) i.val).length := by
    rw [hGate]
    exact hTr
  have hReplay := targetActualTypedReplay_honestStep (retained := retained) hContext hSeed hHadamard hHStep
    hRoots hPrepare split tracks hCCZ hCStep V lam C tape tr i ambient first offsetBits gates reports B R state
    hPerm hRoster hJobs hDepth (fun history h =>
      hAt history (by
        rcases h with he | ⟨k,_,hk,he⟩
        · exact he ▸ hPrefix
        · rw [he,← hClip]; exact List.take_prefix_take_left hk))
    hOffset hBounds hTrBlock (tup before) (tup (next.rows B.place outKeys)) (by rwa [hClip]) hSucc
  obtain ⟨_,_,hPhysical⟩ := targetHadamardBoundary_step i q hGate chart next B.place hNext hKeep R.π (pads 0) (pads 1) old
    resource support hWithin hResource φ hState hCount hSlots hSupport hCurrent
  exact ⟨next,hReplay.2,hPhysical raw label hDecode hGates⟩

end QSampVerif
