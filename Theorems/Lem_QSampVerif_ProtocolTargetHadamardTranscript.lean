import Theorems.Lem_QSampVerif_ProtocolTargetLiveH
import Theorems.Lem_QSampVerif_ProtocolTargetPreparedTable
import Theorems.Lem_QSampVerif_ProtocolTargetSuffixSchedule
import Theorems.Lem_QSampVerif_VerifierClippedReply

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout
open TrapCode Distillation TriorthogonalCCZ CCZInjection

/-- Replay one H from the original verifier transcript, using its
literal current data packet and both actual prepared H endpoints. -/
theorem targetHadamardTranscriptAdvance_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan} (V : ClassicalVerifier) lam C tape
      (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
      (L : PreparationLeafPlacement .hadamard v base ambient sourceRounds plans)
      (keys roster live : List Str) (height : ℕ) (hLeaf : 0 < L.selected.length)
      (data : Fin (3*7^v) → Fin ambient) (π : Equiv.Perm (Positions v)) (input : Pad (Positions v))
      (tr : List (Str × Str)) (hLive : q.val < live.length)
      (hRound : protocolThroughCCZRounds lam C+targetReadGateStart lam C i.val < tr.length),
      (compiledTargetWord lam C)[i] = .h q →
      live[q.val] = targetLivePacket data input →
      4^height ≤ L.selected.length →
      (∀ j : Fin L.selected.length, mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans)
        (L.copyIndex j).val 0+PreparationTreeKind.hadamard.resourceRows v ≤ keys.length) →
      (∀ w ∈ keys, w.length ≤ 2) →
      roster[targetInstructionRosterBase lam C i.val]? = some (distillationKeyRecords (L.distillationBank keys)) →
      let x := commonInput lam C
      let context := tup [V.view x tape tr,unary (7^v),unary (3*7^v),unary (4^height),
        wireList (List.ofFn (flatTrapPermutation π)),tup roster]
      let raw := (tr[protocolThroughCCZRounds lam C+targetReadGateStart lam C i.val]'hRound).2.take (V.msgBound x)
      let firstKey := distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
        (L.distillationBank keys) 0 height ⟨0,by decide⟩
      let secondKey := distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
        (L.distillationBank keys) 0 height ⟨1,by decide⟩
      let second := preparationLeafPacket L ⟨0,hLeaf⟩ ⟨1,by decide⟩
      f (tup [tup [context,unary i.val],tup live]) =
        if 2*(3*7^v) ≤ raw.length then
          encOpt ((decodeBell v π input firstKey (nativeBellRawPair (pairs := 1) (fun j => raw.getD j.val false) 0)).map
            fun b => tup (live.set q.val (targetLivePacket second (absorbLogicalFrame π secondKey b.1 b.2))))
        else [false] := by
  obtain ⟨advance,hAdvance,ha⟩ := targetHadamardLiveReply_polytime
  obtain ⟨prepare,hPrepare,hp⟩ := targetHadamardPreparedPackets_polytime
  obtain ⟨prefixStart,hPrefixStart,hPrefix⟩ := protocolThroughCCZRounds_polytime
  obtain ⟨gateStart,hGateStart,hs⟩ := targetReadGateStart_polytime
  obtain ⟨rawReply,hRawReply,hRaw⟩ := verifierClippedReply_polytime
  obtain ⟨common,hCommon,hc⟩ := tupField_polytime (0 : Fin 3)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 6 => tupField_polytime j)
  let part (j : Fin 6) := field j ∘ pair 0 ∘ pair 0
  have hPart (j : Fin 6) : PolyTimeComputable (part j) := (hField j).comp ((hPair 0).comp (hPair 0))
  let x := common ∘ part 0
  have hX : PolyTimeComputable x := hCommon.comp (hPart 0)
  let gate := pair 1 ∘ pair 0
  have hGate : PolyTimeComputable gate := (hPair 1).comp (hPair 0)
  let publicReq (w : Str) := tup [x w,gate w]
  have hPublicReq : PolyTimeComputable publicReq := hX.tup2 hGate
  let absolute (w : Str) := prefixStart (x w) ++ gateStart (publicReq w)
  have hAbsolute : PolyTimeComputable absolute := (hPrefixStart.comp hX).append (hGateStart.comp hPublicReq)
  let raw (w : Str) := rawReply (tup [part 0 w,absolute w])
  have hRawPPT : PolyTimeComputable raw := hRawReply.comp ((hPart 0).tup2 hAbsolute)
  let prepFields := [x,gate,part 2,part 3,part 5]
  let prepared (w : Str) := prepare (tup (prepFields.map fun f => f w))
  have hPrepared : PolyTimeComputable prepared := by
    apply hPrepare.comp
    apply tuple_polytime prepFields
    intro f hf
    simp only [prepFields,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hX | exact hGate | exact hPart _
  let fs := [publicReq,pair 1,part 1,part 4,prepared,raw]
  refine ⟨fun w => advance (tup (fs.map fun f => f w)),hAdvance.comp (tuple_polytime fs ?_),?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hPublicReq | exact hPair _ | exact hPart _ | exact hPrepared | exact hRawPPT
  intro v base ambient sourceRounds plans V lam C tape i q L keys roster live height hLeaf data π input tr hLive hRound
    hInstruction hAt hFit hWidths hDigits hRoster commonInputWord context rawAt k₁ k₂ second
  let view := V.view commonInputWord tape tr
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let b : Fin 6 → Str := ![view,unary (7^v),unary (3*7^v),unary (4^height),perm,tup roster]
  let request := tup [context,unary i.val]
  let w := tup [request,tup live]
  have hReq : pair 0 w = request := hP 0 ![request,tup live]
  have hPart' (j : Fin 6) : part j w = b j :=
    (congrArg (field j) ((congrArg (pair 0) hReq).trans (hP 0 ![context,unary i.val]))).trans (hF j b)
  let clipped := tup (tr.flatMap fun p => [p.1.take (V.msgBound commonInputWord),p.2.take (V.msgBound commonInputWord)])
  have hX' : x w = commonInputWord := (congrArg common (hPart' 0)).trans (hc ![commonInputWord,tape,clipped])
  have hGate' : gate w = unary i.val := (congrArg (pair 1) hReq).trans (hP 1 ![context,unary i.val])
  have hPublicReq' : publicReq w = tup [commonInputWord,unary i.val] := by
    change tup [x w,gate w] = _
    rw [hX',hGate']
  have hAbsolute' : absolute w = unary (protocolThroughCCZRounds lam C+targetReadGateStart lam C i.val) := by
    change prefixStart (x w) ++ gateStart (publicReq w) = _
    rw [hX',hPublicReq',show prefixStart commonInputWord = unary (protocolThroughCCZRounds lam C) from hPrefix lam C,
      show gateStart (tup [commonInputWord,unary i.val]) = unary (targetReadGateStart lam C i.val) from hs lam C _ i.isLt.le]
    exact (List.replicate_add _ _ true).symm
  have hRaw' : raw w = rawAt := by
    change rawReply (tup [part 0 w,absolute w]) = _
    rw [show part 0 w = view from hPart' 0,hAbsolute']
    exact hRaw V commonInputWord tape tr ⟨_,hRound⟩
  let first := preparationLeafPacket L ⟨0,hLeaf⟩ (⟨0,by decide⟩ : Fin PreparationTreeKind.hadamard.logicalWires)
  have hPrepared' : prepared w = tup [targetLivePacket first k₁,targetLivePacket second k₂] := by
    change prepare (tup [x w,gate w,part 2 w,part 3 w,part 5 w]) = _
    rw [hX',hGate',hPart',hPart',hPart']
    exact hp lam C i q L keys roster height hLeaf hInstruction hFit hWidths hDigits hRoster
  change advance (tup [publicReq w,pair 1 w,part 1 w,part 4 w,prepared w,raw w]) = _
  rw [hPublicReq',show pair 1 w = tup live from hP 1 ![request,tup live],hPart',hPart',hPrepared',hRaw']
  exact ha lam C i q data first second π input k₁ k₂ live rawAt hLive hInstruction hAt

end QSampVerif
