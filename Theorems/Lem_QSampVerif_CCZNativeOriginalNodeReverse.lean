import Theorems.Lem_QSampVerif_CCZNativeOriginalLayerReverse
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeReplay
import Theorems.Lem_QSampVerif_CCZNativeOriginalStrictTrajectory
import Theorems.Lem_QSampVerif_CCZNativeOriginalFrontierPads
import Theorems.Lem_QSampVerif_ProtocolCCZLiteralDecoderReverse
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalControlClock

set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 10500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation
open scoped Classical

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Clock := Fin (Rounds+1)

private def useSlot (i : Fin 14) (j : Fin 11) : Clock :=
  ⟨1+10*i.val+j.val,by have := i.isLt; have := j.isLt; change 1+10*i.val+j.val < 155; omega⟩

private def useBoundary (i : Fin 15) : Clock :=
  ⟨1+10*i.val,by have := i.isLt; change 1+10*i.val < 155; omega⟩

private def decoderSlot (j : Fin 12) : Clock :=
  ⟨143+j.val,by have := j.isLt; change 143+j.val < 155; omega⟩

/-- The local round of the original decoder's Bell reply. -/
def originalNodeDecoderRound (g : Fin 11) : Fin Rounds :=
  ⟨143+g.val,by have := g.isLt; change 143+g.val < 154; omega⟩

/-- Extract just the authenticated packets from the complete clipped
prover words at the original node's scheduled cuts. -/
def originalNodeClippedRecord (v : ℕ) (raw : Fin Rounds → Str) : OriginalNodeRecords v :=
  (fun i => targetCCZClippedBankReports v (fun s => raw (useNodeRound i s)),
    nativeSyndromeRawEquiv v (fun j => (raw ⟨141,by decide⟩).getD j.val false),
    fun g => nativeSingleBellRawEquiv v (fun j => (raw (originalNodeDecoderRound g)).getD j.val false))

private theorem useSlot_before (i : Fin 14) (s : Fin 10) : useSlot i s.castSucc = (useNodeRound i s).castSucc := by
  apply Fin.ext
  change 1+10*i.val+s.val = 1+(s.val+10*i.val)
  omega

private theorem useSlot_after (i : Fin 14) (s : Fin 10) : useSlot i s.succ = (useNodeRound i s).succ := by
  apply Fin.ext
  change 1+10*i.val+(s.val+1) = 1+(s.val+10*i.val)+1
  omega

/-- Once the scheduled original direct response arrives, the selected
member stays fixed through the rest of the same typed node trajectory. -/
theorem originalNode_member_of_arrived {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (digits : ∀ d ∈ P.keys, d.length ≤ 2) (raw : Fin Rounds → Str)
    (state : Clock → NativeCCZKeyState v)
    (hStep : ∀ k, P.roundAdvance split tracks node first π orders digits k (raw k) (state k.castSucc) = some (state k.succ))
    (j : Clock) (i : Fin 14) (g : Fin 3) (hArrived : cczMemberSignalRound i g < j.val) :
    cczStateMembers first (state j).verifierState node i g = cczStateMembers first (state 154).verifierState node i g := by
  induction j using Fin.reverseInduction with
  | last => rfl
  | cast k ih =>
    let n := first+(cczTreeNodeOrdinal node).val
    have hKeep := P.roundAdvance_control_away split tracks node first π orders digits k (raw k)
      (state k.castSucc) (state k.succ) n i g (fun h => (Nat.ne_of_gt hArrived) h.2) (hStep k)
    exact (congrArg (fun r : Option Str => (r.getD []).getD 1 false) hKeep.symm).trans
      (ih (hArrived.trans (Nat.lt_succ_self k.val)))

/-- Recover the strict use, syndrome and decoder records from every
accepted original node trajectory. The conclusion records the actual
retained keys and the node's unchanged outside pad and control slots. -/
theorem literalNode_recoverOriginal {v depth ambient nodes : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (fixed : CCZPublicMembers depth) (first : ℕ)
    (hNode : first+(cczTreeNodeOrdinal node).val < nodes)
    (π : Equiv.Perm (Positions v)) (orders : List Bool) (digits : ∀ d ∈ P.keys, d.length ≤ 2)
    (raw : Fin Rounds → Str) (state : Clock → NativeCCZKeyState v) (child : Fin 14 → RegisterKeys v 3)
    (hValid : (state 0).Valid ambient nodes)
    (hChild : ∀ i r, P.liveTreePad digits (state 0) (node.childPacket fixed i r) = child i r)
    (hFresh : ∀ p, P.liveTreePad digits (state 0) (.inr (node,p)) = P.originalPacketPad (.inr (node,p)) digits)
    (hCells : ∀ (i : Fin 14) (g : Fin 3),
      (state 0).controls[NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g]? = some [])
    (hEarlier : ∀ n : CCZTreeNode depth, (cczTreeNodeOrdinal n).val < (cczTreeNodeOrdinal node).val →
      cczStateMembers first (state 0).verifierState n = fixed n)
    (hFinish : cczStateMembers first (state 154).verifierState node = fixed node)
    (hStep : ∀ k, P.roundAdvance split tracks node first π orders digits k (raw k) (state k.castSucc) = some (state k.succ)) :
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) digits
    let order (i : Fin 14) (g : Fin 3) := orders.getD (cczUseControlJob (firstNodeJob before node) i g) false
    let b := originalNodeDecoderRound
    let record := originalNodeClippedRecord v raw
    (∀ (i : Fin 14) (s : Fin 10), (cczUseReadWord s).length*(3*7^v) ≤ (raw (useNodeRound i s)).length) ∧
    36*(3*7^v) ≤ (raw ⟨141,by decide⟩).length ∧ (∀ g : Fin 11, 2*(3*7^v) ≤ (raw (b g)).length) ∧
    (state 154).Valid ambient nodes ∧
    (∀ w : Fin ambient, w ∉ Set.range P.place → (state 154).pads[w.val]? = (state 0).pads[w.val]?) ∧
    (∀ a, (∀ i g, a ≠ NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g) →
      (state 154).controls[a]? = (state 0).controls[a]?) ∧
    (∀ a, a ∉ node.honestNodePackets fixed → P.liveTreePad digits (state 154) a = P.liveTreePad digits (state 0) a) ∧
    ∃ (decoded : Fin 14 → UseDecodedRecord) (z : RegisterKeys v 42 × ℂ),
      Nonempty (OriginalNodeLiteralInputs node fixed split tracks π order K child record z.1 z.2 decoded) ∧
      ∀ r : Fin 3, P.liveTreePad digits (state 154) (node.retainedPacket fixed r) = z.1 (firstCandidateAddress r) := by
  intro K order b record
  let native (j : Clock) := P.originalNodePath_preserves_outside split tracks π orders node first digits raw state hValid hStep j
  let S (i : Fin 14) (j : Fin 11) := state (useSlot i j)
  let B (i : Fin 15) := state (useBoundary i)
  let absolute := first+(cczTreeNodeOrdinal node).val
  let keys := originalNodeUseInput K child
  have hStart := hStep ⟨0,by decide⟩
  obtain ⟨start,hEncoder,hEncoderCtrl,_,hEncoderKeys,hEncoderAway⟩ :=
    P.roundAdvance_outerEncoder_honest split tracks node first π orders digits (raw ⟨0,by decide⟩) (state 0) hValid.1
      (originalNodeOuterKeys K) (fun j => hFresh _)
  have hStartEq : start = B 0 := Option.some.inj (hEncoder.symm.trans hStart)
  subst start
  have hIn (i : Fin 14) (r : Fin 6) : P.liveTreePad digits (B 0) (node.useInputPacket fixed i r) = keys i r := by
    rw [useInputPacket_is]
    unfold keys originalNodeUseInput
    generalize (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm r = t
    cases t with
    | inl j =>
      rw [hEncoderAway _ (fun k h => node.childPacket_ne_fresh fixed i j _ h.symm)]
      exact hChild i j
    | inr j => exact hEncoderKeys (transversalAddress i j)
  have hFreshUse (i : Fin 14) (p : TargetCCZAuxPacket) : P.liveTreePad digits (B 0) (.inr (node,nodeUseAuxAddress i p)) =
      P.originalPacketPad (.inr (node,nodeUseAuxAddress i p)) digits := by
    rw [hEncoderAway _ (fun r => encoderPacket_ne_relativeAux node r i p)]
    exact hFresh _
  have hEarlierAt (j : Clock) (n : CCZTreeNode depth)
      (hn : (cczTreeNodeOrdinal n).val < (cczTreeNodeOrdinal node).val) :
      cczStateMembers first (state j).verifierState n = fixed n :=
    (originalNode_otherMembers_eq (state 0) (state j) absolute first (native j).2.2 n (by dsimp [absolute]; omega)).trans (hEarlier n hn)
  have hInputAt (i : Fin 14) (s : Fin 10) (r : Fin 6) :
      node.useInputPacket (cczStateMembers first (S i s.castSucc).verifierState) i r = node.useInputPacket fixed i r :=
    DFunLike.congr_fun (node.useInputPacket_agrees _ fixed i (hEarlierAt (useSlot i s.castSucc))) r
  have hAfter (i : Fin 14) (g : Fin 3) : cczMemberSignalRound i g < (useSlot i 10).val := by
    unfold cczMemberSignalRound useSlot
    exact Nat.add_lt_add_left (nativeCCZControlReportIndex g).isLt _
  have hSelected (i : Fin 14) : cczStateMembers first (S i 10).verifierState node i = fixed node i := by
    funext g
    exact (P.originalNode_member_of_arrived split tracks node first π orders digits raw state hStep _ i g (hAfter i g)).trans
      (congrFun (congrFun hFinish i) g)
  have hGlue (i : Fin 14) : S i 0 = B i.castSucc ∧ S i 10 = B i.succ := by
    constructor
    · rfl
    · apply congrArg state
      apply Fin.ext
      change 1+10*i.val+10 = 1+10*(i.val+1)
      omega
  have hUseStep (i : Fin 14) (s : Fin 10) : P.roundAdvance split tracks node first π orders digits (useNodeRound i s)
      (raw (useNodeRound i s)) (S i s.castSucc) = some (S i s.succ) := by
    simpa only [S,useSlot_before,useSlot_after] using hStep (useNodeRound i s)
  obtain ⟨hWidths,decoded,hDecoded,hSelectedDecode,hRetained,hUseAway,hUseCtrl⟩ := P.literalUseLayer_recoverOriginal
    node fixed first hNode digits split tracks π orders order (fun _ _ => rfl) (fun i s => raw (useNodeRound i s)) keys B S
    hGlue (fun i j => (native (useSlot i j)).1) hIn hFreshUse (fun i g => (congrArg (fun R : List Str =>
      R[NativeCCZVerifierState.controlIndex absolute i g]?) hEncoderCtrl).trans (hCells i g)) hInputAt hSelected hUseStep
  have hAtSy : cczStateMembers first (state 141).verifierState node = fixed node := by
    funext i g
    have hg := (nativeCCZControlReportIndex g).isLt
    have hi := i.isLt
    have hTime : cczMemberSignalRound i g < (141 : Clock).val := by unfold cczMemberSignalRound; change _ < 141; omega
    exact (P.originalNode_member_of_arrived split tracks node first π orders digits raw state hStep 141 i g hTime).trans
      (congrFun (congrFun hFinish i) g)
  let a : CCZPublicMembers depth := cczStateMembers first (state 141).verifierState
  have hSyndromePlace : node.syndromePacket a = node.syndromePacket fixed := by
    apply Function.Embedding.ext
    intro j
    unfold CCZTreeNode.syndromePacket
    change Sum.inr (node,match syndromeSites.symm j with
      | .inl (r,i) => CCZNodeAuxPacket.useOutput (a node i) i r
      | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
      | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c) = _
    rw [show a node = fixed node from hAtSy]
    rfl
  have hFrame (f : NodePostUseFresh) : P.liveTreePad digits (state 141) (.inr (node,nodePostUseFreshPacket f)) =
      K (nodePostUseFreshPacket f) := by
    change P.liveTreePad digits (B 14) _ = _
    have hFreshAway (i : Fin 14) (w : Fin 6 ⊕ TargetCCZAuxPacket) :
        Sum.inr (node,nodePostUseFreshPacket f) ≠ originalUseBankPacket node fixed i w := by
      rw [originalUseBankPacket_eq]
      exact (useBankPacket_ne_postUseFresh node fixed i _ f).symm
    rw [hUseAway _ hFreshAway,
      hEncoderAway _ (fun j => postUseFresh_ne_encoderPacket node j f)]
    exact hFresh _
  let Ksy := originalNodeSyndromeKeys node fixed split tracks π K child decoded
  have hSy (j : Fin 78) : P.liveTreePad digits (state 141) (node.syndromePacket a j) = Ksy j := by
    rw [hSyndromePlace]
    change P.liveTreePad digits (state 141) (.inr (node,match syndromeSites.symm j with
      | .inl (r,i) => CCZNodeAuxPacket.useOutput (fixed node i) i r
      | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
      | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c)) = _
    unfold Ksy originalNodeSyndromeKeys
    rw [interleaveSyndromeKeys_apply]
    rcases syndromeSites.symm j with ⟨r,i⟩ | (⟨r,c⟩ | ⟨r,c⟩)
    · simp only [transversalAddress,Equiv.symm_apply_apply]
      exact hRetained i r
    · exact hFrame (.inl (r,c))
    · exact hFrame (.inr (.inl (r,c)))
  have hH (g : Fin 11) (t : Fin 2) : P.liveTreePad digits (state 141) (.inr (node,CCZNodeAuxPacket.decoderH g t)) =
      if t = 0 then (originalNodeDecoderKeys K g).1 else (originalNodeDecoderKeys K g).2 := by
    rw [show P.liveTreePad digits (state 141) (.inr (node,CCZNodeAuxPacket.decoderH g t)) = K (CCZNodeAuxPacket.decoderH g t)
      from hFrame (.inr (.inr (g,t)))]
    fin_cases t <;> rfl
  let D (g : Fin 12) := state (decoderSlot g)
  let replay := P.literalDecoderReplayPrefix split tracks node first π orders digits (fun g => raw (b g)) (state 143)
  have hD (g : Fin 12) : replay g = some (D g) := by
    induction g using Fin.induction with
    | zero => rfl
    | succ g ih =>
      unfold replay literalDecoderReplayPrefix
      rw [Fin.induction_succ]
      change (replay g.castSucc).bind _ = _
      rw [ih,Option.bind_some]
      exact hStep (b g)
  have hTail : ((P.roundAdvance split tracks node first π orders digits ⟨141,by decide⟩ (raw ⟨141,by decide⟩) (state 141)).bind
      (P.roundAdvance split tracks node first π orders digits ⟨142,by decide⟩ (raw ⟨142,by decide⟩))).bind
      (fun q => P.literalDecoderReplayPrefix split tracks node first π orders digits (fun g => raw (b g)) q 11) = some (state 154) := by
    rw [show P.roundAdvance split tracks node first π orders digits ⟨141,by decide⟩ (raw ⟨141,by decide⟩) (state 141) = some (state 142) from hStep ⟨141,by decide⟩,
      Option.bind_some,
      show P.roundAdvance split tracks node first π orders digits ⟨142,by decide⟩ (raw ⟨142,by decide⟩) (state 142) = some (state 143) from hStep ⟨142,by decide⟩,
      Option.bind_some]
    exact hD 11
  obtain ⟨hSWidth,hRawSy,hHWidth,z,hDecoder,_,hRet,hOutside⟩ := P.literalSyndromeTail_recoverFrame split tracks node first π orders
    digits (raw ⟨141,by decide⟩) (raw ⟨142,by decide⟩) (fun g => raw (b g)) (state 141) (state 154) (native 141).1.1
    Ksy hSy (originalNodeDecoderKeys K) hH hTail
  refine ⟨hWidths,hSWidth,hHWidth,(native 154).1,(native 154).2.1,(native 154).2.2,?_,decoded,z,
    ⟨⟨hDecoded,hSelectedDecode,hRawSy,hDecoder⟩⟩,?_⟩
  · intro p hp
    apply P.originalNode_liveTreePad_of_outside node fixed digits (state 0) (state 154) _ p hp
    intro p he hu hs hh
    refine (hOutside p ?_ hh).trans ((hUseAway p hu).trans (hEncoderAway p he))
    intro j
    have hChart : node.decoderInputPacket a = node.decoderInputPacket fixed := by
      unfold CCZTreeNode.decoderInputPacket
      rw [hSyndromePlace]
    change node.decoderInputPacket a j ≠ p
    rw [hChart]
    exact hs j
  · intro r
    have h := hRet (firstCandidateAddress r)
    rw [CCZTreeNode.decoderWorkingPackets_terminal,CCZTreeNode.retainedPacket,hFinish] at h
    exact h

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
