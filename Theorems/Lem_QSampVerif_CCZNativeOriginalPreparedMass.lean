import Theorems.Lem_QSampVerif_CCZNativePreparedReference
import Theorems.Lem_QSampVerif_CCZNativePreparedNodeWeight

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- The actual original seed of a node uses its fourteen live inputs,
its own prepared auxiliary columns, and the entire outside reference. -/
def originalPreparedNodeInput (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (node : CCZTreeNode depth) (members : CCZPublicMembers depth)
    (child : Fin 14 → RegisterKeys v 3) (outside : QState ambient) : QState ambient :=
  fun x =>
    (∏ i : Fin 14, authenticatedMagicColumn (PreparationTreeKind.reportPerm v P.π) (child i)
      (fun r => P.decoderPacketReport x (node.childPacket members i r))) *
    ((∏ a : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots node a x) * outside x)

theorem originalPreparedNodeInput_agrees (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (node : CCZTreeNode depth) (members fixed : CCZPublicMembers depth)
    (hEarlier : ∀ u : CCZTreeNode depth, (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val → members u = fixed u)
    (child : Fin 14 → RegisterKeys v 3) (outside : QState ambient) :
    P.originalPreparedNodeInput gates reports hDigits hSlots node members child outside =
      P.originalPreparedNodeInput gates reports hDigits hSlots node fixed child outside := by
  have hChild (i : Fin 14) (r : Fin 3) : node.childPacket members i r = node.childPacket fixed i r := by
    by_cases h : node.1.val+1 < depth
    · rw [node.childPacket_node members i r h,node.childPacket_node fixed i r h]
      unfold CCZTreeNode.retainedPacket
      rw [hEarlier _ (cczTreeChildOrdinal_lt node i h)]
    · have he : node.1.val+1 = depth := by have := node.1.isLt; omega
      rw [node.childPacket_leaf members i r he,node.childPacket_leaf fixed i r he]
  funext x
  unfold originalPreparedNodeInput
  apply congrArg (fun t => t * _)
  apply Finset.prod_congr rfl
  intro i _
  apply congrArg (authenticatedMagicColumn _ (child i))
  funext r
  exact congrArg (P.decoderPacketReport x) (hChild i r)

/-- On the actual original prepared state, the strict physical branch
weight is its raw coefficient times the incoming state weight. The same
incoming state serves every local branch because only earlier child
member choices affect its live input addresses. -/
theorem originalPreparedNode_branch_weight (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (node : CCZTreeNode depth) (members fixed : CCZPublicMembers depth)
    (hEarlier : ∀ u : CCZTreeNode depth, (cczTreeNodeOrdinal u).val < (cczTreeNodeOrdinal node).val → members u = fixed u)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (child : Fin 14 → RegisterKeys v 3) (decoded : Fin 14 → UseDecodedRecord)
    (raw : OriginalNodeRecords v) (final : RegisterKeys v 42) (c : ℂ)
    (outside : QState ambient) (hOutside : SupportedAwayFrom (Set.range (P.fullBankPlace node fixed)) outside) :
    let π := PreparationTreeKind.reportPerm v P.π
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) hDigits
    let order (i : Fin 14) (g : Fin 3) :=
      P.auxOriginalOrder gates reports hDigits hSlots node (.inr (.inr (.inr (finProdFinEquiv (i,g)))))
    ∀ (hUse : ∀ i, OriginalUseDecoded split tr π i (order i) K (originalNodeUseInput K child i) (raw.1 i) (decoded i))
      (hMember : ∀ i, members node i = orderedNativeUseMembers (useDecodedBit (decoded i).2.2) (order i))
      (hSyndrome : zeroSyndromeAccepted v π
        (syndromeReportKeys (runSyndromeKeys (originalNodeSyndromeKeys node members split tr π K child decoded))) raw.2.1)
      (hDecoder : decoderFramePrefix π (originalNodeDecoderKeys K) raw.2.2
        (runThreeBlockCnotKeys outerDecoderGates
          (syndromeDataKeys (runSyndromeKeys (originalNodeSyndromeKeys node members split tr π K child decoded)))) 11 = some (final,c))
      (syndrome : (Fin 14 → UseBankReports v) → RegisterKeys v 78)
      (decoder : (Fin 14 → UseBankReports v) → SyndromeRegisters (Report v) → DecoderPairKeys v)
      (hs : syndrome raw.1 = originalNodeSyndromeKeys node members split tr π K child decoded)
      (hd : decoder raw.1 raw.2.1 = originalNodeDecoderKeys K),
    let input := P.originalPreparedNodeInput gates reports hDigits hSlots node fixed child outside
    bornWeight (P.projectPlacedNode node members split tr raw.1 raw.2.1 raw.2.2 input) =
      originalNodeRecordWeight split tr π order K (originalNodeUseInput K child) syndrome decoder raw * bornWeight input := by
  intro π K order hUse hMember hSyndrome hDecoder syndrome decoder hs hd input
  have hSupport : SupportedAwayFrom (Set.range (P.fullBankPlace node members)) outside := by
    rw [P.fullBankPlace_agrees node members fixed hEarlier]
    exact hOutside
  let η := P.literalNodeOutsideAmplitude node members outside
  let R := originalNodeReplay node members split tr π K child decoded order raw.1 raw.2.1 raw.2.2 final c
    (fun i => by rw [originalNodeUsePads,hMember]; exact hUse i) hMember hDecoder
  let analytic := P.honestPlacedNodeInput node members split tr π R η
  have hEq : analytic = input := by
    have he := P.originalNodeReplayInput_eq gates reports hDigits hSlots node members split tr child decoded
      raw final c η hUse hMember hDecoder
    change analytic = _ at he
    calc
      analytic = _ := he
      _ = P.originalPreparedNodeInput gates reports hDigits hSlots node members child outside := by
        funext x
        dsimp only [originalPreparedNodeInput,η]
        rw [P.literalNodeOutsideAmplitude_word node members outside hSupport]
      _ = input := P.originalPreparedNodeInput_agrees gates reports hDigits hSlots node members fixed hEarlier child outside
  have hWeight := P.originalPreparedNodeInput_weight gates reports hDigits hSlots node members π child η
  dsimp only at hWeight
  simp only [η,P.literalNodeOutsideAmplitude_word node members outside hSupport] at hWeight
  have hInput : bornWeight input =
      ∑ r : AmbientPacketReference (P.fullBankPlace node members), ‖η (P.fullBankOutside node members r)‖^2 := by
    change bornWeight (P.originalPreparedNodeInput gates reports hDigits hSlots node fixed child outside) = _
    rw [← P.originalPreparedNodeInput_agrees gates reports hDigits hSlots node members fixed hEarlier child outside]
    exact hWeight
  have hBranch := P.originalNodeReplay_branch_weight node members split tr π K child decoded order raw final c
    hUse hMember hSyndrome hDecoder η syndrome decoder hs hd
  change bornWeight (P.projectPlacedNode node members split tr raw.1 raw.2.1 raw.2.2 analytic) = _ at hBranch
  rw [hEq,← hInput] at hBranch
  exact hBranch

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
