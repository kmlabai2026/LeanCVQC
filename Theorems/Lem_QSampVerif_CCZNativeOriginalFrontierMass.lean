import Theorems.Lem_QSampVerif_CCZNativeTreeReplay
import Theorems.Lem_QSampVerif_CCZNativeOriginalTreeSeed
import Theorems.Lem_QSampVerif_CCZNativePreparedNodeWeight

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- The next physical branch in a strict original tree multiplies the
weight of its incoming frontier by the coefficient of its raw reports.
Retired wires and all future preparations keep their incoming weight. -/
theorem originalTreeFrontier_step_weight (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (member : CCZPublicMembers depth) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (leafKeys : Fin (14^depth) → RegisterKeys v 3) {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ρ external : QState ambient) (hρ : P.TreeResidueSupported member done ρ) (hExternal : P.TreeExternal member external)
    (child : Fin 14 → RegisterKeys v 3) (raw : OriginalNodeRecords v) (decoded : Fin 14 → UseDecodedRecord)
    (final : RegisterKeys v 42) (c : ℂ) :
    let π := PreparationTreeKind.reportPerm v P.π
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) hDigits
    let order := P.auxNodeOriginalOrder gates reports hDigits hSlots node
    ∀ (R : ∀ n, HonestPlacedNodeReplay (v := v) n member split tr π),
    (∀ i, child i = treeSourceKeys member split tr π R leafKeys (node.childSource i)) →
    ∀ (hUse : ∀ i, OriginalUseDecoded split tr π i (order i) K (originalNodeUseInput K child i) (raw.1 i) (decoded i))
      (hMember : ∀ i, member node i = orderedNativeUseMembers (useDecodedBit (decoded i).2.2) (order i))
      (_hSyndrome : zeroSyndromeAccepted v π
        (syndromeReportKeys (runSyndromeKeys (originalNodeSyndromeKeys node member split tr π K child decoded))) raw.2.1)
      (hDecoder : decoderFramePrefix π (originalNodeDecoderKeys K) raw.2.2
        (runThreeBlockCnotKeys outerDecoderGates
          (syndromeDataKeys (runSyndromeKeys (originalNodeSyndromeKeys node member split tr π K child decoded)))) 11 = some (final,c)),
    let localModel := originalNodeReplay node member split tr π K child decoded order raw.1 raw.2.1 raw.2.2 final c
      (fun i => by rw [originalNodeUsePads,hMember]; exact hUse i) hMember hDecoder
    R node = localModel →
    ∀ (syndrome : (Fin 14 → UseBankReports v) → RegisterKeys v 78)
      (decoder : (Fin 14 → UseBankReports v) → SyndromeRegisters (Report v) → DecoderPairKeys v),
    syndrome raw.1 = originalNodeSyndromeKeys node member split tr π K child decoded →
    decoder raw.1 raw.2.1 = originalNodeDecoderKeys K →
    let input := P.treeFrontierState member split tr π R leafKeys done (node :: future) ρ external
    bornWeight (P.honestTreeStep member split tr π R node input) =
      originalNodeRecordWeight split tr π order K (originalNodeUseInput K child) syndrome decoder raw * bornWeight input := by
  intro π K order R hChild hUse hMember hSyndrome hDecoder localModel hModel syndrome decoder hs hd input
  have hKeys (i : Fin 14) : childInitialKeys node member split tr π (R node) i =
      treeSourceKeys member split tr π R leafKeys (node.childSource i) :=
    (congrArg (fun M => childInitialKeys node member split tr π M i) hModel).trans
      ((originalNodeReplay_child node member split tr π K child decoded order raw.1 raw.2.1 raw.2.2 final c _ hMember hDecoder i).trans
        (hChild i))
  let outside : QState ambient := fun x =>
    (∏ s ∈ cczLiveSources done \ node.childSources, P.treeSourceColumn member split tr π R leafKeys s x) *
      (P.treeFreshAmplitude member split tr π R future x * (ρ x * external x))
  let η := outside ∘ P.outsideNodeLift member node
  have hInput : input = P.honestPlacedNodeInput node member split tr π localModel η :=
    (P.honestTreeFrontier_nodeInput member split tr π R leafKeys hOrder hKeys ρ external hρ hExternal).2.trans
      (congrArg (fun M => P.honestPlacedNodeInput node member split tr π M η) hModel)
  have hBorn := P.originalPreparedNodeInput_weight gates reports hDigits hSlots node member π child η
  change bornWeight (fun x =>
    (∏ i : Fin 14, authenticatedMagicColumn π (child i) (fun r => P.decoderPacketReport x (node.childPacket member i r))) *
      ((∏ a : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots node a x) * η (P.outsideNodeWord node member x))) = _ at hBorn
  have hPrep := P.originalNodeReplayInput_eq gates reports hDigits hSlots node member split tr child decoded
    raw final c η hUse hMember hDecoder
  have hIncoming := (congrArg bornWeight (hInput.trans hPrep)).trans hBorn
  have hProject := congrArg (fun (M : HonestPlacedNodeReplay (v := v) node member split tr π) =>
    P.projectPlacedNode node member split tr M.useRaw M.syndromeRaw M.decoderRaw input) hModel
  have hAct : P.honestTreeStep member split tr π R node input =
      P.projectPlacedNode node member split tr raw.1 raw.2.1 raw.2.2
        (P.honestPlacedNodeInput node member split tr π localModel η) :=
    hProject.trans (congrArg (P.projectPlacedNode node member split tr raw.1 raw.2.1 raw.2.2) hInput)
  have hBranch := P.originalNodeReplay_branch_weight node member split tr π K child decoded order raw final c
    hUse hMember hSyndrome hDecoder η syndrome decoder hs hd
  exact (congrArg bornWeight hAct).trans (hBranch.trans (congrArg (_ * ·) hIncoming.symm))

/-- Compose the physical frontier weights in the original bottom-up
order, retaining the incoming mass of the whole physical branch. -/
theorem honestTreePrefix_weight (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (R : ∀ n, HonestPlacedNodeReplay (v := v) n member split tr π) (leafKeys : Fin (14^depth) → RegisterKeys v 3)
    (external : QState ambient) (hExternal : P.TreeExternal member external)
    (hKeys : ∀ n i, childInitialKeys n member split tr π (R n) i =
      treeSourceKeys member split tr π R leafKeys (n.childSource i))
    (w : CCZTreeNode depth → ℝ)
    (hLocal : ∀ {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth},
      cczTreeNodeOrder depth = done ++ node :: future →
      ∀ (ρ : QState ambient), P.TreeResidueSupported member done ρ →
      let incoming := P.treeFrontierState member split tr π R leafKeys done (node :: future) ρ external
      bornWeight (P.honestTreeStep member split tr π R node incoming) = w node * bornWeight incoming)
    (k : ℕ) (hk : k ≤ (cczTreeNodeOrder depth).length) :
    let order := cczTreeNodeOrder depth
    let initial := P.treeFrontierState member split tr π R leafKeys [] order (fun _ => 1) external
    bornWeight (P.honestTreePrefix member split tr π R k initial) =
      ((order.take k).map w).prod * bornWeight initial := by
  intro order initial
  induction k with
  | zero => simp [honestTreePrefix]
  | succ k ih =>
    have hlt : k < order.length := hk
    let n := order[k]
    let done := order.take k
    let future := order.drop (k+1)
    have hTake : order.take (k+1) = done ++ [n] := List.take_succ_eq_append_getElem hlt
    have hDrop : order.drop k = n :: future := List.drop_eq_getElem_cons hlt
    have hOrder : cczTreeNodeOrder depth = done ++ n :: future :=
      (List.take_append_drop k order).symm.trans (congrArg (done ++ ·) hDrop)
    obtain ⟨ρ,hρ,hState⟩ := P.honestTreePrefix_frontier member split tr π R leafKeys external hExternal hKeys k hlt.le
    change P.honestTreePrefix member split tr π R k initial = _ at hState
    rw [hDrop] at hState
    have hStep : P.honestTreePrefix member split tr π R (k+1) initial =
        P.honestTreeStep member split tr π R n (P.honestTreePrefix member split tr π R k initial) := by
      change (order.take (k+1)).foldl (fun ψ u => P.honestTreeStep member split tr π R u ψ) initial = _
      rw [hTake,List.foldl_append]
      rfl
    rw [hStep,hState,hLocal hOrder ρ hρ,← hState,ih hlt.le,hTake,List.map_append,List.prod_append]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    ring

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
