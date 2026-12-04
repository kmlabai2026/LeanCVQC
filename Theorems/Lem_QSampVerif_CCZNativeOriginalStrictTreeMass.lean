import Theorems.Lem_QSampVerif_CCZNativeOriginalFrontierMass
import Theorems.Lem_QSampVerif_CCZNativeOriginalTreeModel
import Theorems.Lem_QSampVerif_CCZNativeOriginalTreeReportMass

set_option autoImplicit false
set_option maxRecDepth 2300
set_option maxHeartbeats 220000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical

attribute [local irreducible] originalUseDecodedCandidate originalNodeDecodedCandidates originalTreeChildKeys

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- The complete chronological product includes each physical node
exactly once. -/
theorem cczTreeNodeOrder_prod (w : CCZTreeNode depth → ℝ) :
    ((cczTreeNodeOrder depth).map w).prod = ∏ n, w n := by
  have hFull : (cczTreeNodeOrder depth).toFinset = Finset.univ := by
    ext n
    simp only [List.mem_toFinset,Finset.mem_univ,iff_true]
    exact cczTreeNodeOrder_mem n
  rw [← List.prod_toFinset w (cczTreeNodeOrder_nodup depth),hFull]

private theorem originalNodeReplayData_replay_eq
    {node : CCZTreeNode depth} {member : CCZPublicMembers depth}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2} {π : Equiv.Perm (Positions v)}
    {K : CCZNodeAuxPacket → Pad (Positions v)} {child : Fin 14 → RegisterKeys v 3}
    {order : Fin 14 → Fin 3 → Bool} {raw : OriginalNodeRecords v} {decoded : Fin 14 → UseDecodedRecord}
    (data : OriginalNodeReplayData split tracks π node member K child order raw decoded)
    (hUse : ∀ i, OriginalUseDecoded split tracks π i (order i) K (originalNodeUseInput K child i) (raw.1 i) (decoded i)) :
    data.replay = originalNodeReplay node member split tracks π K child decoded order raw.1 raw.2.1 raw.2.2 data.final data.scalar
      (fun i => by rw [originalNodeUsePads,data.member_eq i]; exact hUse i) data.member_eq data.decoder_eq := rfl

private theorem originalNodeStrict_syndromeAccepted
    {node : CCZTreeNode depth} {member : CCZPublicMembers depth}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2} {π : Equiv.Perm (Positions v)}
    {K : CCZNodeAuxPacket → Pad (Positions v)} {child : Fin 14 → RegisterKeys v 3}
    {order : Fin 14 → Fin 3 → Bool} {raw : OriginalNodeRecords v}
    (hStrict : OriginalNodeStrictReplayAt split tracks π order K child node raw)
    (hDerived : member node = originalNodeDerivedMembers split tracks π order K child raw.1) :
    let decoded := originalNodeDecodedCandidates split tracks π order K child raw.1
    zeroSyndromeAccepted v π
      (syndromeReportKeys (runSyndromeKeys (originalNodeSyndromeKeys node member split tracks π K child decoded))) raw.2.1 := by
  intro decoded
  have hSyndromeKeys := originalNodeSyndromeKeys_eq_derived split tracks π order K child node raw.1 member hDerived
  exact Eq.mpr (congrArg (fun s => zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys s)) raw.2.1) hSyndromeKeys) hStrict.2.1

private theorem originalTreeFrontier_dataWeight (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (member : CCZPublicMembers depth) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (leaf : Fin (14^depth) → RegisterKeys v 3) {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ρ external : QState ambient) (hρ : P.TreeResidueSupported member done ρ) (hExternal : P.TreeExternal member external)
    (child : Fin 14 → RegisterKeys v 3) (raw : OriginalNodeRecords v) (decoded : Fin 14 → UseDecodedRecord) :
    let π := PreparationTreeKind.reportPerm v P.π
    let K (a : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,a)) hDigits
    let order := P.auxNodeOriginalOrder gates reports hDigits hSlots node
    ∀ (model : ∀ n, HonestPlacedNodeReplay (v := v) n member split tracks π),
    (∀ i, child i = treeSourceKeys member split tracks π model leaf (node.childSource i)) →
    ∀ (data : OriginalNodeReplayData split tracks π node member K child order raw decoded),
    model node = data.replay →
    (∀ i, OriginalUseDecoded split tracks π i (order i) K (originalNodeUseInput K child i) (raw.1 i) (decoded i)) →
    zeroSyndromeAccepted v π
      (syndromeReportKeys (runSyndromeKeys (originalNodeSyndromeKeys node member split tracks π K child decoded))) raw.2.1 →
    ∀ (syndrome : (Fin 14 → UseBankReports v) → RegisterKeys v 78),
    syndrome raw.1 = originalNodeSyndromeKeys node member split tracks π K child decoded →
    let input := P.treeFrontierState member split tracks π model leaf done (node :: future) ρ external
    bornWeight (P.honestTreeStep member split tracks π model node input) =
      originalNodeRecordWeight split tracks π order K (originalNodeUseInput K child)
        syndrome (fun _ _ => originalNodeDecoderKeys K) raw * bornWeight input := by
  intro π K order model hChild data hModel hUse hSyndrome syndrome hs input
  exact P.originalTreeFrontier_step_weight gates reports hDigits hSlots member split tracks leaf hOrder ρ external hρ hExternal
    child raw decoded data.final data.scalar model hChild hUse data.member_eq hSyndrome data.decoder_eq
    (hModel.trans (originalNodeReplayData_replay_eq data hUse)) syndrome (fun _ _ => originalNodeDecoderKeys K) hs rfl

private theorem originalTreeFrontier_strictWeight (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (member : CCZPublicMembers depth) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (leaf : Fin (14^depth) → RegisterKeys v 3) {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ρ external : QState ambient) (hρ : P.TreeResidueSupported member done ρ) (hExternal : P.TreeExternal member external)
    (child : Fin 14 → RegisterKeys v 3) (raw : OriginalNodeRecords v) :
    let π := PreparationTreeKind.reportPerm v P.π
    let K (a : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,a)) hDigits
    let order := P.auxNodeOriginalOrder gates reports hDigits hSlots node
    ∀ (model : ∀ n, HonestPlacedNodeReplay (v := v) n member split tracks π),
    (∀ i, child i = treeSourceKeys member split tracks π model leaf (node.childSource i)) →
    OriginalNodeStrictReplayAt split tracks π order K child node raw →
    OriginalNodeReplayMatches split tracks π node member K child order raw (model node) →
    let input := P.treeFrontierState member split tracks π model leaf done (node :: future) ρ external
    bornWeight (P.honestTreeStep member split tracks π model node input) =
      originalNodeRecordWeight split tracks π order K (originalNodeUseInput K child)
        (originalNodeDerivedSyndrome split tracks π order K child node) (fun _ _ => originalNodeDecoderKeys K) raw * bornWeight input := by
  intro π K order model hChild hStrict hMatch input
  let decoded := originalNodeDecodedCandidates split tracks π order K child raw.1
  have hDerived := hMatch.members
  have hUse := originalNodeStrict_use hStrict
  let data := hMatch.choose
  have hSyndromeKeys := originalNodeSyndromeKeys_eq_derived split tracks π order K child node raw.1 member hDerived
  have hSyndrome := originalNodeStrict_syndromeAccepted hStrict hDerived
  exact P.originalTreeFrontier_dataWeight gates reports hDigits hSlots member split tracks leaf hOrder ρ external hρ hExternal
    child raw decoded model hChild data hMatch.choose_spec hUse hSyndrome
    (originalNodeDerivedSyndrome split tracks π order K child node) hSyndromeKeys.symm

/-- The physical prefix of the strict original tree has exactly the
product of the chronological raw coefficients at its completed nodes. -/
theorem originalStrictTreePrefix_weight (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (member : CCZPublicMembers depth) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (raw : CCZTreeNode depth → OriginalNodeRecords v) (external : QState ambient)
    (hExternal : P.TreeExternal member external) (k : ℕ) (hk : k ≤ (cczTreeNodeOrder depth).length) :
    let π := PreparationTreeKind.reportPerm v P.π
    let K (n : CCZTreeNode depth) (a : CCZNodeAuxPacket) := P.originalPacketPad (.inr (n,a)) hDigits
    let order := P.auxNodeOriginalOrder gates reports hDigits hSlots
    let leaf (l : Fin (14^depth)) (r : Fin 3) := P.originalPacketPad (.inl (l,r)) hDigits
    OriginalTreeStrict split tracks π K order leaf raw →
    ∀ (model : ∀ n, HonestPlacedNodeReplay (v := v) n member split tracks π),
    (∀ n i, childInitialKeys n member split tracks π (model n) i = treeSourceKeys member split tracks π model leaf (n.childSource i)) →
    (∀ n, OriginalNodeReplayMatches split tracks π n member (K n) (originalTreeChildKeys split tracks π K order leaf raw n)
      (order n) (raw n) (model n)) →
    let initial := fun x => P.physicalRootSeed member split tracks π model leaf x * external x
    bornWeight (P.honestTreePrefix member split tracks π model k initial) =
      (((cczTreeNodeOrder depth).take k).map (fun n => originalTreeNodeRecordWeight split tracks π K order leaf raw n (raw n))).prod * bornWeight initial := by
  intro π K order leaf hValid model hKeys hModel initial
  let w (n : CCZTreeNode depth) := originalTreeNodeRecordWeight split tracks π K order leaf raw n (raw n)
  have hInitial : P.treeFrontierState member split tracks π model leaf [] (cczTreeNodeOrder depth) (fun _ => 1) external = initial := by
    funext x
    simp only [treeFrontierState,physicalRootSeed,initial,one_mul,mul_assoc]
  rw [← hInitial]
  refine P.honestTreePrefix_weight member split tracks π model leaf external hExternal hKeys w (fun {done future node} hOrder ρ hρ => ?_) k hk
  let r := raw node
  let child := originalTreeChildKeys split tracks π K order leaf raw node
  have hStrict : OriginalNodeStrictReplayAt split tracks π (order node) (K node) child node r := by
    apply (originalNodeStrictResult_isSome split tracks π (order node) (K node) child node r).mp
    rw [← originalTreeNodeResult_eq split tracks π K order leaf raw node]
    exact hValid node
  have hMatch := hModel node
  have hChild (i : Fin 14) : child i = treeSourceKeys member split tracks π model leaf (node.childSource i) :=
    (hMatch.child i).symm.trans (hKeys node i)
  exact P.originalTreeFrontier_strictWeight gates reports hDigits hSlots member split tracks leaf hOrder ρ external
    hρ hExternal child r model hChild hStrict hMatch

/-- On a complete original root, the physical Born factor is the
product over that tree's strict chronological raw reports. -/
theorem originalStrictTree_weight (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (member : CCZPublicMembers depth) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (raw : CCZTreeNode depth → OriginalNodeRecords v) (external : QState ambient)
    (hExternal : SupportedAwayFrom (Set.range P.place) external) :
    let π := PreparationTreeKind.reportPerm v P.π
    let K (n : CCZTreeNode depth) (a : CCZNodeAuxPacket) := P.originalPacketPad (.inr (n,a)) hDigits
    let order := P.auxNodeOriginalOrder gates reports hDigits hSlots
    let leaf (l : Fin (14^depth)) (r : Fin 3) := P.originalPacketPad (.inl (l,r)) hDigits
    OriginalTreeStrict split tracks π K order leaf raw →
    ∀ (model : ∀ n, HonestPlacedNodeReplay (v := v) n member split tracks π),
    (∀ n i, childInitialKeys n member split tracks π (model n) i = treeSourceKeys member split tracks π model leaf (n.childSource i)) →
    (∀ n, OriginalNodeReplayMatches split tracks π n member (K n) (originalTreeChildKeys split tracks π K order leaf raw n)
      (order n) (raw n) (model n)) →
    let initial := fun x => P.physicalRootSeed member split tracks π model leaf x * external x
    bornWeight (P.honestTreePrefix member split tracks π model (cczTreeNodeOrder depth).length initial) =
      (∏ n, originalTreeNodeRecordWeight split tracks π K order leaf raw n (raw n)) * bornWeight initial := by
  intro π K order leaf hValid model hKeys hModel initial
  have hTreeExternal : P.TreeExternal member external := by
    intro node x y hxy
    apply hExternal
    intro w hw
    apply hxy
    rintro ⟨p,q,_,h⟩
    exact hw ⟨(p,q),h⟩
  simpa only [List.take_length,cczTreeNodeOrder_prod] using P.originalStrictTreePrefix_weight gates reports hDigits hSlots
    member split tracks raw external hTreeExternal (cczTreeNodeOrder depth).length le_rfl hValid model hKeys hModel

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
