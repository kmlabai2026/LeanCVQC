import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureEncoder
import Theorems.Lem_QSampVerif_CCZNativeOriginalPairedNodeInput

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 10500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical Matrix

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
variable (hJobs : R.jobs = protocolPreparationJobs lam C)

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev Members := R.Roots → CCZPublicMembers depth
private abbrev Clear := R.Roots → MagicSource depth → RegisterBasis v 3 → ℂ
private abbrev Fresh (v lam ambient : ℕ) (C : TargetCircuit) :=
  TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient

/-- The actual pure forest can be read on the shared physical chart
with its exact independently recorded current node pads and exterior. -/
theorem originalCCZForestPureKet_encoder_onPairedPlace {before after : List PreparationTreeKind}
    (Q : CCZGlobalPreparationLayout v depth ambient before after)
    (hPerm : B.perm = flatTrapPermutation R.π) (member : R.Members)
    (j : R.Roots) (node : CCZTreeNode depth) (hPlace : (R.originalCCZReplayBlock B hJobs j).place = Q.place)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (clear : R.Clear) (pad : R.OriginalCCZForestSlot lam C → Pad (Positions v))
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : Fresh v lam ambient C)
    (retired : R.Roots → QState ambient) (blank : QState ambient) (b : Fin 14 → UseDecodedRecord) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let P := R.originalCCZReplayBlock B hJobs j
    let column := R.originalCCZForestPaddedColumns member clear pad j
    let done := R.originalCCZTreePrefix k j
    let tail := (cczTreeNodeOrder depth).drop ((cczTreeNodeOrdinal node).val+1)
    let ext := R.originalCCZForestTreeExternalKet B hJobs k member gates reports hSlots clear pad order fresh retired blank j
    let out := P.originalArbitraryFrontierOutside (member j) gates reports B.keyDigits hSlots column done tail node (retired j) ext
    let ord := P.auxNodeOriginalOrder gates reports B.keyDigits hSlots node
    let K (a : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,a)) B.keyDigits
    let children (i : Fin 14) (r : Fin 3) := pad (.inl (j,(node.childSource i).packet (member j) r))
    let E := originalNodeKeyTapeEquiv node (member j) tr
    P.TreeResidueSupported (member j) done (retired j) → P.TreeExternal (member j) ext →
    (∀ i, member j node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (ord i)) →
    ∀ (opened : OriginalNodeOpenedKeys v) (unused : OriginalNodeUnopenedKeys v), E (K,children) = (opened,unused) →
    let t := E.symm (opened,unused)
    let ψ (a : Fin 14 → RegisterBasis v 3) := ∏ i : Fin 14, clear j (node.childSource i) (a i)
    let η a r := ψ a *
      (Q.originalNodePreparedInactiveColumn node (member j) R.π t.1 ord r * out ((Q.fullNodeBankBasis node (member j)).symm (0,r.2)))
    R.originalCCZForestPureKet B hJobs k member gates reports hSlots clear pad order fresh retired blank =
      Q.originalNodeArbitraryCipherColumn node (member j) split tr R.π t.1 t.2 b η := by
  intro k P column done tail ext out ord K children E hRet hExt hPick opened unused hKeys t ψ η
  have he : t = (K,children) := E.symm_apply_eq.mpr hKeys.symm
  have hPermutation : PreparationTreeKind.reportPerm v P.π = R.π := by
    change PreparationTreeKind.reportPerm v B.perm = R.π
    rw [hPerm]
    apply Equiv.ext
    intro p
    simp only [PreparationTreeKind.reportPerm,flatTrapPermutation,Equiv.trans_apply,Equiv.symm_apply_apply]
  have hCut := R.originalCCZForestPureKet_tree B hJobs k member gates reports hSlots clear pad order fresh retired blank j
  dsimp only at hCut
  rw [(R.treeRest_atNode j node).1] at hCut
  have hLayer := P.originalArbitraryFrontier_cipher_onPairedPlace Q (member j) hPlace gates reports B.keyDigits hSlots split tr b children
    (fun i => clear j (node.childSource i)) column (R.originalCCZTreePrefix_next node (j := j)).1 (retired j) ext hRet hExt
    hPick (fun _ _ => by rw [hPermutation]; rfl)
  rw [hPermutation] at hLayer
  refine hCut.trans (hLayer.trans ?_)
  have hη : η = fun a r => Q.originalNodePreparedInactiveColumn node (member j) R.π K ord r *
      Q.originalNodeChildrenClearInput node (member j) (fun i => clear j (node.childSource i)) out a r := by
    funext a r
    simp only [η,he,ψ,originalNodeChildrenClearInput]
    ac_rfl
  rw [hη,he]

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
