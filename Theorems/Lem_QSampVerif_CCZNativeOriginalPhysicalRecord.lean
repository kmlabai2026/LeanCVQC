import Theorems.Lem_QSampVerif_CCZNativeOriginalNodePhysical
import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeMass
import Theorems.Lem_QSampVerif_ProtocolCCZTypedNodeReplay

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeEvalProgram TrapCode CCZInjection Distillation

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- Render the canonical physical report records of one node, using
only the member decisions available at each literal command. -/
theorem originalNodeRecords_of_state {gates reports : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (first : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (state : Fin (cczDistillationNodeRounds+1) → NativeCCZKeyState v) (raw : OriginalNodeRecords v)
    (hGates : 195*(3*7^v) ≤ gates)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (hKnown : ∀ (i : Fin 14) (k : Fin 10) g, (cczUseControlCut g).val ≤ k.val →
      cczStateMembers first (state (useNodeRound i k).castSucc).verifierState node i g = member node i g)
    (hInputs : ∀ (i : Fin 14) (k : Fin 10) r, node.useInputPacket
      (cczStateMembers first (state (useNodeRound i k).castSucc).verifierState) i r = node.useInputPacket member i r)
    (hStatic : ∀ (k : Fin cczDistillationNodeRounds), 141 ≤ k.val →
      cczStateMembers first (state k.castSucc).verifierState node = member node) :
    ∃ record : Fin cczDistillationNodeRounds → SharedEvalRecord ambient gates reports,
      (∀ k, (record k).circuit = P.roundEval split tracks node (cczStateMembers first (state k.castSucc).verifierState) k ∧
        (record k).reply = originalNodePaddedReply raw.1 raw.2.1 raw.2.2 hUse hSyndrome hBell k) ∧
      ∀ ψ, (List.ofFn record).foldl sharedEvalCoreStep ψ = P.projectPlacedNode node member split tracks raw.1 raw.2.1 raw.2.2 ψ := by
  let actual (k : Fin cczDistillationNodeRounds) : CCZPublicMembers depth := cczStateMembers first (state k.castSucc).verifierState
  have hGate (k : Fin cczDistillationNodeRounds) : (P.roundEval split tracks node (actual k) k).circ.flatten.length ≤ gates :=
    (P.roundEval_capacity split tracks node (actual k) k).1.trans hGates
  let record (k : Fin cczDistillationNodeRounds) : SharedEvalRecord ambient gates reports :=
    ⟨P.roundEval split tracks node (actual k) k,(P.roundEval_wires split tracks node (actual k) k).le,hGate k,
      originalNodePaddedReply raw.1 raw.2.1 raw.2.2 hUse hSyndrome hBell k⟩
  refine ⟨record,fun _ => ⟨rfl,rfl⟩,?_⟩
  intro ψ
  rw [List.ofFn_eq_map]
  exact P.originalNodeSharedPath node member actual split tracks raw.1 raw.2.1 raw.2.2 hUse hSyndrome hBell hGate
    hInputs hKnown hStatic ψ

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
