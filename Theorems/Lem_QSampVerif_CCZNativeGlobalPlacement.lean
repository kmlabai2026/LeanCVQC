import Theorems.Lem_QSampVerif_CCZNativeGlobalJobAddress
import Theorems.Lem_QSampVerif_CCZNativeAcceptedRoster

set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 1800000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity

/-- The accepted original job plan and authenticated resource roster
around one target CCZ instruction. All unrelated jobs remain outside
the selected tree but still use the same physical coordinate space. -/
structure CCZGlobalPreparationLayout (v depth ambient : ℕ) (before after : List PreparationTreeKind) where
  bits : ℕ
  base : ℕ
  sourceRounds : ℕ
  π : Equiv.Perm (Fin (3*7^v))
  tapes : List Str
  keys : List Str
  tapes_length : (cczGlobalJobs depth before after).length = tapes.length
  dataFits : base+mbqcPlanVertices (preparationRosterPlans v depth bits π (cczGlobalJobs depth before after) tapes) ≤ ambient
  keysFit : ((mbqcVerifierCopies 0 0 sourceRounds
    (preparationRosterPlans v depth bits π (cczGlobalJobs depth before after) tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

noncomputable def plans := preparationRosterPlans v depth P.bits P.π (cczGlobalJobs depth before after) P.tapes

noncomputable def copies := mbqcVerifierCopies 0 0 P.sourceRounds P.plans

noncomputable def reveals := preparationRosterRevealRows v depth P.bits P.π (cczGlobalJobs depth before after) P.tapes

noncomputable def roster := preparationSelectedRosterBank v P.base (cczGlobalJobs depth before after) P.reveals P.copies P.keys

/-- A single injective physical assignment for the original CCZ leaves,
all the separate auxiliary jobs, and every later retained child. -/
noncomputable def place : CCZTreePacket depth × Fin (3*7^v) ↪ Fin ambient :=
  (⟨cczTreePreparedAddress v depth before after,cczTreePreparedAddress_injective v depth before after⟩ :
      CCZTreePacket depth × Fin (3*7^v) ↪ PreparedRosterAddress v depth (cczGlobalJobs depth before after)).trans
    (preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
      (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit)

/-- Absolute first auxiliary job of this native node in the global
accepted preparation roster. -/
def firstNodeJob (before : List PreparationTreeKind) (node : CCZTreeNode depth) : ℕ :=
  cczNodeRosterBase (before.length+cczEvaluationJobs.length) (cczTreeNodeOrdinal node).val

private theorem jobsAtNode (node : CCZTreeNode depth) (s : CCZPreparedAuxPacket) :
    ∃ h : firstNodeJob before node+s.job.val < (cczGlobalJobs depth before after).length,
      (cczGlobalJobs depth before after)[firstNodeJob before node+s.job.val] = s.kind :=
  ⟨(cczGlobalAuxJob before after node s).isLt,cczGlobalAuxJob_kind before after node s⟩

noncomputable def nodeRoster (node : CCZTreeNode depth) :
    CCZAcceptedNodeRoster (3*7^v) ambient P.roster (firstNodeJob before node) :=
  cczAcceptedNodeRoster_fromPreparation v depth P.bits P.base ambient P.sourceRounds (firstNodeJob before node)
    P.π (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit
      (jobsAtNode (before := before) (after := after) node)

/-- The literal nested-roster lookup and independently verified global
physical placement yield exactly the same auxiliary wire. -/
theorem nodeRoster_wire (node : CCZTreeNode depth) (p : CCZNodeAuxPacket) (j : Fin (3*7^v)) :
    (P.nodeRoster node).wire p j = P.place (.inr (node,p),j) := rfl

/-- The child's three packet addresses and the node's three outer-code
input packets, placed in literal native injection wire order. -/
noncomputable def useInput (node : CCZTreeNode depth) (member : CCZPublicMembers depth) (i : Fin 14) :
    Fin 6 × Fin (3*7^v) ↪ Fin ambient :=
  CCZTreeNode.placePackets (node.useInputPacket member i) P.place

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
