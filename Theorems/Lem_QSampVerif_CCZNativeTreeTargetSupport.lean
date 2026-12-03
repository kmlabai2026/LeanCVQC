import Theorems.Lem_QSampVerif_CCZNativeTreeRootDensity
import Theorems.Lem_QSampVerif_NativeFourForestSelection
import Theorems.Lem_QSampVerif_ProtocolTargetFrozenCCZResource

set_option autoImplicit false
set_option maxRecDepth 8300
set_option maxHeartbeats 4400000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection
open scoped Classical

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- All original packet wires of a Section 10 tree lie in its own
instruction's original roster interval. -/
theorem treePreparedAddress_between (p : CCZTreePacket depth) (q : Fin (3*7^v)) :
    let a := cczTreePreparedAddress v depth before after (p,q)
    before.length ≤ a.1.val ∧
      a.1.val < before.length+(gatePreparationJobs (cczDistillationNodes depth) true).length := by
  intro a
  rcases p with ⟨leaf,r⟩ | ⟨node,p⟩
  · change before.length ≤ before.length+0 ∧ before.length+0 < _
    have hl : 0 < cczEvaluationJobs.length := by decide
    have h := Nat.le_add_right cczEvaluationJobs.length (List.replicate (cczDistillationNodes depth) cczDistillationNodeJobs).flatten.length
    refine ⟨by omega,?_⟩
    rw [gatePreparationJobs,List.length_append]
    omega
  · let packet := cczPreparedAuxPacketEquiv p
    have hb := (cczTreeAuxGateJob node packet).isLt
    change cczNodeRosterBase cczEvaluationJobs.length (cczTreeNodeOrdinal node).val+packet.job.val < _ at hb
    change before.length ≤ (cczGlobalAuxJob before after node packet).val ∧ (cczGlobalAuxJob before after node packet).val < _
    rw [cczGlobalAuxJob_val]
    unfold cczNodeRosterBase at *
    omega

/-- Every target injection auxiliary packet belongs to the evaluation
disclosure of its gate, outside the entire Section 10 tree bank. -/
theorem targetUseFresh_not_tree (p : TargetCCZAuxPacket) (q : Fin (3*7^v)) :
    P.targetUseFreshPlacement (p,q) ∉ Set.range P.place := by
  rintro ⟨⟨a,b⟩,he⟩
  let global := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
    (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit
  change global (cczTreePreparedAddress v depth before after (a,b)) =
    global (targetCCZFreshPreparedAddress v depth before after p q) at he
  have h := congrArg (fun z : PreparedRosterAddress v depth (cczGlobalJobs depth before after) => z.1.val) (global.injective he)
  rcases a with ⟨leaf,r⟩ | ⟨node,s⟩
  · change before.length+0 = before.length+p.jobOffset at h
    have hp : 0 < p.jobOffset := by cases p <;> simp [TargetCCZAuxPacket.jobOffset]
    omega
  · change (cczGlobalAuxJob before after node (cczPreparedAuxPacketEquiv s)).val = before.length+p.jobOffset at h
    rw [cczGlobalAuxJob_val] at h
    unfold cczNodeRosterBase at h
    have hp : p.jobOffset < cczEvaluationJobs.length := (List.getElem?_eq_some_iff.mp p.rosterKind).choose
    omega

def treeTargetWires (member : CCZPublicMembers depth) (hDepth : 0 < depth) : Set (Fin ambient) :=
  Set.range (P.retainedCCZTreeWires (cczTreeRoot hDepth) member) ∪ Set.range P.targetUseFreshPlacement

/-- The complete native tree history can depend only on its retired
original rows. It ignores both its surviving magic output and all
future target auxiliary packets, including unchosen controlled members. -/
theorem residue_ignores_targetWires (member : CCZPublicMembers depth) (hDepth : 0 < depth)
    (ρ : QState ambient) (hρ : P.TreeResidueSupported member (cczTreeNodeOrder depth) ρ) :
    SupportedAwayFrom (P.treeTargetWires member hDepth) ρ := by
  intro x y h
  apply hρ
  intro node _ a q ha
  apply h
  intro he
  rcases he with he | he
  · obtain ⟨b,hb⟩ := he
    obtain ⟨⟨r,p⟩,rfl⟩ := (PreparationTreeKind.ccz.flattenedResource v).surjective b
    rw [P.retainedCCZTreeWires_at (cczTreeRoot hDepth) member r p] at hb
    have hh := congrArg Prod.fst (P.place.injective hb)
    change (cczTreeRoot hDepth).retainedPacket member r = a at hh
    exact (root_packet_not_retired member hDepth r node) (hh.symm ▸ ha)
  · obtain ⟨⟨p,b⟩,hEq⟩ := he
    exact P.targetUseFresh_not_tree p b ⟨(a,q),hEq.symm⟩

/-- Wires on which different original roster intervals are placed are
disjoint, regardless of their quantum state or report choices. -/
theorem treeResidue_preserves_outsideRoster (member : CCZPublicMembers depth)
    (ρ : QState ambient) (hρ : P.TreeResidueSupported member (cczTreeNodeOrder depth) ρ) (x y : Qubits ambient) :
    let global := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
      (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit
    (∀ a : PreparedRosterAddress v depth (cczGlobalJobs depth before after),
      before.length ≤ a.1.val → a.1.val < before.length+(gatePreparationJobs (cczDistillationNodes depth) true).length →
      x (global a) = y (global a)) →
    ρ x = ρ y := by
  intro global agree
  apply hρ
  intro node _ p q _
  exact agree (cczTreePreparedAddress v depth before after (p,q))
    (treePreparedAddress_between (before := before) (after := after) p q).1
    (treePreparedAddress_between (before := before) (after := after) p q).2

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout
