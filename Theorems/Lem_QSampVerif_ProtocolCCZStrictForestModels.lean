import Theorems.Lem_QSampVerif_ProtocolCCZForestFrontier
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestReportMass
import Theorems.Lem_QSampVerif_CCZNativeOriginalTreeModel

set_option autoImplicit false
set_option maxRecDepth 2500
set_option maxHeartbeats 250000

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation CCZGlobalPreparationLayout

noncomputable section

/-- Interpret a strict original report family at the actual root
indices. The controller's input pads are the analytic live source pads,
and its retained local result is the very same certified decoder result. -/
theorem originalCCZStrictForestModels {v depth ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (raw : Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → OriginalNodeRecords v) :
    let roots := Fin (cczRootJobIndices R.jobs).length
    let chart := R.originalCCZReplayBlock B hJobs
    let aux (j : roots) (n : CCZTreeNode depth) (a : CCZNodeAuxPacket) := (chart j).originalPacketPad (.inr (n,a)) B.keyDigits
    let order (j : roots) (n : CCZTreeNode depth) (i : Fin 14) (g : Fin 3) :=
      R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before n) i g) false
    let leaf (j : roots) (l : Fin (14^depth)) (r : Fin 3) := (chart j).originalPacketPad (.inl (l,r)) B.keyDigits
    R.OriginalForestReportsStrict split tracks aux order leaf raw →
    ∃ (member : roots → CCZPublicMembers depth)
      (model : ∀ (j : roots) (n : CCZTreeNode depth), HonestPlacedNodeReplay (v := v) n (member j) split tracks R.π),
    let keys j := treeSourceKeys (member j) split tracks R.π (model j) (leaf j)
    (∀ j n, originalNodeStrictResult split tracks R.π (order j n) (aux j n) (fun i => keys j (n.childSource i)) n (raw j n) =
      some (member j n,(model j n).final,(model j n).decoderScalar)) ∧
    (∀ j n, (model j n).useRaw = (raw j n).1 ∧ (model j n).syndromeRaw = (raw j n).2.1 ∧
      (model j n).decoderRaw = (raw j n).2.2 ∧ (model j n).order = order j n) ∧
    (∀ j n i, childInitialKeys n (member j) split tracks R.π (model j n) i = keys j (n.childSource i)) ∧
    ∀ j n, OriginalNodeReplayMatches split tracks R.π n (member j) (aux j n)
      (originalTreeChildKeys split tracks R.π (aux j) (order j) (leaf j) (raw j) n) (order j n) (raw j n) (model j n) := by
  intro roots chart aux order leaf hValid
  have hAt (j : roots) := originalTreeModel_fromStrict split tracks R.π (aux j) (order j) (leaf j) (raw j) (hValid j)
  let member (j : roots) := (hAt j).choose
  let model (j : roots) := (hAt j).choose_spec.choose
  have hData (j : roots) := (hAt j).choose_spec.choose_spec
  refine ⟨member,model,?_,fun j => (hData j).2.1,fun j => (hData j).2.2.1,fun j => (hData j).2.2.2⟩
  intro j n
  let keys := treeSourceKeys (member j) split tracks R.π (model j) (leaf j)
  let children := originalTreeChildKeys split tracks R.π (aux j) (order j) (leaf j) (raw j) n
  have hMatch := (hData j).2.2.2 n
  have hChildren : (fun i => keys (n.childSource i)) = children :=
    funext fun i => ((hData j).2.2.1 n i).symm.trans (hMatch.child i)
  exact (congrArg (fun child => originalNodeStrictResult split tracks R.π (order j n) (aux j n) child n (raw j n)) hChildren).trans
    ((originalTreeNodeResult_eq split tracks R.π (aux j) (order j) (leaf j) (raw j) n).symm.trans ((hData j).1 n))

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
