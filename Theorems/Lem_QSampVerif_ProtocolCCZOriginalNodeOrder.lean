import Theorems.Lem_QSampVerif_CCZNativeOriginalTreeSeed
import Theorems.Lem_QSampVerif_ProtocolTargetCCZOriginalLayout
import Theorems.Lem_QSampVerif_ProtocolCCZLiteralRootSlot

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 9000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms.Complexity HonestSourceEval HNTest.NativeMeasurement

/-- The original controlled-gadget job in the CCZ verifier and the Four
column at that job read the same private order bit. -/
theorem auxNodeOriginalOrder_eq_tape {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (gates reports : ℕ) (digits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (node : CCZTreeNode depth) (i : Fin 14) (g : Fin 3) :
    (FourRosterReplay.secrets P.tapes).getD (cczUseControlJob (firstNodeJob before node) i g) false =
      P.auxNodeOriginalOrder gates reports digits hSlots node i g := by
  let a : CCZPreparedAuxJob := .inr (.inr (.inr (finProdFinEquiv (i,g))))
  let j := auxJob (before := before) (after := after) node a
  have hJ : j.val = cczUseControlJob (firstNodeJob before node) i g := by
    unfold j auxJob
    rw [cczGlobalAuxJob_val]
    change firstNodeJob before node+(229+(finProdFinEquiv (i,g) : Fin 42).val) = _
    unfold cczUseControlJob
    omega
  have hFit : j.val < (FourRosterReplay.secrets P.tapes).length := by
    rw [FourRosterReplay.secrets,List.length_map,← P.tapes_length]
    exact j.isLt
  rw [← hJ,List.getD_eq_getElem _ _ hFit]
  rfl

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

namespace QSampVerif.TargetAcceptedLayout

open QAlgorithms.Complexity HonestSourceEval HNTest.NativeMeasurement TriorthogonalCCZ

/-- A canonical physical root block shares the verifier's exact private
order reads at every native controlled-gadget cut. -/
theorem originalCCZBlock_order_eq {v depth ambient lam : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C) {before after : List PreparationTreeKind}
    (hJobs : protocolPreparationJobs lam C = cczGlobalJobs depth before after)
    (R : NativeCCZRun v depth ambient) (boundary : ℕ) (tape : Str)
    (hTapes : B.tapes = protocolPreparationRunTapes lam C boundary tape)
    (hOrders : R.orders = protocolDistillationOrderTable lam C boundary tape)
    (gates reports : ℕ) (digits : ∀ d ∈ (B.originalCCZBlock hJobs).keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (node : CCZTreeNode depth) (i : Fin 14) (g : Fin 3) :
    R.orders.getD (cczUseControlJob (CCZGlobalPreparationLayout.firstNodeJob before node) i g) false =
      (B.originalCCZBlock hJobs).auxNodeOriginalOrder gates reports digits hSlots node i g := by
  rw [(B.originalCCZBlock hJobs).auxNodeOriginalOrder_eq_tape gates reports digits hSlots node i g |>.symm,hOrders]
  unfold protocolDistillationOrderTable FourRosterReplay.secrets
  change ((protocolPreparationRunTapes lam C boundary tape).map (fun w => w.getD 0 false)).getD _ _ =
    (B.tapes.map (fun w => w.getD 0 false)).getD _ _
  rw [hTapes]

end QSampVerif.TargetAcceptedLayout
