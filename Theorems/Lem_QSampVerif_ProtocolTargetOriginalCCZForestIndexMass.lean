import Theorems.Lem_QSampVerif_ProtocolTargetOriginalCCZRoot
import Theorems.Lem_QSampVerif_ProtocolCCZForestFrontier
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestReportMass
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalNodeOrder

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 350000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection
open TriorthogonalCCZ TriorthogonalCCZ.CCZGlobalPreparationLayout HNTest.NativeMeasurement
open scoped Classical

noncomputable section

/-- Reindex the compiled CCZ instructions by their actual original
ledger root positions. -/
def targetOriginalCCZRootEquiv {v depth ambient lam : ℕ} {C : TargetCircuit}
    (run : NativeCCZRun v depth ambient) (hJobs : run.jobs = protocolPreparationJobs lam C) :
    TargetCCZIndex lam C ≃ Fin (cczRootJobIndices run.jobs).length :=
  (targetCCZRootIndexEquiv lam C).trans (finCongr (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs.symm))

/-- The compiled target schedule visits the actual ledger roots in
their literal increasing order. -/
theorem targetOriginalCCZSchedule_ledger {v depth ambient lam : ℕ} {C : TargetCircuit}
    (run : NativeCCZRun v depth ambient) (hJobs : run.jobs = protocolPreparationJobs lam C) :
    (targetOriginalCCZSchedule lam C).map (targetOriginalCCZRootEquiv run hJobs) =
      List.finRange (cczRootJobIndices run.jobs).length := by
  let h := congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs.symm
  change (targetOriginalCCZSchedule lam C).map (Fin.cast h ∘ targetCCZRootIndexEquiv lam C) = _
  rw [← List.map_map,targetOriginalCCZSchedule_root_order]
  have castRange {a b : ℕ} (e : a = b) : (List.finRange a).map (Fin.cast e) = List.finRange b := by
    subst b
    exact List.map_id _
  exact castRange h

/-- Folding the physical root actions follows the same root schedule as
the original Section 10 records. -/
theorem targetOriginalCCZSchedule_fold_ledger {v depth ambient lam : ℕ} {C : TargetCircuit} {α : Type*}
    (run : NativeCCZRun v depth ambient) (hJobs : run.jobs = protocolPreparationJobs lam C)
    (act : α → Fin (cczRootJobIndices run.jobs).length → α) (seed : α) :
    (targetOriginalCCZSchedule lam C).foldl (fun f i => act f (targetOriginalCCZRootEquiv run hJobs i)) seed =
      (List.finRange (cczRootJobIndices run.jobs).length).foldl act seed := by
  rw [← targetOriginalCCZSchedule_ledger run hJobs,List.foldl_map]

/-- The physical accepted root chart and the literal CCZ verifier use
the same report permutation. -/
theorem targetOriginalCCZRoot_reportPerm_eq {v depth ambient lam : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C) (run : NativeCCZRun v depth ambient)
    (hJobs : run.jobs = protocolPreparationJobs lam C) (hPerm : B.perm = flatTrapPermutation run.π) (i : TargetCCZIndex lam C) :
    run.π = PreparationTreeKind.reportPerm v (B.originalCCZRootLayout run hJobs i).π := by
  change run.π = PreparationTreeKind.reportPerm v B.perm
  rw [hPerm]
  apply Equiv.ext
  intro p
  simp only [PreparationTreeKind.reportPerm,flatTrapPermutation,Equiv.trans_apply,Equiv.symm_apply_apply]

/-- Every original controlled gadget reads the same private order from
the actual ledger and the accepted physical preparation chart. -/
theorem targetOriginalCCZRoot_orders_eq {v depth ambient lam gates reports : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C) (run : NativeCCZRun v depth ambient)
    (hJobs : run.jobs = protocolPreparationJobs lam C) (hOrders : run.orders = FourRosterReplay.secrets B.tapes)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (i : TargetCCZIndex lam C) :
    let j := targetOriginalCCZRootEquiv run hJobs i
    (fun n p g => run.orders.getD (cczUseControlJob (firstNodeJob (run.rootAt j).before n) p g) false) =
      (B.originalCCZRootLayout run hJobs i).auxNodeOriginalOrder gates reports B.keyDigits hSlots := by
  intro j
  funext n p g
  have he := (run.originalCCZReplayBlock B hJobs j).auxNodeOriginalOrder_eq_tape gates reports B.keyDigits hSlots n p g
  change (FourRosterReplay.secrets B.tapes).getD (cczUseControlJob (firstNodeJob (run.rootAt j).before n) p g) false = _ at he
  simp only [hOrders]
  exact he

/-- The analytic weights indexed by compiled target instructions use
exactly the same original raw records, pads and private order table as
the verifier's chronological report distribution. -/
theorem originalForestReportWeight_targetOrder {v depth ambient lam gates reports : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C) (run : NativeCCZRun v depth ambient)
    (hJobs : run.jobs = protocolPreparationJobs lam C) (hPerm : B.perm = flatTrapPermutation run.π)
    (hOrders : run.orders = FourRosterReplay.secrets B.tapes)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (raw : Fin (cczRootJobIndices run.jobs).length → CCZTreeNode depth → OriginalNodeRecords v) :
    let roots := Fin (cczRootJobIndices run.jobs).length
    let chart := run.originalCCZReplayBlock B hJobs
    let aux (j : roots) (n : CCZTreeNode depth) (a : CCZNodeAuxPacket) := (chart j).originalPacketPad (.inr (n,a)) B.keyDigits
    let order (j : roots) (n : CCZTreeNode depth) (i : Fin 14) (g : Fin 3) :=
      run.orders.getD (cczUseControlJob (firstNodeJob (run.rootAt j).before n) i g) false
    let leaf (j : roots) (l : Fin (14^depth)) (r : Fin 3) := (chart j).originalPacketPad (.inl (l,r)) B.keyDigits
    let e := targetOriginalCCZRootEquiv run hJobs
    run.originalForestReportWeight split tracks aux order leaf raw =
      ∏ i : TargetCCZIndex lam C, let P := B.originalCCZRootLayout run hJobs i
        ∏ n, originalTreeNodeRecordWeight split tracks (PreparationTreeKind.reportPerm v P.π)
          (aux (e i)) (P.auxNodeOriginalOrder gates reports B.keyDigits hSlots) (leaf (e i)) (raw (e i)) n (raw (e i) n) := by
  intro roots chart aux order leaf e
  let weight (j : roots) (π : Equiv.Perm (Positions v)) (orders : CCZTreeNode depth → Fin 14 → Fin 3 → Bool) :=
    ∏ n, originalTreeNodeRecordWeight split tracks π (aux j) orders (leaf j) (raw j) n (raw j n)
  change (∏ j, weight j run.π (order j)) = _
  refine (Equiv.prod_comp e (fun j => weight j run.π (order j))).symm.trans (Finset.prod_congr rfl (fun i _ => ?_))
  exact congrArg₂ (weight (e i)) (targetOriginalCCZRoot_reportPerm_eq B run hJobs hPerm i)
    (targetOriginalCCZRoot_orders_eq B run hJobs hOrders hSlots i)

end

end QSampVerif
