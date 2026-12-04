import Theorems.Lem_QSampVerif_CCZNativeOriginalTreeReportMass
import Theorems.Lem_QSampVerif_ProtocolCCZChronologicalReportMass
import Theorems.Lem_QSampVerif_ProtocolCCZLiteralForestTable

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 10500

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)

abbrev OriginalForestReports (v depth : ℕ) (J : Type*) := J → CCZTreeNode depth → OriginalNodeRecords v

/-- The weight of an original chronological report history. It uses the
actual child outputs and all original local key banks. -/
def originalForestReportWeight
    (K : Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → CCZNodeAuxPacket → Pad (Positions v))
    (order : Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → Fin 14 → Fin 3 → Bool)
    (leaf : Fin (cczRootJobIndices R.jobs).length → Fin (14^depth) → RegisterKeys v 3)
    (raw : OriginalForestReports v depth (Fin (cczRootJobIndices R.jobs).length)) : ℝ :=
  ∏ j, ∏ node, originalTreeNodeRecordWeight split tracks R.π (K j) (order j) (leaf j) (raw j) node (raw j node)

/-- Strictness of the individual physical node paths on every original
root, with the exact earlier child results determining the next keys. -/
def OriginalForestReportsStrict
    (K : Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → CCZNodeAuxPacket → Pad (Positions v))
    (order : Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → Fin 14 → Fin 3 → Bool)
    (leaf : Fin (cczRootJobIndices R.jobs).length → Fin (14^depth) → RegisterKeys v 3)
    (raw : OriginalForestReports v depth (Fin (cczRootJobIndices R.jobs).length)) : Prop :=
  ∀ j node, (originalTreeNodeResult split tracks R.π (K j) (order j) (leaf j) (raw j) node).isSome = true

/-- The strict original report histories retain the full normalized
local weight, including all child-dependent feedback across each tree. -/
theorem originalForestReportWeight_strict_total [Fintype (OriginalNodeRecords v)] [Nonempty (OriginalNodeRecords v)]
    (K : Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → CCZNodeAuxPacket → Pad (Positions v))
    (order : Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → Fin 14 → Fin 3 → Bool)
    (leaf : Fin (cczRootJobIndices R.jobs).length → Fin (14^depth) → RegisterKeys v 3) :
    (∑ raw, if R.OriginalForestReportsStrict split tracks K order leaf raw then
      R.originalForestReportWeight split tracks K order leaf raw else 0) = 1 := by
  let w (j : Fin (cczRootJobIndices R.jobs).length) (r : CCZTreeNode depth → OriginalNodeRecords v) :=
    ∏ node, originalTreeNodeRecordWeight split tracks R.π (K j) (order j) (leaf j) r node (r node)
  have hZero (raw : OriginalForestReports v depth (Fin (cczRootJobIndices R.jobs).length))
      (h : ¬ R.OriginalForestReportsStrict split tracks K order leaf raw) :
      R.originalForestReportWeight split tracks K order leaf raw = 0 := by
    unfold OriginalForestReportsStrict at h
    push Not at h
    obtain ⟨j,node,hfail⟩ := h
    let child := originalTreeChildKeys split tracks R.π (K j) (order j) (leaf j) (raw j) node
    have hb : ¬ OriginalNodeStrictReplayAt split tracks R.π (order j node) (K j node) child node (raw j node) := by
      intro hp
      apply hfail
      rw [originalTreeNodeResult_eq]
      exact (originalNodeStrictResult_isSome ..).mpr hp
    have hLocal : originalTreeNodeRecordWeight split tracks R.π (K j) (order j) (leaf j) (raw j) node (raw j node) = 0 :=
      originalNodeRecordWeight_zero_outside split tracks R.π (order j node) (K j node) (originalNodeUseInput (K j node) child)
        (originalNodeDerivedSyndrome split tracks R.π (order j node) (K j node) child node) (fun _ _ => originalNodeDecoderKeys (K j node)) _ hb
    have hj : w j (raw j) = 0 := Finset.prod_eq_zero (Finset.mem_univ node) hLocal
    exact Finset.prod_eq_zero (Finset.mem_univ j) hj
  calc
    _ = ∑ raw, R.originalForestReportWeight split tracks K order leaf raw := by
      refine Finset.sum_congr rfl (fun raw _ => ?_)
      split
      · rfl
      · rename_i h
        exact (hZero raw h).symm
    _ = ∏ j, ∑ raw, w j raw := (Fintype.prod_sum w).symm
    _ = 1 := by simp only [w,originalTreeNodeRecordWeight_total,Finset.prod_const_one]

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
