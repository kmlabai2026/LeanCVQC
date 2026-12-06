import Theorems.Lem_QSampVerif_RSPOriginalRetainedComputationAxes
import Theorems.Lem_QSampVerif_RSPMBQCInputModeLaw
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceLoggedPrefix
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterPlainProduct
import Theorems.Lem_QSampVerif_ProtocolGroupedSourceEffect
import Theorems.Lem_QSampVerif_MBQCSourceFaultSupport

set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement NativeLabel NativeFixedTranscript
open scoped Classical

noncomputable section

/-- The literal realized log keeps the computation mode requested at
each original retained rank, after the first reply has been decoded. -/
theorem NativeMeasurement.ProtocolSourceLogRealized.computationPlain {S : QFHEScheme} {p : RSPPublicSetup}
    {cap : ℕ} {later : Str} {log : RSPAttemptLog} {w : Str × Transcript}
    (h : ProtocolSourceLogRealized S p cap later log w) (i : Fin log.retained.reverse.length) :
    (rspComputationLabel (log.retained.reverse.get i)).unpadded = (p.modes.getD i.val .computational).plain := by
  have hAxes := rspVerifierPrefixLog_retainedComputationAxis S p.security p.depth p.bits p.calibration p.defect
    p.modes (sourceFirstDecoder p.evalCode) w.1 (w.2.map fun row => row.2.take cap)
  change (∀ j : Fin (protocolSourceLogOf S p cap w.1 w.2).retained.reverse.length, ∃ c : Fin 4,
    ((protocolSourceLogOf S p cap w.1 w.2).retained.reverse.get j).axes 0 = (p.modes.getD j.val .computational).axis c) at hAxes
  rw [h.2.2] at hAxes
  obtain ⟨c,hc⟩ := hAxes i
  rw [← computationSiteLabel_record,hc]
  exact computationSiteLabel_axis_plain _ _ _

private theorem retainedRankLabel {r : ℕ} [NeZero r] (log : RSPAttemptLog) (keep : r*r ≤ log.retained.length)
    (i : Fin (r*r)) :
    rspComputationLabel (keptAtTagVertex r log keep ((rspTagVertexOrder r).symm i)) =
      log.computationLabels.getD i.val (.computational false) := by
  have h : i.val < log.retained.reverse.length := by rw [List.length_reverse]; exact i.isLt.trans_le keep
  unfold RSPAttemptLog.computationLabels keptAtTagVertex
  simp only [Equiv.apply_symm_apply]
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using h),List.getElem_map]
  rfl

/-- The literal majority-normalized graph input leaves each real and
test site's scheduled clear state in place. The copied minority layer
acts in the original rectangular source operator. -/
theorem NativeLabel.NativeSourceOrientationHistory.graphLabels_plain_at_originalCopy
    {S : QFHEScheme} {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type}
    (X : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (plans : List MBQCCopyPlan) (hFit : mbqcPlanVertices plans ≤ r*r)
    {p : RSPPublicSetup} {cap : ℕ} {later : Str} {w : Str × Transcript}
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hLog : ProtocolSourceLogRealized S p cap later (X.log.withCheckedTags r marks tags) w)
    (i : Fin plans.length) (a : Fin plans[i].shape.rows) (b : Fin plans[i].shape.columns) :
    let j := mbqcCopySourceSlot plans hFit i a b
    let x := (rspTagVertexOrder r).symm j
    let label := X.graphLabels marks tags x 0
    (computationSiteLabel label.1 label.2).unpadded = (RSPCopyShape.inputMode plans[i].shape.trapColor a.val b.val).plain := by
  intro j x label
  let log := X.log.withCheckedTags r marks tags
  have hKeep : r*r ≤ log.retained.length := by
    simpa only [log,RSPAttemptLog.withCheckedTags,List.length_reverse,List.length_mapIdx] using X.kept
  let mode := rspCopyModes (plans.map MBQCCopyPlan.shape)
  have hSlot : j.val < mode.length := by
    rw [show mode.length = mbqcPlanVertices plans from rspCopyModes_planLength plans]
    exact (mbqcCopySourceSlot plans (le_rfl : mbqcPlanVertices plans ≤ mbqcPlanVertices plans) i a b).isLt
  have hRank : j.val < log.retained.reverse.length := by rw [List.length_reverse]; exact j.isLt.trans_le hKeep
  let rank : Fin log.retained.reverse.length := ⟨j.val,hRank⟩
  have hLabel : computationSiteLabel label.1 label.2 = rspComputationLabel (log.retained.reverse.get rank) := by
    calc
      _ = X.log.computationLabels.getD j.val (.computational false) := by
        rw [← retainedRankLabel X.log X.kept j]
        simp only [label,NativeSourceOrientationHistory.graphLabels,Fin.cons_zero,computationSiteLabel_record,x]
      _ = log.computationLabels.getD j.val (.computational false) := by
        rw [show log.computationLabels = X.log.computationLabels from X.log.withCheckedTags_computation r marks tags]
      _ = _ := by
        unfold RSPAttemptLog.computationLabels
        rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hRank),List.getElem_map]
        rfl
  have hMode : p.modes.getD j.val .computational = RSPCopyShape.inputMode plans[i].shape.trapColor a.val b.val := by
    rw [hModes,rspPaddedModes,List.getD_eq_getElem?_getD,List.getElem?_append_left hSlot,← List.getD_eq_getElem?_getD]
    exact rspCopyModes_at_plan plans i a b
  rw [hLabel,hLog.computationPlain rank,hMode]

/-- The clear vector supplied at the original graph cut is the product
of the scheduled mode inputs in their exact per-copy charts and the
same carried spectator column. -/
theorem NativeLabel.NativeSourceOrientationHistory.graphPlainInput_product
    {S : QFHEScheme} {κ L n r : ℕ} [NeZero r] {I : Fin (r*r) → Type}
    (X : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (plans : List MBQCCopyPlan) (hFit : mbqcPlanVertices plans ≤ r*r)
    {p : RSPPublicSetup} {cap : ℕ} {later : Str} {w : Str × Transcript}
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hLog : ProtocolSourceLogRealized S p cap later (X.log.withCheckedTags r marks tags) w)
    {Ref : Type*} (η : Ref → ℂ) (z : MBQCOriginalRosterBasis plans Ref 0) :
    let chart := mbqcOriginalRosterInputEquiv plans Ref
    let label (j : Fin (mbqcPlanVertices plans)) := X.graphLabels marks tags (nativeSourceGraphPrefixAddresses hFit (.inl j)) 0
    let factor (i : Fin plans.length) (u : MBQCOriginalRosterCopyWords plans 0 i) :=
      ∏ v : MBQCOriginalRosterVertex plans 0 i,
        (RSPCopyShape.inputMode plans[i].shape.trapColor v.val.1.val v.val.2.val).plain (u v)
    (∏ j : Fin (mbqcPlanVertices plans), (computationSiteLabel (label j).1 (label j).2).unpadded ((chart z).1 j)) *
      η (chart z).2 = mbqcOriginalRosterClearProduct factor η z := by
  intro chart label factor
  rw [mbqcOriginalRosterInputEquiv_product_live]
  unfold mbqcOriginalRosterClearProduct
  apply congrArg (fun c => c * η z.2)
  refine Finset.prod_congr rfl (fun i _ => ?_)
  change _ = ∏ v : MBQCOriginalRosterVertex plans 0 i,
    (RSPCopyShape.inputMode plans[i].shape.trapColor v.val.1.val v.val.2.val).plain (z.1 i v)
  refine Finset.prod_congr rfl (fun v _ => ?_)
  let j := mbqcCopySourceSlot plans le_rfl i v.val.1 v.val.2
  have hAddr : nativeSourceGraphPrefixAddresses hFit (.inl j) =
      (rspTagVertexOrder r).symm (mbqcCopySourceSlot plans hFit i v.val.1 v.val.2) := by
    apply (rspTagVertexOrder r).injective
    rw [nativeSourceGraphPrefixAddresses_active,Equiv.apply_symm_apply]
    rfl
  have hPlain : (computationSiteLabel (label j).1 (label j).2).unpadded =
      (RSPCopyShape.inputMode plans[i].shape.trapColor v.val.1.val v.val.2.val).plain := by
    unfold label
    rw [hAddr]
    exact X.graphLabels_plain_at_originalCopy marks tags plans hFit hModes hLog i v.val.1 v.val.2
  exact congrFun hPlain _

end

end QSampVerif.HNTest
