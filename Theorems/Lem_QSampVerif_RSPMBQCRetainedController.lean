import Theorems.Lem_QSampVerif_RSPMBQCReplayTail
import Theorems.Lem_QSampVerif_RSPCanonicalMBQCContinuation
import Theorems.Lem_QSampVerif_NativeAdaptivePrefixCongruence

set_option autoImplicit false

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMeasurement HonestSourceEval MBQCPadWord
open scoped Matrix Classical

noncomputable section

/-- The literal front, after a fixed accepted source/Bell transcript,
has exactly the effect of the retained-only controller on the compact
bank. The equality imposes no condition on its quantum input. -/
theorem frontEffect_afterSource (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) (plans : List MBQCCopyPlan)
    (next : Transcript → Str) (accept : Transcript → Bool) (prior : Transcript)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hSetup : setup (V.view x tape prior) = p.encode) (hValid : p.Valid)
    (hPlans : ∀ q ∈ plans, q.Valid)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hNext : ∀ tail, RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape (prior ++ tail) prior.length p plans
      (next (prior ++ tail)))
    (hKept : p.modes.length ≤ (rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (prior.map fun row => row.2.take (V.msgBound x))).retained.length)
    (k : ℕ) (hTime : k ≤ mbqcPlanEdgeRounds plans+((dimensions plans).map Prod.fst).sum) :
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (prior.map fun row => row.2.take (V.msgBound x))
    let keys := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
    (∀ tail : Transcript, tail.length = k → accept (prior ++ tail) = validateCopies plans prior.length keys maskTape V x (prior ++ tail)) →
    adaptiveEffect (compactMBQCProver (dimensions plans)) next accept 0 k prior =
      adaptiveEffect (compactMBQCProver (dimensions plans)) (retainedNext plans keys maskTape V x)
        (validateCopies plans 0 keys maskTape V x) 0 k [] := by
  intro log keys hAccept
  apply adaptiveEffect_congr_prefix
  · intro tail h
    exact frontNext_afterSource S setup V x tape keyTape maskTape p plans next prior tail hCols hSetup hValid hPlans hModes
      (hNext tail) hKept (h.trans_le hTime)
  · intro tail h
    exact (hAccept tail h).trans (validateCopies_append plans keys maskTape V x prior tail)

variable {r : ℕ} [NeZero r]

private def keyLog (axes : Fin (r*r) → Fin 9 → Axis) (labels : Fin (r*r) → Qubits 9) : RSPAttemptLog :=
  rspTagLabelLog r axes (fun i => List.ofFn (labels i))

private theorem report_getD {n : ℕ} (bits : Qubits n) (i : Fin n) : (List.ofFn bits).getD i.val false = bits i := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt),List.getElem_ofFn]

/-- Replaying the original initial-key tape only needs the retained
computation axes and labels, in their chronological order. -/
theorem rspMBQCKeyList_labelLog (log : RSPAttemptLog) (hKeep : r*r ≤ log.retained.length)
    (m : ℕ) (hM : m ≤ r*r) (tape : Str) :
    rspMBQCKeyList (keyLog (RetainedContinuation.axes log hKeep) (RetainedContinuation.labels log hKeep)) m tape =
      rspMBQCKeyList log m tape := by
  let axes := RetainedContinuation.axes log hKeep
  let labels := RetainedContinuation.labels log hKeep
  let K := keyLog axes labels
  have hK : r*r ≤ K.retained.length := tagLabelLog_keep axes _
  unfold rspMBQCKeyList
  apply List.map_congr_left
  intro j hj
  have hj' : j < m := List.mem_range.mp hj
  let i : Fin (r*r) := ⟨j,hj'.trans_le hM⟩
  let v := (rspTagVertexOrder r).symm i
  have hIndex : j = (rspTagVertexOrder r v).val :=
    congrArg (fun z : Fin (r*r) => z.val) (Equiv.apply_symm_apply (rspTagVertexOrder r) i).symm
  have hLeft : (K.retained.reverse.map rspComputationLabel).getD j (.computational false) =
      rspComputationLabel (keptAtTagVertex r K hK v) := by
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map,List.length_reverse] using i.isLt.trans_le hK),List.getElem_map]
    congr 1
    unfold v keptAtTagVertex
    exact congrArg K.retained.reverse.get (Fin.ext hIndex)
  have hRight : (log.retained.reverse.map rspComputationLabel).getD j (.computational false) =
      rspComputationLabel (keptAtTagVertex r log hKeep v) := by
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map,List.length_reverse] using i.isLt.trans_le hKeep),List.getElem_map]
    congr 1
    unfold v keptAtTagVertex
    exact congrArg log.retained.reverse.get (Fin.ext hIndex)
  rw [hLeft,hRight,show keptAtTagVertex r K hK v = _ from tagLabelLog_entry axes _ v]
  simp only [rspComputationLabel,v,Equiv.apply_symm_apply,axes,labels,RetainedContinuation.axes,RetainedContinuation.labels,
    report_getD]

/-- The reference continuation uses canonical Bell ports followed by
the same native copy schedule and the retained-key controller. -/
def mbqcRetainedContinuation (plans : List MBQCCopyPlan) (hM : mbqcPlanVertices plans ≤ r*r)
    (V : ClassicalVerifier) (x keyTape maskTape : Str) : RetainedContinuation r (CanonicalMBQC.work r (dimensions plans)) :=
  CanonicalMBQC.continuation r (dimensions plans) hM
    (fun axes labels tr => retainedNext plans (rspMBQCKeyList (keyLog axes labels) (mbqcPlanVertices plans) keyTape) maskTape V x (tr.drop 1))
    (fun axes labels tr => validateCopies plans 0 (rspMBQCKeyList (keyLog axes labels) (mbqcPlanVertices plans) keyTape) maskTape V x (tr.drop 1))

private theorem rspTagReplyAccepted_labelLog (log : RSPAttemptLog) (hKeep : r*r ≤ log.retained.length) (raw : Str) :
    rspTagReplyAccepted r (keyLog (RetainedContinuation.axes log hKeep) (RetainedContinuation.labels log hKeep)) raw =
      rspTagReplyAccepted r log raw := by
  let axes := RetainedContinuation.axes log hKeep
  let labels (i : Fin (r*r)) := List.ofFn (RetainedContinuation.labels log hKeep i)
  have hPrivate (p : RSPTagVertex r × Fin 8) :
      rspTagPrivateLabel r (rspTagLabelLog r axes labels) p = rspTagPrivateLabel r log p := by
    rw [rspTagPrivateLabel_kept r _ (tagLabelLog_keep axes labels),rspTagPrivateLabel_kept r _ hKeep,tagLabelLog_entry]
    simp only [axes,labels,RetainedContinuation.axes,RetainedContinuation.labels,Equiv.symm_apply_apply,report_getD]
  change rspTagReplyAccepted r (rspTagLabelLog r axes labels) raw = _
  unfold rspTagReplyAccepted
  simp only [hPrivate]

theorem retainedNext_afterBell (plans : List MBQCCopyPlan) (hM : mbqcPlanVertices plans ≤ r*r)
    (V : ClassicalVerifier) (x keyTape maskTape : Str) (log : RSPAttemptLog) (hKeep : r*r ≤ log.retained.length)
    (raw : Str) (tail : Transcript) :
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let keys := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
    T.next axes labels (([],raw) :: tail) = retainedNext plans keys maskTape V x tail := by
  intro T axes labels keys
  change retainedNext plans (rspMBQCKeyList (keyLog axes labels) (mbqcPlanVertices plans) keyTape) maskTape V x tail = _
  rw [rspMBQCKeyList_labelLog log hKeep _ hM]

theorem retainedAccept_afterBell (plans : List MBQCCopyPlan) (hM : mbqcPlanVertices plans ≤ r*r)
    (V : ClassicalVerifier) (x keyTape maskTape : Str) (log : RSPAttemptLog) (hKeep : r*r ≤ log.retained.length)
    (raw : Str) (tail : Transcript) :
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let keys := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
    T.accept axes labels (([],raw) :: tail) =
      (rspTagReplyAccepted r log raw && validateCopies plans 0 keys maskTape V x tail) := by
  intro T axes labels keys
  change (rspTagReplyAccepted r (keyLog axes labels) raw &&
    validateCopies plans 0 (rspMBQCKeyList (keyLog axes labels) (mbqcPlanVertices plans) keyTape) maskTape V x tail) = _
  rw [rspMBQCKeyList_labelLog log hKeep _ hM,rspTagReplyAccepted_labelLog log hKeep raw]

/-- Each canonical Bell report selects the same compact retained effect
as the actual private tag check and chronological initial pads. This
equality is independent of the data density on the selected bank. -/
theorem retainedController_effect_afterBell (plans : List MBQCCopyPlan) (hM : mbqcPlanVertices plans ≤ r*r)
    (V : ClassicalVerifier) (x keyTape maskTape : Str) (log : RSPAttemptLog) (hKeep : r*r ≤ log.retained.length)
    (raw : Str) (k : ℕ) :
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    let P := compactMBQCProver (dimensions plans)
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let keys := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
    adaptiveEffect P (T.next axes labels) (T.accept axes labels) 0 k [([],raw)] =
      if rspTagReplyAccepted r log raw then adaptiveEffect P (retainedNext plans keys maskTape V x)
        (validateCopies plans 0 keys maskTape V x) 0 k [] else 0 := by
  intro T P axes labels keys
  by_cases hPass : rspTagReplyAccepted r log raw = true
  · rw [if_pos hPass]
    apply adaptiveEffect_congr_prefix
    · intro tail _
      exact retainedNext_afterBell plans hM V x keyTape maskTape log hKeep raw tail
    · intro tail _
      rw [List.singleton_append,retainedAccept_afterBell plans hM V x keyTape maskTape log hKeep raw tail,
        hPass,Bool.true_and,List.nil_append]
  · rw [if_neg hPass]
    apply adaptiveEffect_zero_of_terminal_rejection
    intro tail _
    have hFail : rspTagReplyAccepted r log raw = false := Bool.eq_false_iff.mpr hPass
    rw [List.singleton_append,retainedAccept_afterBell plans hM V x keyTape maskTape log hKeep raw tail,
      hFail,Bool.false_and]

/-- The actual placed continuation after a passing tag reads the
arbitrary physical input through the same retained effect as the
canonical Bell branch, tracing out all other wires. -/
theorem placedAfterTag_retainedEffect {n : ℕ} (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) (plans : List MBQCCopyPlan)
    (next : Transcript → Str) (accept : Transcript → Bool) (prior : Transcript)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hSetup : setup (V.view x tape prior) = p.encode) (hValid : p.Valid)
    (hPlans : ∀ q ∈ plans, q.Valid)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hNext : ∀ tail, RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape (prior ++ tail) prior.length p plans
      (next (prior ++ tail)))
    (log : RSPAttemptLog) (hLog : log = rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (prior.map fun row => row.2.take (V.msgBound x)))
    (hKept : p.modes.length ≤ log.retained.length) (hKeep : r*r ≤ log.retained.length)
    (raw : Str) (hTag : rspTagReplyAccepted r log raw = true)
    (data work : ℕ) (hM : mbqcPlanVertices plans ≤ r*r)
    (hd : data+mbqcPlanVertices plans ≤ work) (hw : work+mbqcPlanVertices plans*7 ≤ n)
    (front : List (RoundStep n)) (ψ : QState n)
    (k : ℕ) (hTime : k ≤ mbqcPlanEdgeRounds plans+((dimensions plans).map Prod.fst).sum) :
    let m := mbqcPlanVertices plans
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    let keys := rspMBQCKeyList log m keyTape
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let actual := placedMBQCSteps data work (dimensions plans) hd hw
    let E : Fin (compactMBQCProver (dimensions plans)).n ↪ Fin n := mbqcSplitPlacement m data work hd hw
    (∀ tail : Transcript, tail.length = k → accept (prior ++ tail) = validateCopies plans prior.length keys maskTape V x (prior ++ tail)) →
    runFrom (party next accept) ⟨n,front ++ (actual.1 ++ actual.2)⟩ (some [true]) front.length k prior ψ =
      (adaptiveEffect (compactMBQCProver (dimensions plans)) (T.next axes labels) (T.accept axes labels) 0 k [([],raw)] *
        referenceMarginal E (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  subst log
  intro m T keys axes labels actual E hAccept
  have hFront := frontEffect_afterSource S setup V x tape keyTape maskTape p plans next accept prior hCols
    hSetup hValid hPlans hModes hNext hKept k hTime hAccept
  have hCanonical := retainedController_effect_afterBell plans hM V x keyTape maskTape _ hKeep raw k
  simp only [hTag,if_true] at hCanonical
  have hEval := runFrom_placedMBQC_marginal_after_prefix data work (dimensions plans) hd hw front next accept k prior ψ
  exact hEval.trans (congrArg (fun effect => (effect * referenceMarginal E (Matrix.vecMulVec ψ (star ψ))).trace.re)
    (hFront.trans hCanonical.symm))

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
