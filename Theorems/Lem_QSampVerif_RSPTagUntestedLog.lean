import Theorems.Lem_QSampVerif_RSPLoggedLabelCongruence
import Theorems.Lem_QSampVerif_RSPHonestTagPlacement

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeMeasurement

/-- Replace only the private Bell tags by the untested `F` basis. The
computation sites, retained attempt positions, and test counters are unchanged. -/
def RSPAttemptLog.withUntestedTags (log : RSPAttemptLog) : RSPAttemptLog :=
  { log with retained := log.retained.map fun row =>
      { row with axes := Fin.cons (row.axes 0) (fun _ => F)
                 label := Fin.cons (row.label 0) (fun _ => false) } }

theorem RSPAttemptLog.withUntestedTags_computationLabels (log : RSPAttemptLog) :
    log.withUntestedTags.computationLabels = log.computationLabels := by
  simp only [RSPAttemptLog.withUntestedTags, RSPAttemptLog.computationLabels,
    ← List.map_reverse, List.map_map]
  rfl

theorem RSPAttemptLog.withUntestedTags_checks (log : RSPAttemptLog) (C₀ d K : ℕ) :
    rspAttemptChecks C₀ d K log.withUntestedTags = rspAttemptChecks C₀ d K log := by
  simp only [rspAttemptChecks, RSPAttemptLog.withUntestedTags, List.length_map]

theorem RSPAttemptLog.withUntestedTags_question (log : RSPAttemptLog) (r : ℕ) :
    rspVerifierTagMessage r log.withUntestedTags = rspVerifierTagMessage r log := by
  simp only [rspVerifierTagMessage, RSPAttemptLog.withUntestedTags, ← List.map_reverse, List.map_map]
  rfl

theorem RSPAttemptLog.withUntestedTags_retainedLabels (log : RSPAttemptLog) :
    log.withUntestedTags.retainedLabels = log.retainedLabels.map (fun p =>
      (Fin.cons (p.1 0) (fun _ => F), Fin.cons (p.2 0) (fun _ => false))) := by
  simp only [RSPAttemptLog.withUntestedTags, RSPAttemptLog.retainedLabels, ← List.map_reverse, List.map_map]
  rfl

private theorem RSPAttemptLog.withUntestedTags_label (log : RSPAttemptLog) (r : ℕ) [NeZero r]
    (hKeep : r*r ≤ log.retained.length) (p : RSPTagVertex r × Fin 8) :
    rspTagPrivateLabel r log.withUntestedTags p = (F,false) := by
  have hIndex : p.1.1.val*r+p.1.2.val < log.retained.reverse.length := by
    rw [← rspTagVertexOrder_index, List.length_reverse]
    exact (rspTagVertexOrder r p.1).isLt.trans_le hKeep
  simp only [rspTagPrivateLabel, RSPAttemptLog.withUntestedTags, ← List.map_reverse,
    List.getElem?_map, List.getElem?_eq_getElem hIndex, Option.map_some, Fin.cons_succ]

/-- A complete original Bell reply always passes when the retained private
records use the untested basis. No output coordinates are modified. -/
theorem RSPAttemptLog.withUntestedTags_bell (log : RSPAttemptLog) (r : ℕ) [NeZero r]
    (hKeep : r*r ≤ log.retained.length) (raw : Str) (hWidth : 8*r^2 ≤ raw.length) :
    rspTagReplyAccepted r log.withUntestedTags raw = true := by
  simp only [rspTagReplyAccepted, decide_eq_true hWidth, Bool.true_and, List.all_eq_true,
    List.mem_finRange, true_implies, RSPAttemptLog.withUntestedTags_label log r hKeep]
  intro x y i
  simp [rspTagEdgeAccepted, X, Y, Z, F, Fin.ext_iff]

end QSampVerif.HNTest
