import Theorems.Lem_QSampVerif_NativeSourceLowGraphRecords
import Theorems.Lem_QSampVerif_NativeSourceLowPhysicalOrientation
import Theorems.Lem_QSampVerif_NativeSourceLowRecordedPrefix

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement

/-- The private labels read by the original Bell verifier at a
pristine vertex are the labels of the actual native ideal call at
that vertex's retained attempt. The row certificate is on the complete
original response history, including all intervening attempts. -/
theorem nativeSourceOrientationLabels_of_retainedRow {S : QFHEScheme} {κ L n r : ℕ} [NeZero r]
    {I : Fin (r*r) → Type*} (x : NativeSourceOrientationHistory S κ L n r I)
    (request : ℕ → RSPAttemptRequest) (history : List NativeSourcePublicRecord) (windows : RSPKeepWindows)
    (hLen : windows.before.length = r*r)
    (hWindows : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares request) (r*r) history.length)
    (hLog : x.log = nativeSourceGroupedLog (r*r) request history)
    (marks : Finset (RSPTagVertex r)) (v : RSPTagVertex r) (hv : v ∉ marks)
    (pre : List NativeSourcePublicRecord) (row : NativeSourcePublicRecord) (hPre : pre ++ [row] <+: history)
    (hIndex : pre.length = (windows.before.get (Fin.cast hLen.symm (rspTagVertexOrder r v))).2)
    (J : NativeSourceFixedIdealCall S κ L (nativeSourceWidth n (rspTagVertexOrder r v).val))
    (hAxes : J.choice.axes = sourceRequestAxes (request pre.length)) (hLabel : J.label = row.2.2)
    (j : Fin 9) :
    let a := (rspCheckedTagAssignments r marks (rspTagPrivateLabel r x.log)).1
    x.labels marks a v j = (J.choice.axes j,J.label j) := by
  intro a
  have hKeep : r*r ≤ (nativeSourceGroupedLog (r*r) request history).retained.length := by
    rw [← hLog]
    exact x.kept
  have hRow := nativeSourceGroupedLog_keptRow_fromPrefix request history windows hLen hWindows hKeep v pre row hPre hIndex
  have hx : keptAtTagVertex r x.log x.kept v =
      ⟨pre.length,sourceRequestAxes (request pre.length),row.2.2⟩ := by
    rw [← hIndex] at hRow
    let read (l : {log : RSPAttemptLog // r*r ≤ log.retained.length}) :=
      keptAtTagVertex r l.val l.property v
    have hRead : read ⟨x.log,x.kept⟩ = read ⟨nativeSourceGroupedLog (r*r) request history,hKeep⟩ :=
      congrArg read (Subtype.ext hLog)
    exact hRead.trans hRow
  rw [x.labels_original marks v hv j,hx,hAxes,hLabel]

end QSampVerif.HNTest.NativeLabel
