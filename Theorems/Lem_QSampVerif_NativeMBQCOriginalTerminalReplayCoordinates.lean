import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalChart
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalReplay

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord

private abbrev Rows (plans : List MBQCCopyPlan) := Σ j : Fin plans.length, Fin plans[j].shape.rows

/-- The final graph key book is determined before any original terminal
downgrade reply. Every complete raw terminal reply can be carried through. -/
theorem mbqcOriginalTerminalReplayKey_after_graph (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (graph tail : Transcript) (hGraph : mbqcPlanEdgeRounds plans ≤ graph.length) :
    mbqcOriginalTerminalReplayKey plans keys mask V x (graph++tail) = mbqcOriginalTerminalReplayKey plans keys mask V x graph := by
  funext row
  let copies := mbqcVerifierCopies 0 0 0 plans
  have hCopy : row.1.val < copies.length := by simpa only [copies,mbqcVerifierCopies_length] using row.1.isLt
  let i : Fin copies.length := ⟨row.1.val,hCopy⟩
  let p := copies[i]
  let default : MBQCVerifierCopy := ⟨⟨0,0,0,0,0⟩,.trap false⟩
  have hAt : copies.getD row.1.val default = p := List.getD_eq_getElem _ _ hCopy
  have hRows : p.layout.rows = plans[row.1].shape.rows := by
    change copies[i].layout.rows = _
    rw [mbqcVerifierCopies_at_zero]
  have hWithin : p.layout.firstRound + (brickworkEdges p.layout.rows p.layout.columns).length ≤ mbqcPlanEdgeRounds plans := by
    simpa only [Nat.zero_add,MBQCVerifierCopy.rounds] using
      (mbqcVerifierCopies_bounded 0 plans p (List.getElem_mem i.isLt)).2
  have hEnd := hWithin.trans hGraph
  have hKey := p.layout.outputKey_take_after_edges p.choice keys mask V x (graph++tail) graph.length row.2.val
    (hRows.symm ▸ row.2.isLt) hEnd
  rw [List.take_append_length] at hKey
  unfold mbqcOriginalTerminalReplayKey
  change MBQCCopyReplay.outputKey
    ((copies.getD row.1.val default).layout.replay (copies.getD row.1.val default).choice keys mask V x (graph++tail))
    (copies.getD row.1.val default).layout.columns row.2.val =
      MBQCCopyReplay.outputKey
        ((copies.getD row.1.val default).layout.replay (copies.getD row.1.val default).choice keys mask V x graph)
        (copies.getD row.1.val default).layout.columns row.2.val
  simpa only [hAt] using hKey.symm

/-- The two binary pads in the reindexed graph book are exactly the
downgraded binary keys of the actual original replay. -/
theorem mbqcOriginalRosterTerminalPauliKeyCut_of_replay (plans : List MBQCCopyPlan)
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (book : MBQCOriginalRosterKeys plans (mbqcPlanEdgeRounds plans)) (key : Rows plans → Key)
    (hBook : mbqcOriginalRosterTerminalFlatKeys plans le_rfl hCols book = key) :
    (mbqcOriginalRosterTerminalPauliKeyCut plans le_rfl hCols book).1 =
      fun row => ((key row).1,downgradePhase (key row).1 (key row).2) := by
  change (mbqcOriginalTerminalKeyCut (Rows plans) (mbqcOriginalRosterTerminalFlatKeys plans le_rfl hCols book)).1 = _
  rw [hBook]
  rfl

end QSampVerif.HNTest.RSPMBQCSharedReplay
