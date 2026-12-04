import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterReplayHistory
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalReplay
import Theorems.Lem_QSampVerif_NativeMBQCOriginalControllerStep

set_option autoImplicit false
set_option maxHeartbeats 5650000
set_option maxRecDepth 9750

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Classical

private def copyAddress (plans : List MBQCCopyPlan) (i : Fin plans.length) : Fin (dimensions plans).length :=
  ⟨i.val,by simpa only [dimensions,List.length_map] using i.isLt⟩

/-- Use the original retained verifier's replay for every copy of one
complete original graph transcript. -/
def mbqcOriginalRosterReplay (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (tr : Transcript) (i : Fin plans.length) : MBQCCopyReplay :=
  replay plans 0 keys mask V x tr (copyAddress plans i)

theorem mbqcOriginalRosterReplay_rows (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (tr : Transcript) (i : Fin plans.length) :
    (mbqcOriginalRosterReplay plans keys mask V x tr i).rows = plans[i].shape.rows := by
  change (copy plans 0 (copyAddress plans i)).layout.rows = _
  rw [copy_info]
  rfl

private theorem absolute_horizontal_clock (plans : List MBQCCopyPlan) {k : ℕ} (hk : k < mbqcPlanEdgeRounds plans)
    (row col : ℕ)
    (h : let i := mbqcOriginalEdgeCopy plans hk
      let off := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
      (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[off]? = some (.horizontal row col)) :
    let i := mbqcOriginalEdgeCopy plans hk
    let C := copy plans 0 (copyAddress plans i)
    C.layout.firstRound + brickworkHorizontalRound C.layout.rows row col = k := by
  intro i C
  let sizes := mbqcOriginalEdgeSizes plans
  let off := (mbqcCopyAtRound sizes k).2
  change (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[off]? = some (.horizontal row col) at h
  have hGrid := brickworkEdges_inGrid _ _ (List.mem_iff_getElem?.mpr ⟨_,h⟩)
  have hRio := brickworkHorizontalRound_of_index hGrid.1 hGrid.2.2.2 h
  change off = brickworkHorizontalRound plans[i].shape.rows row col at hRio
  have hPfx := mbqcCopyAtRound_prefix_le sizes k
  have hOffset := mbqcCopyAtRound_offset sizes k
  have hFirst : C.layout.firstRound = (sizes.take i.val).sum := by
    change (copy plans 0 (copyAddress plans i)).layout.firstRound = _
    rw [copy_first,Nat.zero_add]
    simp only [copyAddress,sizes,mbqcPlanEdgeRounds,mbqcOriginalEdgeSizes,List.map_take]
  have hRows : C.layout.rows = plans[i].shape.rows := by
    change (copy plans 0 (copyAddress plans i)).layout.rows = _
    rw [copy_info]
    rfl
  rw [hFirst,hRows,← hRio]
  change (sizes.take (mbqcCopyAtRound sizes k).1).sum + (mbqcCopyAtRound sizes k).2 = k
  omega

/-- The actual read of a complete native raw reply at a horizontal
graph cut decodes exactly the replay bit used by the roster book. -/
theorem mbqcOriginalRosterReplay_report {width k : ℕ} (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (tr : Transcript) (hk : k < mbqcPlanEdgeRounds plans)
    (row col : ℕ) (msg : Str) (raw : Qubits width) (hRecord : tr[k]? = some (msg,List.ofFn raw))
    (h : let i := mbqcOriginalEdgeCopy plans hk
      let off := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
      (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[off]? = some (.horizontal row col)) :
    (mbqcOriginalRosterReplay plans keys mask V x tr (mbqcOriginalEdgeCopy plans hk)).report row col =
      nativeMBQCClippedFirst (V.msgBound x) raw := by
  let C := copy plans 0 (copyAddress plans (mbqcOriginalEdgeCopy plans hk))
  have hAt := absolute_horizontal_clock plans hk row col h
  change (((tr.getD (C.layout.firstRound+brickworkHorizontalRound C.layout.rows row col) ([],[])).2.take (V.msgBound x)).getD 0 false) = _
  have hPair : tr.getD k ([],[]) = (msg,List.ofFn raw) := by
    rw [List.getD_eq_getElem?_getD,hRecord]
    rfl
  rw [hAt,hPair]
  rfl

/-- At every native horizontal cut the retained controller on the
prefix sends the phase computed by the corresponding original copy. -/
theorem mbqcOriginalRosterReplay_horizontal_send {k : ℕ} (plans : List MBQCCopyPlan) (keys : List Key)
    (mask : Str) (V : ClassicalVerifier) (x : Str) (tr : Transcript)
    (hk : k < mbqcPlanEdgeRounds plans) (hTime : k ≤ tr.length) (row col : ℕ)
    (hEdge : let i := mbqcOriginalEdgeCopy plans hk
      let off := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
      (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[off]? = some (.horizontal row col)) :
    let B := mbqcOriginalRosterReplay plans keys mask V x tr (mbqcOriginalEdgeCopy plans hk)
    retainedNext plans keys mask V x (tr.take k) = List.ofFn (phaseBits (B.horizontalMessage row col)) := by
  intro B
  let j := mbqcOriginalEdgeCopy plans hk
  let i := copyAddress plans j
  let C := copy plans 0 i
  let off := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
  have hLen : (tr.take k).length = k := by rw [List.length_take,Nat.min_eq_left hTime]
  have hV : (mbqcVerifierCopies 0 0 0 plans).map MBQCVerifierCopy.rounds = mbqcOriginalEdgeSizes plans :=
    mbqcVerifierCopies_orderedRounds 0 0 0 plans
  have hSlot : mbqcCopyAtRound ((mbqcVerifierCopies 0 0 0 plans).map MBQCVerifierCopy.rounds) (tr.take k).length =
      (i.val,off) := by
    rw [hV,hLen]
    exact (Prod.eta _).symm
  have hAt : (brickworkEdges C.layout.rows C.layout.columns)[off]? = some (.horizontal row col) := by
    change (brickworkEdges (copy plans 0 i).layout.rows (copy plans 0 i).layout.columns)[off]? = _
    rw [copy_info]
    exact hEdge
  have h := retainedNext_horizontal_at plans keys mask V x (tr.take k) row col (by rwa [hLen]) i off hSlot hAt
  have hGrid := brickworkEdges_inGrid _ _ (List.mem_iff_getElem?.mpr ⟨_,hAt⟩)
  have hClock : C.layout.firstRound + brickworkHorizontalRound C.layout.rows row col = k :=
    absolute_horizontal_clock plans hk row col hEdge
  have hAngle := C.layout.horizontalMessage_take_round C.choice keys mask V x tr row col hGrid.1
  change (C.layout.replay C.choice keys mask V x (tr.take (C.layout.firstRound + brickworkHorizontalRound C.layout.rows row col))).horizontalMessage row col =
    B.horizontalMessage row col at hAngle
  rw [hClock] at hAngle
  exact h.trans (congrArg (fun a => List.ofFn (phaseBits a)) hAngle)

/-- The retained verifier's native vertical command is independent
of the private tape and sends the empty string at its exact clock. -/
theorem mbqcOriginalRosterReplay_vertical_send {k : ℕ} (plans : List MBQCCopyPlan) (keys : List Key)
    (mask : Str) (V : ClassicalVerifier) (x : Str) (tr : Transcript)
    (hk : k < mbqcPlanEdgeRounds plans) (hTime : k ≤ tr.length) (row col : ℕ)
    (hEdge : let i := mbqcOriginalEdgeCopy plans hk
      let off := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
      (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[off]? = some (.vertical row col)) :
    retainedNext plans keys mask V x (tr.take k) = [] := by
  let j := mbqcOriginalEdgeCopy plans hk
  let i := copyAddress plans j
  let C := copy plans 0 i
  let copies := mbqcVerifierCopies 0 0 0 plans
  let off := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
  have hLen : (tr.take k).length = k := by rw [List.length_take,Nat.min_eq_left hTime]
  have hV : copies.map MBQCVerifierCopy.rounds = mbqcOriginalEdgeSizes plans :=
    mbqcVerifierCopies_orderedRounds 0 0 0 plans
  have hSlot : mbqcCopyAtRound (copies.map MBQCVerifierCopy.rounds) (tr.take k).length = (i.val,off) := by
    rw [hV,hLen]
    exact (Prod.eta _).symm
  have hi : i.val < copies.length := by
    simpa only [copies,mbqcVerifierCopies_length,i,copyAddress] using j.isLt
  have hCopy (fallback : MBQCVerifierCopy) : copies.getD i.val fallback = C :=
    List.getD_eq_getElem _ _ hi
  have hAt : (brickworkEdges C.layout.rows C.layout.columns)[off]? = some (.vertical row col) := by
    change (brickworkEdges (copy plans 0 i).layout.rows (copy plans 0 i).layout.columns)[off]? = _
    rw [copy_info]
    exact hEdge
  have hEdgeClock : (tr.take k).length < mbqcPlanEdgeRounds plans := by rwa [hLen]
  let clock := mbqcCopyAtRound (copies.map MBQCVerifierCopy.rounds) (tr.take k).length
  let selected := copies.getD clock.1 ⟨⟨0,0,0,0,0⟩,.trap false⟩
  have hClock : clock = (i.val,off) := hSlot
  have hSelected : selected = C := by
    unfold selected
    rw [hClock,hCopy]
  unfold retainedNext
  rw [if_pos hEdgeClock]
  change (selected.layout.replay selected.choice keys mask V x (tr.take k)).edgeMessage
    ((brickworkEdges selected.layout.rows selected.layout.columns).getD clock.2 (.vertical 0 0)) = []
  rw [hSelected,hClock,List.getD_eq_getElem?_getD,hAt]
  rfl

/-- The final graph pad book in the original retained row chart is
the actual long key book driving all the verifier's terminal phases. -/
theorem mbqcOriginalRosterReplay_terminal_book (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (tr : Transcript)
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns) :
    (mbqcOriginalRosterTerminalFlatKeys plans le_rfl hCols)
      (mbqcOriginalRosterReplayKeys plans (mbqcPlanEdgeRounds plans) (mbqcOriginalRosterReplay plans keys mask V x tr)) =
      mbqcOriginalTerminalReplayKey plans keys mask V x tr := by
  rw [mbqcOriginalRosterReplayKeys_terminal plans le_rfl hCols _ (mbqcOriginalRosterReplay_rows plans keys mask V x tr)]
  funext row
  rcases row with ⟨j,r⟩
  let i := copyAddress plans j
  let copies := mbqcVerifierCopies 0 0 0 plans
  have hFit : j.val < copies.length := by simpa only [copies,mbqcVerifierCopies_length] using j.isLt
  let default : MBQCVerifierCopy := ⟨⟨0,0,0,0,0⟩,.trap false⟩
  have hCopy : copies.getD j.val default = copy plans 0 i := List.getD_eq_getElem _ _ hFit
  have hColsT : (copy plans 0 i).layout.columns = plans[j].shape.columns := by
    rw [copy_info]
    rfl
  change ((copy plans 0 i).layout.replay (copy plans 0 i).choice keys mask V x tr).outputKey plans[j].shape.columns r.val =
    ((copies.getD j.val default).layout.replay (copies.getD j.val default).choice keys mask V x tr).outputKey
      (copies.getD j.val default).layout.columns r.val
  rw [hCopy,hColsT]

end QSampVerif.HNTest.RSPMBQCSharedReplay
