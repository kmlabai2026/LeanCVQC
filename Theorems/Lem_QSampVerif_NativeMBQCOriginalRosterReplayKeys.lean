import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyReplayCut
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCutData
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalChart

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 9650

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Classical

/-- The actual replayed key book on the complete original mixed
roster, with all active and inactive copies at their native clocks. -/
noncomputable def mbqcOriginalRosterReplayKeys (plans : List MBQCCopyPlan) (k : ℕ)
    (replay : Fin plans.length → MBQCCopyReplay) : MBQCOriginalRosterKeys plans k :=
  fun j => mbqcOriginalCopyReplayKeys plans[j].shape.rows plans[j].shape.columns (mbqcOriginalCopyProgress plans k j) (replay j)

private theorem replayKey_progress {rows cols p q : ℕ} (h : p = q) (B : MBQCCopyReplay) :
    let V := fun s => MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take s)
    let e := Equiv.cast (congrArg V h)
    (fun z => mbqcOriginalCopyReplayKeys rows cols p B (e.symm z)) = mbqcOriginalCopyReplayKeys rows cols q B := by
  subst q
  rfl

private abbrev offset (plans : List MBQCCopyPlan) (k : ℕ) := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2

theorem mbqcOriginalRosterReplayKeys_before (plans : List MBQCCopyPlan) {k : ℕ}
    (hk : k < mbqcPlanEdgeRounds plans) (replay : Fin plans.length → MBQCCopyReplay) :
    let i := mbqcOriginalEdgeCopy plans hk
    let r := offset plans k
    let live := mbqcOriginalRosterReplayKeys plans k replay
    mbqcOriginalRosterEdgeKeysBefore plans hk live = (mbqcOriginalCopyReplayKeys plans[i].shape.rows plans[i].shape.columns r (replay i),
      fun j : {j : Fin plans.length // j ≠ i} => live j.val) := by
  intro i r live
  apply Prod.ext
  · exact replayKey_progress (mbqcOriginalCopyProgress_current plans hk).1 (replay i)
  · rfl

theorem mbqcOriginalRosterReplayKeys_after (plans : List MBQCCopyPlan) {k : ℕ}
    (hk : k < mbqcPlanEdgeRounds plans) (replay : Fin plans.length → MBQCCopyReplay) :
    let i := mbqcOriginalEdgeCopy plans hk
    let r := offset plans k
    let live := mbqcOriginalRosterReplayKeys plans k replay
    let after := mbqcOriginalRosterReplayKeys plans (k+1) replay
    mbqcOriginalRosterEdgeKeysAfter plans hk after = (mbqcOriginalCopyReplayKeys plans[i].shape.rows plans[i].shape.columns (r+1) (replay i),
      fun j : {j : Fin plans.length // j ≠ i} => live j.val) := by
  intro i r live after
  apply Prod.ext
  · exact replayKey_progress (mbqcOriginalCopyProgress_current plans hk).2 (replay i)
  · funext j
    exact replayKey_progress (mbqcOriginalCopyProgress_away plans hk j.val j.property) (replay j.val)

/-- The original physical graph cut uses the mask from the active
copy's actual verifier replay at that original local clock. -/
noncomputable def mbqcOriginalRosterReplayMaskAt {n k : ℕ} (plans : List MBQCCopyPlan) (S : Type*)
    [Fintype S] [DecidableEq S] (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (replay : Fin plans.length → MBQCCopyReplay) (s : RoundStep n) :
    (mbqcOriginalRosterCutAt plans S hk cap (fun j => (replay j).choice.mode) s).Mask :=
  let i := mbqcOriginalEdgeCopy plans hk
  mbqcOriginalCopyReplayMask plans[i].shape.rows plans[i].shape.columns (offset plans k) (replay i)

/-- The actual raw joint roster cut advances precisely the verifier's
key book. Every unaddressed original copy retains its exact key table. -/
theorem mbqcOriginalRosterCutAt_replay_keys {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (replay : Fin plans.length → MBQCCopyReplay) (hRows : ∀ j, (replay j).rows = plans[j].shape.rows)
    (s : RoundStep n) (raw : Qubits s.outW.length)
    (hReport : let i := mbqcOriginalEdgeCopy plans hk
      let r := offset plans k
      ∀ row col, (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[r]? = some (.horizontal row col) →
        (replay i).report row col = nativeMBQCClippedFirst cap raw) :
    let D := mbqcOriginalRosterCutAt plans S hk cap (fun j => (replay j).choice.mode) s
    ((D.keys raw) (mbqcOriginalRosterReplayKeys plans k replay,mbqcOriginalRosterReplayMaskAt plans S hk cap replay s)).1 =
      mbqcOriginalRosterReplayKeys plans (k+1) replay := by
  intro D
  let i := mbqcOriginalEdgeCopy plans hk
  let r := offset plans k
  let rows := plans[i].shape.rows
  let cols := plans[i].shape.columns
  let E := mbqcOriginalRosterEdgeKeysBefore plans hk
  let F := mbqcOriginalRosterEdgeKeysAfter plans hk
  let live := mbqcOriginalRosterReplayKeys plans k replay
  let after := mbqcOriginalRosterReplayKeys plans (k+1) replay
  let mask := mbqcOriginalRosterReplayMaskAt plans S hk cap replay s
  let C := mbqcOriginalCopyFixedRawKeyStep (rows := rows) (cols := cols) (k := r)
    (mbqcOriginalEdgeCopy_at plans hk) cap (replay i).choice.mode s raw
  change F.symm ((C ((E live).1,mask)).1,(E live).2) = after
  apply F.injective
  rw [Equiv.apply_symm_apply]
  rw [show E live = (mbqcOriginalCopyReplayKeys rows cols r (replay i),fun j : {j : Fin plans.length // j ≠ i} => live j.val) from
    mbqcOriginalRosterReplayKeys_before plans hk replay,
    show F after = (mbqcOriginalCopyReplayKeys rows cols (r+1) (replay i),fun j : {j : Fin plans.length // j ≠ i} => live j.val) from
      mbqcOriginalRosterReplayKeys_after plans hk replay]
  apply Prod.ext
  · exact mbqcOriginalCopyFixedRawKeyStep_replay (rows := rows) (cols := cols) (k := r)
      (mbqcOriginalEdgeCopy_at plans hk) cap (replay i) (hRows i) s raw hReport
  · rfl

private theorem replayKey_at_completed {rows cols t : ℕ} (ht : t = (brickworkEdges rows cols).length)
    (B : MBQCCopyReplay) (hRows : B.rows = rows)
    (v : MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take t)) :
    mbqcOriginalCopyReplayKeys rows cols t B v = B.outputKey cols v.val.1.val := by
  subst t
  exact mbqcOriginalCopyReplayKeys_terminal B hRows v

private theorem terminalVertex_row (plans : List MBQCCopyPlan) {k : ℕ} (hk : mbqcPlanEdgeRounds plans ≤ k)
    (j : Fin plans.length) (hCol : 0 < plans[j].shape.columns) (v : MBQCOriginalRosterVertex plans k j) :
    (mbqcOriginalRosterTerminalVertex plans hk j hCol v).val = v.val.1.val := by
  let edges := brickworkEdges plans[j].shape.rows plans[j].shape.columns
  have ht : edges.take (mbqcOriginalCopyProgress plans k j) = edges := by
    rw [mbqcOriginalCopyProgress_terminal plans hk j]
    exact List.take_length
  change (((Equiv.cast (congrArg (MBQCOriginalLiveVertex plans[j].shape.rows plans[j].shape.columns) ht)) v).val.1).val = _
  exact congrArg (fun z : Fin plans[j].shape.rows × Fin plans[j].shape.columns => z.1.val)
    (mbqcOriginalLiveCast_address ht v)

/-- The carried graph key book on the original terminal chart is
exactly the verifier's replayed output key for every copy row. -/
theorem mbqcOriginalRosterReplayKeys_terminal (plans : List MBQCCopyPlan) {k : ℕ}
    (hk : mbqcPlanEdgeRounds plans ≤ k) (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (replay : Fin plans.length → MBQCCopyReplay) (hRows : ∀ j, (replay j).rows = plans[j].shape.rows) :
    (mbqcOriginalRosterTerminalFlatKeys plans hk hCols) (mbqcOriginalRosterReplayKeys plans k replay) =
      (fun row => (replay row.1).outputKey plans[row.1].shape.columns row.2.val) := by
  funext row
  rcases row with ⟨j,r⟩
  let E := mbqcOriginalRosterTerminalVertex plans hk j (hCols j)
  let v := E.symm r
  have hRow := terminalVertex_row plans hk j (hCols j) v
  change (E v).val = v.val.1.val at hRow
  rw [show E v = r from E.apply_symm_apply _] at hRow
  change mbqcOriginalCopyReplayKeys plans[j].shape.rows plans[j].shape.columns
      (mbqcOriginalCopyProgress plans k j) (replay j) v = (replay j).outputKey plans[j].shape.columns r.val
  rw [replayKey_at_completed (mbqcOriginalCopyProgress_terminal plans hk j) (replay j) (hRows j) v,← hRow]

end QSampVerif
