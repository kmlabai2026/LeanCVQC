import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterReplayKeys

set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 9750

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Classical

private abbrev offset (plans : List MBQCCopyPlan) (k : ℕ) := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2

private theorem copyAngleAt_horizontal {rows cols k row col : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal row col))
    (angles : ∀ j, mbqcOriginalCopyPublicAngle rows cols j) :
    mbqcOriginalCopyAngleAt rows cols angles k =
      cast (show mbqcOriginalCopyPublicAngle rows cols k = ZMod 8 by simp only [mbqcOriginalCopyPublicAngle,h]) (angles k) := by
  rw [mbqcOriginalCopyAngleAt.eq_1]
  split
  · rfl
  · rename_i he
    exact (he row col h).elim

/-- In the exact joint original graph chart, the horizontal message
and private accept bit are those of the same literal verifier replay. -/
theorem mbqcOriginalRosterCutAt_replay_horizontal_records {n k row col : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans)
    (cap : ℕ) (book : Fin plans.length → MBQCCopyReplay)
    (hRows : ∀ j, (book j).rows = plans[j].shape.rows) (s : RoundStep n) (raw : Qubits s.outW.length)
    (hEdge : let i := mbqcOriginalEdgeCopy plans hk
      (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[offset plans k]? = some (.horizontal row col))
    (hRaw : (book (mbqcOriginalEdgeCopy plans hk)).report row col = nativeMBQCClippedFirst cap raw) :
    let i := mbqcOriginalEdgeCopy plans hk
    let D := mbqcOriginalRosterCutAt plans S hk cap (fun j => (book j).choice.mode) s
    let v := D.keys raw (mbqcOriginalRosterReplayKeys plans k book,mbqcOriginalRosterReplayMaskAt plans S hk cap book s)
    let B := book i
    D.message v.2.1 = List.ofFn (phaseBits (B.horizontalMessage row col)) ∧
    ((D.select raw + v.2.2.1 ∈ D.accept) ↔
      (mbqcHorizontalResult (B.choice.mode row col) (B.horizontalKey row col) (B.initial row (col+1))
        (B.mask row col) (B.report row col)).2 = true) := by
  intro i D v B
  let r := offset plans k
  let rows := plans[i].shape.rows
  let cols := plans[i].shape.columns
  let a := mbqcOriginalCopyReplayKeys rows cols r B
  let mask := mbqcOriginalCopyReplayMask rows cols r B
  let C := mbqcOriginalCopyFixedRawKeyStep (rows := rows) (cols := cols) (k := r)
    (mbqcOriginalEdgeCopy_at plans hk) cap B.choice.mode s raw
  let E := mbqcOriginalRosterEdgeKeysBefore plans hk
  let live := mbqcOriginalRosterReplayKeys plans k book
  have hKey : (E live).1 = a := congrArg Prod.fst (mbqcOriginalRosterReplayKeys_before plans hk book)
  change (brickworkEdges rows cols)[r]? = some (.horizontal row col) at hEdge
  have hRec : v.2 = (C (a,mask)).2 := by
    change (C ((E live).1,mask)).2 = _
    rw [hKey]
  have hV := mbqcOriginalCopyFixedRawKeyStep_horizontal_records (rows := rows) (cols := cols) (k := r)
    (mbqcOriginalEdgeCopy_at plans hk) hEdge cap B (hRows i) s raw hRaw
  let angles := mbqcOriginalCopyAngles rows cols r 1 (v.2.1,())
  have hSelf : angles r = v.2.1 := by
    simp only [angles,mbqcOriginalCopyAngles,dif_pos (show r = r from rfl)]
    rfl
  constructor
  · change mbqcOriginalCopyPublicMessage rows cols angles r = _
    rw [mbqcOriginalCopyPublicMessage_horizontal angles hEdge,copyAngleAt_horizontal hEdge,hSelf,hRec]
    exact congrArg (fun a => List.ofFn (phaseBits a)) hV.1
  · rw [hRec]
    change (mbqcOriginalCopyProjectedRaw rows cols cap r s raw + (C (a,mask)).2.2.1 ∈ mbqcOriginalCopyAccept rows cols B.choice.mode r) ↔ _
    rw [mbqcOriginalCopyAccept_horizontal hEdge]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    have hPass : nativeMBQCOriginalHorizontalPass (B.choice.mode row col)
        (mbqcOriginalCopyHorizontalWord hEdge
          (mbqcOriginalCopyProjectedRaw rows cols cap r s raw + (C (a,mask)).2.2.1)) =
        (mbqcHorizontalResult (B.choice.mode row col) (B.horizontalKey row col) (B.initial row (col+1))
          (B.mask row col) (B.report row col)).2 := hV.2
    rw [hPass]

/-- The original native vertical dispatcher sends the empty command
and keeps its unique private decoded word. -/
theorem mbqcOriginalRosterCutAt_replay_vertical_records {n k row col : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans)
    (cap : ℕ) (book : Fin plans.length → MBQCCopyReplay) (s : RoundStep n)
    (hEdge : let i := mbqcOriginalEdgeCopy plans hk
      (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[offset plans k]? = some (.vertical row col)) :
    let D := mbqcOriginalRosterCutAt plans S hk cap (fun j => (book j).choice.mode) s
    (∀ a : D.Angle, D.message a = []) ∧ (∀ y, y ∈ D.accept) := by
  intro D
  let i := mbqcOriginalEdgeCopy plans hk
  let r := offset plans k
  let rows := plans[i].shape.rows
  let cols := plans[i].shape.columns
  change (brickworkEdges rows cols)[r]? = some (.vertical row col) at hEdge
  refine ⟨fun a => ?_,fun y => ?_⟩
  · exact mbqcOriginalCopyPublicMessage_vertical (mbqcOriginalCopyAngles rows cols r 1 (a,())) hEdge
  · change y ∈ mbqcOriginalCopyAccept rows cols (book i).choice.mode r
    rw [mbqcOriginalCopyAccept_vertical hEdge]
    exact Finset.mem_univ _

end QSampVerif
