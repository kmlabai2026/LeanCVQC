import Theorems.Lem_QSampVerif_NativeMBQCOriginalControllerStep
import Theorems.Lem_QSampVerif_NativeMBQCOriginalKeyCut
import Theorems.Lem_QSampVerif_NativeMBQCOriginalEdgeOrder
import Theorems.Lem_QSampVerif_NativeMBQCOriginalFixedRawKeys
import Theorems.Lem_QSampVerif_NativeMBQCOriginalFixedRawVertical

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord MBQCCopyReplay
open scoped Classical

private abbrev Vertex (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)

private def matchedEdge (B : MBQCCopyReplay) (row col : ℕ) : Option BrickworkEdge :=
  (verticalMate B.rows row col).map fun mate => .vertical (min row mate) col

/-- The original verifier's long pad at any vertex still live at a
graph cut. It uses the entering key after its own incoming report,
and the post-CZ key after its own matched vertical turn. -/
noncomputable def mbqcOriginalCopyReplayKeys (rows cols k : ℕ) (B : MBQCCopyReplay) :
    Vertex rows cols k → Key :=
  fun v =>
    let row := v.val.1.val
    let col := v.val.2.val
    let done := (brickworkEdges rows cols).take k
    if (matchedEdge B row col).any (fun e => decide (e ∈ done)) then B.horizontalKey row col
    else if col = 0 ∨ .horizontal row (col-1) ∈ done then B.enteringKey row col
    else B.initial row col

theorem mbqcOriginalCopyReplayKeys_initial (rows cols : ℕ) (B : MBQCCopyReplay) (v : Vertex rows cols 0) :
    mbqcOriginalCopyReplayKeys rows cols 0 B v = B.initial v.val.1.val v.val.2.val := by
  cases h : matchedEdge B v.val.1.val v.val.2.val <;>
    by_cases hc : v.val.2.val = 0 <;>
    simp [mbqcOriginalCopyReplayKeys,h,hc,MBQCCopyReplay.enteringKey]

private theorem vertical_in_edges {rows cols row col : ℕ}
    (hr : row+1 < rows) (hc : col < cols) (hV : brickworkVertical row col = true) :
    BrickworkEdge.vertical row col ∈ brickworkEdges rows cols := by
  apply List.mem_flatMap.mpr
  refine ⟨col,List.mem_range.mpr hc,?_⟩
  rw [brickworkColumnEdges,List.mem_append]
  apply Or.inl
  apply List.mem_map.mpr
  exact ⟨row,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),hV⟩,rfl⟩

private theorem matchedEdge_in_edges {rows cols : ℕ} (B : MBQCCopyReplay) (hRows : B.rows = rows)
    {row col : ℕ} (hr : row < rows) (hc : col < cols) (e : BrickworkEdge)
    (h : matchedEdge B row col = some e) : e ∈ brickworkEdges rows cols := by
  unfold matchedEdge at h
  rw [hRows] at h
  by_cases hUpper : row+1 < rows ∧ brickworkVertical row col = true
  · rw [verticalMate_upper hUpper.1 hUpper.2,Option.map_some,Option.some.injEq,Nat.min_eq_left (Nat.le_succ _)] at h
    rw [← h]
    exact vertical_in_edges hUpper.1 hc hUpper.2
  · have hUp : (decide (row+1 < rows) && brickworkVertical row col) = false := by
      apply Bool.eq_false_of_not_eq_true
      intro hv
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hv
      exact hUpper hv
    by_cases hLower : 0 < row ∧ brickworkVertical (row-1) col = true
    · simp only [verticalMate,hUp,Bool.false_eq_true,if_false,hLower.1,hLower.2,decide_true,Bool.true_and,if_true,
        Option.map_some,Option.some.injEq,Nat.min_eq_right (Nat.sub_le _ _)] at h
      rw [← h]
      exact vertical_in_edges (by omega) hc hLower.2
    · have hLo : (decide (0 < row) && brickworkVertical (row-1) col) = false := by
        apply Bool.eq_false_of_not_eq_true
        intro hv
        simp only [Bool.and_eq_true,decide_eq_true_eq] at hv
        exact hLower hv
      simp [verticalMate,hUp,hLo] at h

/-- On the original retained terminal chart the graph's running pad
book becomes exactly the verifier's completed output key. -/
theorem mbqcOriginalCopyReplayKeys_terminal {rows cols : ℕ} (B : MBQCCopyReplay) (hRows : B.rows = rows)
    (v : Vertex rows cols (brickworkEdges rows cols).length) :
    mbqcOriginalCopyReplayKeys rows cols (brickworkEdges rows cols).length B v = B.outputKey cols v.val.1.val := by
  let row := v.val.1.val
  let col := v.val.2.val
  have hCol : col = cols-1 := by
    have hNo : ¬ col+1 < cols := by
      intro h
      have hv : BrickworkEdge.horizontal row col ∉ (brickworkEdges rows cols).take (brickworkEdges rows cols).length := v.property
      rw [List.take_length] at hv
      exact hv (List.mem_iff_getElem?.mpr ⟨_,brickworkHorizontalRound_getElem? v.val.1.isLt h⟩)
    have hBound := v.val.2.isLt
    change col < cols at hBound
    omega
  unfold mbqcOriginalCopyReplayKeys
  simp only [List.take_length]
  cases h : matchedEdge B row col with
  | some e =>
    have hMem := matchedEdge_in_edges B hRows v.val.1.isLt v.val.2.isLt e h
    simp only [Option.any_some,hMem,decide_true,if_true,MBQCCopyReplay.outputKey,← hCol]
    rfl
  | none =>
    have hMate : verticalMate B.rows row col = none := by
      unfold matchedEdge at h
      cases ht : verticalMate B.rows row col
      · rfl
      · simp [ht] at h
    have hEnter : col = 0 ∨ BrickworkEdge.horizontal row (col-1) ∈ brickworkEdges rows cols := by
      by_cases hz : col = 0
      · exact Or.inl hz
      · refine Or.inr (List.mem_iff_getElem?.mpr ⟨_,brickworkHorizontalRound_getElem? v.val.1.isLt ?_⟩)
        have hc := v.val.2.isLt
        change col < cols at hc
        omega
    simp only [Option.any_none,Bool.false_eq_true,if_false]
    change (if col = 0 ∨ BrickworkEdge.horizontal row (col-1) ∈ brickworkEdges rows cols then
      B.enteringKey row col else B.initial row col) = B.outputKey cols row
    rw [if_pos hEnter,MBQCCopyReplay.outputKey,← hCol,MBQCCopyReplay.horizontalKey,hMate]

private theorem entered_before_column {rows cols k row col : ℕ} {current : BrickworkEdge}
    (hCur : (brickworkEdges rows cols)[k]? = some current) (hr : row < rows) (hc : col < cols)
    (hPhase : 2*col ≤ brickworkEdgeOrder current) :
    col = 0 ∨ BrickworkEdge.horizontal row (col-1) ∈ (brickworkEdges rows cols).take k := by
  by_cases hz : col = 0
  · exact Or.inl hz
  · have hOld : BrickworkEdge.horizontal row (col-1) ∈ brickworkEdges rows cols :=
      List.mem_iff_getElem?.mpr ⟨_,brickworkHorizontalRound_getElem? hr (by omega)⟩
    exact Or.inr (brickworkEdge_mem_take_of_order_lt hCur hOld (by
      change 2*(col-1)+1 < brickworkEdgeOrder current
      omega))

private theorem matchedEdge_order {B : MBQCCopyReplay} {r c : ℕ} {e : BrickworkEdge}
    (h : matchedEdge B r c = some e) : brickworkEdgeOrder e = 2*c := by
  unfold matchedEdge at h
  cases he : verticalMate B.rows r c with
  | none => simp [he] at h
  | some mate =>
    simp only [he,Option.map_some,Option.some.injEq] at h
    rw [← h]
    rfl

/-- Every original live vertex measured in this column uses its
completed vertical-matching key before an outgoing horizontal reply. -/
theorem mbqcOriginalCopyReplayKeys_horizontal_current {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (B : MBQCCopyReplay) (hRows : B.rows = rows) (v : Vertex rows cols k) (hCol : v.val.2.val = c) :
    mbqcOriginalCopyReplayKeys rows cols k B v = B.horizontalKey v.val.1.val c := by
  have hi : v.val.1.val < rows := v.val.1.isLt
  have hc : c < cols := hCol ▸ v.val.2.isLt
  cases hm : matchedEdge B v.val.1.val c with
  | none =>
    have hMate : verticalMate B.rows v.val.1.val c = none := by
      unfold matchedEdge at hm
      cases ht : verticalMate B.rows v.val.1.val c
      · rfl
      · simp [ht] at hm
    have hE := entered_before_column h hi hc (by simp [brickworkEdgeOrder])
    simp only [mbqcOriginalCopyReplayKeys,hCol,hm,Option.any_none,
      Bool.false_eq_true,if_false,hE,if_true,MBQCCopyReplay.horizontalKey,hMate]
  | some e =>
    have he := matchedEdge_in_edges B hRows hi hc e hm
    have he' := matchedEdge_order hm
    have hPrev := brickworkEdge_mem_take_of_order_lt h he (by
      rw [he']
      change 2*c < 2*c+1
      omega)
    simp only [mbqcOriginalCopyReplayKeys,hCol,hm,Option.any_some,hPrev,decide_true,if_true]

/-- The literal successor of the pending horizontal step still uses
its fresh original source pad. -/
theorem mbqcOriginalCopyReplayKeys_horizontal_successor {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (B : MBQCCopyReplay) (v : Vertex rows cols k) (hRow : v.val.1.val = r) (hCol : v.val.2.val = c+1) :
    mbqcOriginalCopyReplayKeys rows cols k B v = B.initial r (c+1) := by
  have hNever : ¬ (c+1 = 0 ∨ BrickworkEdge.horizontal r (c+1-1) ∈ (brickworkEdges rows cols).take k) := by
    rw [Nat.add_sub_cancel]
    exact fun hBad => hBad.elim (by omega) (brickworkEdge_current_not_mem_take h)
  cases hm : matchedEdge B r (c+1) with
  | none =>
    simp only [mbqcOriginalCopyReplayKeys,hRow,hCol,hm,Option.any_none,Bool.false_eq_true,if_false,hNever]
  | some e =>
    have he := matchedEdge_order hm
    have hLater := brickworkEdge_not_mem_take_of_order_gt h (later := e) (by
      rw [he]
      change 2*c+1 < 2*(c+1)
      omega)
    simp only [mbqcOriginalCopyReplayKeys,hRow,hCol,hm,Option.any_some,hLater,decide_false,
      Bool.false_eq_true,if_false,hNever]

private theorem replayKey_eq_of_flags {a b : Bool} {p q : Prop} [Decidable p] [Decidable q] (x y z : Key)
    (hA : a = b) (hP : p ↔ q) :
    (if a then x else if p then y else z) = (if b then x else if q then y else z) := by
  rw [hA]
  by_cases hp : p
  · simp only [hp,hP.mp hp,if_true]
  · have hq : ¬ q := fun h => hp (hP.mpr h)
    simp only [hp,hq,if_false]

/-- Beyond the measured vertex, only the original right endpoint has
a new replayed pad after the native horizontal command. -/
theorem mbqcOriginalCopyReplayKeys_horizontal_away {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (B : MBQCCopyReplay)
    (v : Vertex rows cols (k+1)) (hOff : v ≠ mbqcOriginalHorizontalRight h) :
    mbqcOriginalCopyReplayKeys rows cols (k+1) B v =
      mbqcOriginalHorizontalSurvivorKeys h (mbqcOriginalCopyReplayKeys rows cols k B) v := by
  have hAddr := mbqcOriginalHorizontalSurvivors_address h v
  have hPrefix : (brickworkEdges rows cols).take (k+1) = (brickworkEdges rows cols).take k ++ [.horizontal r c] := by
    obtain ⟨hk,hAt⟩ := List.getElem?_eq_some_iff.mp h
    rw [List.take_succ_eq_append_getElem hk,hAt]
  simp only [mbqcOriginalHorizontalSurvivorKeys,mbqcOriginalCopyReplayKeys,hAddr,hPrefix]
  let i := v.val.1.val
  let j := v.val.2.val
  have hIncoming : (j = 0 ∨ BrickworkEdge.horizontal i (j-1) ∈
      (brickworkEdges rows cols).take k ++ [.horizontal r c]) ↔
    (j = 0 ∨ BrickworkEdge.horizontal i (j-1) ∈ (brickworkEdges rows cols).take k) := by
    by_cases hj : j = 0
    · simp [hj]
    · have he : BrickworkEdge.horizontal i (j-1) ≠ .horizontal r c := by
        intro he
        injection he with hr hc
        apply hOff
        apply Subtype.ext
        apply Prod.ext
        · exact Fin.ext hr
        · apply Fin.ext
          change j = c+1
          omega
      simp [hj,List.mem_append,he]
  have hVertical : (matchedEdge B i j).any
      (fun e => decide (e ∈ (brickworkEdges rows cols).take k ++ [.horizontal r c])) =
      (matchedEdge B i j).any (fun e => decide (e ∈ (brickworkEdges rows cols).take k)) := by
    cases hm : matchedEdge B i j with
    | none => rfl
    | some e =>
      have he : e ≠ .horizontal r c := by
        intro he
        have hPhase := matchedEdge_order hm
        rw [he,brickworkEdgeOrder] at hPhase
        omega
      simp [List.mem_append,he]
  exact replayKey_eq_of_flags _ _ _ hVertical hIncoming

/-- The original fixed-raw horizontal key cut produces exactly the
running verifier key table, including the updated right endpoint. -/
theorem mbqcOriginalCopyReplayKeys_horizontal_next {rows cols k r c cap width : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (B : MBQCCopyReplay) (hRows : B.rows = rows) (raw : Qubits width)
    (hRaw : B.report r c = nativeMBQCClippedFirst cap raw) :
    (mbqcOriginalHorizontalFixedRawKeyCut h (B.choice.mode r c) (nativeMBQCClippedFirst cap raw)
      (mbqcOriginalCopyReplayKeys rows cols k B,B.mask r c)).1 = mbqcOriginalCopyReplayKeys rows cols (k+1) B := by
  let mode := B.choice.mode r c
  let old := mbqcOriginalCopyReplayKeys rows cols k B
  let b := nativeMBQCClippedFirst cap raw
  let e := mbqcOriginalHorizontalFixedRawKeyCut h mode b
  let t := e (old,B.mask r c)
  let j := mbqcOriginalHorizontalRight h
  let l := mbqcOriginalHorizontalLeft h
  let r0 := (mbqcOriginalHorizontalSurvivors h j).val
  have hLeft : old l = B.horizontalKey r c :=
    mbqcOriginalCopyReplayKeys_horizontal_current h B hRows l rfl
  have hAddr := mbqcOriginalHorizontalSurvivors_address h j
  change r0.val = j.val at hAddr
  have hRow : r0.val.1.val = r := congrArg (fun v : Fin rows × Fin cols => v.1.val) hAddr
  have hCol : r0.val.2.val = c+1 := congrArg (fun v : Fin rows × Fin cols => v.2.val) hAddr
  have hRight : old r0 = B.initial r (c+1) := mbqcOriginalCopyReplayKeys_horizontal_successor h B r0 hRow hCol
  have hPrefix : (brickworkEdges rows cols).take (k+1) = (brickworkEdges rows cols).take k ++ [.horizontal r c] := by
    obtain ⟨hk,hAt⟩ := List.getElem?_eq_some_iff.mp h
    rw [List.take_succ_eq_append_getElem hk,hAt]
  have hNext : mbqcOriginalCopyReplayKeys rows cols (k+1) B j = B.enteringKey r (c+1) := by
    have hIncoming : c+1 = 0 ∨ .horizontal r (c+1-1) ∈ (brickworkEdges rows cols).take (k+1) := by
      exact Or.inr (by rw [Nat.add_sub_cancel,hPrefix]; exact List.mem_append_right _ List.mem_cons_self)
    have hVertical : (matchedEdge B r (c+1)).any (fun e => decide (e ∈ (brickworkEdges rows cols).take (k+1))) = false := by
      cases hm : matchedEdge B r (c+1) with
      | none => rfl
      | some f =>
        have he := matchedEdge_order hm
        have hLater := brickworkEdge_not_mem_take_of_order_gt h (later := f) (by
          rw [he]
          change 2*c+1 < 2*(c+1)
          omega)
        have hNe : f ≠ .horizontal r c := by
          intro hF
          rw [hF,brickworkEdgeOrder] at he
          omega
        simp [hPrefix,List.mem_append,hLater,hNe]
    change (if (matchedEdge B r (c+1)).any (fun e => decide (e ∈ (brickworkEdges rows cols).take (k+1))) then
      B.horizontalKey r (c+1) else if c+1 = 0 ∨ .horizontal r (c+1-1) ∈ (brickworkEdges rows cols).take (k+1) then
        B.enteringKey r (c+1) else B.initial r (c+1)) = B.enteringKey r (c+1)
    simp only [hVertical,Bool.false_eq_true,if_false,hIncoming,if_true]
  funext v
  by_cases he : v = j
  · subst v
    rw [hNext]
    let b0 := nativeMBQCClippedFirst cap raw
    let f := mbqcOriginalHorizontalKeyCut h mode
    let data := f (old,B.mask r c,b0)
    have hh := (mbqcOriginalHorizontalKeyCut_replay h mode data.1 data.2.1 data.2.2.1 data.2.2.2).2.2
    change mbqcHorizontalResult mode ((f.symm data).1 l) ((f.symm data).1 r0) (f.symm data).2.1 (f.symm data).2.2 = _ at hh
    rw [f.symm_apply_apply] at hh
    change mbqcHorizontalResult mode (old l) (old r0) (B.mask r c) b0 = _ at hh
    rw [hLeft,hRight,← show B.report r c = b0 from hRaw] at hh
    rw [MBQCCopyReplay.enteringKey_horizontal]
    exact (congrArg Prod.fst hh).symm
  · exact (mbqcOriginalHorizontalFixedRawKeyCut_away h (B.choice.mode r c) (nativeMBQCClippedFirst cap raw)
      (mbqcOriginalCopyReplayKeys rows cols k B) (B.mask r c) ⟨v,he⟩).trans
      (mbqcOriginalCopyReplayKeys_horizontal_away h B v he).symm

private theorem matchedEdge_endpoints {B : MBQCCopyReplay} {row col r c : ℕ}
    (h : matchedEdge B row col = some (.vertical r c)) :
    col = c ∧ (row = r ∨ row = r+1) := by
  unfold matchedEdge verticalMate at h
  split at h
  · simp only [Option.map_some,Option.some.injEq,BrickworkEdge.vertical.injEq,Nat.min_eq_left (Nat.le_succ _)] at h
    exact ⟨h.2,Or.inl h.1⟩
  · split at h
    · rename_i hPos
      simp only [Option.map_some,Option.some.injEq,BrickworkEdge.vertical.injEq,Nat.min_eq_right (Nat.sub_le _ _)] at h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hPos
      exact ⟨h.2,Or.inr (by omega)⟩
    · cases h

private theorem scheduled_vertical_condition {rows cols r c : ℕ} (h : BrickworkEdge.vertical r c ∈ brickworkEdges rows cols) :
    brickworkVertical r c = true := by
  obtain ⟨col,_,he⟩ := List.mem_flatMap.mp h
  rw [brickworkColumnEdges,List.mem_append] at he
  rcases he with hv | hh
  · obtain ⟨row,hRow,hEdge⟩ := List.mem_map.mp hv
    injection hEdge with hR hC
    subst row
    subst col
    exact (List.mem_filter.mp hRow).2
  · split at hh
    · obtain ⟨_,_,he⟩ := List.mem_map.mp hh
      cases he
    · cases hh

private theorem before_matched_vertical {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (B : MBQCCopyReplay) (v : Vertex rows cols k)
    (hCol : v.val.2.val = c) (hMate : matchedEdge B v.val.1.val c = some (.vertical r c)) :
    mbqcOriginalCopyReplayKeys rows cols k B v = B.enteringKey v.val.1.val c := by
  have hc : c < cols := hCol ▸ v.val.2.isLt
  have hE := entered_before_column h v.val.1.isLt hc (by simp [brickworkEdgeOrder])
  have hNot := brickworkEdge_current_not_mem_take h
  simp only [mbqcOriginalCopyReplayKeys,hCol,hMate,Option.any_some,hNot,decide_false,Bool.false_eq_true,if_false,hE,if_true]

/-- The original full live-pad replay performs exactly the native
vertical pair update and leaves every other graph vertex unchanged. -/
theorem mbqcOriginalCopyReplayKeys_vertical_next {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c))
    (B : MBQCCopyReplay) (hRows : B.rows = rows) :
    mbqcOriginalVerticalKeyCut h (mbqcOriginalCopyReplayKeys rows cols k B) =
      mbqcOriginalCopyReplayKeys rows cols (k+1) B := by
  let top := mbqcOriginalVerticalEndpoints h 0
  let bottom := mbqcOriginalVerticalEndpoints h 1
  let old := mbqcOriginalCopyReplayKeys rows cols k B
  let new := mbqcOriginalVerticalUpdatedKeys h old
  let e := mbqcOriginalVerticalRetain h
  let done := (brickworkEdges rows cols).take k
  have hMem : BrickworkEdge.vertical r c ∈ brickworkEdges rows cols := List.mem_iff_getElem?.mpr ⟨k,h⟩
  have hAllowed := scheduled_vertical_condition hMem
  have hRow : r+1 < B.rows := hRows.symm ▸ (brickworkEdges_inGrid rows cols hMem).2.2.1
  have hMateTop : matchedEdge B r c = some (.vertical r c) := by
    simp only [matchedEdge,verticalMate_upper hRow hAllowed,Option.map_some,Nat.min_eq_left (Nat.le_succ _)]
  have hMateBottom : matchedEdge B (r+1) c = some (.vertical r c) := by
    simp only [matchedEdge,verticalMate_lower (rows := B.rows) hAllowed,Option.map_some,Nat.min_eq_right (Nat.le_succ _)]
  have hTop : old top = B.enteringKey r c := before_matched_vertical h B top rfl hMateTop
  have hBottom : old bottom = B.enteringKey (r+1) c := before_matched_vertical h B bottom rfl hMateBottom
  have hPair : (new top,new bottom) = (B.horizontalKey r c,B.horizontalKey (r+1) c) := by
    rw [mbqcOriginalVerticalUpdatedKeys_pair h old,hTop,hBottom,B.horizontalKey_pair hRow hAllowed]
  have hPfx : (brickworkEdges rows cols).take (k+1) = done ++ [.vertical r c] := by
    obtain ⟨hk,hAt⟩ := List.getElem?_eq_some_iff.mp h
    rw [List.take_succ_eq_append_getElem hk,hAt]
  have hNow : BrickworkEdge.vertical r c ∈ (brickworkEdges rows cols).take (k+1) := by
    rw [hPfx]
    exact List.mem_append_right _ List.mem_cons_self
  funext v
  change new (e v) = mbqcOriginalCopyReplayKeys rows cols (k+1) B v
  have hAddr : (e v).val = v.val := mbqcOriginalVerticalRetain_address h v
  by_cases hT : e v = top
  · have hRowV : v.val.1.val = r := congrArg (fun z : Fin rows × Fin cols => z.1.val)
      (hAddr.symm.trans (congrArg Subtype.val hT))
    have hColV : v.val.2.val = c := congrArg (fun z : Fin rows × Fin cols => z.2.val)
      (hAddr.symm.trans (congrArg Subtype.val hT))
    simp only [hT,mbqcOriginalCopyReplayKeys,hRowV,hColV,hMateTop,Option.any_some,hNow,decide_true,if_true]
    exact congrArg Prod.fst hPair
  by_cases hB : e v = bottom
  · have hRowV : v.val.1.val = r+1 := congrArg (fun z : Fin rows × Fin cols => z.1.val)
      (hAddr.symm.trans (congrArg Subtype.val hB))
    have hColV : v.val.2.val = c := congrArg (fun z : Fin rows × Fin cols => z.2.val)
      (hAddr.symm.trans (congrArg Subtype.val hB))
    simp only [hB,mbqcOriginalCopyReplayKeys,hRowV,hColV,hMateBottom,Option.any_some,hNow,decide_true,if_true]
    exact congrArg Prod.snd hPair
  have hNew : new (e v) = old (e v) := by
    let p := mbqcCZKeys (old top) (old bottom)
    change Function.update (Function.update old top p.1) bottom p.2 (e v) = old (e v)
    rw [Function.update_of_ne hB,Function.update_of_ne hT]
  rw [hNew]
  simp only [old,mbqcOriginalCopyReplayKeys,hAddr,hPfx]
  let i := v.val.1.val
  let j := v.val.2.val
  have hVertical : (matchedEdge B i j).any (fun f => decide (f ∈ done)) =
      (matchedEdge B i j).any (fun f => decide (f ∈ done ++ [.vertical r c])) := by
    cases hf : matchedEdge B i j with
    | none => rfl
    | some f =>
      have hn : f ≠ .vertical r c := by
        intro he
        have hm := matchedEdge_endpoints (hf.trans (congrArg some he))
        rcases hm.2 with hu | hd
        · apply hT
          exact Subtype.ext (hAddr.trans (Prod.ext (Fin.ext hu) (Fin.ext hm.1)))
        · apply hB
          exact Subtype.ext (hAddr.trans (Prod.ext (Fin.ext hd) (Fin.ext hm.1)))
      simp [List.mem_append,hn]
  have hIncoming : (j = 0 ∨ .horizontal i (j-1) ∈ done) ↔
      (j = 0 ∨ .horizontal i (j-1) ∈ done ++ [.vertical r c]) := by
    simp [List.mem_append]
  exact replayKey_eq_of_flags _ _ _ hVertical hIncoming

end QSampVerif
