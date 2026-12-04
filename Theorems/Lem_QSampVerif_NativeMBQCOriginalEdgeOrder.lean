import Theorems.Lem_QSampVerif_BrickworkReportAddress

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 8800

namespace QSampVerif

/-- The chronological column order, with each column's vertical
matching before its outgoing horizontal measurements. -/
def brickworkEdgeOrder : BrickworkEdge → ℕ
  | .vertical _ col => 2*col
  | .horizontal _ col => 2*col+1

private theorem column_order_bounds {rows cols col : ℕ} {e : BrickworkEdge}
    (h : e ∈ brickworkColumnEdges rows cols col) : 2*col ≤ brickworkEdgeOrder e ∧ brickworkEdgeOrder e ≤ 2*col+1 := by
  rw [brickworkColumnEdges,List.mem_append] at h
  rcases h with hv | hh
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp hv
    simp only [brickworkEdgeOrder]
    omega
  · split at hh
    · obtain ⟨r,_,rfl⟩ := List.mem_map.mp hh
      simp only [brickworkEdgeOrder]
      omega
    · cases hh

private theorem column_order_pairwise (rows cols col : ℕ) :
    (brickworkColumnEdges rows cols col).Pairwise (fun a b => brickworkEdgeOrder a ≤ brickworkEdgeOrder b) := by
  unfold brickworkColumnEdges
  have hV : ((List.range (rows-1)).filter (fun r => brickworkVertical r col)).Pairwise (fun _ _ => True) :=
    List.pairwise_iff_getElem.mpr (fun _ _ _ _ _ => trivial)
  have hH : (List.range rows).Pairwise (fun _ _ => True) :=
    List.pairwise_iff_getElem.mpr (fun _ _ _ _ _ => trivial)
  rw [List.pairwise_append]
  refine ⟨List.pairwise_map.mpr (hV.imp (fun _ => le_rfl)),?_,?_⟩
  · split
    · exact List.pairwise_map.mpr (hH.imp (fun _ => le_rfl))
    · exact List.Pairwise.nil
  · intro a ha b hb
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
    split at hb
    · obtain ⟨s,_,rfl⟩ := List.mem_map.mp hb
      simp only [brickworkEdgeOrder]
      omega
    · cases hb

theorem brickworkEdges_order_pairwise (rows cols : ℕ) :
    (brickworkEdges rows cols).Pairwise (fun a b => brickworkEdgeOrder a ≤ brickworkEdgeOrder b) := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun c _ => column_order_pairwise rows cols c,?_⟩
  apply (List.pairwise_lt_range (n := cols)).imp
  intro a b hab p hp q hq
  obtain ⟨_,hp'⟩ := column_order_bounds hp
  obtain ⟨hq',_⟩ := column_order_bounds hq
  omega

/-- All instructions in a strictly earlier column phase are already
in the original live prefix at the current native edge. -/
theorem brickworkEdge_mem_take_of_order_lt {rows cols k : ℕ} {old current : BrickworkEdge}
    (hCurrent : (brickworkEdges rows cols)[k]? = some current)
    (hOld : old ∈ brickworkEdges rows cols) (hBefore : brickworkEdgeOrder old < brickworkEdgeOrder current) :
    old ∈ (brickworkEdges rows cols).take k := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hOld
  obtain ⟨hJ,heJ⟩ := List.getElem?_eq_some_iff.mp hj
  obtain ⟨hK,heK⟩ := List.getElem?_eq_some_iff.mp hCurrent
  have hjk : j < k := by
    by_contra! hLe
    obtain he | hLt := eq_or_lt_of_le hLe
    · subst j
      exact hBefore.ne (congrArg brickworkEdgeOrder (heJ.symm.trans heK))
    · have hOrder := (List.pairwise_iff_getElem.mp (brickworkEdges_order_pairwise rows cols)) k j hK hJ hLt
      rw [heJ,heK] at hOrder
      omega
  exact List.mem_iff_getElem?.mpr ⟨j,by rw [List.getElem?_take_of_lt hjk,hj]⟩

/-- No instruction in a later column phase has yet changed a key at
the current original native edge. -/
theorem brickworkEdge_not_mem_take_of_order_gt {rows cols k : ℕ} {later current : BrickworkEdge}
    (hCurrent : (brickworkEdges rows cols)[k]? = some current)
    (hAfter : brickworkEdgeOrder current < brickworkEdgeOrder later) :
    later ∉ (brickworkEdges rows cols).take k := by
  intro hl
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hl
  have hjk : j < k := (List.getElem?_eq_some_iff.mp hj).1.trans_le (by rw [List.length_take]; exact min_le_left ..)
  rw [List.getElem?_take_of_lt hjk] at hj
  obtain ⟨hJ,heJ⟩ := List.getElem?_eq_some_iff.mp hj
  obtain ⟨hK,heK⟩ := List.getElem?_eq_some_iff.mp hCurrent
  have hOrder := (List.pairwise_iff_getElem.mp (brickworkEdges_order_pairwise rows cols)) j k hJ hK hjk
  rw [heJ,heK] at hOrder
  omega

/-- The current original instruction has not been processed before
its own native round. -/
theorem brickworkEdge_current_not_mem_take {rows cols k : ℕ} {current : BrickworkEdge}
    (hCurrent : (brickworkEdges rows cols)[k]? = some current) : current ∉ (brickworkEdges rows cols).take k := by
  intro hm
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hm
  have hjk : j < k := (List.getElem?_eq_some_iff.mp hj).1.trans_le (by rw [List.length_take]; exact min_le_left ..)
  rw [List.getElem?_take_of_lt hjk] at hj
  have he := (List.getElem?_inj (List.getElem?_eq_some_iff.mp hCurrent).1 (brickworkEdges_nodup rows cols)).mp (hCurrent.trans hj.symm)
  omega

end QSampVerif
