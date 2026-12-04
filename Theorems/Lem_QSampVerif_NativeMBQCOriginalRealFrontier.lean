import Theorems.Lem_QSampVerif_NativeMBQCOriginalHorizontalPads
import Theorems.Lem_QSampVerif_NativeMBQCOriginalFixedRawVertical
import Theorems.Lem_QSampVerif_NativeMBQCOriginalEdgeOrder

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 9300

namespace QSampVerif

open scoped Classical

noncomputable section

private abbrev Live (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)
private abbrev Open (rows cols k : ℕ) (r c : ℕ) :=
  c < cols ∧ BrickworkEdge.horizontal r c ∉ (brickworkEdges rows cols).take k

private theorem horizontal_mem_prefix {rows cols k r c : ℕ} (hr : r < rows) (hc : c+1 < cols) :
    BrickworkEdge.horizontal r c ∈ (brickworkEdges rows cols).take k ↔ brickworkHorizontalRound rows r c < k := by
  have hAt := brickworkHorizontalRound_getElem? hr hc
  constructor
  · intro hm
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hm
    have hjk : j < k := (List.getElem?_eq_some_iff.mp hj).1.trans_le (by
      rw [List.length_take]
      exact min_le_left _ _)
    rw [List.getElem?_take_of_lt hjk] at hj
    rw [← brickworkHorizontalRound_of_index hr hc hj]
    exact hjk
  · intro hj
    exact List.mem_iff_getElem?.mpr ⟨_,(List.getElem?_take_of_lt hj).trans hAt⟩

private theorem horizontal_prefix_downward {rows cols k r c p : ℕ} (hr : r < rows) (hp : p < c)
    (h : BrickworkEdge.horizontal r c ∈ (brickworkEdges rows cols).take k) :
    BrickworkEdge.horizontal r p ∈ (brickworkEdges rows cols).take k := by
  have hCol : c+1 < cols := (brickworkEdges_inGrid rows cols (List.mem_of_mem_take h)).2.2.2
  have hTime := (horizontal_mem_prefix hr hCol).mp h
  have hBefore := brickworkHorizontalRound_before hr hp
  apply (horizontal_mem_prefix hr (by omega : p+1 < cols)).mpr
  unfold brickworkHorizontalRound at hTime
  omega

private theorem existsOpen (rows cols k r : ℕ) (hc : 0 < cols) : ∃ j, Open rows cols k r j := by
  refine ⟨cols-1,by omega,?_⟩
  intro hm
  have hBound : cols-1+1 < cols := (brickworkEdges_inGrid rows cols (List.mem_of_mem_take hm)).2.2.2
  omega

/-- One logical row inhabits its earliest live original graph vertex.
This address advances only when that row's horizontal reply is used. -/
def mbqcOriginalRealFront (rows cols k : ℕ) (hc : 0 < cols) (r : Fin rows) : Live rows cols k :=
  let j := Nat.find (existsOpen rows cols k r.val hc)
  let h := Nat.find_spec (existsOpen rows cols k r.val hc)
  ⟨(r,⟨j,h.1⟩),h.2⟩

theorem mbqcOriginalRealFront_row {rows cols k : ℕ} (hc : 0 < cols) (r : Fin rows) :
    (mbqcOriginalRealFront rows cols k hc r).val.1 = r := rfl

/-- A live vertex is on the real logical frontier exactly after the
incoming physical edge has taken place, including the initial column. -/
theorem mbqcOriginalRealFront_eq {rows cols k : ℕ} (hc : 0 < cols) (v : Live rows cols k) :
    mbqcOriginalRealFront rows cols k hc v.val.1 = v ↔
      v.val.2.val = 0 ∨ BrickworkEdge.horizontal v.val.1.val (v.val.2.val-1) ∈ (brickworkEdges rows cols).take k := by
  let r := v.val.1
  let c := v.val.2.val
  let h := existsOpen rows cols k r.val hc
  have hv : Open rows cols k r.val c := ⟨v.val.2.isLt,v.property⟩
  have hLe : Nat.find h ≤ c := Nat.find_min' h hv
  have hAt : mbqcOriginalRealFront rows cols k hc r = v ↔ Nat.find h = c := by
    constructor
    · intro he
      exact congrArg (fun w : Live rows cols k => w.val.2.val) he
    · intro he
      exact Subtype.ext (Prod.ext rfl (Fin.ext he))
  rw [hAt]
  constructor
  · intro he
    by_cases hZero : c = 0
    · exact Or.inl hZero
    · apply Or.inr
      by_contra hNot
      have hPrev : Open rows cols k r.val (c-1) := ⟨by have := hv.1; omega,hNot⟩
      have := Nat.find_min' h hPrev
      omega
  · rintro (hZero | hPrev)
    · omega
    · by_contra hNe
      have hLt : Nat.find h < c := by omega
      have hFound := Nat.find_spec h
      rcases lt_or_eq_of_le (show Nat.find h ≤ c-1 by omega) with hLess | hLast
      · exact hFound.2 (horizontal_prefix_downward r.isLt hLess hPrev)
      · exact hFound.2 (by simpa only [hLast] using hPrev)

private theorem edgePrefix_succ {rows cols k : ℕ} {edge : BrickworkEdge}
    (h : (brickworkEdges rows cols)[k]? = some edge) :
    (brickworkEdges rows cols).take (k+1) = (brickworkEdges rows cols).take k ++ [edge] := by
  obtain ⟨hk,hEdge⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.take_succ_eq_append_getElem hk,hEdge]

private theorem incoming_before {rows cols k r c : ℕ} {edge : BrickworkEdge}
    (h : (brickworkEdges rows cols)[k]? = some edge) (hr : r < rows) (hc : c < cols)
    (hPhase : 2*c ≤ brickworkEdgeOrder edge) :
    c = 0 ∨ BrickworkEdge.horizontal r (c-1) ∈ (brickworkEdges rows cols).take k := by
  by_cases hZero : c = 0
  · exact Or.inl hZero
  · apply Or.inr
    have hOld := List.mem_iff_getElem?.mpr
      ⟨_,brickworkHorizontalRound_getElem? hr (by omega : c-1+1 < cols)⟩
    exact brickworkEdge_mem_take_of_order_lt h hOld (by
      change 2*(c-1)+1 < brickworkEdgeOrder edge
      omega)

/-- The left endpoint of the actual horizontal cut is the current
logical row, and its successor is the same logical row after the cut. -/
theorem mbqcOriginalRealFront_horizontal {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (hc : 0 < cols) :
    let a := mbqcOriginalHorizontalLeft h
    let b := mbqcOriginalHorizontalRight h
    mbqcOriginalRealFront rows cols k hc a.val.1 = a ∧
      mbqcOriginalRealFront rows cols (k+1) hc b.val.1 = b := by
  intro a b
  constructor
  · apply (mbqcOriginalRealFront_eq hc a).mpr
    change c = 0 ∨ BrickworkEdge.horizontal r (c-1) ∈ (brickworkEdges rows cols).take k
    exact incoming_before h a.val.1.isLt a.val.2.isLt (by simp [brickworkEdgeOrder])
  · apply (mbqcOriginalRealFront_eq hc b).mpr
    right
    change BrickworkEdge.horizontal r (c+1-1) ∈ (brickworkEdges rows cols).take (k+1)
    rw [Nat.add_sub_cancel,edgePrefix_succ h]
    exact List.mem_append_right _ List.mem_cons_self

/-- Each nonparticipating row keeps its exact frontier address at the
original horizontal read. -/
theorem mbqcOriginalRealFront_horizontal_away {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (hc : 0 < cols)
    (i : Fin rows) (hi : i.val ≠ r) :
    (mbqcOriginalHorizontalSurvivors h (mbqcOriginalRealFront rows cols (k+1) hc i)).val =
      mbqcOriginalRealFront rows cols k hc i := by
  let v := mbqcOriginalRealFront rows cols (k+1) hc i
  let w := (mbqcOriginalHorizontalSurvivors h v).val
  have hAddr : w.val = v.val := mbqcOriginalHorizontalSurvivors_address h v
  have hFront : mbqcOriginalRealFront rows cols (k+1) hc v.val.1 = v := rfl
  have hEnter := (mbqcOriginalRealFront_eq hc v).mp hFront
  have hw : mbqcOriginalRealFront rows cols k hc w.val.1 = w := by
    apply (mbqcOriginalRealFront_eq hc w).mpr
    rw [hAddr]
    rcases hEnter with hZero | hIncoming
    · exact Or.inl hZero
    · right
      simp only [edgePrefix_succ h,List.mem_append,List.mem_singleton] at hIncoming
      rcases hIncoming with hOld | hNew
      · exact hOld
      · exact (hi (congrArg (fun e : BrickworkEdge => e.left.1) hNew)).elim
  change w = mbqcOriginalRealFront rows cols k hc i
  exact hw.symm.trans (congrArg (mbqcOriginalRealFront rows cols k hc) (congrArg Prod.fst hAddr))

/-- Both endpoints of an original vertical edge are on the logical
frontier, and that edge preserves every frontier address. -/
theorem mbqcOriginalRealFront_vertical {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (hc : 0 < cols) :
    (∀ b : Fin 2, let v := mbqcOriginalVerticalEndpoints h b
      mbqcOriginalRealFront rows cols k hc v.val.1 = v) ∧
    ∀ i : Fin rows, mbqcOriginalVerticalRetain h (mbqcOriginalRealFront rows cols (k+1) hc i) =
      mbqcOriginalRealFront rows cols k hc i := by
  constructor
  · intro b v
    apply (mbqcOriginalRealFront_eq hc v).mpr
    change c = 0 ∨ BrickworkEdge.horizontal (r+b.val) (c-1) ∈ (brickworkEdges rows cols).take k
    exact incoming_before h v.val.1.isLt v.val.2.isLt (by simp [brickworkEdgeOrder])
  · intro i
    let v := mbqcOriginalRealFront rows cols (k+1) hc i
    let w := mbqcOriginalVerticalRetain h v
    have hAddr : w.val = v.val := mbqcOriginalVerticalRetain_address h v
    have hFront : mbqcOriginalRealFront rows cols (k+1) hc v.val.1 = v := rfl
    have hEnter := (mbqcOriginalRealFront_eq hc v).mp hFront
    have hw : mbqcOriginalRealFront rows cols k hc w.val.1 = w := by
      apply (mbqcOriginalRealFront_eq hc w).mpr
      rw [hAddr]
      simpa only [edgePrefix_succ h,List.mem_append,List.mem_singleton,reduceCtorEq,or_false] using hEnter
    change w = mbqcOriginalRealFront rows cols k hc i
    exact hw.symm.trans (congrArg (mbqcOriginalRealFront rows cols k hc) (congrArg Prod.fst hAddr))

end

end QSampVerif
