import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterPauliSites

set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 9500

namespace QSampVerif

open HNTest.RSPMBQCSharedReplay
open scoped Classical

/-- The original horizontal sites in copy, row and outgoing column
order. Every site consumes exactly one verifier mask and one Pauli bit. -/
abbrev MBQCOriginalRosterMeasuredSite (plans : List MBQCCopyPlan) :=
  Σ i : Fin plans.length, Fin plans[i].shape.rows × Fin (plans[i].shape.columns-1)

/-- The actual measured clocks of the original mixed-width graph. -/
abbrev MBQCOriginalRosterMeasuredClock (plans : List MBQCCopyPlan) :=
  {j : Fin (mbqcPlanEdgeRounds plans) // mbqcOriginalRosterGraphWidth plans j = 1}

private noncomputable def measuredSite_address (plans : List MBQCCopyPlan) (v : MBQCOriginalRosterMeasuredSite plans) :
    MBQCOriginalRosterMeasuredClock plans := by
  have hc : v.2.2.val+1 < plans[v.1].shape.columns := by have := v.2.2.isLt; omega
  have hAddr := mbqcOriginalRosterHorizontal_address_at plans v.1 v.2.1.val v.2.2.val v.2.1.isLt hc
  exact ⟨⟨mbqcOriginalRosterSiteClock plans v.1 v.2,hAddr.choose⟩,mbqcOriginalRosterSiteClock_width plans v.1 v.2⟩

private theorem measuredSite_address_injective (plans : List MBQCCopyPlan) :
    Function.Injective (measuredSite_address plans) := by
  rintro ⟨i,r,c⟩ ⟨j,s,d⟩ he
  let x := mbqcOriginalRosterSiteClock plans i (r,c)
  let y := mbqcOriginalRosterSiteClock plans j (s,d)
  have hTime : x = y := congrArg (fun t : MBQCOriginalRosterMeasuredClock plans => t.val.val) he
  have hColC : c.val+1 < plans[i].shape.columns := by have := c.isLt; omega
  have hColD : d.val+1 < plans[j].shape.columns := by have := d.isLt; omega
  obtain ⟨hx,hI,hEdgeI⟩ := mbqcOriginalRosterHorizontal_address_at plans i r.val c.val r.isLt hColC
  obtain ⟨hy,hJ,hEdgeJ⟩ := mbqcOriginalRosterHorizontal_address_at plans j s.val d.val s.isLt hColD
  have hCopy := congrArg (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans)) hTime
  have hOwner := congrArg Prod.fst hCopy
  have hOwnerI : (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) x).1 = i.val := congrArg Fin.val hI
  have hOwnerJ : (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) y).1 = j.val := congrArg Fin.val hJ
  have hIJ : i = j := Fin.ext (hOwnerI.symm.trans (hOwner.trans hOwnerJ))
  subst j
  have hOffset := congrArg Prod.snd hCopy
  change (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[(mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) x).2]? =
    some (.horizontal r.val c.val) at hEdgeI
  change (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[(mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) y).2]? =
    some (.horizontal s.val d.val) at hEdgeJ
  rw [hOffset] at hEdgeI
  obtain ⟨hr,hc⟩ := BrickworkEdge.horizontal.inj (Option.some.inj (hEdgeI.symm.trans hEdgeJ))
  exact congrArg (Sigma.mk i) (Prod.ext (Fin.ext hr) (Fin.ext hc))

private theorem measuredSite_address_surjective (plans : List MBQCCopyPlan) :
    Function.Surjective (measuredSite_address plans) := by
  rintro ⟨⟨k,hk⟩,hWidth⟩
  let i := mbqcOriginalEdgeCopy plans hk
  let sizes := mbqcOriginalEdgeSizes plans
  let r := (mbqcCopyAtRound sizes k).2
  let edges := brickworkEdges plans[i].shape.rows plans[i].shape.columns
  have hBound : r < edges.length := mbqcOriginalEdgeCopy_at plans hk
  let e := edges[r]
  have he : edges[r]? = some e := List.getElem?_eq_getElem hBound
  have hMeasure : mbqcOriginalCopyMeasuredWidth plans[i].shape.rows plans[i].shape.columns r = 1 := by
    change mbqcOriginalRosterGraphWidth plans k = 1 at hWidth
    unfold mbqcOriginalRosterGraphWidth at hWidth
    rw [dif_pos hk] at hWidth
    exact hWidth
  cases hEdge : e with
  | vertical row col =>
    have hAt := he.trans (congrArg some hEdge)
    change (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[r]? = some (.vertical row col) at hAt
    simp only [mbqcOriginalCopyMeasuredWidth,hAt,Nat.zero_ne_one] at hMeasure
  | horizontal row col =>
    have hAt := he.trans (congrArg some hEdge)
    change (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[r]? = some (.horizontal row col) at hAt
    have hGrid := brickworkEdges_inGrid _ _ (List.mem_iff_getElem?.mpr ⟨_,hAt⟩)
    have hr : row < plans[i].shape.rows := hGrid.1
    have hc : col+1 < plans[i].shape.columns := hGrid.2.2.2
    let v : MBQCOriginalRosterMeasuredSite plans := ⟨i,⟨row,hr⟩,⟨col,by omega⟩⟩
    have hR := brickworkHorizontalRound_of_index hr hc hAt
    change r = brickworkHorizontalRound plans[i].shape.rows row col at hR
    have hp : (sizes.take i.val).sum ≤ k := mbqcCopyAtRound_prefix_le sizes k
    have hOff : r = k-(sizes.take i.val).sum := mbqcCopyAtRound_offset sizes k
    refine ⟨v,Subtype.ext (Fin.ext ?_)⟩
    change (sizes.take i.val).sum + brickworkHorizontalRound plans[i].shape.rows row col = k
    omega

/-- Reindex every measured site by its exact original graph clock in
both directions, preserving physical copy identity and outgoing site. -/
noncomputable def mbqcOriginalRosterMeasuredSiteEquiv (plans : List MBQCCopyPlan) :
    MBQCOriginalRosterMeasuredSite plans ≃ MBQCOriginalRosterMeasuredClock plans :=
  Equiv.ofBijective (measuredSite_address plans)
    ⟨measuredSite_address_injective plans,measuredSite_address_surjective plans⟩

theorem mbqcOriginalRosterMeasuredSiteEquiv_clock (plans : List MBQCCopyPlan) (v : MBQCOriginalRosterMeasuredSite plans) :
    (mbqcOriginalRosterMeasuredSiteEquiv plans v).val.val = mbqcOriginalRosterSiteClock plans v.1 v.2 := rfl

end QSampVerif
