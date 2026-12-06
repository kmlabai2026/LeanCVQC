import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentTrapBank

set_option autoImplicit false
set_option maxHeartbeats 6900000
set_option maxRecDepth 11200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

noncomputable section

private abbrev I (plans : List MBQCCopyPlan) := Fin plans.length
private abbrev W := NativeMeasuredWord
private abbrev Site (plans : List MBQCCopyPlan) (i : I plans) :=
  Fin plans[i].shape.rows × Fin (plans[i].shape.columns-1)

/-- Reindex a common public Pauli tape in the roster produced by a
different private selection with the same original physical geometry. -/
def mbqcOriginalRosterGeometryPauli {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (label : ∀ j, W (mbqcOriginalRosterGraphWidth p j) × W (mbqcOriginalRosterGraphWidth p j)) :
    ∀ j, W (mbqcOriginalRosterGraphWidth q j) × W (mbqcOriginalRosterGraphWidth q j) :=
  fun j =>
    let eq := congrFun (mbqcOriginalRosterGraphWidth_geometry h) j
    let E := Equiv.cast (congrArg W eq)
    (E (label j).1,E (label j).2)

/-- The same original horizontal brickwork position under two private
rosters of the same public geometry. -/
def mbqcOriginalRosterGeometrySite {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (i : I p) :
    Site p i ≃ Site q (mbqcOriginalRosterGeometryCopies h i) :=
  let hd := mbqcOriginalRosterGeometry_copy_dimensions h i
  (finCongr (congrArg Prod.fst hd)).prodCongr (finCongr (congrArg (fun s : MBQCDimensions => s.2-1) hd))

theorem mbqcOriginalRosterGeometry_siteClock {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (i : I p) (v : Site p i) :
    mbqcOriginalRosterSiteClock p i v =
      mbqcOriginalRosterSiteClock q (mbqcOriginalRosterGeometryCopies h i) (mbqcOriginalRosterGeometrySite h i v) := by
  unfold mbqcOriginalRosterSiteClock
  rw [(mbqcOriginalRoster_geometry_clocks h).1]
  exact congrArg (fun rows => ((mbqcOriginalEdgeSizes q).take i.val).sum +
    brickworkHorizontalRound rows v.1.val v.2.val)
      (congrArg Prod.fst (mbqcOriginalRosterGeometry_copy_dimensions h i))

private theorem castMeasured_apply {a b : ℕ} (h : a = b) (w : W a) (j : Fin b) :
    Equiv.cast (congrArg W h) w j = w ((finCongr h).symm j) := by
  subst b
  rfl

private theorem singleSiteBit_transport {a b : ℕ} (h : a = b) (ha : a = 1) (hb : b = 1) (w : W a) :
    (Equiv.cast (congrArg W h) w) ((finCongr hb).symm 0) = w ((finCongr ha).symm 0) := by
  subst b
  rfl

/-- A tested original physical fault has the same value at its exact
compiled horizontal site for either private roster. -/
theorem mbqcOriginalRosterGeometry_siteFlip {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (label : ∀ j, W (mbqcOriginalRosterGraphWidth p j) × W (mbqcOriginalRosterGraphWidth p j))
    (i : I p) (v : Site p i) :
    mbqcOriginalRosterSiteFlip p label i v =
      mbqcOriginalRosterSiteFlip q (mbqcOriginalRosterGeometryPauli h label)
        (mbqcOriginalRosterGeometryCopies h i) (mbqcOriginalRosterGeometrySite h i v) := by
  let C := mbqcOriginalRosterGeometryCopies h i
  let V := mbqcOriginalRosterGeometrySite h i v
  let k := mbqcOriginalRosterSiteClock p i v
  let l := mbqcOriginalRosterSiteClock q C V
  have hEq : k = l := mbqcOriginalRosterGeometry_siteClock h i v
  let a : mbqcOriginalRosterGraphWidth p k = 1 := mbqcOriginalRosterSiteClock_width p i v
  let b : mbqcOriginalRosterGraphWidth q l = 1 := mbqcOriginalRosterSiteClock_width q C V
  let lift := mbqcOriginalRosterGeometryPauli h label
  change decide ((label k).1 ((finCongr a).symm 0) = 1) =
    decide ((lift l).1 ((finCongr b).symm 0) = 1)
  have hValue (j : ℕ) (he : k = j) (hOne : mbqcOriginalRosterGraphWidth q j = 1) :
      (label k).1 ((finCongr a).symm 0) = (lift j).1 ((finCongr hOne).symm 0) := by
    subst j
    exact (singleSiteBit_transport (congrFun (mbqcOriginalRosterGraphWidth_geometry h) k)
      a hOne (label k).1).symm
  rw [hValue l hEq b]

/-- The entire detectable support outside the source-fault set is
independent of the hidden choice of real copies and trap colors,
with the exact same shared public chronological Pauli tape. -/
theorem mbqcOriginalRosterDetectableSupport_geometry {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (bank changed : Finset (I p))
    (label : ∀ j, W (mbqcOriginalRosterGraphWidth p j) × W (mbqcOriginalRosterGraphWidth p j)) :
    let e := (mbqcOriginalRosterGeometryCopies h).toEmbedding
    (mbqcOriginalRosterDetectableSupport p bank changed label).map e =
      mbqcOriginalRosterDetectableSupport q (bank.map e) (changed.map e) (mbqcOriginalRosterGeometryPauli h label) := by
  intro e
  let E := mbqcOriginalRosterGeometryCopies h
  ext j
  obtain ⟨i,rfl⟩ := E.surjective j
  change e i ∈ (mbqcOriginalRosterDetectableSupport p bank changed label).map e ↔
    e i ∈ mbqcOriginalRosterDetectableSupport q (bank.map e) (changed.map e) (mbqcOriginalRosterGeometryPauli h label)
  simp only [Finset.mem_map',mbqcOriginalRosterDetectableSupport,Finset.mem_filter]
  have hSite :
      (∃ v : Site p i, mbqcOriginalRosterSiteFlip p label i v = true) ↔
        ∃ v : Site q (E i), mbqcOriginalRosterSiteFlip q (mbqcOriginalRosterGeometryPauli h label) (E i) v = true := by
    constructor
    · rintro ⟨v,hv⟩
      exact ⟨mbqcOriginalRosterGeometrySite h i v,(mbqcOriginalRosterGeometry_siteFlip h label i v).symm.trans hv⟩
    · rintro ⟨v,hv⟩
      obtain ⟨u,rfl⟩ := (mbqcOriginalRosterGeometrySite h i).surjective v
      exact ⟨u,(mbqcOriginalRosterGeometry_siteFlip h label i u).trans hv⟩
  rw [hSite]
  rfl

end

end QSampVerif
