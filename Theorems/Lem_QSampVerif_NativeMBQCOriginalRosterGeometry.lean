import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalOrder

set_option autoImplicit false
set_option maxHeartbeats 5150000
set_option maxRecDepth 9600

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

private theorem dimensions_length {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) : p.length = q.length := by
  simpa only [List.length_map] using congrArg List.length h

/-- Changing the original private copy choices or logical angles while
holding the public geometry fixed leaves the full native schedule fixed. -/
theorem mbqcOriginalRoster_geometry_clocks {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) :
    mbqcOriginalEdgeSizes p = mbqcOriginalEdgeSizes q ∧ mbqcOriginalTerminalSizes p = mbqcOriginalTerminalSizes q := by
  exact ⟨congrArg (List.map MBQCDimensions.edgeRounds) h,congrArg (List.map Prod.fst) h⟩

/-- The physical copy index correspondence for two original tapes
with the same public geometry, on every actual native graph cut. -/
def mbqcOriginalRosterGeometryCopies {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) : Fin p.length ≃ Fin q.length :=
  finCongr (dimensions_length h)

theorem mbqcOriginalRosterGeometry_copy_dimensions {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (i : Fin p.length) :
    p[i].dimensions = q[mbqcOriginalRosterGeometryCopies h i].dimensions := by
  let j := mbqcOriginalRosterGeometryCopies h i
  have hj : j.val = i.val := rfl
  have hRecord := congrArg (fun sizes : List MBQCDimensions => sizes[i.val]?) h
  rw [← hj] at hRecord
  have hp : j.val < (p.map MBQCCopyPlan.dimensions).length := by rw [hj,List.length_map]; exact i.isLt
  have hq : j.val < (q.map MBQCCopyPlan.dimensions).length := by rw [List.length_map]; exact j.isLt
  rw [List.getElem?_eq_getElem hp,List.getElem?_eq_getElem hq,List.getElem_map,List.getElem_map] at hRecord
  exact Option.some.inj hRecord

theorem mbqcOriginalRosterGeometry_copy_progress {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (k : ℕ) (i : Fin p.length) :
    mbqcOriginalCopyProgress p k i = mbqcOriginalCopyProgress q k (mbqcOriginalRosterGeometryCopies h i) := by
  let j := mbqcOriginalRosterGeometryCopies h i
  have hj : j.val = i.val := rfl
  have hd := mbqcOriginalRosterGeometry_copy_dimensions h i
  have hRows : p[i].shape.rows = q[j].shape.rows := congrArg Prod.fst hd
  have hCols : p[i].shape.columns = q[j].shape.columns := congrArg Prod.snd hd
  unfold mbqcOriginalCopyProgress
  rw [hRows,hCols,(mbqcOriginalRoster_geometry_clocks h).1]
  rfl

/-- The complete live quantum roster has the same original copy
coordinates across hidden choices with fixed public geometry. -/
noncomputable def mbqcOriginalRosterGeometryBasis {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (S : Type*) (k : ℕ) :
    MBQCOriginalRosterBasis p S k ≃ MBQCOriginalRosterBasis q S k :=
  let E := mbqcOriginalRosterGeometryCopies h
  let W (p : List MBQCCopyPlan) (i : Fin p.length) := MBQCOriginalRosterVertex p k i → Bool
  let F (i : Fin p.length) : W p i ≃ W q (E i) :=
    let hd := mbqcOriginalRosterGeometry_copy_dimensions h i
    let hr : p[i].shape.rows = q[E i].shape.rows := congrArg Prod.fst hd
    let hc : p[i].shape.columns = q[E i].shape.columns := congrArg Prod.snd hd
    let ht := mbqcOriginalRosterGeometry_copy_progress h k i
    Equiv.cast (by
      change (MBQCOriginalLiveVertex p[i].shape.rows p[i].shape.columns
        ((brickworkEdges p[i].shape.rows p[i].shape.columns).take (mbqcOriginalCopyProgress p k i)) → Bool) =
        (MBQCOriginalLiveVertex q[E i].shape.rows q[E i].shape.columns
          ((brickworkEdges q[E i].shape.rows q[E i].shape.columns).take (mbqcOriginalCopyProgress q k (E i))) → Bool)
      rw [hr,hc,ht])
  (E.piCongr F).prodCongr (Equiv.refl S)

/-- The addressed actual copy index at a fixed global graph clock
is identical in the common original public geometry. -/
theorem mbqcOriginalRosterGeometry_edgeCopy {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) {k : ℕ}
    (hp : k < mbqcPlanEdgeRounds p) (hq : k < mbqcPlanEdgeRounds q) :
    mbqcOriginalRosterGeometryCopies h (mbqcOriginalEdgeCopy p hp) = mbqcOriginalEdgeCopy q hq := by
  apply Fin.ext
  exact congrArg (fun sizes => (mbqcCopyAtRound sizes k).1) (mbqcOriginalRoster_geometry_clocks h).1

end QSampVerif
