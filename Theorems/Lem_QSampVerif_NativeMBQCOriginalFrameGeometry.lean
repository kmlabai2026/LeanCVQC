import Theorems.Lem_QSampVerif_NativeMBQCOriginalFrameSupport
import Theorems.Lem_QSampVerif_NativeMBQCOriginalMarkedChargeGeometry

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

noncomputable section

private abbrev Inputs (p : List MBQCCopyPlan) := Σ i : Fin p.length, MBQCOriginalRosterVertex p 0 i
private abbrev V (r c t : ℕ) := MBQCOriginalLiveVertex r c ((brickworkEdges r c).take t)

private theorem liveVertex_cast_coordinates {r c t r' c' t' : ℕ}
    (hr : r = r') (hc : c = c') (ht : t = t') (h : V r c t = V r' c' t') (x : V r c t) :
    ((Equiv.cast h) x).val.1.val = x.val.1.val ∧ ((Equiv.cast h) x).val.2.val = x.val.2.val := by
  subst r' c' t'
  exact ⟨rfl,rfl⟩

private theorem originalGeometry_vertex_coordinates {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (x : Inputs p) :
    let R := Equiv.sigmaCongr (mbqcOriginalRosterGeometryCopies h) (mbqcOriginalRosterGeometryVertex h 0)
    let y := R x
    y.2.val.1.val = x.2.val.1.val ∧ y.2.val.2.val = x.2.val.2.val := by
  intro R y
  obtain ⟨i,x⟩ := x
  let j := mbqcOriginalRosterGeometryCopies h i
  have base := mbqcOriginalRosterGeometry_copy_dimensions h i
  have hRows : p[i].shape.rows = q[j].shape.rows := congrArg Prod.fst base
  have hCols : p[i].shape.columns = q[j].shape.columns := congrArg Prod.snd base
  change ((mbqcOriginalRosterGeometryVertex h 0 i) x).val.1.val = x.val.1.val ∧
    ((mbqcOriginalRosterGeometryVertex h 0 i) x).val.2.val = x.val.2.val
  unfold mbqcOriginalRosterGeometryVertex
  exact liveVertex_cast_coordinates hRows hCols (mbqcOriginalRosterGeometry_copy_progress h 0 i) _ x

/-- A matched initial marked vertex has the same physical graph
measurement clock and the same final-column test on both rosters. -/
theorem mbqcOriginalInputMeasuredClock_geometry {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (x : Inputs p) :
    let R := Equiv.sigmaCongr (mbqcOriginalRosterGeometryCopies h) (mbqcOriginalRosterGeometryVertex h 0)
    let y := R x
    mbqcOriginalInputMeasuredClock q y = mbqcOriginalInputMeasuredClock p x ∧
      (y.2.val.2.val+1 < q[y.1].shape.columns ↔ x.2.val.2.val+1 < p[x.1].shape.columns) := by
  intro R y
  have hCoord := originalGeometry_vertex_coordinates h x
  let i := x.1
  let j := y.1
  have hIndex : i.val = j.val := rfl
  have hDims := mbqcOriginalRosterGeometry_copy_dimensions h i
  have hRows : p[i].shape.rows = q[j].shape.rows := congrArg Prod.fst hDims
  have hCols : p[i].shape.columns = q[j].shape.columns := congrArg Prod.snd hDims
  have hPrefix : ((mbqcOriginalEdgeSizes p).take i.val).sum = ((mbqcOriginalEdgeSizes q).take j.val).sum := by
    rw [hIndex,(mbqcOriginalRoster_geometry_clocks h).1]
  constructor
  · unfold mbqcOriginalInputMeasuredClock
    have hLocal : brickworkHorizontalRound q[j].shape.rows y.2.val.1.val y.2.val.2.val =
        brickworkHorizontalRound p[i].shape.rows x.2.val.1.val x.2.val.2.val :=
      (congrArg (fun n => brickworkHorizontalRound n y.2.val.1.val y.2.val.2.val) hRows.symm).trans
        (congrArg₂ (brickworkHorizontalRound p[i].shape.rows) hCoord.1 hCoord.2)
    exact congrArg₂ (·+·) hPrefix.symm hLocal
  · exact (congrArg₂ (fun c cols => c+1 < cols) hCoord.2 hCols.symm).to_iff

/-- With the same marked equatorial source positions, the two exact
ranked graph schedules permit the same chronological Fourier frame bits. -/
theorem mbqcOriginalMarkedFrameClocks_geometry {p q : List MBQCCopyPlan} {e e' : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (I : Fin e ≃ Fin e') (left : Fin e ↪ Inputs p) (right : Fin e' ↪ Inputs q) :
    let R := Equiv.sigmaCongr (mbqcOriginalRosterGeometryCopies h) (mbqcOriginalRosterGeometryVertex h 0)
    (∀ a, right (I a) = R (left a)) →
    mbqcOriginalMarkedFrameClocks left = mbqcOriginalMarkedFrameClocks right := by
  intro R hPos
  have left_mem (k : ℕ) : k ∈ mbqcOriginalMarkedFrameClocks left ↔
      ∃ a : Fin e, (left a).2.val.2.val+1 < p[(left a).1].shape.columns ∧ mbqcOriginalInputMeasuredClock p (left a) = k := by
    unfold mbqcOriginalMarkedFrameClocks
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply]
    rfl
  have right_mem (k : ℕ) : k ∈ mbqcOriginalMarkedFrameClocks right ↔
      ∃ a : Fin e', (right a).2.val.2.val+1 < q[(right a).1].shape.columns ∧ mbqcOriginalInputMeasuredClock q (right a) = k := by
    unfold mbqcOriginalMarkedFrameClocks
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply]
    rfl
  have hLocal (a : Fin e) :
      (fun x : Inputs q => mbqcOriginalInputMeasuredClock q x) (right (I a)) = mbqcOriginalInputMeasuredClock p (left a) ∧
      ((fun x : Inputs q => x.2.val.2.val+1 < q[x.1].shape.columns) (right (I a)) ↔
        (left a).2.val.2.val+1 < p[(left a).1].shape.columns) := by
    rw [hPos a]
    exact mbqcOriginalInputMeasuredClock_geometry h (left a)
  ext k
  rw [left_mem,right_mem]
  constructor
  · rintro ⟨a,hC,hK⟩
    exact ⟨I a,(hLocal a).2.mpr hC,(hLocal a).1.trans hK⟩
  · rintro ⟨a,hC,hK⟩
    obtain ⟨i,rfl⟩ := I.surjective a
    exact ⟨i,(hLocal i).2.mp hC,(hLocal i).1.symm.trans hK⟩

end

end QSampVerif
