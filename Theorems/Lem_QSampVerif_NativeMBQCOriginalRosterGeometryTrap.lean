import Theorems.Lem_QSampVerif_NativeMBQCOriginalPauliSupportGeometry
import Theorems.Lem_QSampVerif_NativeQPIPPauliPreparationTail
import Theorems.Lem_QSampVerif_MBQCSourceFaultSupport

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 10700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

noncomputable section

private abbrev Tape (width : ℕ → ℕ) := ∀ k, NativeMeasuredWord (width k) × NativeMeasuredWord (width k)
/-- Marked retained source slots touch the same publicly indexed copy
under any original rank and color choices with fixed geometry. -/
theorem mbqcTouchedCopies_geometry {K : ℕ} {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (marks : Finset (Fin K)) (i : Fin p.length) :
    mbqcOriginalRosterGeometryCopies h i ∈ mbqcTouchedCopies q marks ↔ i ∈ mbqcTouchedCopies p marks := by
  have hOwner (j : ℕ) : mbqcSourceCopyOwner p j = mbqcSourceCopyOwner q j := by
    change (mbqcCopyAtRound ((p.map MBQCCopyPlan.dimensions).map MBQCDimensions.vertices) j).1 =
      (mbqcCopyAtRound ((q.map MBQCCopyPlan.dimensions).map MBQCDimensions.vertices) j).1
    rw [h]
  unfold mbqcTouchedCopies
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,← hOwner]
  rfl

/-- The trap test uses a common public Pauli record and the same marked
source slots on every authentic private realization of the roster. -/
theorem mbqcOriginalRosterTrapPass_geometry {K : ℕ} {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions) (marks : Finset (Fin K))
    (label : Tape (mbqcOriginalRosterGraphWidth p)) (i : Fin p.length) (color : Bool) :
    let label' := mbqcOriginalRosterGeometryPauli h label
    nativePreparationPauliPass (mbqcTouchedCopies q marks) (fun i => q[i].shape.rows) (fun i => q[i].shape.columns)
      (mbqcOriginalRosterSiteFlip q label') (mbqcOriginalRosterGeometryCopies h i) color =
    nativePreparationPauliPass (mbqcTouchedCopies p marks) (fun i => p[i].shape.rows) (fun i => p[i].shape.columns)
      (mbqcOriginalRosterSiteFlip p label) i color := by
  intro label'
  let j := mbqcOriginalRosterGeometryCopies h i
  let e := mbqcOriginalRosterGeometrySite h i
  unfold nativePreparationPauliPass
  have hSupport := mbqcTouchedCopies_geometry h marks i
  by_cases hMem : i ∈ mbqcTouchedCopies p marks
  · rw [if_pos (hSupport.mpr hMem),if_pos hMem]
  · rw [if_neg (fun h => hMem (hSupport.mp h)),if_neg hMem]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro hq v _ hv
      change TrapCopy.brickColor v = color at hv
      have hv' : TrapCopy.brickColor (e v) = color := hv
      exact (mbqcOriginalRosterGeometry_siteFlip h label i v).trans (hq (e v) (Finset.mem_univ _) hv')
    · intro hp w _ hw
      let v := e.symm w
      have hV : e v = w := e.apply_symm_apply w
      have hv : TrapCopy.brickColor v = color := by
        change TrapCopy.brickColor (e v) = color
        rw [hV]
        exact hw
      rw [← hV,← mbqcOriginalRosterGeometry_siteFlip h label i v]
      exact hp v (Finset.mem_univ _) hv

end

end QSampVerif
