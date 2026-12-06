import Theorems.Lem_QSampVerif_ProtocolNativePristinePhysicalProfileEstimate
import Theorems.Lem_QSampVerif_NativeMBQCOriginalMarkedChargeGeometry
import Theorems.Lem_QSampVerif_NativeMBQCOriginalTapeTables

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 11800

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms
open scoped Classical

noncomputable section

private abbrev Inputs (p : List MBQCCopyPlan) := Σ i : Fin p.length, MBQCOriginalRosterVertex p 0 i

/-- Reindexing a supported original Fourier frame keeps every physical
clock bit, using the original edge-count equality. -/
theorem mbqcOriginalMarkedFrames_geometry_apply {p q : List MBQCCopyPlan} {e e' : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (E : Fin e ↪ Inputs p) (F : Fin e' ↪ Inputs q)
    (hClock : mbqcOriginalMarkedFrameClocks F = mbqcOriginalMarkedFrameClocks E)
    (frame : MBQCOriginalFourierChoice (fun j : Fin (mbqcPlanEdgeRounds p) =>
      decide (j.val ∈ mbqcOriginalMarkedFrameClocks E))) (j : Fin (mbqcPlanEdgeRounds p)) :
    let hCount : mbqcPlanEdgeRounds p = mbqcPlanEdgeRounds q :=
      congrArg (fun d : List MBQCDimensions => (d.map MBQCDimensions.edgeRounds).sum) h
    (mbqcOriginalMarkedFrames_geometry h E F hClock frame).val (Fin.cast hCount j) = frame.val j := by
  intro hCount
  change frame.val ((finCongr hCount).symm (Fin.cast hCount j)) = frame.val j
  exact congrArg frame.val (Fin.ext rfl)

private theorem originalFrameTable_cast {n n' : ℕ} (h : n = n') (left : Qubits n) (right : Qubits n')
    (hEq : ∀ j, right (Fin.cast h j) = left j) :
    MBQCOriginalCopyChoices.table (fun _ => false) 0 n
      (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 n left) =
    MBQCOriginalCopyChoices.table (fun _ => false) 0 n'
      (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 n' right) := by
  subst n'
  have hBook : right = left := funext fun j => hEq j
  exact congrArg (fun data : Qubits n =>
    MBQCOriginalCopyChoices.table (fun _ => false) 0 n
      (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 n data)) hBook.symm

/-- The supported physical frame can be used as one chronological
table in every original rank/color realization of its mode profile. -/
theorem originalGraphProfileFrames_transport {p q : List MBQCCopyPlan} {K : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : mbqcPlanVertices p ≤ K) (hq : mbqcPlanVertices q ≤ K)
    (marks : Finset (Fin K)) (profile : Fin marks.card → Bool) :
    ∃ E : originalGraphProfileFrames p hp marks profile ≃ originalGraphProfileFrames q hq marks profile,
      ∀ frame,
      MBQCOriginalCopyChoices.table (fun _ => false) 0 (mbqcPlanEdgeRounds p)
        (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 (mbqcPlanEdgeRounds p) frame.val) =
      MBQCOriginalCopyChoices.table (fun _ => false) 0 (mbqcPlanEdgeRounds q)
        (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 (mbqcPlanEdgeRounds q) (E frame).val) := by
  let equatorial := originalGraphProfileEquatorial marks profile
  let pEquator := mbqcOriginalGraphMarkedEmbedding p (originalGraphSourceEquator p hp marks equatorial)
  let qEquator := mbqcOriginalGraphMarkedEmbedding q (originalGraphSourceEquator q hq marks equatorial)
  obtain ⟨I,_,_,_,hEq,_,_⟩ := mbqcOriginalGraphMarkedCharge_geometry h hp hq marks
    equatorial equatorial (fun _ _ => Iff.rfl)
  have hClock := mbqcOriginalMarkedFrameClocks_geometry h I pEquator qEquator hEq
  let E := mbqcOriginalMarkedFrames_geometry h pEquator qEquator hClock
  refine ⟨E,?_⟩
  intro frame
  exact originalFrameTable_cast (congrArg (fun d : List MBQCDimensions => (d.map MBQCDimensions.edgeRounds).sum) h)
    frame.val (E frame).val (fun i => mbqcOriginalMarkedFrames_geometry_apply h pEquator qEquator hClock frame i)

end

end QSampVerif.HNTest.NativeMeasurement
