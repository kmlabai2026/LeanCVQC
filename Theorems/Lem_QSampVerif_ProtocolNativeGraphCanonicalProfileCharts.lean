import Theorems.Lem_QSampVerif_ProtocolNativeGraphCanonicalProfileMarks
import Theorems.Lem_QSampVerif_ProtocolNativeGraphProfileFrameTransport

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 11600
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms MBQCPadWord
open scoped Classical

private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, MBQCOriginalRosterVertex p 0 i
private abbrev Frames {p : List MBQCCopyPlan} {e : ℕ} (charges : Fin e ↪ Rows p) :=
  MBQCOriginalFourierChoice (fun j : Fin (mbqcPlanEdgeRounds p) => decide (j.val ∈ mbqcOriginalMarkedFrameClocks charges))
private abbrev FrameTable {p : List MBQCCopyPlan} {e : ℕ} {charges : Fin e ↪ Rows p} (frame : Frames charges) :=
  MBQCOriginalCopyChoices.table (fun _ => false) 0 (mbqcPlanEdgeRounds p)
    (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 (mbqcPlanEdgeRounds p) frame.val)
private abbrev Letters (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)

/-- The actual canonical raw cell's marked Fourier letters and
frames are indexed by its common profile representatives. Both
transports preserve the literal source word or chronological tape. -/
theorem nativeSourceCanonicalRawCell_profileCharts {K N r : ℕ} [NeZero r]
    {p q : List MBQCCopyPlan} (geometry : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : mbqcPlanVertices p ≤ K) (hq : mbqcPlanVertices q ≤ K)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (h : N = K) (hK : K = r*r)
    (modes : List RSPComputationMode) (profile : Fin T.card → Bool)
    (hProfile : originalGraphMarkedModeProfile T modes = profile) :
    let actual := nativeSourceCastFamily h.symm T f
    let mark := actual.1.map ((rspTagVertexOrder r).trans (finCongr (h.trans hK).symm)).symm.toEmbedding
    let charged := mbqcOriginalActiveMarkedSlots q (hq.trans hK.le) (mark.map (rspTagVertexOrder r).toEmbedding)
    let mode (j : Fin (mbqcPlanVertices q)) := decide (modes.getD j.val .computational = .computational)
    let equator := charged.filter fun j => mode j = false
    let comp := charged.filter fun j => mode j = true
    let E := mbqcOriginalGraphMarkedEmbedding q equator
    let C := mbqcOriginalGraphMarkedEmbedding q comp
    let profileE := originalGraphProfileEquatorial T profile
    let pEquator := originalGraphSourceEquator p hp T profileE
    let _pComp := originalGraphSourceComp p hp T profileE
    ∃ frames : originalGraphProfileFrames p hp T profile ≃ Frames E,
      (∀ f, FrameTable (p := p) (charges := mbqcOriginalGraphMarkedEmbedding p pEquator) f =
        FrameTable (p := q) (charges := E) (frames f)) ∧
      ∃ letters : OriginalGraphSourceLabels p hp T profileE ≃ Letters equator.card comp.card,
        ∀ key : Fin (mbqcPlanVertices p) → Key,
          let ciphertext := key ∘ (finCongr (congrArg mbqcVertexCount geometry)).symm
          let qBook := (mbqcOriginalRosterInputKeysEquiv q).symm ciphertext
          mbqcOriginalRosterSourceDescriptions E C qBook = letters (originalGraphSourceWord p hp T profileE key) := by
  intro actual mark charged mode equator comp E C profileE pEquator pComp
  have hSlots := nativeSourceCanonicalRawCell_profileSlots T f h hK q hq modes profile hProfile
  let qEquator := originalGraphSourceEquator q hq T profileE
  let qComp := originalGraphSourceComp q hq T profileE
  have hEq : qEquator = equator := hSlots.1
  have hComp : qComp = comp := hSlots.2
  unfold E C
  rw [← hEq,← hComp]
  obtain ⟨φ,hφ⟩ := originalGraphProfileFrames_transport geometry hp hq T profile
  refine ⟨φ,hφ,?_⟩
  obtain ⟨I,J,_,_,hI,hJ,_⟩ := mbqcOriginalGraphMarkedCharge_geometry geometry hp hq T
    profileE profileE (fun _ _ => Iff.rfl)
  let char := mbqcOriginalMarkedLabelEquiv I J
  refine ⟨char,?_⟩
  exact mbqcOriginalRosterSourceDescriptions_geometry geometry I J
    (mbqcOriginalGraphMarkedEmbedding p pEquator) (mbqcOriginalGraphMarkedEmbedding p pComp)
    (mbqcOriginalGraphMarkedEmbedding q qEquator) (mbqcOriginalGraphMarkedEmbedding q qComp) hI hJ

end QSampVerif.HNTest.NativeMeasurement
