import Theorems.Lem_QSampVerif_ProtocolNativePristineCanonicalRawCoordinates
import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceProfileSlots

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 11600

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel
open scoped Classical

/-- The original marked raw positions are common to the canonical
roster charts, even after converting to the physical tag address. -/
theorem nativeSourceCanonicalRawCell_markedPositions {K L : ℕ} (h : L = K)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) {r : ℕ} [NeZero r] (hK : K = r*r) :
    let actual := nativeSourceCastFamily h.symm T f
    let mark := actual.1.map ((rspTagVertexOrder r).trans (finCongr (h.trans hK).symm)).symm.toEmbedding
    mark.map (rspTagVertexOrder r).toEmbedding = T.map (finCongr hK).toEmbedding := by
  intro actual mark
  cases h
  unfold mark actual nativeSourceCastFamily
  rw [Finset.map_map]
  apply congrArg (fun E : Fin K ↪ Fin (r*r) => T.map E)
  ext j
  simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_trans_apply,Equiv.apply_symm_apply]
  rfl

/-- A marked source input occupies its exact original retained
position after installing the authentic roster's mode book. -/
theorem nativeSourceCanonicalRawCell_family_marked {K L : ℕ} (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (h : L = K) :
    let defect (i : Fin L) := if h' : Fin.cast h i ∈ T then some (f ⟨Fin.cast h i,h'⟩) else none
    ∀ j : ↥T, (defect (Fin.cast h.symm j.val)).isSome = true := by
  intro defect j
  have back : Fin.cast h (Fin.cast h.symm j.val) = j.val := Fin.ext rfl
  unfold defect
  rw [back,dif_pos j.property]
  rfl

/-- At the exact roster selected by a fixed profile, the canonical
raw cell uses precisely that profile's supported Fourier type sets. -/
theorem nativeSourceCanonicalRawCell_profileSlots {K L r : ℕ} [NeZero r]
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) (h : L = K) (hK : K = r*r)
    (plans : List MBQCCopyPlan) (hFit : mbqcPlanVertices plans ≤ K) (modes : List RSPComputationMode)
    (profile : Fin T.card → Bool) (hProfile : originalGraphMarkedModeProfile T modes = profile) :
    let mode (j : Fin (mbqcPlanVertices plans)) := decide (modes.getD j.val .computational = .computational)
    let actual := nativeSourceCastFamily h.symm T f
    let mark := actual.1.map ((rspTagVertexOrder r).trans (finCongr (h.trans hK).symm)).symm.toEmbedding
    let charged := mbqcOriginalActiveMarkedSlots plans (hFit.trans hK.le) (mark.map (rspTagVertexOrder r).toEmbedding)
    let equatorial := originalGraphProfileEquatorial T profile
    originalGraphSourceEquator plans hFit T equatorial = charged.filter (fun j => mode j = false) ∧
    originalGraphSourceComp plans hFit T equatorial = charged.filter (fun j => mode j = true) := by
  intro mode actual mark charged equatorial
  have hEqual := nativeSourceCanonicalRawCell_markedPositions h T f hK
  have same : charged = mbqcOriginalActiveMarkedSlots plans hFit T := by
    unfold charged
    rw [hEqual]
    cases hK
    have hId : (finCongr (show r*r = r*r from rfl)).toEmbedding = Function.Embedding.refl _ := by
      ext j
      rfl
    rw [hId,Finset.map_refl]
  rw [same]
  exact originalGraphSourceProfileSlots_eq plans hFit T modes profile hProfile

end QSampVerif.HNTest.NativeMeasurement
