import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceProfileSlots
import Theorems.Lem_QSampVerif_NativeMBQCOriginalFrameSupport

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 11600

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms
open scoped Classical

noncomputable section

private theorem originalGraphProfileEquatorial_atRank {K : ℕ} (marks : Finset (Fin K))
    (profile : Fin marks.card → Bool) (i : Fin marks.card) :
    originalGraphProfileEquatorial marks profile ((marks.orderIsoOfFin rfl) i).val ↔ profile i = true := by
  unfold originalGraphProfileEquatorial
  rw [dif_pos ((marks.orderIsoOfFin rfl) i).property]
  exact Iff.of_eq (congrArg (fun j => profile j = true) ((marks.orderIsoOfFin rfl).symm_apply_apply i))

/-- The actual source Fourier alphabets attached to a profile have
the active-site arities used in the final numerical budget. -/
theorem originalGraphSourceProfileArities {K : ℕ} (plans : List MBQCCopyPlan) (fit : mbqcPlanVertices plans ≤ K)
    (marks : Finset (Fin K)) (profile : Fin marks.card → Bool) :
    let active := originalGraphActiveModeProfile (mbqcPlanVertices plans) marks
    let mode := originalGraphProfileEquatorial marks profile
    (originalGraphSourceEquator plans fit marks mode).card = nativePhysicalProfileEquatorialCount active profile ∧
      (originalGraphSourceComp plans fit marks mode).card = nativePhysicalProfileComputationalCount active profile := by
  intro active mode
  constructor
  · exact (originalGraphActiveModeProfile_filter_card plans fit marks mode).symm.trans
      (by simp only [nativePhysicalProfileEquatorialCount,active,mode,originalGraphProfileEquatorial_atRank])
  · exact (originalGraphActiveModeProfile_filter_card plans fit marks (fun j => ¬ mode j)).symm.trans
      (by simp only [nativePhysicalProfileComputationalCount,active,mode,originalGraphProfileEquatorial_atRank,Bool.not_eq_true])

/-- Every supported physical Fourier frame of the original profile
is included in the frame count of the final centered-output budget. -/
theorem originalGraphSourceProfileFrame_card {K : ℕ} (plans : List MBQCCopyPlan) (fit : mbqcPlanVertices plans ≤ K)
    (marks : Finset (Fin K)) (profile : Fin marks.card → Bool) :
    let eq := originalGraphSourceEquator plans fit marks (originalGraphProfileEquatorial marks profile)
    let E := mbqcOriginalGraphMarkedEmbedding plans eq
    Fintype.card (MBQCOriginalFourierChoice
      (fun j : Fin (mbqcPlanEdgeRounds plans) => decide (j.val ∈ mbqcOriginalMarkedFrameClocks E))) ≤
      2^(nativePhysicalProfileEquatorialCount (originalGraphActiveModeProfile (mbqcPlanVertices plans) marks) profile) := by
  intro eq E
  have hArity : eq.card = nativePhysicalProfileEquatorialCount
      (originalGraphActiveModeProfile (mbqcPlanVertices plans) marks) profile :=
    (originalGraphSourceProfileArities plans fit marks profile).1
  rw [← hArity]
  exact mbqcOriginalMarkedFrameChoices_card_le E

end

end QSampVerif.HNTest.NativeMeasurement
