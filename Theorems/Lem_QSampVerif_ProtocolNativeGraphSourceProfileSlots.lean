import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceCommonCharge
import Theorems.Lem_QSampVerif_ProtocolOriginalMarkedModeProfile

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10400

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

noncomputable section

/-- Extend an original marked mode word to the chronological square
coordinates used by the graph's source Fourier descriptions. -/
def originalGraphProfileEquatorial {K : ℕ} (marks : Finset (Fin K)) (profile : Fin marks.card → Bool)
    (slot : Fin K) : Prop :=
  if h : slot ∈ marks then profile ((marks.orderIsoOfFin rfl).symm ⟨slot,h⟩) = true else False

theorem originalGraphProfileEquatorial_of_mem {K : ℕ} (marks : Finset (Fin K)) (modes : List RSPComputationMode)
    (profile : Fin marks.card → Bool) (hProfile : originalGraphMarkedModeProfile marks modes = profile)
    (slot : Fin K) (hSlot : slot ∈ marks) :
    originalGraphProfileEquatorial marks profile slot ↔ modes.getD slot.val .computational = .equatorial := by
  unfold originalGraphProfileEquatorial
  rw [dif_pos hSlot,← hProfile]
  let a := (marks.orderIsoOfFin rfl).symm ⟨slot,hSlot⟩
  have h := (marks.orderIsoOfFin rfl).apply_symm_apply ⟨slot,hSlot⟩
  unfold originalGraphMarkedModeProfile
  change decide (modes.getD ((marks.orderIsoOfFin rfl) a).val.val .computational = .equatorial) = true ↔ _
  rw [show (marks.orderIsoOfFin rfl) a = ⟨slot,hSlot⟩ from h,decide_eq_true_eq]

/-- The original fixed profile fiber uses exactly the two charged slot
sets read by the authenticated raw source cell at every actual roster. -/
theorem originalGraphSourceProfileSlots_eq {K : ℕ}
    (p : List MBQCCopyPlan) (hFit : mbqcPlanVertices p ≤ K) (marks : Finset (Fin K))
    (modes : List RSPComputationMode) (profile : Fin marks.card → Bool)
    (hProfile : originalGraphMarkedModeProfile marks modes = profile) :
    let mode (j : Fin (mbqcPlanVertices p)) := decide (modes.getD j.val .computational = .computational)
    let charged := mbqcOriginalActiveMarkedSlots p hFit marks
    let equatorial := originalGraphProfileEquatorial marks profile
    originalGraphSourceEquator p hFit marks equatorial = charged.filter (fun j => mode j = false) ∧
    originalGraphSourceComp p hFit marks equatorial = charged.filter (fun j => mode j = true) := by
  intro mode charged equatorial
  have hEquation (j : Fin (mbqcPlanVertices p)) (hj : j ∈ charged) :
      equatorial (j.castLE hFit) ↔ modes.getD j.val .computational = .equatorial :=
    originalGraphProfileEquatorial_of_mem marks modes profile hProfile (j.castLE hFit) (Finset.mem_filter.mp hj).2
  have hMode (j : Fin (mbqcPlanVertices p)) (hj : j ∈ charged) :
      (equatorial (j.castLE hFit) ↔ mode j = false) ∧
      (¬ equatorial (j.castLE hFit) ↔ mode j = true) := by
    rw [hEquation j hj]
    unfold mode
    cases modes.getD j.val .computational <;> simp
  constructor
  · ext j
    change j ∈ charged.filter (fun j => equatorial (j.castLE hFit)) ↔ j ∈ _
    simp only [Finset.mem_filter]
    exact and_congr_right (fun h => (hMode j h).1)
  · ext j
    change j ∈ charged.filter (fun j => ¬ equatorial (j.castLE hFit)) ↔ j ∈ _
    simp only [Finset.mem_filter]
    exact and_congr_right (fun h => (hMode j h).2)

end

end QSampVerif.HNTest.NativeMeasurement
