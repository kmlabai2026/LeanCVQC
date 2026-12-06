import Theorems.Lem_QSampVerif_NativeMBQCOriginalMarkedSlotEmbeddings
import Theorems.Lem_QSampVerif_NativePhysicalMarkedFrameBudget

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 11500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms
open scoped Classical

noncomputable section

private def profileSlot {K : ℕ} (marks : Finset (Fin K)) : Fin marks.card ↪ Fin K :=
  (marks.orderIsoOfFin rfl).toEquiv.toEmbedding.trans (Function.Embedding.subtype _)

/-- The active coordinates in the marked source profile are exactly
the marked square sites in the original graph's contiguous prefix. -/
def originalGraphActiveModeProfile {K : ℕ} (m : ℕ) (marks : Finset (Fin K)) : Finset (Fin marks.card) :=
  Finset.univ.filter fun i => (profileSlot marks i).val < m

/-- Record the source mode at each marked square slot, in the original
source order. An unused slot still has its original source mode. -/
def originalGraphMarkedModeProfile {K : ℕ} (marks : Finset (Fin K)) (modes : List RSPComputationMode) :
    Fin marks.card → Bool :=
  fun i => decide (modes.getD (profileSlot marks i).val .computational = .equatorial)

private theorem profile_filter_card {K : ℕ} (plans : List MBQCCopyPlan) (fit : mbqcPlanVertices plans ≤ K)
    (marks : Finset (Fin K)) (keep : Fin K → Prop) [DecidablePred keep] :
    ((originalGraphActiveModeProfile (mbqcPlanVertices plans) marks).filter (fun i => keep (profileSlot marks i))).card =
      ((mbqcOriginalActiveMarkedSlots plans fit marks).filter (fun j => keep (j.castLE fit))).card := by
  let e := profileSlot marks
  let L := (originalGraphActiveModeProfile (mbqcPlanVertices plans) marks).filter (fun i => keep (e i))
  let R := (mbqcOriginalActiveMarkedSlots plans fit marks).filter (fun j => keep (j.castLE fit))
  have hMap : L.map e = R.map (Fin.castLEEmb fit) := by
    ext a
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
      have hMark : e i ∈ marks := (marks.orderIsoOfFin rfl i).property
      have hLt : (e i).val < mbqcPlanVertices plans := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      have hKeep : keep (e i) := (Finset.mem_filter.mp hi).2
      let j : Fin (mbqcPlanVertices plans) := ⟨(e i).val,hLt⟩
      have hj : j.castLE fit = e i := Fin.ext rfl
      refine Finset.mem_map.mpr ⟨j,?_,hj⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.symm ▸ hMark⟩,hj.symm ▸ hKeep⟩
    · intro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
      have hMark := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      let i := (marks.orderIsoOfFin rfl).symm ⟨j.castLE fit,hMark⟩
      have hi : e i = j.castLE fit :=
        congrArg Subtype.val ((marks.orderIsoOfFin rfl).apply_symm_apply ⟨j.castLE fit,hMark⟩)
      refine Finset.mem_map.mpr ⟨i,?_,hi⟩
      have hLt : (e i).val < mbqcPlanVertices plans := congrArg Fin.val hi ▸ j.isLt
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hLt⟩,hi.symm ▸ (Finset.mem_filter.mp hj).2⟩
  exact (Finset.card_map (s := L) (f := e)).symm.trans
    ((congrArg Finset.card hMap).trans (Finset.card_map (s := R) (f := Fin.castLEEmb fit)))

/-- Reindex a filter of the marked graph prefix onto its coordinates
in the original complete marked mode word. -/
theorem originalGraphActiveModeProfile_filter_card {K : ℕ} (plans : List MBQCCopyPlan)
    (fit : mbqcPlanVertices plans ≤ K) (marks : Finset (Fin K)) (keep : Fin K → Prop) [DecidablePred keep] :
    ((originalGraphActiveModeProfile (mbqcPlanVertices plans) marks).filter
      (fun i => keep ((marks.orderIsoOfFin rfl) i).val)).card =
      ((mbqcOriginalActiveMarkedSlots plans fit marks).filter (fun j => keep (j.castLE fit))).card :=
  profile_filter_card plans fit marks keep

/-- The actual equatorial and computational Fourier arities are the
two counts in the profile used by the global centered-output budget. -/
theorem originalGraphMarkedModeProfile_card {K : ℕ} (plans : List MBQCCopyPlan) (fit : mbqcPlanVertices plans ≤ K)
    (marks : Finset (Fin K)) (modes : List RSPComputationMode) :
    let active := originalGraphActiveModeProfile (mbqcPlanVertices plans) marks
    let profile := originalGraphMarkedModeProfile marks modes
    let sites := mbqcOriginalActiveMarkedSlots plans fit marks
    let mode (j : Fin (mbqcPlanVertices plans)) := decide (modes.getD j.val .computational = .computational)
    (sites.filter (fun j => mode j = false)).card = nativePhysicalProfileEquatorialCount active profile ∧
      (sites.filter (fun j => mode j = true)).card = nativePhysicalProfileComputationalCount active profile := by
  intro active profile sites mode
  have hE (j : ℕ) : (decide (modes.getD j .computational = .computational) = false) ↔
      modes.getD j .computational = .equatorial := by
    cases modes.getD j .computational <;> simp
  have hC (j : ℕ) : (decide (modes.getD j .computational = .equatorial) = false) ↔
      modes.getD j .computational = .computational := by
    cases modes.getD j .computational <;> simp
  constructor
  · unfold nativePhysicalProfileEquatorialCount
    simpa only [active,profile,originalGraphMarkedModeProfile,decide_eq_true_eq,sites,mode,hE,Fin.val_castLE] using
      (profile_filter_card plans fit marks (fun j => modes.getD j.val .computational = .equatorial)).symm
  · unfold nativePhysicalProfileComputationalCount
    simpa only [active,profile,originalGraphMarkedModeProfile,hC,sites,mode,decide_eq_true_eq,Fin.val_castLE] using
      (profile_filter_card plans fit marks (fun j => modes.getD j.val .computational = .computational)).symm

/-- Equality of two actual marked mode profiles gives the same source
mode at every marked physical vertex, for both graph and unused sites. -/
theorem originalGraphMarkedModeProfile_mode_eq {K : ℕ} (marks : Finset (Fin K)) (left right : List RSPComputationMode)
    (h : originalGraphMarkedModeProfile marks left = originalGraphMarkedModeProfile marks right)
    (site : Fin K) (hSite : site ∈ marks) : left.getD site.val .computational = right.getD site.val .computational := by
  let j := (marks.orderIsoOfFin rfl).symm ⟨site,hSite⟩
  have hJ : profileSlot marks j = site :=
    congrArg Subtype.val ((marks.orderIsoOfFin rfl).apply_symm_apply ⟨site,hSite⟩)
  have hWord := congrFun h j
  simp only [originalGraphMarkedModeProfile,hJ] at hWord
  have hInj : Function.Injective (fun a : RSPComputationMode => decide (a = .equatorial)) := by
    intro a b hAB
    cases a <;> cases b <;> simp_all
  exact hInj hWord

end

end QSampVerif.HNTest.NativeMeasurement
