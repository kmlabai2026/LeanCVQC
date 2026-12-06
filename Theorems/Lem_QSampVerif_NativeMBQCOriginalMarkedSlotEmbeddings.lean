import Theorems.Lem_QSampVerif_NativeMBQCOriginalInputChart
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceFourierStart
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourcePrefix
import Theorems.Lem_QSampVerif_ProtocolSourceFaultRoster

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HNTest HNTest.NativeMeasurement HNTest.NativeLabel
open scoped Classical

/-- The active marked positions cut off the unused tail of the original
retained source square. Their indices agree with the graph input book. -/
def mbqcOriginalActiveMarkedSlots {K : ℕ} (plans : List MBQCCopyPlan) (hFit : mbqcPlanVertices plans ≤ K)
    (defects : Finset (Fin K)) : Finset (Fin (mbqcPlanVertices plans)) :=
  Finset.univ.filter fun i => i.castLE hFit ∈ defects

theorem mbqcOriginalActiveMarkedSlots_card_le {K : ℕ} (plans : List MBQCCopyPlan) (hFit : mbqcPlanVertices plans ≤ K)
    (defects : Finset (Fin K)) : (mbqcOriginalActiveMarkedSlots plans hFit defects).card ≤ defects.card := by
  rw [← Finset.card_map (f := Fin.castLEEmb hFit)]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
  exact (Finset.mem_filter.mp hj).2

/-- The mark test on the flattened graph is exactly the mark test at
the same retained square position in the original source log. -/
theorem mbqcOriginalActiveMarkedSlots_source {r : ℕ} [NeZero r] (plans : List MBQCCopyPlan)
    (hFit : mbqcPlanVertices plans ≤ r*r) (marks : Finset (RSPTagVertex r)) (i : Fin (mbqcPlanVertices plans)) :
    i ∈ mbqcOriginalActiveMarkedSlots plans hFit (marks.map (rspTagVertexOrder r).toEmbedding) ↔
      nativeSourceGraphPrefixAddresses hFit (.inl i) ∈ marks := by
  simp only [mbqcOriginalActiveMarkedSlots, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← nativeSourceGraphPrefixAddresses_active hFit i]
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]

/-- Enumerate any marked active group in its original source order and
insert it into precisely the same live vertices used by the verifier. -/
noncomputable def mbqcOriginalGraphMarkedEmbedding (plans : List MBQCCopyPlan)
    (sites : Finset (Fin (mbqcPlanVertices plans))) :
    Fin sites.card ↪ Σ i : Fin plans.length, MBQCOriginalRosterVertex plans 0 i :=
  (sites.orderEmbOfFin rfl).toEmbedding.trans (mbqcOriginalRosterVertexOrder plans).symm.toEmbedding

theorem mbqcOriginalGraphMarkedEmbedding_slot {K : ℕ} (plans : List MBQCCopyPlan)
    (hFit : mbqcPlanVertices plans ≤ K) (sites : Finset (Fin (mbqcPlanVertices plans))) (a : Fin sites.card) :
    let v := mbqcOriginalGraphMarkedEmbedding plans sites a
    mbqcCopySourceSlot plans hFit v.1 v.2.val.1 v.2.val.2 = (sites.orderEmbOfFin rfl a).castLE hFit := by
  intro v
  have hOrder : mbqcOriginalRosterVertexOrder plans v = sites.orderEmbOfFin rfl a :=
    (mbqcOriginalRosterVertexOrder plans).apply_symm_apply _
  have hAddress := (congrArg (mbqcOriginalRosterVertexOrder plans) (Sigma.eta v)).trans hOrder
  exact (mbqcOriginalRosterVertexOrder_slot plans hFit v.1 v.2).symm.trans (congrArg (Fin.castLE hFit) hAddress)

theorem mbqcOriginalGraphMarkedEmbedding_mem {K : ℕ} (plans : List MBQCCopyPlan)
    (hFit : mbqcPlanVertices plans ≤ K) (defects : Finset (Fin K)) (sites : Finset (Fin (mbqcPlanVertices plans)))
    (hSites : sites ⊆ mbqcOriginalActiveMarkedSlots plans hFit defects) (a : Fin sites.card) :
    let v := mbqcOriginalGraphMarkedEmbedding plans sites a
    mbqcCopySourceSlot plans hFit v.1 v.2.val.1 v.2.val.2 ∈ defects := by
  intro v
  have hSlot := mbqcOriginalGraphMarkedEmbedding_slot plans hFit sites a
  change mbqcCopySourceSlot plans hFit v.1 v.2.val.1 v.2.val.2 = _ at hSlot
  exact hSlot.symm ▸ (Finset.mem_filter.mp (hSites (sites.orderEmbOfFin_mem rfl a))).2

/-- The physical graph embeddings for the two types of source
preparation have a total cardinality bounded by the marked source set. -/
theorem mbqcOriginalGraphMarkedTypes_card_le {K : ℕ} (plans : List MBQCCopyPlan)
    (hFit : mbqcPlanVertices plans ≤ K) (defects : Finset (Fin K)) (equatorial : Fin K → Prop)
    [DecidablePred equatorial] :
    let sites := mbqcOriginalActiveMarkedSlots plans hFit defects
    let equator := sites.filter fun i => equatorial (i.castLE hFit)
    let comp := sites.filter fun i => ¬ equatorial (i.castLE hFit)
    equator.card + comp.card ≤ defects.card := by
  intro sites equator comp
  exact (Finset.card_filter_add_card_filter_not (s := sites) (fun i => equatorial (i.castLE hFit))).trans_le
    (mbqcOriginalActiveMarkedSlots_card_le plans hFit defects)

/-- The type embeddings insert Fourier charges only in the public
touched copy set, on either source arm and for every frequency. -/
theorem mbqcOriginalGraphMarkedTypes_charge_zero {K : ℕ} (plans : List MBQCCopyPlan)
    (hFit : mbqcPlanVertices plans ≤ K) (defects : Finset (Fin K)) (equatorial : Fin K → Prop)
    [DecidablePred equatorial] :
    let sites := mbqcOriginalActiveMarkedSlots plans hFit defects
    let equator := sites.filter fun i => equatorial (i.castLE hFit)
    let comp := sites.filter fun i => ¬ equatorial (i.castLE hFit)
    ∀ (ν : (Fin equator.card → ZMod 8) × (Fin comp.card → ZMod 2)) (i : Fin plans.length),
    i.val ∉ mbqcPublicTouchedCopies (plans.map MBQCCopyPlan.dimensions) defects →
    mbqcOriginalRosterSourceCharge (mbqcOriginalGraphMarkedEmbedding plans equator)
      (mbqcOriginalGraphMarkedEmbedding plans comp) ν i = 0 := by
  intro sites equator comp ν i hi
  apply mbqcOriginalRosterSourceCharge_zero_of_defects hFit defects
  · exact mbqcOriginalGraphMarkedEmbedding_mem plans hFit defects equator (Finset.filter_subset ..)
  · exact mbqcOriginalGraphMarkedEmbedding_mem plans hFit defects comp (Finset.filter_subset ..)
  · exact fun h => hi ((mbqcTouchedCopies_iff_public plans defects i).mp h)

end QSampVerif
