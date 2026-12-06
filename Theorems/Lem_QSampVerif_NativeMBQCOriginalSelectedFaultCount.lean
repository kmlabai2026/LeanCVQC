import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentTrapBank
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterRealOutput

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

private abbrev I (plans : List MBQCCopyPlan) := Fin plans.length
private abbrev W := NativeMeasuredWord

/-- The selected leaves requiring arbitrary clear factors inject into
the union of the original source-charged copies and the detectable
physical Pauli support in their public preparation bank. -/
theorem mbqcOriginalSelectedFaultCount_le {A : Type*} [Fintype A] (plans : List MBQCCopyPlan)
    (selected : A ↪ I plans) (bank changed : Finset (I plans))
    (q : ∀ j, W (mbqcOriginalRosterGraphWidth plans j) × W (mbqcOriginalRosterGraphWidth plans j))
    (hBank : ∀ a, selected a ∈ bank) :
    let flip := mbqcOriginalRosterSiteFlip plans q
    let bad := (Finset.univ : Finset A).filter (fun a => selected a ∈ changed ∨ ∃ j, flip (selected a) j = true)
    bad.card ≤ (bank ∩ changed).card + (mbqcOriginalRosterDetectableSupport plans bank changed q).card := by
  classical
  intro flip bad
  let support := mbqcOriginalRosterDetectableSupport plans bank changed q
  let image := bad.map selected
  have hImage : image ⊆ (bank ∩ changed) ∪ support := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
    by_cases hChanged : selected a ∈ changed
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hBank a,hChanged⟩)
    · have hFlip : ∃ j, flip (selected a) j = true := ((Finset.mem_filter.mp ha).2.resolve_left hChanged)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hBank a,hChanged,hFlip⟩)
  calc
    bad.card = image.card := (Finset.card_map selected).symm
    _ ≤ ((bank ∩ changed) ∪ support).card := Finset.card_le_card hImage
    _ ≤ (bank ∩ changed).card + support.card := Finset.card_union_le ..

end QSampVerif
