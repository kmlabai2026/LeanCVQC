import Theorems.Lem_QSampVerif_ProtocolOriginalRankedTrapCoins
import Theorems.Lem_QSampVerif_ProtocolRosterPlans
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterGeometryTrap

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

noncomputable section

/-- The literal job word with a given exact order, rank permutation, and
trap colors. These fields are encoded at their original coin offsets. -/
def originalRankedPreparationRun (k : PreparationTreeKind) (ell bits : ℕ) (order : Bool)
    (rank : Equiv.Perm (Fin (k.copies ell))) (colors : Fin (k.copies ell) → Bool) : PreparationRunTape k ell bits :=
  let slot : PreparationCoinSlot := ⟨1,k.copies ell,k.copies ell⟩
  preparationRunTapeFromWord k ell bits (List.ofFn (slot.encode bits ((fun _ => order),colors) rank))

/-- The original rank/color job inside its unchanged physical roster. -/
def originalRankedPreparationPlans (k : PreparationTreeKind) (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (before after : List MBQCCopyPlan) (order : Bool) (rank : Equiv.Perm (Fin (k.copies ell)))
    (colors : Fin (k.copies ell) → Bool) : List MBQCCopyPlan :=
  before ++ preparationRunPlans v π (originalRankedPreparationRun k ell bits order rank colors) ++ after

/-- One original tape slot occupies exactly its literal block in the
full decoded preparation roster. -/
theorem preparationRosterPlans_oneRun (k : PreparationTreeKind) (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobsBefore jobsAfter : List PreparationTreeKind) (tapesBefore tapesAfter : List Str)
    (hBefore : jobsBefore.length = tapesBefore.length) (order : Bool) (rank : Equiv.Perm (Fin (k.copies ell)))
    (colors : Fin (k.copies ell) → Bool) :
    let slot : PreparationCoinSlot := ⟨1,k.copies ell,k.copies ell⟩
    preparationRosterPlans v ell bits π (jobsBefore++k::jobsAfter)
      (tapesBefore++List.ofFn (slot.encode bits ((fun _ => order),colors) rank)::tapesAfter) =
    originalRankedPreparationPlans k v ell bits π
      (preparationRosterPlans v ell bits π jobsBefore tapesBefore) (preparationRosterPlans v ell bits π jobsAfter tapesAfter)
      order rank colors := by
  intro slot
  unfold preparationRosterPlans originalRankedPreparationPlans originalRankedPreparationRun
  rw [List.zip_append hBefore,List.flatMap_append,List.zip_cons_cons,List.flatMap_cons,List.append_assoc]

private theorem originalRankedPreparationPlans_length (k : PreparationTreeKind) (v ell bits : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (before after : List MBQCCopyPlan) (order : Bool)
    (rank : Equiv.Perm (Fin (k.copies ell))) (colors : Fin (k.copies ell) → Bool) :
    (originalRankedPreparationPlans k v ell bits π before after order rank colors).length = before.length+k.copies ell+after.length := by
  unfold originalRankedPreparationPlans preparationRunPlans mbqcPrivateCopyPlans
  simp only [List.length_append,List.length_ofFn]

/-- The exact physical index of one copy within a ranked original job. -/
def originalRankedPreparationCopy (k : PreparationTreeKind) (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (before after : List MBQCCopyPlan) (order : Bool) (rank : Equiv.Perm (Fin (k.copies ell)))
    (colors : Fin (k.copies ell) → Bool) :
    Fin (k.copies ell) ↪ Fin (originalRankedPreparationPlans k v ell bits π before after order rank colors).length where
  toFun i := ⟨before.length+i.val,by
    rw [originalRankedPreparationPlans_length]
    have := i.isLt
    omega⟩
  inj' := fun i j h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

/-- The public geometry and physical copy indices are fixed across the
original ranked and colored alternatives at the same job slot. -/
theorem originalRankedPreparationPlans_geometry (k : PreparationTreeKind) (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (before after : List MBQCCopyPlan) (order : Bool) (r s : Equiv.Perm (Fin (k.copies ell)))
    (a b : Fin (k.copies ell) → Bool) :
    (originalRankedPreparationPlans k v ell bits π before after order r a).map MBQCCopyPlan.dimensions =
      (originalRankedPreparationPlans k v ell bits π before after order s b).map MBQCCopyPlan.dimensions := by
  simp only [originalRankedPreparationPlans,List.map_append,preparationRunPlans_geometry]

private theorem originalRankedPreparationPlans_at (k : PreparationTreeKind) (v ell bits : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (before after : List MBQCCopyPlan) (order : Bool)
    (rank : Equiv.Perm (Fin (k.copies ell))) (colors : Fin (k.copies ell) → Bool) (i : Fin (k.copies ell)) :
    let run := originalRankedPreparationRun k ell bits order rank colors
    let real := fixedGateSlotCopyPlan (k.preparationSlots v π run.order) none
    let plans := originalRankedPreparationPlans k v ell bits π before after order rank colors
    let address := originalRankedPreparationCopy k v ell bits π before after order rank colors
    plans[address i] = mbqcPrivateCopyPlan real.shape.rows real.shape.columns real.angles (run.trapMask.val i) (run.colors i) := by
  intro run real plans address
  have hLen : (preparationRunPlans v π run).length = k.copies ell := List.length_ofFn
  have hI : before.length+i.val < (before++preparationRunPlans v π run++after).length := (address i).isLt
  change (before++preparationRunPlans v π run++after)[before.length+i.val]'hI = _
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hI,List.append_assoc,List.getElem?_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left,List.getElem?_append_left (hLen.symm ▸ i.isLt),List.getElem?_eq_getElem (hLen.symm ▸ i.isLt)]
  unfold preparationRunPlans mbqcPrivateCopyPlans
  rw [List.getElem_ofFn]

/-- The trap color of a literal ranked job is read at its original
exact private bit. -/
theorem originalRankedPreparationRun_colors (k : PreparationTreeKind) (ell bits : ℕ) (order : Bool)
    (rank : Equiv.Perm (Fin (k.copies ell))) (colors : Fin (k.copies ell) → Bool) :
    (originalRankedPreparationRun k ell bits order rank colors).colors = colors := by
  have h := preparationRunTapeFromWord_decoded k ell bits
    ((⟨1,k.copies ell,k.copies ell⟩ : PreparationCoinSlot).encode bits ((fun _ => order),colors) rank)
  dsimp only at h
  rw [PreparationCoinSlot.decode_encode] at h
  exact h.2.1

/-- A sampled trap has exactly its original private color and graph
choice at the fixed physical copy location. -/
theorem originalRankedPreparationPlans_trap (k : PreparationTreeKind) (v ell bits : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (before after : List MBQCCopyPlan) (order : Bool)
    (rank : Equiv.Perm (Fin (k.copies ell))) (colors : Fin (k.copies ell) → Bool) (i : Fin (k.copies ell)) :
    let run := originalRankedPreparationRun k ell bits order rank colors
    let plans := originalRankedPreparationPlans k v ell bits π before after order rank colors
    let address := originalRankedPreparationCopy k v ell bits π before after order rank colors
    i ∈ originalRunSelectionFinset run.trapMask →
    plans[address i].shape.trapColor = some (colors i) ∧ plans[address i].choice = .trap (colors i) := by
  intro run plans address hTrap
  have hColor : run.colors = colors := originalRankedPreparationRun_colors k ell bits order rank colors
  have hBit : run.trapMask.val i = true := (Finset.mem_filter.mp hTrap).2
  have hAt := originalRankedPreparationPlans_at k v ell bits π before after order rank colors i
  change _ = _ at hAt
  rw [hAt,hBit,hColor]
  exact ⟨rfl,rfl⟩

end

end QSampVerif.HNTest.NativeMeasurement
