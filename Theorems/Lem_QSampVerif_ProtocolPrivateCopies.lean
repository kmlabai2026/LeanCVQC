import Theorems.Lem_QSampVerif_ProtocolPreparationGeometry
import Theorems.Lem_QSampVerif_MBQCPrivateCopyPlans
import Theorems.Lem_QSampVerif_MBQCCopyReveal

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HNTest

/-- Private tape for one run. The order bit is shared across its copies
and the color tape is independent of the positions selected as traps. -/
structure PreparationRunTape (k : PreparationTreeKind) (ell precision : ℕ) where
  order : Bool
  priorities : Qubits (k.copies ell * (2*k.copies ell+precision))
  colors : Qubits (k.copies ell)

noncomputable def PreparationRunTape.trapMask {k : PreparationTreeKind} {ell bits : ℕ}
    (tape : PreparationRunTape k ell bits) : FixedSelection (k.copies ell) (k.realCopies ell) :=
  permutationSelection (by unfold PreparationTreeKind.copies; omega)
    (priorityOrder (priorityTapeEquiv _ _ tape.priorities))

/-- Convert the private gate recipe and the tape to the real/trap copies
in their original physical order. -/
noncomputable def preparationRunPlans {k : PreparationTreeKind} {ell bits : ℕ} (v : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (tape : PreparationRunTape k ell bits) : List MBQCCopyPlan :=
  let real := fixedGateSlotCopyPlan (k.preparationSlots v π tape.order) none
  mbqcPrivateCopyPlans real.shape.rows real.shape.columns real.angles tape.trapMask.val tape.colors

theorem preparationRunPlans_geometry {k : PreparationTreeKind} {ell bits : ℕ} (v : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (tape : PreparationRunTape k ell bits) :
    (preparationRunPlans v π tape).map MBQCCopyPlan.dimensions =
      List.replicate (k.copies ell) (k.dimensions v) := by
  let real := fixedGateSlotCopyPlan (k.preparationSlots v π tape.order) none
  change (mbqcPrivateCopyPlans real.shape.rows real.shape.columns real.angles tape.trapMask.val tape.colors).map
    (fun p => (p.shape.rows,p.shape.columns)) = _
  rw [mbqcPrivateCopyPlans_geometry,(k.preparationCopyGeometry v π tape.order none).1]

theorem preparationRunPlans_valid {k : PreparationTreeKind} {ell bits : ℕ} (v : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (tape : PreparationRunTape k ell bits) :
    ∀ p ∈ preparationRunPlans v π tape, p.Valid := by
  let real := fixedGateSlotCopyPlan (k.preparationSlots v π tape.order) none
  have hp : real.angles.length = real.shape.rows*real.shape.columns :=
    (k.preparationCopyGeometry v π tape.order none).2 rfl
  exact mbqcPrivateCopyPlans_valid _ _ _ _ _ hp

/-- One tape per roster entry. Using an indexed tape keeps the colors and
order of distinct trees separate even for identical resource types. -/
inductive PreparationRosterTape (ell precision : ℕ) : List PreparationTreeKind → Type
  | nil : PreparationRosterTape ell precision []
  | cons {k : PreparationTreeKind} {ks : List PreparationTreeKind}
      (tape : PreparationRunTape k ell precision) (tail : PreparationRosterTape ell precision ks) :
      PreparationRosterTape ell precision (k::ks)

noncomputable def PreparationRosterTape.plans {ell bits : ℕ} (v : ℕ) (π : Equiv.Perm (Fin (3*7^v))) :
    {ks : List PreparationTreeKind} → PreparationRosterTape ell bits ks → List MBQCCopyPlan
  | _,.nil => []
  | _,.cons t ts => preparationRunPlans v π t ++ ts.plans v π

theorem PreparationRosterTape.plans_geometry {ell bits : ℕ} (v : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) {ks : List PreparationTreeKind} (tape : PreparationRosterTape ell bits ks) :
    (tape.plans v π).map MBQCCopyPlan.dimensions = preparationGeometry v ell ks := by
  induction tape with
  | nil => rfl
  | cons t tail ih =>
    rw [PreparationRosterTape.plans,List.map_append,preparationRunPlans_geometry,ih]
    rfl

theorem PreparationRosterTape.plans_valid {ell bits : ℕ} (v : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) {ks : List PreparationTreeKind} (tape : PreparationRosterTape ell bits ks) :
    ∀ p ∈ tape.plans v π, p.Valid := by
  induction tape with
  | nil => simp [PreparationRosterTape.plans]
  | cons t tail ih =>
    intro p hp
    change p ∈ preparationRunPlans v π t ++ tail.plans v π at hp
    exact (List.mem_append.mp hp).elim (preparationRunPlans_valid v π t p) (ih p)

private theorem selectionCount_word (n : ℕ) (w : Qubits n) :
    selectionCount n w = ((List.ofFn w).filter id).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [selectionCount,List.ofFn_succ,List.filter_cons,ih (Fin.tail w)]
    cases w 0 <;> simp [Nat.add_comm] <;> rfl

theorem preparationRunPlans_realPositions {k : PreparationTreeKind} {ell bits : ℕ} (v : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (tape : PreparationRunTape k ell bits) :
    (mbqcRealPositions (preparationRunPlans v π tape)).length = k.realCopies ell := by
  let n := k.copies ell
  let trap : Qubits n := tape.trapMask.val
  let p := preparationRunPlans v π tape
  have hLen : p.length = n := List.length_ofFn
  have hMask : mbqcRealMask p = List.ofFn (fun i => !(trap i)) := by
    change (List.ofFn _).map (fun q : MBQCCopyPlan => q.choice.isReal) = _
    rw [List.map_ofFn]
    congr 1
    funext i
    change (mbqcPrivateCopyPlan _ _ _ (trap i) (tape.colors i)).choice.isReal = !(trap i)
    cases trap i <;> rfl
  have hRange : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp only [List.getElem_map,List.getElem_range,List.getElem_finRange]
      rfl
  have hAt (i : Fin n) : (List.ofFn (fun j => !(trap j))).getD i.val false = !(trap i) := by
    rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
  have hReal : (mbqcRealPositions p).length = ((List.ofFn trap).filter (!·)).length := by
    unfold mbqcRealPositions
    rw [hLen,hRange,hMask,List.filter_map,List.length_map]
    simp only [Function.comp_def,hAt]
    simp only [List.ofFn_eq_map,List.filter_map,List.length_map,Function.comp_def]
  have hTrap : ((List.ofFn trap).filter id).length = k.realCopies ell :=
    (selectionCount_word n trap).symm.trans tape.trapMask.property
  have hSum := List.length_eq_length_filter_add (l := List.ofFn trap) id
  change (List.ofFn trap).length = ((List.ofFn trap).filter id).length + ((List.ofFn trap).filter (!·)).length at hSum
  rw [List.length_ofFn,hTrap,← hReal] at hSum
  change 2*k.realCopies ell = _ at hSum
  exact Nat.add_left_cancel (by simpa only [Nat.two_mul] using hSum.symm)

/-- Once the terminal pad conversions are complete, the reveal contains
every real copy because each run supplies exactly its tree's leaf count. -/
theorem preparationRunPlans_revealsEveryReal {k : PreparationTreeKind} {ell bits : ℕ} (v : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (tape : PreparationRunTape k ell bits) :
    let p := preparationRunPlans v π tape
    mbqcRunReveal (k.realCopies ell) p = tup [mbqcRealMask p,tup ((mbqcRealPositions p).map unary)] := by
  intro p
  rw [mbqcRunReveal,List.take_of_length_le (preparationRunPlans_realPositions v π tape).le]

end QSampVerif
