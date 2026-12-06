import Theorems.Lem_QSampVerif_ProtocolOriginalFourCCZDecoration
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestPartition

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode
open scoped Classical Matrix

noncomputable section

private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Columns (v d : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → Word (jobs[j].resourceRows v) → ℂ

private def originalRosterFourRoots (jobs : List PreparationTreeKind) (d : ℕ) :
    FourJobs jobs ≃ {a : PreparationRosterLeaf d jobs // jobs[a.1] ≠ .ccz ∧ a.2.val = 0} :=
  Equiv.ofBijective (fun j => ⟨⟨originalRosterJobIndex jobs j,originalRosterRootLeaf d j⟩,
    originalRosterJobIndex_four j,rfl⟩) (by
    constructor
    · intro i j h
      have he := congrArg (fun a : {l : PreparationRosterLeaf d jobs // jobs[l.1] ≠ .ccz ∧ l.2.val = 0} =>
        a.val.1) h
      exact (originalRosterJobEquiv jobs).injective (Subtype.ext he)
    · rintro ⟨⟨j,l⟩,hFour,hZero⟩
      obtain ⟨i,hi⟩ := (originalRosterJobEquiv jobs).surjective ⟨j,hFour⟩
      have hj : originalRosterJobIndex jobs i = j := congrArg Subtype.val hi
      subst j
      have hl : originalRosterRootLeaf d i = l := Fin.ext hZero.symm
      exact ⟨i,Subtype.ext (congrArg (Sigma.mk (originalRosterJobIndex jobs i)) hl)⟩)

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- Fill the selected surviving Four addresses with their original bare
columns and keep the given arbitrary unopened CCZ columns. -/
def originalRosterAfterFourColumns (columns : Columns v d jobs) : Columns v d jobs :=
  fun j l => if jobs[j] = .ccz then columns j l else
    wordPadMatrix (distillationReplayKey (jobs[j].distillationOrientation v) (R.originalLeafPads j) 0 d) *ᵥ
      jobs[j].plainResourceColumn v (R.originalJobSecret j) π

theorem originalRosterAfterFourColumns_root (columns : Columns v d jobs) (j : FourJobs jobs) :
    R.originalRosterAfterFourColumns columns (originalRosterJobIndex jobs j) (originalRosterRootLeaf d j) =
      R.originalRosterPaddedRoot j := by
  unfold originalRosterAfterFourColumns originalRosterPaddedRoot
  rw [if_neg (originalRosterJobIndex_four j),R.originalRosterKeyTape_kept]
  rfl

theorem originalRosterAfterFourColumns_ccz (columns : Columns v d jobs)
    (j : Fin jobs.length) (l : Fin (jobs[j].realCopies d)) (h : jobs[j] = .ccz) :
    R.originalRosterAfterFourColumns columns j l = columns j l := by
  unfold originalRosterAfterFourColumns
  rw [if_pos h]

/-- The fixed outside basis ket refers only to wires outside the
prepared Four roots and every unopened original CCZ leaf. -/
def originalRosterAfterFourCCZBlank : QState ambient :=
  fun x => if (R.originalRosterAfterFourCCZBasis x).2 = (fun _ => false) then 1 else 0

theorem originalRosterAfterFourCCZBlank_away :
    SupportedAwayFrom (forestSelectedWires R.originalWirePlacement isPreparedLeaf)
      R.originalRosterAfterFourCCZBlank := by
  intro x y h
  unfold originalRosterAfterFourCCZBlank
  have hOutside : (R.originalRosterAfterFourCCZBasis x).2 = (R.originalRosterAfterFourCCZBasis y).2 := by
    funext w
    rw [R.originalRosterAfterFourCCZBasis_outside,R.originalRosterAfterFourCCZBasis_outside]
    exact h _ (R.originalRosterAfterFourCCZOutside_disjoint w)
  rw [hOutside]

private theorem originalRosterAfterFourCCZOutside_blank_iff (x : Qubits ambient) :
    (R.originalRosterAfterFourCCZBasis x).2 = (fun _ => false) ↔
      ∀ w ∉ forestSelectedWires R.originalWirePlacement isPreparedLeaf, x w = false := by
  constructor
  · intro h w hw
    let outside := R.originalRosterAfterFourCCZOutsideIndex w hw
    have hValue := (R.originalRosterAfterFourCCZBasis_outside x outside).symm.trans (congrFun h outside)
    rw [R.originalRosterAfterFourCCZOutsideIndex_val] at hValue
    exact hValue
  · intro h
    funext w
    rw [R.originalRosterAfterFourCCZBasis_outside]
    exact h _ (R.originalRosterAfterFourCCZOutside_disjoint w)

/-- Replacing hidden pad words on the original unchanged wire
placement preserves the physical embedding of the two prepared banks. -/
theorem originalRosterAfterFourCCZPlacement_eq_of_wirePlacement {bits' base' sourceRounds' : ℕ}
    {π' : Equiv.Perm (Fin (3*7^v))} {tapes' keys' : List Str}
    (Q : FourRosterReplay v d bits' base' ambient sourceRounds' gates reports π' jobs tapes' keys')
    (hPlace : R.originalWirePlacement = Q.originalWirePlacement) :
    R.originalRosterAfterFourCCZPlacement = Q.originalRosterAfterFourCCZPlacement := by
  ext x z
  rw [R.originalRosterAfterFourCCZPlacement_entry,Q.originalRosterAfterFourCCZPlacement_entry,
    R.originalRosterAfterFourCCZWords_eq_of_wirePlacement Q hPlace]
  have hOutside : (R.originalRosterAfterFourCCZBasis x).2 = (fun _ => false) ↔
      (Q.originalRosterAfterFourCCZBasis x).2 = (fun _ => false) := by
    rw [R.originalRosterAfterFourCCZOutside_blank_iff,Q.originalRosterAfterFourCCZOutside_blank_iff,hPlace]
  simp only [hOutside]

theorem originalRosterAfterFourCCZOuter_eq_of_wirePlacement {bits' base' sourceRounds' : ℕ}
    {π' : Equiv.Perm (Fin (3*7^v))} {tapes' keys' : List Str}
    (Q : FourRosterReplay v d bits' base' ambient sourceRounds' gates reports π' jobs tapes' keys')
    (hPlace : R.originalWirePlacement = Q.originalWirePlacement)
    {S O : Type*} [Fintype S] (η : S → ℂ)
    (G : Matrix O (FourOriginalRosterWords d (originalRosterWidth jobs v)
      ((fourPreparationJobIndices jobs).length * (fourTreeNodeOrder d).length) ×
      ((OriginalRosterCCZRows v d jobs → Bool) × S)) ℂ) :
    R.originalRosterAfterFourCCZOuter η G = Q.originalRosterAfterFourCCZOuter η G := by
  unfold originalRosterAfterFourCCZOuter
  rw [R.originalRosterAfterFourCCZPlacement_eq_of_wirePlacement Q hPlace]

/-- The physical clean cut is the original prepared roster, with the
actual CNOT decoration on the Four roots, arbitrary CCZ leaves, and
the unchanged outside amplitude. -/
theorem originalRosterAfterFourCCZDecoratedCipher_forest (columns : Columns v d jobs) (x : Qubits ambient) :
    R.originalRosterAfterFourCCZDecoratedCipher columns x =
      forestSelectedProduct R.originalWirePlacement isPreparedLeaf
        (decorateRoster (R.originalRosterAfterFourColumns columns)) x * R.originalRosterAfterFourCCZBlank x := by
  let keep := fun (_ : PreparationRosterLeaf d jobs) => True
  have hForest := R.originalRosterDecorated_jointProduct (R.originalRosterAfterFourColumns columns)
    (R.originalRosterAfterFourColumns_root columns) keep x
  have hRoots :
      (∏ j : FourJobs jobs, R.preparedLeaf (originalRosterJobIndex jobs j) (originalRosterRootLeaf d j)
        (R.originalRosterRootWord j x)) =
        forestSelectedProduct R.originalWirePlacement
          (fun a : PreparationRosterLeaf d jobs => jobs[a.1] ≠ .ccz ∧ a.2.val = 0) R.preparedLeaf x := by
    let e := originalRosterFourRoots jobs d
    unfold forestSelectedProduct
    refine (Equiv.prod_comp e (fun a => forestColumn R.originalWirePlacement R.preparedLeaf a.val x)).trans ?_
    exact (Finset.prod_subtype (p := fun a : PreparationRosterLeaf d jobs => jobs[a.1] ≠ .ccz ∧ a.2.val = 0)
      _ (fun _ => by simp only [Finset.mem_filter,Finset.mem_univ,true_and])
      (fun a => forestColumn R.originalWirePlacement R.preparedLeaf a x)).symm
  have hCCZ :
      forestSelectedProduct R.originalWirePlacement (fun a : PreparationRosterLeaf d jobs => jobs[a.1] = .ccz)
        (R.originalRosterAfterFourColumns columns) x =
        forestSelectedProduct R.originalWirePlacement (fun a : PreparationRosterLeaf d jobs => jobs[a.1] = .ccz)
          columns x := by
    unfold forestSelectedProduct
    apply Finset.prod_congr rfl
    intro a ha
    have hc := (@Finset.mem_filter (PreparationRosterLeaf d jobs) (fun a => jobs[a.1] = .ccz)
      (fun a => Classical.propDecidable (jobs[a.1] = .ccz)) Finset.univ a).mp ha |>.2
    unfold forestColumn
    rw [R.originalRosterAfterFourColumns_ccz columns a.1 a.2 hc]
  simp only [keep,and_true,hCCZ] at hForest
  unfold originalRosterAfterFourCCZDecoratedCipher originalRosterAfterFourCCZBlank
  rw [hRoots,← hForest]
  exact mul_comm _ _

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
