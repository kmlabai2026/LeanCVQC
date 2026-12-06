import Theorems.Lem_QSampVerif_NativeFourLiveSchedule
import Theorems.Lem_QSampVerif_NativeFourOriginalKeyTape

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 9000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev LocalRounds (d : ℕ) := (fourTreeNodeOrder d).length

/-- Distinct-width jobs occupy consecutive blocks of the original Four
clock. Earlier roots and all later leaves remain on the live chart. -/
def fourOriginalRosterProgress {jobs : ℕ} (d k : ℕ) (j : Fin jobs) : ℕ :=
  min (LocalRounds d) (k-j.val*LocalRounds d)

theorem fourOriginalRosterProgress_end {jobs : ℕ} (d : ℕ) (j : Fin jobs) :
    fourOriginalRosterProgress d (jobs*LocalRounds d) j = LocalRounds d := by
  unfold fourOriginalRosterProgress
  have h := Nat.mul_le_mul_right (LocalRounds d) (Nat.succ_le_of_lt j.isLt)
  rw [Nat.succ_mul] at h
  exact Nat.min_eq_left (by omega)

private theorem fourOriginalRosterRounds_pos {jobs d k : ℕ} (h : k < jobs*LocalRounds d) :
    0 < LocalRounds d := by
  by_contra! hm
  have hz : LocalRounds d = 0 := Nat.eq_zero_of_le_zero hm
  simp [hz] at h

/-- The actual native total window selects one Four job at each round. -/
def fourOriginalRosterJob {jobs d k : ℕ} (h : k < jobs*LocalRounds d) : Fin jobs :=
  ⟨k/LocalRounds d,(Nat.div_lt_iff_lt_mul (fourOriginalRosterRounds_pos h)).2 h⟩

theorem fourOriginalRosterProgress_current {jobs d k : ℕ} (h : k < jobs*LocalRounds d) :
    fourOriginalRosterProgress d k (fourOriginalRosterJob h) = k%LocalRounds d := by
  have ht := fourOriginalRosterRounds_pos h
  have hMod := Nat.mod_add_div k (LocalRounds d)
  rw [Nat.mul_comm (LocalRounds d)] at hMod
  have hLt := Nat.mod_lt k ht
  unfold fourOriginalRosterProgress
  change min (LocalRounds d) (k-k/LocalRounds d*LocalRounds d) = _
  rw [show k-k/LocalRounds d*LocalRounds d = k%LocalRounds d by omega,Nat.min_eq_right hLt.le]

theorem fourOriginalRosterProgress_next {jobs d k : ℕ} (h : k < jobs*LocalRounds d) :
    fourOriginalRosterProgress d (k+1) (fourOriginalRosterJob h) = k%LocalRounds d+1 := by
  have ht := fourOriginalRosterRounds_pos h
  have hMod := Nat.mod_add_div k (LocalRounds d)
  rw [Nat.mul_comm (LocalRounds d)] at hMod
  have hLt := Nat.mod_lt k ht
  unfold fourOriginalRosterProgress
  change min (LocalRounds d) (k+1-k/LocalRounds d*LocalRounds d) = _
  rw [show k+1-k/LocalRounds d*LocalRounds d = k%LocalRounds d+1 by omega,Nat.min_eq_right (by omega)]

theorem fourOriginalRosterProgress_away {jobs d k : ℕ} (h : k < jobs*LocalRounds d)
    (j : Fin jobs) (hj : j ≠ fourOriginalRosterJob h) :
    fourOriginalRosterProgress d (k+1) j = fourOriginalRosterProgress d k j := by
  have ht := fourOriginalRosterRounds_pos h
  have hQ := Nat.mod_add_div k (LocalRounds d)
  rw [Nat.mul_comm (LocalRounds d)] at hQ
  have hL := Nat.mod_lt k ht
  have hNe : j.val ≠ k/LocalRounds d := fun e => hj (Fin.ext e)
  rcases lt_or_gt_of_ne hNe with hl | hg
  · have hB := Nat.mul_le_mul_right (LocalRounds d) (Nat.succ_le_of_lt hl)
    rw [Nat.succ_mul] at hB
    have hBefore : LocalRounds d ≤ k-j.val*LocalRounds d := by omega
    have hAfter : LocalRounds d ≤ k+1-j.val*LocalRounds d := by omega
    change min (LocalRounds d) (k+1-j.val*LocalRounds d) = min (LocalRounds d) (k-j.val*LocalRounds d)
    rw [Nat.min_eq_left hBefore,Nat.min_eq_left hAfter]
  · have hB := Nat.mul_le_mul_right (LocalRounds d) (Nat.succ_le_of_lt hg)
    rw [Nat.succ_mul] at hB
    have hBefore : k ≤ j.val*LocalRounds d := by omega
    have hAfter : k+1 ≤ j.val*LocalRounds d := by omega
    change min (LocalRounds d) (k+1-j.val*LocalRounds d) = min (LocalRounds d) (k-j.val*LocalRounds d)
    rw [Nat.sub_eq_zero_of_le hBefore,Nat.sub_eq_zero_of_le hAfter]

/-- The exact physical live leaf words of all original Four jobs at the
same global native cut, with arbitrary word width for each job. -/
abbrev FourOriginalRosterWords {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ) (k : ℕ) :=
  ∀ j : Fin jobs, FourOriginalTreeWords d (width j) (fourOriginalRosterProgress d k j)

noncomputable instance {jobs : ℕ} (d : ℕ) (width : Fin jobs → ℕ) (k : ℕ) :
    Fintype (FourOriginalRosterWords d width k) := Fintype.ofFinite _

theorem fourOriginalRosterNodeRange {jobs d k : ℕ} (h : k < jobs*LocalRounds d) :
    k%LocalRounds d < LocalRounds d :=
  Nat.mod_lt _ (fourOriginalRosterRounds_pos h)

private abbrev fourOriginalRosterPrefix {jobs d k : ℕ} (_h : k < jobs*LocalRounds d) :=
  (fourTreeNodeOrder d).take (k%LocalRounds d)

private abbrev fourOriginalRosterNode {jobs d k : ℕ} (h : k < jobs*LocalRounds d) : FourTreeNode d :=
  (fourTreeNodeOrder d)[k%LocalRounds d]'(fourOriginalRosterNodeRange h)

/-- The actual untouched words of the current job and all other jobs. -/
abbrev FourOriginalRosterSpectators {jobs d k : ℕ} (width : Fin jobs → ℕ) (h : k < jobs*LocalRounds d) :=
  (FourOriginalUntouched (fourOriginalRosterPrefix h) (fourOriginalRosterNode h) → Word (width (fourOriginalRosterJob h))) ×
    (∀ j : {i : Fin jobs // i ≠ fourOriginalRosterJob h}, FourOriginalTreeWords d (width j.val) (fourOriginalRosterProgress d k j.val))

/-- The original width and all untouched words match across each global
physical node in the mixed-width Four roster. -/
noncomputable def fourOriginalRosterBefore {jobs d k : ℕ} (width : Fin jobs → ℕ) (h : k < jobs*LocalRounds d) :
    FourOriginalRosterWords d width k ≃ (Fin 4 → Word (width (fourOriginalRosterJob h))) × FourOriginalRosterSpectators width h :=
  let i := fourOriginalRosterJob h
  let w := width i
  let focus := (Equiv.cast (congrArg (FourOriginalTreeWords d w) (fourOriginalRosterProgress_current h))).trans
    (fourOriginalBeforeWords (fourOriginalTree_prefix (fourOriginalRosterNodeRange h)) w)
  ((Equiv.piSplitAt i _).trans (focus.prodCongr (Equiv.refl _))).trans (Equiv.prodAssoc _ _ _)

/-- After the same node, its original first word and all spectators
occupy the actual next global physical chart. -/
noncomputable def fourOriginalRosterAfter {jobs d k : ℕ} (width : Fin jobs → ℕ) (h : k < jobs*LocalRounds d) :
    FourOriginalRosterWords d width (k+1) ≃ Word (width (fourOriginalRosterJob h)) × FourOriginalRosterSpectators width h :=
  let i := fourOriginalRosterJob h
  let w := width i
  let hNode := fourOriginalRosterNodeRange h
  let focus := ((Equiv.cast (congrArg (FourOriginalTreeWords d w) (fourOriginalRosterProgress_next h))).trans
    (Equiv.cast (congrArg (fun l => FourOriginalLiveLeaf l → Word w) (List.take_succ_eq_append_getElem hNode)))).trans
      (fourOriginalAfterWords (fourOriginalTree_prefix hNode) w)
  let ref := Equiv.piCongrRight (fun j : {x : Fin jobs // x ≠ i} =>
    Equiv.cast (congrArg (FourOriginalTreeWords d (width j.val)) (fourOriginalRosterProgress_away h j.val j.property)))
  ((Equiv.piSplitAt i _).trans (focus.prodCongr ref)).trans (Equiv.prodAssoc _ _ _)

end QSampVerif.Distillation
