import Theorems.Lem_QSampVerif_NativeFourOriginalRosterBudget
import Theorems.Lem_QSampVerif_ProtocolFourLiteralAcceptance
import Theorems.Lem_QSampVerif_ProtocolFourRosterForest

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8600

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open Distillation
open scoped Classical

/-- A job block during Four processing retains the global selected
preparation job address. CCZ jobs stay in the carried spectator. -/
def originalRosterJobIndex (jobs : List PreparationTreeKind) (j : Fin (fourPreparationJobIndices jobs).length) :
    Fin jobs.length :=
  ⟨(fourPreparationJobIndices jobs)[j],(fourPreparationJobIndices_valid jobs _ (List.getElem_mem j.isLt)).1⟩

/-- The actual width of the scheduled block at that global address. -/
def originalRosterWidth (jobs : List PreparationTreeKind) (v : ℕ)
    (j : Fin (fourPreparationJobIndices jobs).length) : ℕ :=
  jobs[originalRosterJobIndex jobs j].resourceRows v

/-- The original controller and the mixed-width physical chart have the
same total native Four window. -/
theorem originalRosterCount (jobs : List PreparationTreeKind) (d : ℕ) :
    rounds jobs d = (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length := by
  rw [rounds,fourTreeNodeOrder_length]

/-- Each physical block is the actual controller's job, in original
roster order and without moving the carried CCZ leaves or references. -/
theorem originalRosterJob_eq {jobs : List PreparationTreeKind} {d : ℕ} (r : Fin (rounds jobs d))
    (hr : r.val < (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length) :
    originalRosterJobIndex jobs (fourOriginalRosterJob hr) = job r := by
  apply Fin.ext
  change (fourPreparationJobIndices jobs)[fourOriginalRosterJob hr] =
    (fourPreparationJobIndices jobs).getD (r.val/distillationRounds d) 0
  have he : (fourOriginalRosterJob hr).val = r.val/distillationRounds d := by
    change r.val/(fourTreeNodeOrder d).length = r.val/distillationRounds d
    rw [fourTreeNodeOrder_length]
  rw [← he,List.getD_eq_getElem _ _ (fourOriginalRosterJob hr).isLt]
  rfl

/-- The node's chronological offset in its physical block is exactly
the native verifier's original typed Four node index. -/
theorem originalRosterNodeIndex_eq {jobs : List PreparationTreeKind} {d : ℕ} (r : Fin (rounds jobs d)) :
    (nodeIndex r).val = r.val%(fourTreeNodeOrder d).length := by
  change r.val%distillationRounds d = _
  rw [fourTreeNodeOrder_length]

/-- The measured-word coordinate of the common ciphertext chart is the
exact native per-node register width in the original Four controller. -/
theorem originalRosterWidth_eq {jobs : List PreparationTreeKind} {d : ℕ} (v : ℕ) (r : Fin (rounds jobs d))
    (hr : r.val < (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length) :
    fourOriginalRosterWidth d (originalRosterWidth jobs v) r.val = jobs[job r].resourceRows v := by
  rw [fourOriginalRosterWidth,dif_pos hr]
  exact congrArg (fun j : Fin jobs.length => jobs[j].resourceRows v) (originalRosterJob_eq r hr)

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Key (n : ℕ) := Word n × Word n

/-- Raw source keys indexed by the original Four roster, leaving the
actual CCZ leaves and other copies in the independent carried reference. -/
noncomputable def originalRosterLeafPads (j : Fin (fourPreparationJobIndices jobs).length) (l : Fin (4^d)) :
    Key (originalRosterWidth jobs v j) := R.originalLeafPads (originalRosterJobIndex jobs j) l.val

/-- The root and measured key table comes from the exact original
retained source keys at each selected public job. -/
noncomputable def originalRosterKeyTape :=
  fourOriginalRosterKeyEquiv d (originalRosterWidth jobs v)
    (fun j => jobs[originalRosterJobIndex jobs j].distillationOrientation v) R.originalRosterLeafPads

/-- Within each original job, the independent measured-key coordinate
is the original Clifford key replay at the indicated native node. -/
theorem originalRosterKeyTape_consumed (j : Fin (fourPreparationJobIndices jobs).length)
    (i : Fin (fourTreeNodeOrder d).length) :
    R.originalRosterKeyTape.2 j i =
      (distillationMixedKeySplit (jobs[originalRosterJobIndex jobs j].distillationOrientation v)
        ((fourTreeNodeOrder d)[i].replayedKeys (jobs[originalRosterJobIndex jobs j].distillationOrientation v)
          (R.originalLeafPads (originalRosterJobIndex jobs j)))).2 := by
  change (fourOriginalFullKeyTape (jobs[originalRosterJobIndex jobs j].distillationOrientation v)
    (R.originalRosterLeafPads j)).2 i = _
  exact fourOriginalFullKeyTape_consumed _ _ _ (fun _ => rfl) i

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
