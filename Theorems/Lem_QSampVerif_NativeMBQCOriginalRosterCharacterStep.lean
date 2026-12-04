import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyCharacters
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCharacterFocus
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterChronology

set_option autoImplicit false
set_option maxHeartbeats 6700000
set_option maxRecDepth 9850

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Matrix Classical

noncomputable section

private abbrev offset (plans : List MBQCCopyPlan) (k : ℕ) := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2

/-- The exact charge update on a native global roster cut. The copied
row comes from the full original raw reply and the actual consumed mask.
Every unaddressed copy retains its existing charge table. -/
def mbqcOriginalRosterCutAt_characterStep {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length)
    (angle : (mbqcOriginalRosterCutAt plans S hk cap mode s).Angle)
    (p : NativeMeasuredWord (mbqcOriginalRosterCutAt plans S hk cap mode s).width ×
      NativeMeasuredWord (mbqcOriginalRosterCutAt plans S hk cap mode s).width)
    (f : MBQCOriginalRosterCharacters plans k) : MBQCOriginalRosterCharacters plans (k+1) × (Bool → ℂ) :=
  let D := mbqcOriginalRosterCutAt plans S hk cap mode s
  let i := mbqcOriginalEdgeCopy plans hk
  let r := offset plans k
  let rows := plans[i].shape.rows
  let cols := plans[i].shape.columns
  let angles := mbqcOriginalCopyAngles rows cols r 1 (angle,())
  let h := List.getElem?_eq_getElem (mbqcOriginalEdgeCopy_at plans hk)
  let focus := mbqcOriginalRosterEdgeCharactersBefore plans hk f
  let c := mbqcOriginalCopyCharacterStep h (mode i) angles p (D.select raw+p.1) focus.1
  ((mbqcOriginalRosterEdgeCharactersAfter plans hk).symm (c.1,focus.2),c.2)

/-- The charge update for a fully specified original retained-copy
instrument. The exact raw-key inverse, including all untouched copy
keys, gives the same charged product as the forward local update. -/
theorem mbqcOriginalRosterCutAt_characterStep_value {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n) (raw : Qubits s.outW.length)
    (angle : (mbqcOriginalRosterCutAt plans S hk cap mode s).Angle)
    (p : NativeMeasuredWord (mbqcOriginalRosterCutAt plans S hk cap mode s).width ×
      NativeMeasuredWord (mbqcOriginalRosterCutAt plans S hk cap mode s).width)
    (f : MBQCOriginalRosterCharacters plans k) (next : MBQCOriginalRosterKeys plans (k+1)) :
    let D := mbqcOriginalRosterCutAt plans S hk cap mode s
    let t := mbqcOriginalRosterCutAt_characterStep (S := S) plans hk cap mode s raw angle p f
    let key := ((D.keys raw).symm (next,angle,p)).1
    mbqcOriginalRosterCharactersValue f key = mbqcOriginalRosterCharactersValue t.1 next * ∑ b : Bool, t.2 b := by
  intro D t key
  let i := mbqcOriginalEdgeCopy plans hk
  let r := offset plans k
  let rows := plans[i].shape.rows
  let cols := plans[i].shape.columns
  let a : mbqcOriginalCopyPublicAngle rows cols r := angle
  let angles := mbqcOriginalCopyAngles rows cols r 1 (a,())
  let E := mbqcOriginalRosterEdgeKeysBefore plans hk
  let F := mbqcOriginalRosterEdgeKeysAfter plans hk
  let Φ := mbqcOriginalRosterEdgeCharactersBefore plans hk
  let Ψ := mbqcOriginalRosterEdgeCharactersAfter plans hk
  let b := F next
  let d := D.select raw+p.1
  let edge := List.getElem?_eq_getElem (mbqcOriginalEdgeCopy_at plans hk)
  let focus := Φ f
  let c := mbqcOriginalCopyCharacterStep edge (mode i) angles p d focus.1
  let old := (mbqcOriginalCopyInverseKeyStep rows cols (mode i) r (angles r) p d b.1).1
  have hA : angles r = a := by simp only [angles,mbqcOriginalCopyAngles,dif_pos (show r = r from rfl)]
  have hKey : key = E.symm (old,b.2) := by
    let forward := mbqcOriginalCopyFixedRawKeyStep (rows := rows) (cols := cols) (k := r)
      (mbqcOriginalEdgeCopy_at plans hk) cap (mode i) s raw
    change E.symm ((forward.symm (b.1,a,p)).1,b.2) = _
    have h := mbqcOriginalCopyFixedRawKeyStep_inverse (rows := rows) (cols := cols) (k := r)
      (mbqcOriginalEdgeCopy_at plans hk) cap (mode i) angles s raw b.1 p
    rw [hA] at h
    change (forward.symm (b.1,a,p)).1 =
      (mbqcOriginalCopyInverseKeyStep rows cols (mode i) r a p d b.1).1 at h
    unfold old
    rw [h,hA]
  have hIn := mbqcOriginalRosterEdgeCharactersBefore_value hk f key
  have hOut := mbqcOriginalRosterEdgeCharactersAfter_value hk t.1 next
  have hLocal := mbqcOriginalCopyInverseKeyStep_characters edge (mode i) angles p d focus.1 b.1
  change mbqcOriginalLiveCharacters focus.1 old = mbqcOriginalLiveCharacters c.1 b.1 * ∑ j, c.2 j at hLocal
  have hFocused : Ψ t.1 = (c.1,focus.2) := Ψ.apply_symm_apply _
  change mbqcOriginalRosterCharactersValue f key = mbqcOriginalLiveCharacters focus.1 (E key).1 *
    ∏ j, mbqcOriginalLiveCharacters (focus.2 j) ((E key).2 j) at hIn
  change mbqcOriginalRosterCharactersValue t.1 next = mbqcOriginalLiveCharacters (Ψ t.1).1 b.1 *
    ∏ j, mbqcOriginalLiveCharacters ((Ψ t.1).2 j) (b.2 j) at hOut
  rw [hKey,Equiv.apply_symm_apply,hLocal] at hIn
  rw [hFocused] at hOut
  rw [hKey,hIn,hOut]
  change _ = _ * ∑ j, c.2 j
  ring

end

end QSampVerif
