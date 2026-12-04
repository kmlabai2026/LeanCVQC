import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTrapHistory
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterPauliSites

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 9700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection HNTest.RSPMBQCSharedReplay
open scoped Classical

/-- The tested-fault event on the original mixed-width tape is exactly
existence of one of its native clocked checked flips. -/
theorem mbqcOriginalRosterTrapFaultTape_iff_clock (plans : List MBQCCopyPlan) (target : Fin plans.length) (color : Bool)
    (m : ℕ → ℕ) (labels : ∀ j, NativeMeasuredWord (m j) × NativeMeasuredWord (m j)) (k h : ℕ) :
    mbqcOriginalRosterTrapFaultTape plans target color m k h (MBQCOriginalCopyChoices.padTape labels k h) ↔
      ∃ j, k ≤ j ∧ j < k+h ∧ mbqcOriginalRosterTrapFaultAt plans target color j (labels j) := by
  induction h generalizing k with
  | zero =>
    exact ⟨False.elim,fun ⟨j,hj,hJ,_⟩ => by omega⟩
  | succ h ih =>
    change (mbqcOriginalRosterTrapFaultAt plans target color k (labels k) ∨
      mbqcOriginalRosterTrapFaultTape plans target color m (k+1) h (MBQCOriginalCopyChoices.padTape labels (k+1) h)) ↔ _
    rw [ih]
    constructor
    · rintro (hHere | ⟨j,hj,hJ,hFault⟩)
      · exact ⟨k,le_rfl,by omega,hHere⟩
      · exact ⟨j,by omega,by omega,hFault⟩
    · rintro ⟨j,hj,hJ,hFault⟩
      obtain rfl | hAfter := eq_or_lt_of_le hj
      · exact Or.inl hFault
      · exact Or.inr ⟨j,by omega,by omega,hFault⟩

/-- A flipped paper trap-test site of the chosen color occurs at its
unique original protocol clock in the refined physical graph tape. -/
theorem mbqcOriginalRosterSiteFlip_trapFault (plans : List MBQCCopyPlan) (target : Fin plans.length) (color : Bool)
    (m : ℕ → ℕ) (labels : ∀ j, NativeMeasuredWord (m j) × NativeMeasuredWord (m j))
    (v : Fin plans[target].shape.rows × Fin (plans[target].shape.columns-1))
    (hColor : TrapCopy.brickColor v = color)
    (hFlip : ∃ j, (labels (mbqcOriginalRosterSiteClock plans target v)).1 j = 1) :
    let h := mbqcPlanEdgeRounds plans
    mbqcOriginalRosterTrapFaultTape plans target color m 0 h (MBQCOriginalCopyChoices.padTape labels 0 h) := by
  intro h
  let k := mbqcOriginalRosterSiteClock plans target v
  have hCol : v.2.val+1 < plans[target].shape.columns := by have := v.2.isLt; omega
  obtain ⟨hClock,hCopy,hEdge⟩ := mbqcOriginalRosterHorizontal_address_at plans target v.1.val v.2.val v.1.isLt hCol
  have hk : k < h := hClock
  let i := mbqcOriginalEdgeCopy plans hk
  let isEdge (j : Fin plans.length) := (brickworkEdges plans[j].shape.rows plans[j].shape.columns)[
    (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2]? = some (.horizontal v.1.val v.2.val)
  have hHere : isEdge i := (congrArg isEdge hCopy).mpr hEdge
  have hTest : (TrapCopy.brickColor (mbqcOriginalHorizontalLeft hHere).val == color) = true := by
    have hB : TrapCopy.brickColor (mbqcOriginalHorizontalLeft hHere).val = color := hColor
    simp only [hB,beq_self_eq_true]
  apply (mbqcOriginalRosterTrapFaultTape_iff_clock plans target color m labels 0 h).mpr
  exact ⟨k,Nat.zero_le _,by simpa only [Nat.zero_add] using hk,hk,hCopy,v.1.val,v.2.val,hHere,hTest,hFlip⟩

/-- Read a checked flip from the common original public Pauli width
tape. This uses the same selected site and native address as the test. -/
theorem mbqcOriginalRosterPublicSiteFlip_trapFault (plans : List MBQCCopyPlan) (target : Fin plans.length) (color : Bool)
    (labels : ∀ j, NativeMeasuredWord (mbqcOriginalRosterGraphWidth plans j) × NativeMeasuredWord (mbqcOriginalRosterGraphWidth plans j))
    (v : Fin plans[target].shape.rows × Fin (plans[target].shape.columns-1))
    (hColor : TrapCopy.brickColor v = color) (hFlip : mbqcOriginalRosterSiteFlip plans labels target v = true) :
    mbqcOriginalRosterTrapFaultTape plans target color (mbqcOriginalRosterGraphWidth plans) 0 (mbqcPlanEdgeRounds plans)
      (MBQCOriginalCopyChoices.padTape labels 0 (mbqcPlanEdgeRounds plans)) := by
  apply mbqcOriginalRosterSiteFlip_trapFault plans target color (mbqcOriginalRosterGraphWidth plans) labels v hColor
  unfold mbqcOriginalRosterSiteFlip at hFlip
  exact ⟨_,of_decide_eq_true hFlip⟩

end QSampVerif
