import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterBudgetPath
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterBudget
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalReplay

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 9700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HNTest.RSPMBQCSharedReplay
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- The same ciphertext histories as the exact graph expansion satisfy
the joint Kraus bound, with the actual original terminal conversions
and their complete raw responses at the end. -/
theorem mbqcOriginalRosterBudgetGraphTerminal_jointKraus {n : ℕ} {J : Type*} [Fintype J]
    (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S] (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (τ : (Σ j : Fin plans.length, Fin plans[j].shape.rows) → ZMod 4)
    (a : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (history : J → Transcript) (initial : J → Matrix (Qubits n) (MBQCOriginalRosterBasis plans S 0) ℂ)
    (hInitial : (∑ j, (initial j)ᴴ * initial j) ≤ 1) (count : ℕ) :
    let e := mbqcPlanEdgeRounds plans
    let t := (mbqcOriginalTerminalSizes plans).sum
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let layout := mbqcOriginalRosterReferenceLayout plans S
    let correction (k : ℕ) := if hk : k-e < t then τ (mbqcOriginalTerminalSlot plans hk) else 0
    let undo (k : ℕ) := if k < e then mbqcOriginalRosterGraphBudgetUndo plans S cap mode step k (a k)
      else mbqcOriginalRosterTerminalUndo plans S hCols correction k
    let msg (k : ℕ) := if k < e then (D k).message (a k) else mbqcOriginalTerminalSend plans τ (k-e)
    let next (j : J) (tr : Transcript) := msg (tr.length-(history j).length)
    let K j := nativeMBQCInterleavedDirectOperator step cap layout (next j) (history j) (fun k _ => undo k) (initial j) count
    (∑ j : J, ∑ h : NativeMBQCInterleavedHistory step layout count, (K j h)ᴴ * K j h) ≤ 1 := by
  intro e t D layout correction undo msg next K
  have hUndo (k : ℕ) : (undo k)ᴴ * undo k = 1 := by
    unfold undo
    split
    · exact mbqcOriginalRosterGraphBudgetUndo_isometry plans S cap mode step k (a k)
    · have hTerminal := mbqcOriginalRosterTerminalUndo_isometry plans S hCols correction k
      ext p q
      have hEntry := congrArg (fun M : Matrix (MBQCOriginalRosterBasis plans S k) (MBQCOriginalRosterBasis plans S k) ℂ => M p q) hTerminal
      by_cases hEq : p = q
      · simpa only [Matrix.one_apply,if_pos hEq] using hEntry
      · simpa only [Matrix.one_apply,if_neg hEq] using hEntry
  exact nativeMBQCInterleavedDirectOperator_jointKraus step cap layout undo hUndo count next history initial hInitial

end QSampVerif
