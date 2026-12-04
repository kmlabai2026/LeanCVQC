import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTraceLabels
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRealOutput

set_option autoImplicit false
set_option maxHeartbeats 6300000
set_option maxRecDepth 9900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCRealTrajectory
open scoped Classical Matrix

noncomputable section

/-- A copy has no measured X faults exactly when its original public
support is empty. The terminal column supplies no measured letter. -/
theorem mbqcOriginalRosterRealReadTable_noFlip {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (a : ∀ j, NativeMeasuredWord (mbqcOriginalRosterCuts plans S cap mode step j).width)
    (j : Fin plans.length)
    (hSafe : ∀ v : Fin plans[j].shape.rows × Fin (plans[j].shape.columns-1),
      mbqcOriginalRosterSiteFlip plans (fun k => (mbqcOriginalRosterPublicReadWord plans cap mode step a k,0)) j v = false) :
    mbqcOriginalRosterRealReadTable plans cap mode step a j = fun _ _ => false := by
  funext r c
  unfold mbqcOriginalRosterRealReadTable
  split
  · exact hSafe _
  · rfl

/-- The all-plus original source input is the initial logical real-copy
factor in exactly the entire initial physical graph chart. -/
theorem MBQCOriginalRosterRealRecords.factor_initial_plus {plans : List MBQCCopyPlan}
    (T : MBQCOriginalRosterRealRecords plans) (j : Fin plans.length)
    (hu : T.input j = fun x => ∏ r, equatorialState 0 (x r))
    (p : MBQCOriginalRosterCopyWords plans 0 j) :
    T.factor 0 j p = ∏ v : MBQCOriginalRosterVertex plans 0 j, equatorialState 0 (p v) := by
  have h0 : mbqcOriginalCopyProgress plans 0 j = 0 := by simp [mbqcOriginalCopyProgress]
  have hPrefix (k : ℕ) (hk : k = 0) :
      mbqcOriginalRealLogicalPrefix (T.angles j) (T.flip j) (T.sign j) (T.decoded j) (T.input j) k = T.input j := by
    subst k
    rfl
  unfold MBQCOriginalRosterRealRecords.factor MBQCOriginalRosterRealRecords.localFactor
  rw [hPrefix _ h0,hu]
  exact mbqcOriginalRealLive_plus (T.positiveColumns j) (p,())

/-- A resolved good real-copy factor has the same original compiled
logical output in every strict decoded branch, with only its exact
private scalar in the physical terminal row basis. -/
theorem MBQCOriginalRosterRealRecords.factor_terminal_noFlip {plans : List MBQCCopyPlan} {k : ℕ}
    (T : MBQCOriginalRosterRealRecords plans) (hk : mbqcPlanEdgeRounds plans ≤ k) (j : Fin plans.length)
    (hr : 2 ≤ plans[j].shape.rows) (hSafe : T.flip j = fun _ _ => false)
    (p : Fin plans[j].shape.rows → Bool) :
    let e := mbqcOriginalRosterTerminalVertex plans hk j (T.positiveColumns j)
    let c := ((List.finRange plans[j].shape.columns).map
      (pauliRecordedColumnScalar (fun _ _ => false) (T.sign j) (T.decoded j))).prod
    T.factor k j (p ∘ e) = c * logicalOutput hr (T.angles j) plans[j].shape.columns (T.input j) p := by
  intro e c
  rw [T.factor_terminal hk j p,hSafe]
  rw [mbqcOriginalRealLogicalPrefix_noFlip hr]
  rfl

end

end QSampVerif
