import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentTrapBank
import Theorems.Lem_QSampVerif_NativeMBQCOriginalTapeTables

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10600

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical

noncomputable section

private abbrev W := NativeMeasuredWord

/-- Read both Pauli coordinates of the typed original graph tape on
its public physical width table. The extension outside the interval
is inherited from the original chronological tape. -/
def mbqcOriginalRosterPublicPauliTable {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (k h : ℕ) (q : FutureUseMasks (fun j => (mbqcOriginalRosterCuts plans S cap mode step j).width) k h) :
    ∀ j, W (mbqcOriginalRosterGraphWidth plans j) × W (mbqcOriginalRosterGraphWidth plans j) :=
  let labels := mbqcOriginalRecordedPauliTable k h q
  fun j => (mbqcOriginalRosterPublicReadWord (S := S) plans cap mode step (fun a => (labels a).1) j,
    mbqcOriginalRosterPublicReadWord (S := S) plans cap mode step (fun a => (labels a).2) j)

/-- The public Pauli table lifted to the original varying-width chart
recovers both letters at every chronological cut. -/
theorem mbqcOriginalRosterPublicPauliTable_lift {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (k h : ℕ) (q : FutureUseMasks (fun j => (mbqcOriginalRosterCuts plans S cap mode step j).width) k h) :
    mbqcOriginalRosterPublicPauliLift (S := S) plans cap mode step
      (mbqcOriginalRosterPublicPauliTable plans cap mode step k h q) =
        mbqcOriginalRecordedPauliTable k h q := by
  funext j
  let E := Equiv.cast (congrArg W (mbqcOriginalRosterCuts_public_width plans S cap mode step j))
  let t := mbqcOriginalRecordedPauliTable k h q j
  change (E.symm (E t.1),E.symm (E t.2)) = t
  exact Prod.ext (E.symm_apply_apply t.1) (E.symm_apply_apply t.2)

/-- Reconstruct exactly the original typed chronological Pauli tape
from its public two-coordinate table. -/
theorem mbqcOriginalRosterPublicPauliTable_tape {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (k h : ℕ) (q : FutureUseMasks (fun j => (mbqcOriginalRosterCuts plans S cap mode step j).width) k h) :
    MBQCOriginalCopyChoices.padTape (mbqcOriginalRosterPublicPauliLift (S := S) plans cap mode step
      (mbqcOriginalRosterPublicPauliTable plans cap mode step k h q)) k h = q := by
  rw [mbqcOriginalRosterPublicPauliTable_lift]
  exact mbqcOriginalRecordedPauliTable_tape k h q

end

end QSampVerif
