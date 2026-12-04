import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterPlainProduct
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterChronology
import Theorems.Lem_QSampVerif_NativeMBQCFramedHistories

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection Distillation
open scoped Classical

private def preservesRosterProduct {n k : ℕ} {S : Type*} {plans : List MBQCCopyPlan}
    {s : RoundStep n} (D : MBQCOriginalRosterCut plans S k s) : Prop :=
  ∀ (u : ∀ i, MBQCOriginalRosterCopyWords plans k i → ℂ) (η : S → ℂ)
    (q : NativeMeasuredWord D.width × NativeMeasuredWord D.width) (d : NativeMeasuredWord D.width),
    ∃ v : ∀ i, MBQCOriginalRosterCopyWords plans (k+1) i → ℂ,
      D.clear (mbqcOriginalRosterClearProduct u η) q d = mbqcOriginalRosterClearProduct v η

private theorem rosterCuts_preservesProduct {n : ℕ} (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (k : ℕ) (hk : k < mbqcPlanEdgeRounds plans) :
    preservesRosterProduct (mbqcOriginalRosterCuts plans S cap mode step k) := by
  rw [mbqcOriginalRosterCuts,dif_pos hk]
  intro u η q d
  obtain ⟨v,hv,_,_⟩ := mbqcOriginalRosterCutAt_clear_product plans hk cap mode (step k) u η q d
  exact ⟨v,hv⟩

private theorem framedPath_preservesProduct {n : ℕ} {S : Type*} {plans : List MBQCCopyPlan}
    {step : ℕ → RoundStep n} (D : ∀ j, MBQCOriginalRosterCut plans S j (step j))
    (k h : ℕ) (hProduct : ∀ j, k ≤ j → j < k+h → preservesRosterProduct (D j))
    (q : FutureUseMasks (fun j => (D j).width) k h)
    (d : NativeFramedOutcomes (fun j => (D j).width) (fun j => (D j).accept) k h)
    (u : ∀ i, MBQCOriginalRosterCopyWords plans k i → ℂ) (η : S → ℂ) :
    ∃ v : ∀ i, MBQCOriginalRosterCopyWords plans (physicalReadPathEnd k h) i → ℂ,
      nativeFramedClearPath (fun j => (D j).accept) (fun j => (D j).clear) k h q d (mbqcOriginalRosterClearProduct u η) =
        mbqcOriginalRosterClearProduct v η := by
  induction h generalizing k with
  | zero => exact ⟨u,rfl⟩
  | succ h ih =>
    obtain ⟨q,tk⟩ := q
    obtain ⟨d,td⟩ := d
    obtain ⟨v,hv⟩ := hProduct k le_rfl (by omega) u η q d.val
    change ∃ w, nativeFramedClearPath (fun j => (D j).accept) (fun j => (D j).clear) (k+1) h tk td
      ((D k).clear (mbqcOriginalRosterClearProduct u η) q d.val) = mbqcOriginalRosterClearProduct w η
    rw [hv]
    exact ih (k+1) (fun j hj hJ => hProduct j (by omega) (by omega)) tk td v

/-- On every compatible private branch of every complete original
mixed-width Pauli tape, the clear state remains a product of original
copy vectors with its same separate reference. -/
theorem mbqcOriginalRosterFramedClearPath_product {n : ℕ} (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (k h : ℕ) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (u : ∀ i, MBQCOriginalRosterCopyWords plans k i → ℂ) (η : S → ℂ) :
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let accept j := (D j).accept
    ∀ (q : FutureUseMasks m k h) (d : NativeFramedOutcomes m accept k h),
      ∃ v : ∀ i, MBQCOriginalRosterCopyWords plans (physicalReadPathEnd k h) i → ℂ,
        nativeFramedClearPath accept (fun j => (D j).clear) k h q d (mbqcOriginalRosterClearProduct u η) =
          mbqcOriginalRosterClearProduct v η := by
  intro D _ _ q d
  exact framedPath_preservesProduct D k h (fun j _ hj => rosterCuts_preservesProduct plans S cap mode step j (hj.trans_le hTime)) q d u η

end QSampVerif
