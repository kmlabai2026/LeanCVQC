import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterClearMass
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTrapSites
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTraceLabels
import Theorems.Lem_QSampVerif_NativeQPIPPauliPreparationTail

set_option autoImplicit false
set_option maxHeartbeats 6700000
set_option maxRecDepth 9950

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection Distillation
open scoped Classical Matrix

noncomputable section

private abbrev W := NativeMeasuredWord

private theorem originalReadWord_cast_eval {a b : ℕ} (h : a = b) (u : W a) (j : Fin b) :
    (Equiv.cast (congrArg W h)) u j = u ((finCongr h).symm j) := by
  subst b
  rfl

/-- The entire accepted original graph's private decoded mass is
bounded by its incoming norm times the exact original unaffected trap
predicate, for each fixed native public Pauli coefficient. -/
theorem mbqcOriginalRosterFramedClearPath_trapMass_le {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (bank real changed : Finset (Fin plans.length)) (colors : Fin plans.length → Bool)
    (u : ∀ j, MBQCOriginalRosterCopyWords plans 0 j → ℂ) (η : S → ℂ)
    (hMode : ∀ j ∈ bank \ real, j ∉ changed → mode j = (MBQCCopyChoice.trap (colors j)).mode)
    (hInput : ∀ j ∈ bank \ real, j ∉ changed → u j = fun p => mbqcOriginalTrapLiveProduct plans[j].shape.rows
      plans[j].shape.columns (mbqcOriginalCopyProgress plans 0 j) (colors j) 1 (p,()))
    (labels : ∀ j, W (mbqcOriginalRosterCuts plans S cap mode step j).width × W (mbqcOriginalRosterCuts plans S cap mode step j).width) :
    let e := mbqcPlanEdgeRounds plans
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let accept j := (D j).accept
    let q := MBQCOriginalCopyChoices.padTape labels 0 e
    let flip := mbqcOriginalRosterSiteFlip plans
      (fun j => (mbqcOriginalRosterPublicReadWord plans cap mode step (fun k => (labels k).1) j,0))
    let passes := nativePreparationPauliPass changed (fun j => plans[j].shape.rows) (fun j => plans[j].shape.columns) flip
    let ψ := mbqcOriginalRosterClearProduct u η
    (∑ d : NativeFramedOutcomes m accept 0 e,
        bornWeight (nativeFramedClearPath accept (fun j => (D j).clear) 0 e q d ψ)) ≤
      bornWeight ψ * if ∀ j ∈ bank \ real, passes j (colors j) = true then 1 else 0 := by
  intro e D m accept q flip passes ψ
  by_cases hPass : ∀ j ∈ bank \ real, passes j (colors j) = true
  · rw [if_pos hPass,mul_one]
    exact mbqcOriginalRosterFramedClearPath_mass_le plans S cap mode step 0 e
      (by simp only [Nat.zero_add]; exact le_rfl) ψ q
  · push Not at hPass
    obtain ⟨j,hBank,hReject⟩ := hPass
    have hUnaffected : j ∉ changed := by
      intro hj
      exact hReject (by simp [passes,nativePreparationPauliPass,hj])
    have hDetect : ¬ TrapCopy.acceptsTrapColor Finset.univ TrapCopy.brickColor (flip j) (colors j) := by
      intro h
      exact hReject (by simp [passes,nativePreparationPauliPass,hUnaffected,h])
    unfold TrapCopy.acceptsTrapColor at hDetect
    push Not at hDetect
    obtain ⟨v,_,hColor,hRawFlip⟩ := hDetect
    have hFlip : flip j v = true := Bool.eq_true_of_not_eq_false hRawFlip
    let clock := mbqcOriginalRosterSiteClock plans j v
    let hWidth := mbqcOriginalRosterCuts_public_width plans S cap mode step clock
    let hOne := mbqcOriginalRosterSiteClock_width plans j v
    let site := (finCongr hOne).symm 0
    have hAt : (mbqcOriginalRosterPublicReadWord plans cap mode step (fun k => (labels k).1) clock) site = 1 :=
      of_decide_eq_true hFlip
    have hLocal : ∃ x, (labels clock).1 x = 1 :=
      ⟨(finCongr hWidth).symm site,(originalReadWord_cast_eval hWidth (labels clock).1 site).symm.trans hAt⟩
    have hBad := mbqcOriginalRosterSiteFlip_trapFault plans j (colors j) m labels v hColor hLocal
    have hZero (d : NativeFramedOutcomes m accept 0 e) :
        nativeFramedClearPath accept (fun j => (D j).clear) 0 e q d ψ = 0 :=
      mbqcOriginalRosterFramedClearPath_trap_zero plans S cap mode step j (colors j) (hMode j hBank hUnaffected)
        0 e (by simp only [Nat.zero_add]; exact le_rfl) u η 1 (hInput j hBank hUnaffected) q d hBad
    have hFail : ¬ ∀ j ∈ bank \ real, passes j (colors j) = true := fun h => hReject (h j hBank)
    rw [if_neg hFail,mul_zero]
    simp only [hZero,bornWeight,Pi.zero_apply,norm_zero,zero_pow (show (2 : ℕ) ≠ 0 by decide),Finset.sum_const_zero,le_refl]

end

end QSampVerif
