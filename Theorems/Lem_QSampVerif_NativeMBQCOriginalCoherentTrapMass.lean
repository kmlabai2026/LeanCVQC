import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentTrapHistory
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTrapBound

set_option autoImplicit false
set_option maxHeartbeats 8600000
set_option maxRecDepth 11700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection Distillation
open scoped Classical Matrix

noncomputable section

private abbrev W := NativeMeasuredWord
private abbrev I (plans : List MBQCCopyPlan) := Fin plans.length

private theorem readWord_cast_eval {a b : ℕ} (h : a = b) (u : W a) (j : Fin b) :
    (Equiv.cast (congrArg W h)) u j = u ((finCongr h).symm j) := by
  subst b
  rfl

/-- A failed color test against the public Pauli tape identifies a
tested flip in the typed original tape at the exact wire and clock. -/
theorem mbqcOriginalRosterPublicFlip_trapFault {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : I plans → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (i : I plans) (color : Bool)
    (labels : ∀ j, W (mbqcOriginalRosterCuts plans S cap mode step j).width ×
      W (mbqcOriginalRosterCuts plans S cap mode step j).width) :
    let e := mbqcPlanEdgeRounds plans
    let m j := (mbqcOriginalRosterCuts plans S cap mode step j).width
    let flip := mbqcOriginalRosterSiteFlip plans
      (fun j => (mbqcOriginalRosterPublicReadWord plans cap mode step (fun k => (labels k).1) j,0))
    ¬ TrapCopy.acceptsTrapColor Finset.univ TrapCopy.brickColor (flip i) color →
      mbqcOriginalRosterTrapFaultTape plans i color m 0 e (MBQCOriginalCopyChoices.padTape labels 0 e) := by
  intro e m flip hDetect
  unfold TrapCopy.acceptsTrapColor at hDetect
  push Not at hDetect
  obtain ⟨v,_,hColor,hRawFlip⟩ := hDetect
  have hFlip : flip i v = true := Bool.eq_true_of_not_eq_false hRawFlip
  let clock := mbqcOriginalRosterSiteClock plans i v
  let hWidth := mbqcOriginalRosterCuts_public_width plans S cap mode step clock
  let hOne := mbqcOriginalRosterSiteClock_width plans i v
  let site := (finCongr hOne).symm 0
  have hAt : (mbqcOriginalRosterPublicReadWord plans cap mode step (fun k => (labels k).1) clock) site = 1 :=
    of_decide_eq_true hFlip
  have hLocal : ∃ x, (labels clock).1 x = 1 :=
    ⟨(finCongr hWidth).symm site,(readWord_cast_eval hWidth (labels clock).1 site).symm.trans hAt⟩
  exact mbqcOriginalRosterSiteFlip_trapFault plans i color m labels v hColor hLocal

/-- At fixed original raw, angle, public Pauli, and Fourier tapes, the
complete admitted decoded mass contracts, and vanishes whenever an
uncharged trap detects the public measured error. -/
theorem mbqcOriginalRosterCoherentSidePath_trapMass_le {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : I plans → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (bank real changed : Finset (I plans)) (colors : I plans → Bool)
    (w : MBQCOriginalRosterCoherentSide n plans S 0)
    (u : ∀ j, MBQCOriginalRosterCopyWords plans 0 j → ℂ) (η : S → ℂ)
    (hClear : w.clear = mbqcOriginalRosterClearProduct u η)
    (hCharge : ∀ j ∈ bank \ real, j ∉ changed → w.charge j = 0)
    (hMode : ∀ j ∈ bank \ real, j ∉ changed → mode j = (MBQCCopyChoice.trap (colors j)).mode)
    (hInput : ∀ j ∈ bank \ real, j ∉ changed → u j = fun p => mbqcOriginalTrapLiveProduct plans[j].shape.rows
      plans[j].shape.columns (mbqcOriginalCopyProgress plans 0 j) (colors j) 1 (p,()))
    (labels : ∀ j, W (mbqcOriginalRosterCuts plans S cap mode step j).width ×
      W (mbqcOriginalRosterCuts plans S cap mode step j).width)
    (b : MBQCOriginalCopyChoices (fun _ => Bool) 0 (mbqcPlanEdgeRounds plans)) :
    let e := mbqcPlanEdgeRounds plans
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let accept j := (D j).accept
    let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle
    let q := MBQCOriginalCopyChoices.padTape labels 0 e
    let flip := mbqcOriginalRosterSiteFlip plans
      (fun j => (mbqcOriginalRosterPublicReadWord plans cap mode step (fun k => (labels k).1) j,0))
    let passes := nativePreparationPauliPass changed (fun j => plans[j].shape.rows) (fun j => plans[j].shape.columns) flip
    (∑ d : NativeFramedOutcomes m accept 0 e,
      bornWeight (nativeOriginalCoherentSidePath m accept advance 0 e q d b w).clear) ≤
      bornWeight w.clear * if ∀ j ∈ bank \ real, passes j (colors j) = true then 1 else 0 := by
  intro e D m accept advance q flip passes
  have hTime : 0+e ≤ mbqcPlanEdgeRounds plans := by simp only [Nat.zero_add]; exact le_rfl
  by_cases hPass : ∀ j ∈ bank \ real, passes j (colors j) = true
  · rw [if_pos hPass,mul_one]
    exact mbqcOriginalRosterCoherentSidePath_clear_mass_le plans cap mode step raw angle 0 e hTime w q b
  · rw [if_neg hPass,mul_zero]
    push Not at hPass
    obtain ⟨j,hBank,hReject⟩ := hPass
    have hUnaffected : j ∉ changed := by
      intro hj
      exact hReject (by simp [passes,nativePreparationPauliPass,hj])
    have hDetect : ¬ TrapCopy.acceptsTrapColor Finset.univ TrapCopy.brickColor (flip j) (colors j) := by
      intro h
      exact hReject (by simp [passes,nativePreparationPauliPass,hUnaffected,h])
    have hBad := mbqcOriginalRosterPublicFlip_trapFault plans cap mode step j (colors j) labels hDetect
    have hZero (d : NativeFramedOutcomes m accept 0 e) :
        (nativeOriginalCoherentSidePath m accept advance 0 e q d b w).clear = 0 :=
      mbqcOriginalRosterCoherentSidePath_trap_zero plans cap mode step raw angle j (colors j) (hMode j hBank hUnaffected)
        0 e hTime w u η 1 hClear (hCharge j hBank hUnaffected) (hInput j hBank hUnaffected) q d b hBad
    simp only [hZero,bornWeight,Pi.zero_apply,norm_zero,zero_pow (show (2 : ℕ) ≠ 0 by decide),Finset.sum_const_zero,le_refl]

end

end QSampVerif
