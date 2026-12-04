import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTrapMass
import Theorems.Lem_QSampVerif_CutAndChooseColors

set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 9950

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection Distillation
open scoped Classical Matrix

noncomputable section

private abbrev W := NativeMeasuredWord
private abbrev I (plans : List MBQCCopyPlan) := Fin plans.length
private abbrev Site (plans : List MBQCCopyPlan) (i : I plans) :=
  Fin plans[i].shape.rows × Fin (plans[i].shape.columns-1)

/-- The original unaffected graph-fault support of a bank is read
only from its common public measured Pauli tape. -/
def mbqcOriginalRosterDetectableSupport (plans : List MBQCCopyPlan) (bank changed : Finset (I plans))
    (q : ∀ j, W (mbqcOriginalRosterGraphWidth plans j) × W (mbqcOriginalRosterGraphWidth plans j)) : Finset (I plans) :=
  bank.filter (fun i => i ∉ changed ∧ ∃ v : Site plans i, mbqcOriginalRosterSiteFlip plans q i v = true)

private def originalRosterPublicLabelLift {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : I plans → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (q : ∀ j, W (mbqcOriginalRosterGraphWidth plans j) × W (mbqcOriginalRosterGraphWidth plans j)) :
    ∀ j, W (mbqcOriginalRosterCuts plans S cap mode step j).width × W (mbqcOriginalRosterCuts plans S cap mode step j).width :=
  fun j =>
    let U := Equiv.cast (congrArg W (mbqcOriginalRosterCuts_public_width plans S cap mode step j))
    (U.symm (q j).1,U.symm (q j).2)

private theorem originalRosterPublicLabelLift_flip {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : I plans → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (q : ∀ j, W (mbqcOriginalRosterGraphWidth plans j) × W (mbqcOriginalRosterGraphWidth plans j)) :
    let L := originalRosterPublicLabelLift (S := S) plans cap mode step q
    mbqcOriginalRosterSiteFlip plans (fun j =>
      (mbqcOriginalRosterPublicReadWord plans cap mode step (fun k => (L k).1) j,0)) = mbqcOriginalRosterSiteFlip plans q := by
  intro L
  have hX (j : ℕ) : mbqcOriginalRosterPublicReadWord plans cap mode step (fun k => (L k).1) j = (q j).1 := by
    exact (Equiv.cast (congrArg W (mbqcOriginalRosterCuts_public_width plans S cap mode step j))).apply_symm_apply _
  funext i v
  let clock := mbqcOriginalRosterSiteClock plans i v
  let atBit := (finCongr (mbqcOriginalRosterSiteClock_width plans i v)).symm 0
  change decide (mbqcOriginalRosterPublicReadWord plans cap mode step (fun k => (L k).1) clock atBit = 1) =
    decide ((q clock).1 atBit = 1)
  rw [hX clock]

/-- The complete original native decoded graph has the paper's
three-quarter support bound under the original real-subset and trap
color average. The bound applies to each fixed actual public Pauli
tape and keeps all other original copy factors in the joint state. -/
theorem mbqcOriginalRosterFramedClearPath_bank_le {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (bank changed : Finset (I plans)) (size : ℕ) (hBank : bank.card = 2*size)
    (cap : ℕ) (step : ℕ → RoundStep n)
    (mode : Finset (I plans) → (I plans → Bool) → I plans → ℕ → ℕ → MBQCHorizontalMode)
    (u : Finset (I plans) → (I plans → Bool) → ∀ i, MBQCOriginalRosterCopyWords plans 0 i → ℂ) (η : S → ℂ)
    (hNorm : ∀ real colors, bornWeight (mbqcOriginalRosterClearProduct (u real colors) η) ≤ 1)
    (hMode : ∀ real colors i, i ∈ bank \ real → i ∉ changed → mode real colors i = (MBQCCopyChoice.trap (colors i)).mode)
    (hInput : ∀ real colors i, i ∈ bank \ real → i ∉ changed → u real colors i =
      (fun w => mbqcOriginalTrapLiveProduct plans[i].shape.rows plans[i].shape.columns
        (mbqcOriginalCopyProgress plans 0 i) (colors i) 1 (w,())))
    (q : ∀ j, W (mbqcOriginalRosterGraphWidth plans j) × W (mbqcOriginalRosterGraphWidth plans j)) :
    let e := mbqcPlanEdgeRounds plans
    let support := mbqcOriginalRosterDetectableSupport plans bank changed q
    let mass (real : Finset (I plans)) (colors : I plans → Bool) :=
      let C := mbqcOriginalRosterCuts plans S cap (mode real colors) step
      let m j := (C j).width
      let accept j := (C j).accept
      let q₀ := MBQCOriginalCopyChoices.padTape (originalRosterPublicLabelLift (S := S) plans cap (mode real colors) step q) 0 e
      ∑ d : NativeFramedOutcomes m accept 0 e, bornWeight
        (nativeFramedClearPath accept (fun j => (C j).clear) 0 e q₀ d (mbqcOriginalRosterClearProduct (u real colors) η))
    (∑ real ∈ bank.powersetCard size, (((2 : ℝ)^Fintype.card (I plans))⁻¹ * ∑ colors : I plans → Bool, mass real colors)) /
      (bank.powersetCard size).card ≤ (3 / 4 : ℝ)^support.card := by
  intro e support mass
  let flip := mbqcOriginalRosterSiteFlip plans q
  let passes := nativePreparationPauliPass changed (fun j => plans[j].shape.rows) (fun j => plans[j].shape.columns) flip
  have hMass (real : Finset (I plans)) (colors : I plans → Bool) :
      mass real colors ≤ if ∀ i ∈ bank \ real, passes i (colors i) = true then 1 else 0 := by
    have hBound := mbqcOriginalRosterFramedClearPath_trapMass_le plans cap (mode real colors) step bank real changed colors
      (u real colors) η (hMode real colors) (hInput real colors) (originalRosterPublicLabelLift (S := S) plans cap (mode real colors) step q)
    have hRaw := originalRosterPublicLabelLift_flip (S := S) plans cap (mode real colors) step q
    change mass real colors ≤ bornWeight (mbqcOriginalRosterClearProduct (u real colors) η) *
      (if ∀ i ∈ bank \ real, nativePreparationPauliPass changed (fun j => plans[j].shape.rows) (fun j => plans[j].shape.columns)
        (mbqcOriginalRosterSiteFlip plans (fun j => (mbqcOriginalRosterPublicReadWord plans cap (mode real colors) step
          (fun k => (originalRosterPublicLabelLift (S := S) plans cap (mode real colors) step q k).1) j,0))) i (colors i) = true
        then 1 else 0) at hBound
    rw [hRaw] at hBound
    refine hBound.trans ?_
    change bornWeight (mbqcOriginalRosterClearProduct (u real colors) η) *
      (if ∀ i ∈ bank \ real, passes i (colors i) = true then 1 else 0) ≤ _
    split <;> simp [hNorm real colors]
  have hCount (real : Finset (I plans)) :
      ((2 : ℝ)^Fintype.card (I plans))⁻¹ * (∑ colors : I plans → Bool, mass real colors) ≤
        trapColorsAllPass (bank \ real) passes := by
    unfold trapColorsAllPass
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro colors _
    by_cases h : ∀ i ∈ bank \ real, passes i (colors i) = true
    · simpa only [if_pos h] using hMass real colors
    · simpa only [if_neg h] using hMass real colors
  have hSupport : support ⊆ bank := by intro i hi; exact (Finset.mem_filter.mp hi).1
  have hDetect : ∀ i ∈ support, ∃ c, passes i c = false := by
    intro i hi
    obtain ⟨hClean,v,hBit⟩ := (Finset.mem_filter.mp hi).2
    refine ⟨TrapCopy.brickColor v,?_⟩
    have hReject : ¬ TrapCopy.acceptsTrapColor Finset.univ TrapCopy.brickColor (flip i) (TrapCopy.brickColor v) := by
      intro h
      exact Bool.noConfusion (hBit.symm.trans (h v (Finset.mem_univ v) rfl))
    simp [passes,nativePreparationPauliPass,hClean,hReject]
  exact (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun real _ => hCount real)) (by positivity)).trans
    (cutAndChoose_trapColors_accept_le bank support size hBank hSupport passes hDetect)

end

end QSampVerif
