import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentTrapMass

set_option autoImplicit false
set_option maxHeartbeats 9200000
set_option maxRecDepth 12500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection Distillation
open scoped Classical Matrix

noncomputable section

private abbrev W := NativeMeasuredWord
private abbrev I (plans : List MBQCCopyPlan) := Fin plans.length

/-- Interpret a private-choice independent Pauli word in the exact
typed measured-word chart of the selected original graph. -/
def mbqcOriginalRosterPublicPauliLift {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : I plans → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (q : ∀ j, W (mbqcOriginalRosterGraphWidth plans j) × W (mbqcOriginalRosterGraphWidth plans j)) :
    ∀ j, W (mbqcOriginalRosterCuts plans S cap mode step j).width × W (mbqcOriginalRosterCuts plans S cap mode step j).width :=
  fun j =>
    let E := Equiv.cast (congrArg W (mbqcOriginalRosterCuts_public_width plans S cap mode step j))
    (E.symm (q j).1,E.symm (q j).2)

theorem mbqcOriginalRosterPublicPauliLift_flip {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : I plans → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (q : ∀ j, W (mbqcOriginalRosterGraphWidth plans j) × W (mbqcOriginalRosterGraphWidth plans j)) :
    let labels := mbqcOriginalRosterPublicPauliLift (S := S) plans cap mode step q
    mbqcOriginalRosterSiteFlip plans
      (fun j => (mbqcOriginalRosterPublicReadWord plans cap mode step (fun k => (labels k).1) j,0)) =
      mbqcOriginalRosterSiteFlip plans q := by
  intro labels
  have hWord (j : ℕ) : mbqcOriginalRosterPublicReadWord plans cap mode step (fun k => (labels k).1) j = (q j).1 :=
    (Equiv.cast (congrArg W (mbqcOriginalRosterCuts_public_width plans S cap mode step j))).apply_symm_apply _
  funext i v
  let clock := mbqcOriginalRosterSiteClock plans i v
  let bit := (finCongr (mbqcOriginalRosterSiteClock_width plans i v)).symm 0
  change decide (mbqcOriginalRosterPublicReadWord plans cap mode step (fun k => (labels k).1) clock bit = 1) =
    decide ((q clock).1 bit = 1)
  rw [hWord clock]

/-- On the original graph with coherent source faults on the designated
changed copies, the admitted clear mass obeys the same cut-and-choose
bound for each fixed public physical Pauli word and source Fourier
choice. Each clean trap is tested in its actual chronological basis. -/
theorem mbqcOriginalRosterCoherentSidePath_bank_le {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (bank changed : Finset (I plans)) (size : ℕ) (hBank : bank.card = 2*size)
    (cap : ℕ) (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (mode : Finset (I plans) → (I plans → Bool) → I plans → ℕ → ℕ → MBQCHorizontalMode)
    (angle : ∀ real colors j, (mbqcOriginalRosterCuts plans S cap (mode real colors) step j).Angle)
    (w : Finset (I plans) → (I plans → Bool) → MBQCOriginalRosterCoherentSide n plans S 0)
    (u : Finset (I plans) → (I plans → Bool) → ∀ i, MBQCOriginalRosterCopyWords plans 0 i → ℂ) (η : S → ℂ)
    (hNorm : ∀ real colors, bornWeight (w real colors).clear ≤ 1)
    (hClear : ∀ real colors, (w real colors).clear = mbqcOriginalRosterClearProduct (u real colors) η)
    (hCharge : ∀ real colors i, i ∈ bank \ real → i ∉ changed → (w real colors).charge i = 0)
    (hMode : ∀ real colors i, i ∈ bank \ real → i ∉ changed → mode real colors i = (MBQCCopyChoice.trap (colors i)).mode)
    (hInput : ∀ real colors i, i ∈ bank \ real → i ∉ changed → u real colors i =
      (fun p => mbqcOriginalTrapLiveProduct plans[i].shape.rows plans[i].shape.columns
        (mbqcOriginalCopyProgress plans 0 i) (colors i) 1 (p,())))
    (q : ∀ j, W (mbqcOriginalRosterGraphWidth plans j) × W (mbqcOriginalRosterGraphWidth plans j))
    (b : MBQCOriginalCopyChoices (fun _ => Bool) 0 (mbqcPlanEdgeRounds plans)) :
    let e := mbqcPlanEdgeRounds plans
    let support := mbqcOriginalRosterDetectableSupport plans bank changed q
    let mass (real : Finset (I plans)) (colors : I plans → Bool) :=
      let D := mbqcOriginalRosterCuts plans S cap (mode real colors) step
      let m j := (D j).width
      let accept j := (D j).accept
      let advance := mbqcOriginalRosterCoherentAdvance plans cap (mode real colors) step raw (angle real colors)
      let labels := mbqcOriginalRosterPublicPauliLift (S := S) plans cap (mode real colors) step q
      let t := MBQCOriginalCopyChoices.padTape labels 0 e
      ∑ d : NativeFramedOutcomes m accept 0 e,
        bornWeight (nativeOriginalCoherentSidePath m accept advance 0 e t d b (w real colors)).clear
    (∑ real ∈ bank.powersetCard size, (((2 : ℝ)^Fintype.card (I plans))⁻¹ * ∑ colors : I plans → Bool, mass real colors)) /
      (bank.powersetCard size).card ≤ (3 / 4 : ℝ)^support.card := by
  intro e support mass
  let flip := mbqcOriginalRosterSiteFlip plans q
  let passes := nativePreparationPauliPass changed (fun j => plans[j].shape.rows) (fun j => plans[j].shape.columns) flip
  have hMass (real : Finset (I plans)) (colors : I plans → Bool) :
      mass real colors ≤ if ∀ i ∈ bank \ real, passes i (colors i) = true then 1 else 0 := by
    let mode₀ := mode real colors
    let labels := mbqcOriginalRosterPublicPauliLift (S := S) plans cap mode₀ step q
    let flip₀ := mbqcOriginalRosterSiteFlip plans
      (fun j => (mbqcOriginalRosterPublicReadWord plans cap mode₀ step (fun k => (labels k).1) j,0))
    have hBound := mbqcOriginalRosterCoherentSidePath_trapMass_le plans cap mode₀ step raw (angle real colors)
      bank real changed colors (w real colors) (u real colors) η (hClear real colors)
      (hCharge real colors) (hMode real colors) (hInput real colors) labels b
    have hRaw : flip₀ = flip := mbqcOriginalRosterPublicPauliLift_flip (S := S) plans cap mode₀ step q
    change mass real colors ≤ bornWeight (w real colors).clear *
      if ∀ i ∈ bank \ real, nativePreparationPauliPass changed (fun j => plans[j].shape.rows) (fun j => plans[j].shape.columns)
        flip₀ i (colors i) = true then 1 else 0 at hBound
    rw [hRaw] at hBound
    refine hBound.trans ?_
    change bornWeight (w real colors).clear * (if ∀ i ∈ bank \ real, passes i (colors i) = true then 1 else 0) ≤ _
    split <;> simp only [mul_one,mul_zero,hNorm real colors,le_refl]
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
  have hSupport : support ⊆ bank := fun _ hi => (Finset.mem_filter.mp hi).1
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
