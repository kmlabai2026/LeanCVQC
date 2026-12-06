import Theorems.Lem_QSampVerif_NativeMBQCOriginalFourierPlainRecord
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSelectedGauged

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection HNTest
open scoped Classical Matrix

noncomputable section

private abbrev I (plans : List MBQCCopyPlan) := Fin plans.length
private abbrev W := NativeMeasuredWord

/-- A detected flip on an untouched original trap annihilates every
admitted refinement of the same physical Fourier record. -/
theorem mbqcOriginalRosterFourierTerminal_trapZero {n K e z : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (fit : mbqcPlanVertices plans ≤ K) (marks : Finset (Fin K))
    (eq : Fin e ↪ (Σ i : I plans, MBQCOriginalRosterVertex plans 0 i))
    (co : Fin z ↪ (Σ i : I plans, MBQCOriginalRosterVertex plans 0 i))
    (hEq : ∀ j, let a := eq j; mbqcCopySourceSlot plans fit a.1 a.2.val.1 a.2.val.2 ∈ marks)
    (hCo : ∀ j, let a := co j; mbqcCopySourceSlot plans fit a.1 a.2.val.1 a.2.val.2 ∈ marks)
    (X : ((Fin e → ZMod 8) × (Fin z → ZMod 2)) → Matrix (Qubits n) (MBQCOriginalRosterBasis plans S 0) ℂ)
    (frequency : (Fin e → ZMod 8) × (Fin z → ZMod 2))
    (η : S → ℂ) (cap : ℕ) (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (q : ∀ j, W (mbqcOriginalRosterGraphWidth plans j) × W (mbqcOriginalRosterGraphWidth plans j))
    (i : I plans) (color : Bool) (hColor : plans[i].shape.trapColor = some color)
    (hUntouched : i ∉ mbqcTouchedCopies plans marks)
    (hReject : ¬ TrapCopy.acceptsTrapColor Finset.univ TrapCopy.brickColor (mbqcOriginalRosterSiteFlip plans q i) color) :
    let mode (i : I plans) := plans[i].choice.mode
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let accept j := (D j).accept
    let count := mbqcPlanEdgeRounds plans
    let label := mbqcOriginalRosterPublicPauliLift (S := S) plans cap mode step q
    let tape := MBQCOriginalCopyChoices.padTape label 0 count
    let input := mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput plans) η
    let start := mbqcOriginalRosterSourceFourierSide eq co X input frequency
    ∀ (angle : ∀ j, (D j).Angle) (chain : MBQCOriginalCopyChoices (fun _ => Bool) 0 count)
      (record : NativeFramedOutcomes m accept 0 count),
    (nativeOriginalCoherentSidePath m accept (mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle)
      0 count tape record chain start).clear = 0 := by
  intro mode D m accept count label tape input start angle chain record
  have hMode : mode i = (MBQCCopyChoice.trap color).mode := by
    unfold mode MBQCCopyPlan.choice
    rw [hColor]
  have hTime : 0+count ≤ mbqcPlanEdgeRounds plans := by simp only [Nat.zero_add,count,le_refl]
  have hCharge : start.charge i = 0 := mbqcOriginalRosterSourceCharge_zero_of_defects fit marks eq co frequency hEq hCo i hUntouched
  have hInput : mbqcOriginalGraphModeInput plans i =
      fun p => mbqcOriginalTrapLiveProduct plans[i].shape.rows plans[i].shape.columns (mbqcOriginalCopyProgress plans 0 i)
        color 1 (p,()) := funext (mbqcOriginalGraphModeInput_trap plans i color hColor)
  have hFlip : mbqcOriginalRosterSiteFlip plans
      (fun j => (mbqcOriginalRosterPublicReadWord plans cap mode step (fun k => (label k).1) j,0)) =
        mbqcOriginalRosterSiteFlip plans q := mbqcOriginalRosterPublicPauliLift_flip plans cap mode step q
  have hFault := mbqcOriginalRosterPublicFlip_trapFault plans cap mode step i color label
  exact mbqcOriginalRosterCoherentSidePath_trap_zero plans cap mode step raw angle i color hMode
    0 count hTime start (mbqcOriginalGraphModeInput plans) η 1 rfl hCharge hInput tape record chain
      (hFault (fun h => hReject ((congrArg (fun x => TrapCopy.acceptsTrapColor Finset.univ TrapCopy.brickColor (x i) color)
        hFlip).mp h)))

/-- A zero clear arm remains zero after the actual selected terminal
read and its original downstream linear continuation. -/
theorem mbqcOriginalGraphSelectedRead_zero_left {A I S O Y : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [AddCommMonoid Y] [Module ℂ Y]
    (selected : A ↪ I) (τ : I → ZMod 4) (p : A → ZMod 2 × ZMod 2)
    (aux : Matrix S S ℂ) (G H : Matrix O ((I → Bool) × S) ℂ)
    (ψ φ : (I → Bool) × S → ℂ) (u v : I → MBQCOriginalKeyCharacter) (hZero : ψ = 0)
    (read : Matrix O O ℂ →ₗ[ℂ] Y) :
    read (mbqcOriginalTerminalSelectedCoherentAt selected τ p aux G H ψ φ u v) = 0 := by
  rw [mbqcOriginalTerminalSelectedCoherentAt_gauged,hZero,Matrix.mulVec_zero,
    mbqcOriginalTerminalSelectedGauged_zero_left,map_zero]

/-- The same zero law for the second coherent arm. -/
theorem mbqcOriginalGraphSelectedRead_zero_right {A I S O Y : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [AddCommMonoid Y] [Module ℂ Y]
    (selected : A ↪ I) (τ : I → ZMod 4) (p : A → ZMod 2 × ZMod 2)
    (aux : Matrix S S ℂ) (G H : Matrix O ((I → Bool) × S) ℂ)
    (ψ φ : (I → Bool) × S → ℂ) (u v : I → MBQCOriginalKeyCharacter) (hZero : φ = 0)
    (read : Matrix O O ℂ →ₗ[ℂ] Y) :
    read (mbqcOriginalTerminalSelectedCoherentAt selected τ p aux G H ψ φ u v) = 0 := by
  rw [mbqcOriginalTerminalSelectedCoherentAt_gauged,hZero,Matrix.mulVec_zero,
    mbqcOriginalTerminalSelectedGauged_zero_right,map_zero]

end

end QSampVerif
