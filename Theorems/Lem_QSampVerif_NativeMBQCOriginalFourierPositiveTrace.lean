import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterSelectedMass
import Theorems.Lem_QSampVerif_NativeMBQCOriginalFourierPlainRecord

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12600

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev I (plans : List MBQCCopyPlan) := Fin plans.length
private abbrev Rows (plans : List MBQCCopyPlan) := Σ i : I plans, Fin plans[i].shape.rows
private abbrev W := NativeMeasuredWord

/-- The exact original positive Fourier arm has one reference multiplier
throughout the admitted private graph records and selected terminal pads.
The clear scalar is the actual graph branch mass with its original
scheduled inputs and the same normalized spectator. -/
theorem mbqcOriginalRosterFourierPositiveTrace {n e z : ℕ} {A S : Type*} [Fintype A] [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan)
    (eq : Fin e ↪ (Σ i : I plans, MBQCOriginalRosterVertex plans 0 i))
    (co : Fin z ↪ (Σ i : I plans, MBQCOriginalRosterVertex plans 0 i))
    (X : ((Fin e → ZMod 8) × (Fin z → ZMod 2)) → Matrix (Qubits n) (MBQCOriginalRosterBasis plans S 0) ℂ)
    (frequency : (Fin e → ZMod 8) × (Fin z → ZMod 2))
    (η : S → ℂ) (hη : bornWeight η = 1) (hCols : ∀ i : I plans, 0 < plans[i].shape.columns)
    (cap : ℕ) (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (q : ∀ j, W (mbqcOriginalRosterGraphWidth plans j) × W (mbqcOriginalRosterGraphWidth plans j)) (b : ℕ → Bool)
    (selected : A ↪ Rows plans) (τ : Rows plans → ZMod 4) (aux : Matrix S S ℂ)
    (response : Matrix (Qubits n) (Qubits n) ℂ) :
    let mode (i : I plans) := plans[i].choice.mode
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let accept j := (D j).accept
    let count := mbqcPlanEdgeRounds plans
    let label := mbqcOriginalRosterPublicPauliLift (S := S) plans cap mode step q
    let tape := MBQCOriginalCopyChoices.padTape label 0 count
    let bits := MBQCOriginalCopyChoices.ofFunction b 0 count
    let input := mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput plans) η
    let start := mbqcOriginalRosterSourceFourierSide eq co X input frequency
    let finish := physicalReadPathEnd 0 count
    let hEnd : mbqcPlanEdgeRounds plans ≤ finish := by simp only [finish,physicalReadPathEnd_eq_add,Nat.zero_add,count,le_refl]
    let E := mbqcOriginalRosterTerminalFlatEquiv plans S hEnd hCols
    let F := mbqcOriginalRosterTerminalFlatCharacters plans hEnd hCols
    ∀ (angle : ∀ j, (D j).Angle),
    let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle
    let out (d : NativeFramedOutcomes m accept 0 count) :=
      nativeOriginalCoherentSidePath m accept advance 0 count tape d bits start
    let zero := MBQCOriginalCopyChoices.ofFunction (fun j => (0 : W (m j))) 0 count
    let fixed := mbqcOriginalDecodedWordsRun m advance 0 count tape zero bits start
    let G (arm : MBQCOriginalRosterCoherentSide n plans S finish) :=
      (response * arm.cipher.submatrix id E.symm) * mbqcOriginalTerminalBankUndo τ
    (∑ d : NativeFramedOutcomes m accept 0 count,
      (Fintype.card (A → ZMod 2 × ZMod 2) : ℝ)⁻¹ * ∑ p : A → ZMod 2 × ZMod 2,
        (mbqcOriginalTerminalSelectedCoherentAt selected τ p aux (G (out d)) (G (out d))
          ((out d).clear ∘ E.symm) ((out d).clear ∘ E.symm) (F (out d).charge) (F (out d).charge)).trace.re) =
      (∑ d : NativeFramedOutcomes m accept 0 count, bornWeight (out d).clear) *
        refMass (liveReference (Rows plans → Bool) (amplitudeDensity (aux *ᵥ η))) (G fixed) := by
  intro mode D m accept count label tape bits input start finish hEnd E F angle advance out zero fixed G
  have hTime : 0+count ≤ mbqcPlanEdgeRounds plans := by simp only [Nat.zero_add,count,le_refl]
  let initial (i : I plans) : MBQCOriginalCopyFactor plans 0 i :=
    ⟨mbqcOriginalGraphModeInput plans i,mbqcOriginalRosterSourceCharge eq co frequency i⟩
  exact mbqcOriginalRosterSelectedRecord_meanTrace plans cap mode step raw angle label b hTime hEnd hCols start
    initial η hη rfl rfl selected τ aux response

end

end QSampVerif
