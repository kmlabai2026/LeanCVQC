import Theorems.Lem_QSampVerif_ProtocolGraphOriginalFourierArm
import Theorems.Lem_QSampVerif_ProtocolGraphOriginalSelectedRecordRead
import Theorems.Lem_QSampVerif_NativeMBQCOriginalPublicPauliTable
import Theorems.Lem_QSampVerif_NativeMBQCOriginalFourierTrapRead

set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 13300

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript Distillation TrapCode PauliBinary CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev Leaves (d : ℕ) (jobs : List PreparationTreeKind) := PreparationRosterLeaf d jobs
private abbrev I (plans : List MBQCCopyPlan) := Fin plans.length
private abbrev Rows (plans : List MBQCCopyPlan) := Σ i : I plans, Fin plans[i].shape.rows
private abbrev Vertices (plans : List MBQCCopyPlan) := Σ i : I plans, MBQCOriginalRosterVertex plans 0 i
private abbrev Label (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev Drop {A B : Type*} (embedding : A ↪ B) := {b : B // b ∉ Set.range embedding}
private abbrev Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) :=
  preparationRosterPlans v d bits π jobs tapes

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- At one original graph Fourier record, the common selected reader
acts on the literal padded resource products of both coherent arms.
The chronological Pauli tape determines one common exceptional leaf
set, and a zero clear arm gives zero on every pad table. -/
theorem originalRosterGraphFourierRecordedRead {n K e₁ z₁ e₂ z₂ : ℕ} {S O Y : Type*}
    [Fintype S] [DecidableEq S] [AddCommMonoid Y] [Module ℂ Y]
    (hv : 1 ≤ v) (fit : mbqcPlanVertices (Plans v d bits π jobs tapes) ≤ K) (marks : Finset (Fin K)) :
    let plans := Plans v d bits π jobs tapes
    ∀ (eq₁ : Fin e₁ ↪ Vertices plans) (co₁ : Fin z₁ ↪ Vertices plans)
      (eq₂ : Fin e₂ ↪ Vertices plans) (co₂ : Fin z₂ ↪ Vertices plans),
    (∀ j, let a := eq₁ j; mbqcCopySourceSlot plans fit a.1 a.2.val.1 a.2.val.2 ∈ marks) →
    (∀ j, let a := co₁ j; mbqcCopySourceSlot plans fit a.1 a.2.val.1 a.2.val.2 ∈ marks) →
    (∀ j, let a := eq₂ j; mbqcCopySourceSlot plans fit a.1 a.2.val.1 a.2.val.2 ∈ marks) →
    (∀ j, let a := co₂ j; mbqcCopySourceSlot plans fit a.1 a.2.val.1 a.2.val.2 ∈ marks) →
    ∀ (X : Label e₁ z₁ → Matrix (Qubits n) (MBQCOriginalRosterBasis plans S 0) ℂ)
      (Y' : Label e₂ z₂ → Matrix (Qubits n) (MBQCOriginalRosterBasis plans S 0) ℂ)
      (leftFrequency : Label e₁ z₁) (rightFrequency : Label e₂ z₂)
      (η ξ : S → ℂ) (hCols : ∀ i : I plans, 0 < plans[i].shape.columns)
      (cap : ℕ) (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length),
    let mode (i : I plans) := plans[i].choice.mode
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let accept j := (D j).accept
    let count := mbqcPlanEdgeRounds plans
    let leftInput := mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput plans) η
    let rightInput := mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput plans) ξ
    let leftStart := mbqcOriginalRosterSourceFourierSide eq₁ co₁ X leftInput leftFrequency
    let rightStart := mbqcOriginalRosterSourceFourierSide eq₂ co₂ Y' rightInput rightFrequency
    let finish := physicalReadPathEnd 0 count
    let hEnd : mbqcPlanEdgeRounds plans ≤ finish := by simp only [finish,physicalReadPathEnd_eq_add,Nat.zero_add,count,le_refl]
    let E := mbqcOriginalRosterTerminalFlatEquiv plans S hEnd hCols
    let F := mbqcOriginalRosterTerminalFlatCharacters plans hEnd hCols
    ∀ (angle : ∀ j, (D j).Angle) (q : FutureUseMasks m 0 count)
      (lc rc : MBQCOriginalCopyChoices (fun _ => Bool) 0 count) (record : NativeFramedOutcomes m accept 0 count)
      (τ : Rows plans → ZMod 4) (aux : Matrix S S ℂ) (response : Matrix O (Qubits n) ℂ),
    let selected := R.originalRosterTerminalByLeaf
    let pauli := mbqcOriginalRosterPublicPauliTable (S := S) plans cap mode step 0 count q
    let bad := R.originalRosterGraphRecordBad marks pauli
    let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle
    let left := nativeOriginalCoherentSidePath m accept advance 0 count q record lc leftStart
    let right := nativeOriginalCoherentSidePath m accept advance 0 count q record rc rightStart
    let G := (response * left.cipher.submatrix id E.symm) * mbqcOriginalTerminalBankUndo (S := S) τ
    let H := (response * right.cipher.submatrix id E.symm) * mbqcOriginalTerminalBankUndo (S := S) τ
    let lf := F left.charge
    let rf := F right.charge
    let ψ := left.clear ∘ E.symm
    let φ := right.clear ∘ E.symm
    ∀ (read : ((Σ a : Leaves d jobs, Fin (jobs[a.1].resourceRows v)) → ZMod 2 × ZMod 2) → Matrix O O ℂ →ₗ[ℂ] Y),
    let scalar p := read p (mbqcOriginalTerminalSelectedCoherentAt selected τ p aux G H ψ φ lf rf)
    (∀ p, scalar p = 0) ∨
      ∃ leftFactor rightFactor : ∀ i : I plans, (Fin plans[i].shape.rows → Bool) → ℂ,
      (∀ (discarded : Drop selected → Bool) (a : Leaves d jobs), a ∉ bad →
        ∃ c : ℂ, R.originalRosterGraphRecordColumns leftFactor discarded a.1 a.2 =
          c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π) ∧
      (∀ (discarded : Drop selected → Bool) (a : Leaves d jobs), a ∉ bad →
        ∃ c : ℂ, R.originalRosterGraphRecordColumns rightFactor discarded a.1 a.2 =
          c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π) ∧
      ∀ p, scalar p = read p (mbqcOriginalTerminalSelectedDyads selected (mbqcOriginalTerminalBankPauli p aux)
        (mbqcOriginalTerminalSelectedOperator selected τ G lf) (mbqcOriginalTerminalSelectedOperator selected τ H rf)
        (fun discarded => originalRosterGraphColumnVector (R.originalRosterGraphRecordColumns leftFactor discarded)
          (R.originalRosterGraphRecordSpectator leftFactor discarded η))
        (fun discarded => originalRosterGraphColumnVector (R.originalRosterGraphRecordColumns rightFactor discarded)
          (R.originalRosterGraphRecordSpectator rightFactor discarded ξ))) := by
  intro plans eq₁ co₁ eq₂ co₂ hEq₁ hCo₁ hEq₂ hCo₂ X Y' leftFrequency rightFrequency η ξ hCols cap step raw mode D m accept count
    leftInput rightInput leftStart rightStart finish hEnd E F angle q lc rc record τ aux response selected pauli bad advance left right
    G H lf rf ψ φ read scalar
  let tape := MBQCOriginalCopyChoices.padTape (mbqcOriginalRosterPublicPauliLift (S := S) plans cap mode step pauli) 0 count
  have hTape : tape = q := mbqcOriginalRosterPublicPauliTable_tape (S := S) plans cap mode step 0 count q
  have hLeftRaw := R.originalRosterGraphFourierTerminalArm hv fit marks eq₁ co₁ hEq₁ hCo₁ X leftFrequency η hCols cap step raw pauli angle lc record
  have hRightRaw := R.originalRosterGraphFourierTerminalArm hv fit marks eq₂ co₂ hEq₂ hCo₂ Y' rightFrequency ξ hCols cap step raw pauli angle rc record
  let leftOut := nativeOriginalCoherentSidePath m accept advance 0 count tape record lc leftStart
  let rightOut := nativeOriginalCoherentSidePath m accept advance 0 count tape record rc rightStart
  have hLeftOut : leftOut = left := by unfold leftOut left; rw [hTape]
  have hRightOut : rightOut = right := by unfold rightOut right; rw [hTape]
  change leftOut.clear = 0 ∨ ∃ factor : ∀ i : I plans, (Fin plans[i].shape.rows → Bool) → ℂ,
    mbqcOriginalTerminalCharacterGauge (F leftOut.charge) *ᵥ (leftOut.clear ∘ E.symm) =
        (fun p : (Rows plans → Bool) × S => (∏ i, factor i (fun a => p.1 ⟨i,a⟩)) * η p.2) ∧
      ∀ (discarded : Drop selected → Bool) (a : Leaves d jobs), a ∉ bad →
        ∃ c : ℂ, R.originalRosterGraphRecordColumns factor discarded a.1 a.2 =
          c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π at hLeftRaw
  change rightOut.clear = 0 ∨ ∃ factor : ∀ i : I plans, (Fin plans[i].shape.rows → Bool) → ℂ,
    mbqcOriginalTerminalCharacterGauge (F rightOut.charge) *ᵥ (rightOut.clear ∘ E.symm) =
        (fun p : (Rows plans → Bool) × S => (∏ i, factor i (fun a => p.1 ⟨i,a⟩)) * ξ p.2) ∧
      ∀ (discarded : Drop selected → Bool) (a : Leaves d jobs), a ∉ bad →
        ∃ c : ℂ, R.originalRosterGraphRecordColumns factor discarded a.1 a.2 =
          c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π at hRightRaw
  rw [hLeftOut] at hLeftRaw
  rw [hRightOut] at hRightRaw
  rcases hLeftRaw with hZero | ⟨leftFactor,hLeft,hCleanLeft⟩
  · have he : ψ = 0 := by unfold ψ; rw [hZero]; rfl
    exact Or.inl (fun p => mbqcOriginalGraphSelectedRead_zero_left selected τ p aux G H ψ φ lf rf he (read p))
  rcases hRightRaw with hZero | ⟨rightFactor,hRight,hCleanRight⟩
  · have he : φ = 0 := by unfold φ; rw [hZero]; rfl
    exact Or.inl (fun p => mbqcOriginalGraphSelectedRead_zero_right selected τ p aux G H ψ φ lf rf he (read p))
  exact Or.inr ⟨leftFactor,rightFactor,hCleanLeft,hCleanRight,fun p =>
    R.originalRosterGraphRecordedOutput τ p aux G H ψ φ lf rf leftFactor rightFactor η ξ hLeft hRight (read p)⟩

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
