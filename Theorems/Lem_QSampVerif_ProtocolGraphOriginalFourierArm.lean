import Theorems.Lem_QSampVerif_ProtocolGraphOriginalSelectedRecord
import Theorems.Lem_QSampVerif_NativeMBQCOriginalFourierPlainRecord

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 13100

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript Distillation CCZInjection TrapCode PauliBinary
open scoped Classical Matrix

noncomputable section

private abbrev W := NativeMeasuredWord
private abbrev I (plans : List MBQCCopyPlan) := Fin plans.length
private abbrev Rows (plans : List MBQCCopyPlan) := Σ i : I plans, Fin plans[i].shape.rows
private abbrev Leaves (d : ℕ) (jobs : List PreparationTreeKind) := PreparationRosterLeaf d jobs
private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

private abbrev Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) :=
  preparationRosterPlans v d bits π jobs tapes

/-- One surviving Fourier arm yields the exact original selected
resource columns. Its exception set uses the actual marked source
slots and the measured physical Pauli word on this graph. -/
theorem originalRosterGraphFourierTerminalArm {n K e z : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hv : 1 ≤ v) (fit : mbqcPlanVertices (Plans v d bits π jobs tapes) ≤ K) (marks : Finset (Fin K)) :
    let plans := Plans v d bits π jobs tapes
    ∀ (eq : Fin e ↪ (Σ i : I plans, MBQCOriginalRosterVertex plans 0 i))
      (co : Fin z ↪ (Σ i : I plans, MBQCOriginalRosterVertex plans 0 i)),
    (∀ j, let a := eq j; mbqcCopySourceSlot plans fit a.1 a.2.val.1 a.2.val.2 ∈ marks) →
    (∀ j, let a := co j; mbqcCopySourceSlot plans fit a.1 a.2.val.1 a.2.val.2 ∈ marks) →
    ∀ (X : ((Fin e → ZMod 8) × (Fin z → ZMod 2)) → Matrix (Qubits n) (MBQCOriginalRosterBasis plans S 0) ℂ)
      (frequency : (Fin e → ZMod 8) × (Fin z → ZMod 2))
      (η : S → ℂ) (hCols : ∀ i : I plans, 0 < plans[i].shape.columns)
      (cap : ℕ) (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
      (q : ∀ j, W (mbqcOriginalRosterGraphWidth plans j) × W (mbqcOriginalRosterGraphWidth plans j)),
    let mode (i : I plans) := plans[i].choice.mode
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let accept j := (D j).accept
    let count := mbqcPlanEdgeRounds plans
    let label := mbqcOriginalRosterPublicPauliLift (S := S) plans cap mode step q
    let tape := MBQCOriginalCopyChoices.padTape label 0 count
    let input := mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput plans) η
    let start := mbqcOriginalRosterSourceFourierSide eq co X input frequency
    let finish := physicalReadPathEnd 0 count
    let hEnd : mbqcPlanEdgeRounds plans ≤ finish := by simp only [finish,physicalReadPathEnd_eq_add,Nat.zero_add,count,le_refl]
    let E := mbqcOriginalRosterTerminalFlatEquiv plans S hEnd hCols
    let F := mbqcOriginalRosterTerminalFlatCharacters plans hEnd hCols
    ∀ (angle : ∀ j, (D j).Angle) (chain : MBQCOriginalCopyChoices (fun _ => Bool) 0 count)
      (record : NativeFramedOutcomes m accept 0 count),
    let out := nativeOriginalCoherentSidePath m accept
      (mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle) 0 count tape record chain start
    let bad := R.originalRosterGraphRecordBad marks q
    out.clear = 0 ∨
      ∃ factor : ∀ i : I plans, (Fin plans[i].shape.rows → Bool) → ℂ,
        mbqcOriginalTerminalCharacterGauge (F out.charge) *ᵥ (out.clear ∘ E.symm) =
          (fun p : (Rows plans → Bool) × S => (∏ i, factor i (fun a => p.1 ⟨i,a⟩)) * η p.2) ∧
        ∀ (discarded : Drop R.originalRosterTerminalByLeaf → Bool) (a : Leaves d jobs), a ∉ bad →
          ∃ c : ℂ, R.originalRosterGraphRecordColumns factor discarded a.1 a.2 =
            c • jobs[a.1].plainResourceColumn v (R.originalJobSecret a.1) π := by
  intro plans eq co hEq hCo X frequency η hCols cap step raw q mode D m accept count label tape input start finish
    hEnd E F angle chain record out bad
  have h := mbqcOriginalRosterFourierTerminalProduct plans fit marks eq co hEq hCo X frequency η hCols
    cap step raw q angle chain record
  rcases h with hZero | ⟨decoded,factor,hProduct,hGood⟩
  · exact Or.inl hZero
  let α (i : I plans) (r c : ℕ) := plans[i].angles.getD (c*plans[i].shape.rows+r) 0
  let T := mbqcOriginalRosterRealRecords_ofTrace plans cap mode step hCols α
    (fun i => MBQCRecordedCopy.plusRows plans[i].shape.rows) label decoded
  refine Or.inr ⟨factor,hProduct,fun discarded a ha => ?_⟩
  let i := R.originalRosterLeafCopyEmbedding a
  have hReal : plans[i].shape.trapColor = none :=
    congrArg (fun p : MBQCCopyPlan => p.shape.trapColor) (R.originalRosterLeafCopy_plan a)
  have hSource : i ∉ mbqcTouchedCopies plans marks := by
    intro hi
    exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a,Or.inl hi⟩)
  have hPauli (j : Fin plans[i].shape.rows × Fin (plans[i].shape.columns-1)) :
      mbqcOriginalRosterSiteFlip plans q i j = false := by
    apply Bool.eq_false_of_not_eq_true
    intro hj
    exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a,Or.inr ⟨j,hj⟩⟩)
  obtain ⟨hFlip,hColumn⟩ := hGood i ⟨hReal,hSource,hPauli⟩
  exact R.originalRosterGraphRecordColumns_clean hv hEnd T factor discarded a rfl hFlip rfl hColumn

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
