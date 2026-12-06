import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentRealHistory
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentTrapBank
import Theorems.Lem_QSampVerif_NativeMBQCOriginalScheduledPlainInput
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalCopyFactors
import Theorems.Lem_QSampVerif_NativeMBQCOriginalMarkedSlotEmbeddings

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection HNTest
open scoped Classical Matrix

noncomputable section

private abbrev I (plans : List MBQCCopyPlan) := Fin plans.length
private abbrev Rows (plans : List MBQCCopyPlan) := Σ i : I plans, Fin plans[i].shape.rows
private abbrev W := NativeMeasuredWord

private theorem framedTrace_padTape_exists {m : ℕ → ℕ} {accept : ∀ j, Finset (W (m j))}
    (k h : ℕ) (labels : ∀ j, W (m j) × W (m j)) (d : NativeFramedOutcomes m accept k h) :
    ∃ decoded : ∀ j, W (m j),
      mbqcFramedTraceAgrees labels decoded k h (MBQCOriginalCopyChoices.padTape labels k h) d := by
  induction h generalizing k with
  | zero => exact ⟨fun _ => 0,trivial⟩
  | succ h ih =>
    obtain ⟨r,ds⟩ := d
    obtain ⟨decoded,hTrace⟩ := ih (k+1) ds
    let update (j : ℕ) : W (m j) := if hj : k = j then hj ▸ r.val else decoded j
    have hTail := mbqcFramedTraceAgrees_congr (other := labels) (prior := update) (k+1) h
      (MBQCOriginalCopyChoices.padTape labels (k+1) h) ds (fun _ _ _ => rfl)
      (fun j hJ _ => by simp only [update,dif_neg (show k ≠ j by omega)]) hTrace
    exact ⟨update,rfl,by simp only [update,dif_pos rfl],hTail⟩

/-- The admitted original graph branch has its native clear product
after the terminal character gauge. The only arbitrary real-copy factors
come from touched source copies and actual horizontal Pauli flips. -/
theorem mbqcOriginalRosterFourierTerminalProduct {n K e z : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (fit : mbqcPlanVertices plans ≤ K) (marks : Finset (Fin K))
    (eq : Fin e ↪ (Σ i : I plans, MBQCOriginalRosterVertex plans 0 i))
    (co : Fin z ↪ (Σ i : I plans, MBQCOriginalRosterVertex plans 0 i))
    (hEq : ∀ j, let a := eq j; mbqcCopySourceSlot plans fit a.1 a.2.val.1 a.2.val.2 ∈ marks)
    (hCo : ∀ j, let a := co j; mbqcCopySourceSlot plans fit a.1 a.2.val.1 a.2.val.2 ∈ marks)
    (X : ((Fin e → ZMod 8) × (Fin z → ZMod 2)) → Matrix (Qubits n) (MBQCOriginalRosterBasis plans S 0) ℂ)
    (frequency : (Fin e → ZMod 8) × (Fin z → ZMod 2))
    (η : S → ℂ) (hCols : ∀ i : I plans, 0 < plans[i].shape.columns)
    (cap : ℕ) (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (q : ∀ j, W (mbqcOriginalRosterGraphWidth plans j) × W (mbqcOriginalRosterGraphWidth plans j)) :
    let mode (i : I plans) := plans[i].choice.mode
    let α (i : I plans) (r c : ℕ) := plans[i].angles.getD (c*plans[i].shape.rows+r) 0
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
    let good (i : I plans) := plans[i].shape.trapColor = none ∧ i ∉ mbqcTouchedCopies plans marks ∧
      ∀ j, mbqcOriginalRosterSiteFlip plans q i j = false
    ∀ (angle : ∀ j, (D j).Angle) (chain : MBQCOriginalCopyChoices (fun _ => Bool) 0 count)
      (record : NativeFramedOutcomes m accept 0 count),
    let out := nativeOriginalCoherentSidePath m accept
      (mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle) 0 count tape record chain start
    out.clear = 0 ∨
      ∃ (decoded : ∀ j, W (m j)) (factor : ∀ i, (Fin plans[i].shape.rows → Bool) → ℂ),
        let T := mbqcOriginalRosterRealRecords_ofTrace plans cap mode step hCols α
          (fun i => MBQCRecordedCopy.plusRows plans[i].shape.rows) label decoded
        mbqcOriginalTerminalCharacterGauge (F out.charge) *ᵥ (out.clear ∘ E.symm) =
          (fun p : (Rows plans → Bool) × S => (∏ i, factor i (fun a => p.1 ⟨i,a⟩)) * η p.2) ∧
        ∀ i, good i →
          T.flip i = (fun _ _ => false) ∧
          ∀ w, factor i w = T.factor finish i (w ∘ mbqcOriginalRosterTerminalVertex plans hEnd i (hCols i)) := by
  intro mode α D m accept count label tape input start finish hEnd E F good angle chain record out
  obtain ⟨decoded,hTrace⟩ := framedTrace_padTape_exists 0 count label record
  let T := mbqcOriginalRosterRealRecords_ofTrace plans cap mode step hCols α
    (fun i => MBQCRecordedCopy.plusRows plans[i].shape.rows) label decoded
  have hMode (i : I plans) (hi : good i) : mode i = fun r c => .real (T.angles i r c) := by
    unfold mode MBQCCopyPlan.choice
    rw [hi.1]
    rfl
  have hInput : T.carriesCleanCopies good η start := by
    refine Or.inr ⟨mbqcOriginalGraphModeInput plans,rfl,fun i hi => ?_⟩
    refine ⟨funext (fun w => ?_), ?_⟩
    · exact (mbqcOriginalGraphModeInput_real plans i hi.1 w).trans (T.factor_initial_plus i rfl w).symm
    · exact mbqcOriginalRosterSourceCharge_zero_of_defects fit marks eq co frequency hEq hCo i hi.2.1
  have hRecord : T.historyAgrees (S := S) cap mode step good 0 count tape record :=
    mbqcOriginalRosterRealRecords_ofTrace_historyAgrees plans cap mode step hCols α
      (fun i => MBQCRecordedCopy.plusRows plans[i].shape.rows) label decoded good 0 count tape record hTrace
  have hTime : 0+count ≤ mbqcPlanEdgeRounds plans := by simp only [Nat.zero_add,count,le_refl]
  have hOut : T.carriesCleanCopies good η out :=
    T.coherentClearPath cap mode step raw angle good hMode η 0 count hTime start hInput tape record chain hRecord
  rcases hOut with hZero | ⟨u,hClear,hGood⟩
  · exact Or.inl hZero
  let val (i : I plans) : MBQCOriginalCopyFactor plans finish i := ⟨u i,out.charge i⟩
  let factor := fun i => mbqcOriginalRosterTerminalCopyFactor plans hEnd i (hCols i) (val i)
  refine Or.inr ⟨decoded,factor,?_,fun i hi => ?_⟩
  · exact mbqcOriginalRosterTerminalCoherentProduct plans hEnd hCols out val η hClear rfl
  · have hPauli : mbqcOriginalRosterSiteFlip plans
        (fun j => (mbqcOriginalRosterPublicReadWord plans cap mode step (fun k => (label k).1) j,0)) =
          mbqcOriginalRosterSiteFlip plans q := mbqcOriginalRosterPublicPauliLift_flip plans cap mode step q
    have hFlip : T.flip i = (fun _ _ => false) :=
      mbqcOriginalRosterRealReadTable_noFlip (S := S) plans cap mode step (fun k => (label k).1) i
        (fun j => (congrFun (congrFun hPauli i) j).trans (hi.2.2 j))
    refine ⟨hFlip,fun w => ?_⟩
    have hClean := mbqcOriginalRosterTerminalCopyFactor_clean plans hEnd i (hCols i) (val i) (hGood i hi).2
    exact (congrFun hClean w).trans (congrFun (hGood i hi).1 _)

end

end QSampVerif
