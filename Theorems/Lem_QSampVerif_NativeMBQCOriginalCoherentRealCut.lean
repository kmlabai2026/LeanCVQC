import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterRealCut
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCoherentProduct
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentCleanCharge

set_option autoImplicit false
set_option maxHeartbeats 7800000
set_option maxRecDepth 11200

namespace QSampVerif.MBQCOriginalRosterRealRecords

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

private abbrev CopyState (rows cols r : ℕ) :=
  MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take r) → Bool

private abbrev off (plans : List MBQCCopyPlan) (k : ℕ) := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2

private theorem realFactor_reindex {plans : List MBQCCopyPlan} (T : MBQCOriginalRosterRealRecords plans)
    (j : Fin plans.length) {a b : ℕ} (h : a = b)
    (u : CopyState plans[j].shape.rows plans[j].shape.columns a) :
    T.localFactor j b (Equiv.cast (congrArg (CopyState plans[j].shape.rows plans[j].shape.columns) h) u,()) =
      T.localFactor j a (u,()) := by
  subst b
  rfl

/-- The coherent original graph cut advances every clean real copy
exactly along its original local logical path. An unsupported odd
Fourier choice on the addressed clean copy makes its entire factor
zero, independently of all the other charged copy factors. -/
theorem coherentClearStep {plans : List MBQCCopyPlan} (T : MBQCOriginalRosterRealRecords plans)
    {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (s : RoundStep n) (raw : Qubits s.outW.length)
    (a : (mbqcOriginalRosterCutAt plans S hk cap mode s).Angle)
    (w : MBQCOriginalRosterCoherentSide n plans S k)
    (u : ∀ j, MBQCOriginalRosterCopyWords plans k j → ℂ) (η : S → ℂ)
    (hClear : w.clear = mbqcOriginalRosterClearProduct u η)
    (good : Fin plans.length → Prop)
    (hMode : ∀ j, good j → mode j = fun r c => .real (T.angles j r c))
    (hInput : ∀ j, good j → u j = T.factor k j)
    (hCharge : ∀ j, good j → w.charge j = 0) :
    let D := mbqcOriginalRosterCutAt plans S hk cap mode s
    let i := mbqcOriginalEdgeCopy plans hk
    ∀ (q : NativeMeasuredWord D.width × NativeMeasuredWord D.width) (d : NativeMeasuredWord D.width) (b : Bool),
      (good i → T.stepAgrees (S := S) hk cap mode s q d) →
      let w' := mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode s raw a w q d b
      ∃ v : ∀ j, MBQCOriginalRosterCopyWords plans (k+1) j → ℂ,
        w'.clear = mbqcOriginalRosterClearProduct v η ∧
        ∀ j, good j → w'.charge j = 0 ∧ v j = if j = i ∧ b = true then 0 else T.factor (k+1) j := by
  intro D i q d b hTrace w'
  let source : MBQCOriginalRosterCoherentSide n plans S k := ⟨w.cipher,mbqcOriginalRosterClearProduct u η,w.charge⟩
  have hSource : w = source := by
    change w = ⟨w.cipher,_,w.charge⟩
    rw [← hClear]
  obtain ⟨v,hProduct,hAt,hIdle⟩ := mbqcOriginalRosterCutAt_coherent_clear_product (S := S)
    plans hk cap mode s raw a w.cipher u η w.charge q d b
  have hClear' : w'.clear = mbqcOriginalRosterClearProduct v η := by
    change (mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode s raw a w q d b).clear = _
    rw [hSource]
    exact hProduct
  refine ⟨v,hClear',fun j hj => ⟨mbqcOriginalRosterCutAt_coherentCharge_zero plans hk cap mode s raw a w
    j (hCharge j hj) q d b,?_⟩⟩
  by_cases hJ : j = i
  · subst j
    let rows := plans[i].shape.rows
    let cols := plans[i].shape.columns
    let r := off plans k
    let before := (mbqcOriginalCopyProgress_current plans hk).1
    let after := (mbqcOriginalCopyProgress_current plans hk).2
    let E := Equiv.cast (congrArg (CopyState rows cols) before)
    let F := Equiv.cast (congrArg (CopyState rows cols) after)
    let f := (mbqcOriginalRosterEdgeCharactersBefore plans hk w.charge).1
    let state : MBQCOriginalCopyCoherentSide n rows cols Unit r := ⟨0,fun p => u i (E.symm p.1),f⟩
    let angles := mbqcOriginalCopyAngles rows cols r 1 (a,())
    let word := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols r)
    let q₀ : word × word := q
    let d₀ : word := d
    have hFocus := (mbqcOriginalRosterFocusCharacters_zero_iff (plans := plans) (k := k) (ref := k)
      (offset := r) i before (fun _ => rfl) w.charge).1.mpr (hCharge i hj)
    have hLocal : v i = fun p => (mbqcOriginalCopyCoherentAdvance state cap s raw (mode i) angles q₀ d₀ b).clear
      (F p,()) := hAt
    have hNext := mbqcOriginalCopyCoherentAdvance_clear_uncharged (mbqcOriginalEdgeCopy_at plans hk)
      state hFocus cap s raw (mode i) angles q₀ d₀ b
    cases b
    · have hIn : state.clear = T.localFactor i r := by
        funext ⟨p,z⟩
        cases z
        change u i (E.symm p) = _
        rw [hInput i hj]
        have hChart := realFactor_reindex T i before (E.symm p)
        change T.localFactor i r (E (E.symm p),()) = _ at hChart
        rw [Equiv.apply_symm_apply] at hChart
        exact hChart.symm
      have hStep : mbqcOriginalCopyPlainAdvance rows cols Unit (fun a b => .real (T.angles i a b)) r
          (T.localFactor i r) q₀ d₀ = T.localFactor i (r+1) :=
        mbqcOriginalRealLive_next_of_trace (T.positiveColumns i) (mbqcOriginalEdgeCopy_at plans hk)
          (T.angles i) (T.flip i) (T.sign i) (T.decoded i) (T.input i) q₀ d₀ (hTrace hj)
      rw [hLocal,hNext]
      simp only [Bool.false_eq_true,if_false,hIn,hMode i hj,and_false]
      funext p
      exact (congrFun hStep (F p,())).trans (realFactor_reindex T i after p)
    · rw [hLocal,hNext]
      simp only [if_true,Pi.zero_apply,and_self]
      rfl
  · let away := mbqcOriginalCopyProgress_away plans hk j hJ
    have hEq : v j = u j ∘ (Equiv.cast (congrArg (CopyState plans[j].shape.rows plans[j].shape.columns) away)) :=
      hIdle ⟨j,hJ⟩
    rw [hEq,hInput j hj,if_neg (fun h => hJ h.1)]
    funext p
    exact realFactor_reindex T j away p

end

end QSampVerif.MBQCOriginalRosterRealRecords
