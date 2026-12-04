import Theorems.Lem_QSampVerif_NativeMBQCOriginalTrapFault
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterPlainProduct

set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 9950

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

private abbrev CopyState (rows cols k : ℕ) :=
  MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k) → Bool
private abbrev off (plans : List MBQCCopyPlan) (k : ℕ) := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2

private theorem trapProduct_reindex {rows cols j k : ℕ} (h : j = k) (color : Bool) (c : ℂ) (p : CopyState rows cols j) :
    mbqcOriginalTrapLiveProduct rows cols k color c ((Equiv.cast (congrArg (CopyState rows cols) h)) p,()) =
      mbqcOriginalTrapLiveProduct rows cols j color c (p,()) := by
  subst k
  rfl

/-- A designated unaffected original trap factor moves through each
joint graph cut with an explicit scalar. An allowed native decode at a
tested fault kills that factor, and its zero scalar remains absorbing. -/
theorem mbqcOriginalRosterCutAt_trap_product {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n)
    (u : ∀ j, MBQCOriginalRosterCopyWords plans k j → ℂ) (η : S → ℂ)
    (target : Fin plans.length) (color : Bool) (α : ℂ)
    (hMode : mode target = (MBQCCopyChoice.trap color).mode)
    (hTrap : u target = fun w => mbqcOriginalTrapLiveProduct plans[target].shape.rows plans[target].shape.columns
      (mbqcOriginalCopyProgress plans k target) color α (w,())) :
    let D := mbqcOriginalRosterCutAt plans S hk cap mode s
    let i := mbqcOriginalEdgeCopy plans hk
    ∀ (q : NativeMeasuredWord D.width × NativeMeasuredWord D.width) (d : NativeMeasuredWord D.width),
    d ∈ D.accept →
    ∃ (v : ∀ j, MBQCOriginalRosterCopyWords plans (k+1) j → ℂ) (β : ℂ),
      D.clear (mbqcOriginalRosterClearProduct u η) q d = mbqcOriginalRosterClearProduct v η ∧
      v target = (fun w => mbqcOriginalTrapLiveProduct plans[target].shape.rows plans[target].shape.columns
        (mbqcOriginalCopyProgress plans (k+1) target) color β (w,())) ∧
      ((α = 0 ∨ (target = i ∧ mbqcOriginalTrapLocalFault plans[i].shape.rows plans[i].shape.columns (off plans k) color q)) → β = 0) := by
  intro D i q d hAccept
  obtain ⟨v,hClear,hActive,hIdle⟩ := mbqcOriginalRosterCutAt_clear_product (S := S) plans hk cap mode s u η q d
  by_cases hTarget : target = i
  · subst target
    let rows := plans[i].shape.rows
    let cols := plans[i].shape.columns
    let r := off plans k
    let bef := (mbqcOriginalCopyProgress_current plans hk).1
    let aft := (mbqcOriginalCopyProgress_current plans hk).2
    let inChart := Equiv.cast (congrArg (CopyState rows cols) bef)
    let outChart := Equiv.cast (congrArg (CopyState rows cols) aft)
    let w := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols r)
    let q₀ : w × w := q
    let d₀ : w := d
    have hPass : d₀ ∈ mbqcOriginalCopyAccept rows cols (MBQCCopyChoice.trap color).mode r := by
      change d₀ ∈ mbqcOriginalCopyAccept rows cols (mode i) r at hAccept
      rw [hMode] at hAccept
      exact hAccept
    obtain ⟨β,hStep,hZero⟩ := mbqcOriginalTrapLiveProduct_step (rows := rows) (cols := cols) (k := r)
      (mbqcOriginalEdgeCopy_at plans hk) color α q₀ d₀ hPass
    refine ⟨v,β,hClear,?_,fun h => hZero (h.imp id And.right)⟩
    have hLocal : v i = fun p => mbqcOriginalCopyPlainAdvance rows cols Unit (mode i) r
        (fun p => u i (inChart.symm p.1)) q₀ d₀ (outChart p,()) := hActive
    have hIn : (fun p : MBQCOriginalCopyBasis rows cols Unit r => u i (inChart.symm p.1)) =
        mbqcOriginalTrapLiveProduct rows cols r color α := by
      funext ⟨p,z⟩
      rw [hTrap]
      have hAgain := trapProduct_reindex (rows := rows) (cols := cols) bef color α (inChart.symm p)
      change mbqcOriginalTrapLiveProduct rows cols r color α (inChart (inChart.symm p),()) = _ at hAgain
      rw [Equiv.apply_symm_apply] at hAgain
      cases z
      exact hAgain.symm
    rw [hLocal,hMode,hIn,hStep]
    funext p
    exact trapProduct_reindex (rows := rows) (cols := cols) aft color β p
  · let j : {j : Fin plans.length // j ≠ i} := ⟨target,hTarget⟩
    let away := mbqcOriginalCopyProgress_away plans hk target hTarget
    refine ⟨v,α,hClear,?_,?_⟩
    · have hU := hIdle j
      change v target = u target ∘ (Equiv.cast (congrArg (CopyState plans[target].shape.rows plans[target].shape.columns) away)) at hU
      rw [hU,hTrap]
      funext p
      exact trapProduct_reindex away color α p
    · rintro (hZero | ⟨h,falseBranch⟩)
      · exact hZero
      · exact (hTarget h).elim

end QSampVerif
