import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentCleanCharge
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCoherentProduct
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTrapHistory

set_option autoImplicit false
set_option maxHeartbeats 7400000
set_option maxRecDepth 10700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

noncomputable section

private abbrev CopyState (rows cols r : ℕ) :=
  MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take r) → Bool

private abbrev W {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

private theorem trapProduct_reindex {rows cols j k : ℕ} (h : j = k)
    (color : Bool) (c : ℂ) (p : CopyState rows cols j) :
    mbqcOriginalTrapLiveProduct rows cols k color c ((Equiv.cast (congrArg (CopyState rows cols) h)) p,()) =
      mbqcOriginalTrapLiveProduct rows cols j color c (p,()) := by
  subst k
  rfl

private theorem graphHorizontalWord_nonzero {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (q : NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)) (hq : ∃ j, q j = 1) :
    nativeMBQCMeasuredBit (mbqcOriginalCopyHorizontalWord h q) = true := by
  obtain ⟨j,hj⟩ := hq
  let w : mbqcOriginalCopyMeasuredWidth rows cols k = 1 := by simp only [mbqcOriginalCopyMeasuredWidth,h]
  have hAt {a b : ℕ} (e : a = b) (x : NativeMeasuredWord a) (l : Fin a) :
      Equiv.cast (congrArg NativeMeasuredWord e) x (finCongr e l) = x l := by subst b; rfl
  have hBit := hAt w q j
  have hZero : finCongr w j = (0 : Fin 1) := Subsingleton.elim _ _
  rw [hZero,hj] at hBit
  change decide ((Equiv.cast (congrArg NativeMeasuredWord w) q) 0 = 1) = true
  exact decide_eq_true hBit

/-- One original charged graph cut preserves a designated trap's clear
factor and its zero charge. A measured flip tested by that trap forces
its scalar to zero even with arbitrary coherent charges on the other
copies and an arbitrary full original ciphertext operator. -/
theorem mbqcOriginalRosterCutAt_coherentTrapProduct {n k : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (s : RoundStep n) (raw : Qubits s.outW.length)
    (a : (mbqcOriginalRosterCutAt plans S hk cap mode s).Angle)
    (w : MBQCOriginalRosterCoherentSide n plans S k)
    (u : ∀ j, MBQCOriginalRosterCopyWords plans k j → ℂ) (η : S → ℂ)
    (target : Fin plans.length) (color : Bool) (α : ℂ)
    (hMode : mode target = (MBQCCopyChoice.trap color).mode)
    (hClear : w.clear = mbqcOriginalRosterClearProduct u η)
    (hCharge : w.charge target = 0)
    (hTrap : u target = fun p => mbqcOriginalTrapLiveProduct plans[target].shape.rows plans[target].shape.columns
      (mbqcOriginalCopyProgress plans k target) color α (p,())) :
    let D := mbqcOriginalRosterCutAt plans S hk cap mode s
    ∀ (q : W D × W D) (d : W D) (b : Bool), d ∈ D.accept →
    let w' := mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode s raw a w q d b
    ∃ (v : ∀ j, MBQCOriginalRosterCopyWords plans (k+1) j → ℂ) (β : ℂ),
      w'.clear = mbqcOriginalRosterClearProduct v η ∧ w'.charge target = 0 ∧
      v target = (fun p => mbqcOriginalTrapLiveProduct plans[target].shape.rows plans[target].shape.columns
        (mbqcOriginalCopyProgress plans (k+1) target) color β (p,())) ∧
      ((α = 0 ∨ mbqcOriginalRosterTrapFaultAt plans target color k q) → β = 0) := by
  intro D q d b hAccept w'
  let i := mbqcOriginalEdgeCopy plans hk
  let r := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
  let w₀ : MBQCOriginalRosterCoherentSide n plans S k := ⟨w.cipher,mbqcOriginalRosterClearProduct u η,w.charge⟩
  have hW : w = w₀ := by
    change w = ⟨w.cipher,_,w.charge⟩
    rw [← hClear]
  obtain ⟨v,hNew,hActive,hIdle⟩ := mbqcOriginalRosterCutAt_coherent_clear_product (S := S)
    plans hk cap mode s raw a w.cipher u η w.charge q d b
  have hClear' : w'.clear = mbqcOriginalRosterClearProduct v η := by
    change (mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode s raw a w q d b).clear = _
    rw [hW]
    exact hNew
  have hCharge' : w'.charge target = 0 :=
    mbqcOriginalRosterCutAt_coherentCharge_zero plans hk cap mode s raw a w target hCharge q d b
  by_cases ht : target = i
  · subst target
    let rows := plans[i].shape.rows
    let cols := plans[i].shape.columns
    let before := (mbqcOriginalCopyProgress_current plans hk).1
    let after := (mbqcOriginalCopyProgress_current plans hk).2
    let inChart := Equiv.cast (congrArg (CopyState rows cols) before)
    let outChart := Equiv.cast (congrArg (CopyState rows cols) after)
    let f := (mbqcOriginalRosterEdgeCharactersBefore plans hk w.charge).1
    let φ : MBQCOriginalCopyCoherentSide n rows cols Unit r := ⟨0,fun p => u i (inChart.symm p.1),f⟩
    let angles := mbqcOriginalCopyAngles rows cols r 1 (a,())
    let word := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols r)
    let q₀ : word × word := q
    let d₀ : word := d
    have hFocus := (mbqcOriginalRosterFocusCharacters_zero_iff (plans := plans) (k := k) (ref := k)
      (offset := r) i before (fun _ => rfl) w.charge).1.mpr hCharge
    have hNext : v i = fun p => (mbqcOriginalCopyCoherentAdvance φ cap s raw (mode i) angles q₀ d₀ b).clear
        (outChart p,()) := hActive
    have hLocal := mbqcOriginalCopyCoherentAdvance_clear_uncharged
      (mbqcOriginalEdgeCopy_at plans hk) φ hFocus cap s raw (mode i) angles q₀ d₀ b
    cases b
    · have hIn : φ.clear = mbqcOriginalTrapLiveProduct rows cols r color α := by
        funext ⟨p,z⟩
        change u i (inChart.symm p) = _
        rw [hTrap]
        have hAgain := trapProduct_reindex (rows := rows) (cols := cols) before color α (inChart.symm p)
        change mbqcOriginalTrapLiveProduct rows cols r color α (inChart (inChart.symm p),()) = _ at hAgain
        rw [Equiv.apply_symm_apply] at hAgain
        cases z
        exact hAgain.symm
      have hPass : d₀ ∈ mbqcOriginalCopyAccept rows cols (MBQCCopyChoice.trap color).mode r := by
        change d₀ ∈ mbqcOriginalCopyAccept rows cols (mode i) r at hAccept
        rw [hMode] at hAccept
        exact hAccept
      obtain ⟨β,hStep,hZero⟩ := mbqcOriginalTrapLiveProduct_step (rows := rows) (cols := cols) (k := r)
        (mbqcOriginalEdgeCopy_at plans hk) color α q₀ d₀ hPass
      refine ⟨v,β,hClear',hCharge',?_,?_⟩
      · rw [hNext,hLocal]
        simp only [Bool.false_eq_true,if_false,hIn,hMode]
        funext p
        exact (congrFun hStep (outChart p,())).trans (trapProduct_reindex (rows := rows) (cols := cols) after color β p)
      · rintro (hα | ⟨hClock,hCopy,x,y,hEdge,hColor,hNonzero⟩)
        · exact hZero (Or.inl hα)
        · exact hZero (Or.inr ⟨x,y,hEdge,hColor,graphHorizontalWord_nonzero hEdge q₀.1 hNonzero⟩)
    · refine ⟨v,0,hClear',hCharge',?_,fun _ => rfl⟩
      rw [hNext,hLocal]
      simp only [if_true,Pi.zero_apply,mbqcOriginalTrapLiveProduct,zero_mul]
      rfl
  · let j : {j : Fin plans.length // j ≠ i} := ⟨target,ht⟩
    let away := mbqcOriginalCopyProgress_away plans hk target ht
    refine ⟨v,α,hClear',hCharge',?_,?_⟩
    · have hU := hIdle j
      change v target = u target ∘ (Equiv.cast (congrArg (CopyState plans[target].shape.rows plans[target].shape.columns) away)) at hU
      rw [hU,hTrap]
      funext p
      exact trapProduct_reindex away color α p
    · rintro (hZero | ⟨hClock,hCopy,_⟩)
      · exact hZero
      · exact (ht hCopy.symm).elim

end

end QSampVerif
