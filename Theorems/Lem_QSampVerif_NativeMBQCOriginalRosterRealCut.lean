import Theorems.Lem_QSampVerif_NativeMBQCOriginalRealChronology
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterPlainProduct

set_option autoImplicit false
set_option maxHeartbeats 6900000
set_option maxRecDepth 9950

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

noncomputable section

private abbrev CopyState (rows cols k : ℕ) :=
  MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k) → Bool
private abbrev off (plans : List MBQCCopyPlan) (k : ℕ) := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2

/-- The physical label tables for the actual uncorrupted real-copy
factors, in their original row and column charts. -/
structure MBQCOriginalRosterRealRecords (plans : List MBQCCopyPlan) where
  positiveColumns : ∀ j : Fin plans.length, 0 < plans[j].shape.columns
  angles : Fin plans.length → ℕ → ℕ → ZMod 8
  input : ∀ j : Fin plans.length, QState plans[j].shape.rows
  flip : ∀ j : Fin plans.length, Fin plans[j].shape.rows → Fin plans[j].shape.columns → Bool
  sign : ∀ j : Fin plans.length, Fin plans[j].shape.rows → Fin plans[j].shape.columns → Bool
  decoded : ∀ j : Fin plans.length, Fin plans[j].shape.rows → Fin plans[j].shape.columns → Bool

namespace MBQCOriginalRosterRealRecords

variable {plans : List MBQCCopyPlan} (T : MBQCOriginalRosterRealRecords plans)

/-- The original logical real factor at a local prefix, including the
unused graph vertices in their true still-live addresses. -/
def localFactor (j : Fin plans.length) (r : ℕ) :
    MBQCOriginalCopyBasis plans[j].shape.rows plans[j].shape.columns Unit r → ℂ :=
  mbqcOriginalRealLive (T.positiveColumns j)
    (mbqcOriginalRealLogicalPrefix (T.angles j) (T.flip j) (T.sign j) (T.decoded j) (T.input j) r)

/-- The same factor on the joint original timeline. -/
def factor (k : ℕ) (j : Fin plans.length) : MBQCOriginalRosterCopyWords plans k j → ℂ :=
  fun p => T.localFactor j (mbqcOriginalCopyProgress plans k j) (p,())

private theorem localFactor_cast (j : Fin plans.length) {a b : ℕ} (h : a = b)
    (u : CopyState plans[j].shape.rows plans[j].shape.columns a) :
    T.localFactor j b (Equiv.cast (congrArg (CopyState plans[j].shape.rows plans[j].shape.columns) h) u,()) =
      T.localFactor j a (u,()) := by
  subst b
  rfl

/-- Per-cut coherence checks the full Pauli and private decoded letters
of the designated original real copies. -/
def stepAgrees {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S] (hk : k < mbqcPlanEdgeRounds plans)
    (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n)
    (q : NativeMeasuredWord (mbqcOriginalRosterCutAt plans S hk cap mode s).width ×
      NativeMeasuredWord (mbqcOriginalRosterCutAt plans S hk cap mode s).width)
    (d : NativeMeasuredWord (mbqcOriginalRosterCutAt plans S hk cap mode s).width) : Prop :=
  let i := mbqcOriginalEdgeCopy plans hk
  let r := off plans k
  ∀ (row col : ℕ) (h : (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[r]? = some (.horizontal row col)),
    let p := mbqcOriginalHorizontalLeft h
    let w := mbqcOriginalCopyHorizontalWord h
    T.flip i p.val.1 p.val.2 = nativeMBQCMeasuredBit (w q.1) ∧
    T.sign i p.val.1 p.val.2 = nativeMBQCMeasuredBit (w q.2) ∧
    T.decoded i p.val.1 p.val.2 = nativeMBQCMeasuredBit (w d)

/-- One actual mixed-roster graph cut preserves the prescribed logical
factor for every unaffected real copy at once. Other copies remain
arbitrary product factors and all reference data is carried jointly. -/
theorem clearStep {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n)
    (good : Fin plans.length → Prop)
    (hMode : ∀ j, good j → mode j = fun a b => .real (T.angles j a b))
    (u : ∀ j, MBQCOriginalRosterCopyWords plans k j → ℂ) (η : S → ℂ)
    (hInput : ∀ j, good j → u j = T.factor k j) :
    let D := mbqcOriginalRosterCutAt plans S hk cap mode s
    ∀ (q : NativeMeasuredWord D.width × NativeMeasuredWord D.width) (d : NativeMeasuredWord D.width),
      (good (mbqcOriginalEdgeCopy plans hk) → T.stepAgrees (S := S) hk cap mode s q d) →
      ∃ v : ∀ j, MBQCOriginalRosterCopyWords plans (k+1) j → ℂ,
        D.clear (mbqcOriginalRosterClearProduct u η) q d = mbqcOriginalRosterClearProduct v η ∧
        ∀ j, good j → v j = T.factor (k+1) j := by
  intro D q d hTrace
  obtain ⟨v,hClear,hAt,hAway⟩ := mbqcOriginalRosterCutAt_clear_product (S := S) plans hk cap mode s u η q d
  refine ⟨v,hClear,?_⟩
  let i := mbqcOriginalEdgeCopy plans hk
  intro j hj
  by_cases hJ : j = i
  · subst j
    let rows := plans[i].shape.rows
    let cols := plans[i].shape.columns
    let r := off plans k
    let before := (mbqcOriginalCopyProgress_current plans hk).1
    let after := (mbqcOriginalCopyProgress_current plans hk).2
    let E := Equiv.cast (congrArg (CopyState rows cols) before)
    let F := Equiv.cast (congrArg (CopyState rows cols) after)
    let word := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols r)
    let q₀ : word × word := q
    let d₀ : word := d
    have hLocal : v i = fun p => mbqcOriginalCopyPlainAdvance rows cols Unit (mode i) r
        (fun p => u i (E.symm p.1)) q₀ d₀ (F p,()) := hAt
    have hIn : (fun p : MBQCOriginalCopyBasis rows cols Unit r => u i (E.symm p.1)) = T.localFactor i r := by
      funext ⟨p,z⟩
      cases z
      rw [hInput i hj]
      have hChart := T.localFactor_cast i before (E.symm p)
      change T.localFactor i r (E (E.symm p),()) = _ at hChart
      rw [Equiv.apply_symm_apply] at hChart
      exact hChart.symm
    have hStep : mbqcOriginalCopyPlainAdvance rows cols Unit (fun a b => .real (T.angles i a b)) r
        (T.localFactor i r) q₀ d₀ = T.localFactor i (r+1) :=
      mbqcOriginalRealLive_next_of_trace (T.positiveColumns i) (mbqcOriginalEdgeCopy_at plans hk)
        (T.angles i) (T.flip i) (T.sign i) (T.decoded i) (T.input i) q₀ d₀ (hTrace hj)
    rw [hLocal,hMode i hj,hIn,hStep]
    funext p
    exact T.localFactor_cast i after p
  · let away := mbqcOriginalCopyProgress_away plans hk j hJ
    have hEq : v j = u j ∘ (Equiv.cast (congrArg (CopyState plans[j].shape.rows plans[j].shape.columns) away)) :=
      hAway ⟨j,hJ⟩
    rw [hEq,hInput j hj]
    funext p
    exact T.localFactor_cast j away p

end MBQCOriginalRosterRealRecords

end

end QSampVerif
