import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterRealHistory
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterPauliSites
import Theorems.Lem_QSampVerif_NativeMBQCFramedTraceArray

set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 9970

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection Distillation
open scoped Classical

noncomputable section

private abbrev W := NativeMeasuredWord

private def oneBit {m : ℕ} (h : m = 1) (q : W m) : Bool :=
  decide (q ((finCongr h).symm 0) = 1)

private theorem oneBit_cast {a b : ℕ} (e : a = b) (h : b = 1) (q : W a) :
    oneBit h ((Equiv.cast (congrArg W e)) q) = oneBit (e.trans h) q := by
  subst b
  rfl

private theorem oneBit_measureChart {m : ℕ} (h : m = 1) (q : W m) :
    nativeMBQCMeasuredBit ((Equiv.cast (congrArg W h)) q) = oneBit h q := by
  subst m
  rfl

/-- A verified horizontal address is precisely its original measured
clock, with no renumbering around the vertical graph rounds. -/
theorem mbqcOriginalRosterSiteClock_at {k : ℕ} (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans)
    (r c : ℕ)
    (edge : let i := mbqcOriginalEdgeCopy plans hk
      (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[(mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2]? =
        some (.horizontal r c)) :
    let i := mbqcOriginalEdgeCopy plans hk
    let v := mbqcOriginalHorizontalLeft edge
    mbqcOriginalRosterSiteClock plans i (v.val.1,⟨v.val.2.val,by
      have hIn := (brickworkEdges_inGrid _ _ (List.mem_iff_getElem?.mpr ⟨_,edge⟩)).2.2.2
      change c+1 < plans[i].shape.columns at hIn
      change c < _
      omega⟩) = k := by
  intro i v
  let sizes := mbqcOriginalEdgeSizes plans
  let off := (mbqcCopyAtRound sizes k).2
  have hr : r < plans[i].shape.rows := v.val.1.isLt
  have hc : c+1 < plans[i].shape.columns :=
    (brickworkEdges_inGrid _ _ (List.mem_iff_getElem?.mpr ⟨_,edge⟩)).2.2.2
  have hRound : off = brickworkHorizontalRound plans[i].shape.rows r c :=
    brickworkHorizontalRound_of_index hr hc edge
  have hOff := mbqcCopyAtRound_offset sizes k
  have hPre := mbqcCopyAtRound_prefix_le sizes k
  change off = k-(sizes.take i.val).sum at hOff
  change (sizes.take i.val).sum ≤ k at hPre
  change (sizes.take i.val).sum + brickworkHorizontalRound plans[i].shape.rows r c = k
  omega

private theorem toCopyWidth {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n) :
    (mbqcOriginalRosterCuts plans S cap mode step k).width = (mbqcOriginalRosterCutAt plans S hk cap mode (step k)).width := by
  rw [mbqcOriginalRosterCuts,dif_pos hk]

/-- The measured Pauli array in the native roster chart, reindexed to
its canonical public geometry. -/
def mbqcOriginalRosterPublicReadWord {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (a : ∀ j, W (mbqcOriginalRosterCuts plans S cap mode step j).width) (j : ℕ) :
    W (mbqcOriginalRosterGraphWidth plans j) :=
  (Equiv.cast (congrArg W (mbqcOriginalRosterCuts_public_width plans S cap mode step j))) (a j)

private theorem siteOneBit_at {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (a : ∀ j, W (mbqcOriginalRosterCuts plans S cap mode step j).width) (r c : ℕ)
    (edge : let i := mbqcOriginalEdgeCopy plans hk
      (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[(mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2]? =
        some (.horizontal r c)) :
    let i := mbqcOriginalEdgeCopy plans hk
    let v := mbqcOriginalHorizontalLeft edge
    let vc : Fin (plans[i].shape.columns-1) := ⟨c,by
      have hIn := (brickworkEdges_inGrid _ _ (List.mem_iff_getElem?.mpr ⟨_,edge⟩)).2.2.2
      change c+1 < plans[i].shape.columns at hIn
      omega⟩
    mbqcOriginalRosterSiteFlip plans
        (fun j => (mbqcOriginalRosterPublicReadWord (S := S) plans cap mode step a j,0)) i (v.val.1,vc) =
      nativeMBQCMeasuredBit (mbqcOriginalCopyHorizontalWord edge
        ((Equiv.cast (congrArg W (toCopyWidth (S := S) plans hk cap mode step))) (a k))) := by
  intro i v vc
  let j := mbqcOriginalRosterSiteClock plans i (v.val.1,vc)
  let width := mbqcOriginalRosterGraphWidth plans
  have hClock : j = k := mbqcOriginalRosterSiteClock_at plans hk r c edge
  let hPublic : width j = 1 := mbqcOriginalRosterSiteClock_width plans i (v.val.1,vc)
  let hCopy : (mbqcOriginalRosterCutAt plans S hk cap mode (step k)).width = 1 := by
    change mbqcOriginalCopyMeasuredWidth plans[i].shape.rows plans[i].shape.columns
      (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2 = 1
    have hHere : (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[(mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2]? = some (.horizontal r c) := edge
    simp only [mbqcOriginalCopyMeasuredWidth,hHere]
  let book := mbqcOriginalRosterPublicReadWord (S := S) plans cap mode step a
  have hBitClock {x y : ℕ} (he : x = y) (hx : width x = 1) (hy : width y = 1) :
      oneBit hx (book x) = oneBit hy (book y) := by subst y; rfl
  let w := toCopyWidth (S := S) plans hk cap mode step
  change oneBit hPublic (book j) = nativeMBQCMeasuredBit ((Equiv.cast (congrArg W hCopy))
    ((Equiv.cast (congrArg W w)) (a k)))
  rw [hBitClock hClock hPublic (hClock ▸ hPublic),
    oneBit_measureChart hCopy ((Equiv.cast (congrArg W w)) (a k)),oneBit_cast w hCopy (a k)]
  exact oneBit_cast (mbqcOriginalRosterCuts_public_width plans S cap mode step k) (hClock ▸ hPublic) (a k)

/-- Collect the exact bit of one original read word at each real-copy
horizontal site, using the unshortened native graph address. -/
def mbqcOriginalRosterRealReadTable {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (a : ∀ j, W (mbqcOriginalRosterCuts plans S cap mode step j).width)
    (j : Fin plans.length) (r : Fin plans[j].shape.rows) (c : Fin plans[j].shape.columns) : Bool :=
  if hc : c.val+1 < plans[j].shape.columns then
    mbqcOriginalRosterSiteFlip plans (fun k => (mbqcOriginalRosterPublicReadWord (S := S) plans cap mode step a k,0))
      j (r,⟨c.val,by omega⟩)
  else false

/-- The exact copied chronological record of each real original graph
copy. Its X history also defines the original public trap support. -/
def mbqcOriginalRosterRealRecords_ofTrace {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (angles : Fin plans.length → ℕ → ℕ → ZMod 8) (input : ∀ j : Fin plans.length, QState plans[j].shape.rows)
    (q : ∀ j, W (mbqcOriginalRosterCuts plans S cap mode step j).width × W (mbqcOriginalRosterCuts plans S cap mode step j).width)
    (d : ∀ j, W (mbqcOriginalRosterCuts plans S cap mode step j).width) : MBQCOriginalRosterRealRecords plans where
  positiveColumns := hCols
  angles := angles
  input := input
  flip := mbqcOriginalRosterRealReadTable (S := S) plans cap mode step (fun j => (q j).1)
  sign := mbqcOriginalRosterRealReadTable (S := S) plans cap mode step (fun j => (q j).2)
  decoded := mbqcOriginalRosterRealReadTable (S := S) plans cap mode step d

private theorem realReadTable_at {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (a : ∀ j, W (mbqcOriginalRosterCuts plans S cap mode step j).width) (r c : ℕ)
    (edge : let i := mbqcOriginalEdgeCopy plans hk
      (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[(mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2]? =
        some (.horizontal r c)) :
    let i := mbqcOriginalEdgeCopy plans hk
    let v := mbqcOriginalHorizontalLeft edge
    mbqcOriginalRosterRealReadTable (S := S) plans cap mode step a i v.val.1 v.val.2 =
      nativeMBQCMeasuredBit (mbqcOriginalCopyHorizontalWord edge
        ((Equiv.cast (congrArg W (toCopyWidth (S := S) plans hk cap mode step))) (a k))) := by
  intro i v
  have hBound : v.val.2.val+1 < plans[i].shape.columns :=
    (brickworkEdges_inGrid _ _ (List.mem_iff_getElem?.mpr ⟨_,edge⟩)).2.2.2
  rw [mbqcOriginalRosterRealReadTable,dif_pos hBound]
  exact siteOneBit_at plans hk cap mode step a r c edge

private theorem rosterReadLabel_one {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*}
    {s : RoundStep n} {D E : MBQCOriginalRosterCut plans S k s} (h : D = E) (q : W D.width × W D.width) :
    let Q := (congrArg (fun D : MBQCOriginalRosterCut plans S k s => W D.width × W D.width) h).mp q
    let U := Equiv.cast (congrArg W (congrArg MBQCOriginalRosterCut.width h))
    Q = (U q.1,U q.2) := by
  subst E
  rfl

/-- The canonical native arrays supply the precise three real-copy
letters at every original measured graph clock. -/
theorem mbqcOriginalRosterRealRecords_ofTrace_stepAgrees {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (angles : Fin plans.length → ℕ → ℕ → ZMod 8) (input : ∀ j : Fin plans.length, QState plans[j].shape.rows)
    (q : ∀ j, W (mbqcOriginalRosterCuts plans S cap mode step j).width × W (mbqcOriginalRosterCuts plans S cap mode step j).width)
    (d : ∀ j, W (mbqcOriginalRosterCuts plans S cap mode step j).width) (good : Fin plans.length → Prop) :
    let T := mbqcOriginalRosterRealRecords_ofTrace plans cap mode step hCols angles input q d
    T.stepAgreesAt (S := S) cap mode step good (q k) (d k) := by
  intro T hk _ r c edge
  let D := mbqcOriginalRosterCuts plans S cap mode step k
  let E := mbqcOriginalRosterCutAt plans S hk cap mode (step k)
  let i := mbqcOriginalEdgeCopy plans hk
  let v := mbqcOriginalHorizontalLeft edge
  let w := mbqcOriginalCopyHorizontalWord edge
  let hDE : D = E := by unfold D mbqcOriginalRosterCuts; rw [dif_pos hk]
  let U := Equiv.cast (congrArg W (toCopyWidth (S := S) plans hk cap mode step))
  let Q := (congrArg (fun D : MBQCOriginalRosterCut plans S k (step k) => W D.width × W D.width) hDE).mp (q k)
  change T.flip i v.val.1 v.val.2 = nativeMBQCMeasuredBit (w Q.1) ∧
    T.sign i v.val.1 v.val.2 = nativeMBQCMeasuredBit (w Q.2) ∧
    T.decoded i v.val.1 v.val.2 = nativeMBQCMeasuredBit (w (U (d k)))
  rw [show Q = (U (q k).1,U (q k).2) from rosterReadLabel_one hDE (q k)]
  exact ⟨realReadTable_at plans hk cap mode step (fun j => (q j).1) r c edge,
    realReadTable_at plans hk cap mode step (fun j => (q j).2) r c edge,
    realReadTable_at plans hk cap mode step d r c edge⟩

/-- Every complete native Pauli and decoder path yields its canonical
recorded real copy at every matched original site. -/
theorem mbqcOriginalRosterRealRecords_ofTrace_historyAgrees {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (angles : Fin plans.length → ℕ → ℕ → ZMod 8) (input : ∀ j : Fin plans.length, QState plans[j].shape.rows)
    (q : ∀ j, W (mbqcOriginalRosterCuts plans S cap mode step j).width × W (mbqcOriginalRosterCuts plans S cap mode step j).width)
    (d : ∀ j, W (mbqcOriginalRosterCuts plans S cap mode step j).width) (good : Fin plans.length → Prop)
    (k h : ℕ) :
    let T := mbqcOriginalRosterRealRecords_ofTrace plans cap mode step hCols angles input q d
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let accept j := (D j).accept
    ∀ (p : FutureUseMasks m k h) (read : NativeFramedOutcomes m accept k h),
      mbqcFramedTraceAgrees q d k h p read → T.historyAgrees (S := S) cap mode step good k h p read := by
  intro T D m accept p read hTrace
  induction h generalizing k with
  | zero => exact trivial
  | succ h ih =>
    obtain ⟨p,ps⟩ := p
    obtain ⟨read,reads⟩ := read
    obtain ⟨hp,hRead,hTail⟩ := hTrace
    refine ⟨?_,ih (k+1) ps reads hTail⟩
    rw [← hp,← hRead]
    exact mbqcOriginalRosterRealRecords_ofTrace_stepAgrees plans cap mode step hCols angles input q d good

end

end QSampVerif
