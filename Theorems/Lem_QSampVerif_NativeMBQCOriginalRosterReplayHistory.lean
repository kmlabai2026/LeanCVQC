import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterReplayKeys
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterRawTape

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 9650

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection
open scoped Classical

/-- Collect the original private choices in chronological cut order. -/
def MBQCOriginalCopyChoices.ofFunction {D : ℕ → Type} (choice : ∀ j, D j) :
    (k h : ℕ) → MBQCOriginalCopyChoices D k h
  | _,0 => ()
  | k,h+1 => (choice k,ofFunction choice (k+1) h)

/-- Collect the original measured Pauli coordinates in native cut order. -/
def MBQCOriginalCopyChoices.padTape {m : ℕ → ℕ}
    (choice : ∀ j, NativeMeasuredWord (m j) × NativeMeasuredWord (m j)) :
    (k h : ℕ) → FutureUseMasks m k h
  | _,0 => ()
  | k,h+1 => (choice k,padTape choice (k+1) h)

private theorem nativeMBQCRosterKeyTape_book {n : ℕ} {plans : List MBQCCopyPlan} {S : Type*}
    {step : ℕ → RoundStep n} (D : ∀ j, MBQCOriginalRosterCut plans S j (step j)) (raw : ∀ j, Qubits (step j).outW.length)
    (book : ∀ j, MBQCOriginalRosterKeys plans j) (mask : ∀ j, (D j).Mask) (last k h : ℕ) (hk : k+h = last)
    (hStep : ∀ j, k ≤ j → j < last → ((D j).keys (raw j) (book j,mask j)).1 = book (j+1)) :
    ((mbqcOriginalRosterFixedRawKeyTape D raw last k h hk) (book k,MBQCOriginalCopyChoices.ofFunction mask k h)).1 =
      book last := by
  induction h generalizing k with
  | zero =>
    have hK : k = last := hk
    subst last
    rfl
  | succ h ih =>
    let next := mbqcOriginalRosterFixedRawKeyTape D raw last (k+1) h (by omega)
    change (next (((D k).keys (raw k) (book k,mask k)).1,MBQCOriginalCopyChoices.ofFunction mask (k+1) h)).1 = _
    rw [hStep k (by omega) (by omega)]
    exact ih (k+1) (by omega) (fun j hj hJ => hStep j (by omega) hJ)

private theorem nativeMBQCRosterKeyTape_records {n : ℕ} {plans : List MBQCCopyPlan} {S : Type*}
    {step : ℕ → RoundStep n} (D : ∀ j, MBQCOriginalRosterCut plans S j (step j)) (raw : ∀ j, Qubits (step j).outW.length)
    (book : ∀ j, MBQCOriginalRosterKeys plans j) (mask : ∀ j, (D j).Mask) (last k h : ℕ) (hk : k+h = last)
    (hStep : ∀ j, k ≤ j → j < last → ((D j).keys (raw j) (book j,mask j)).1 = book (j+1)) :
    let R j := (D j).keys (raw j) (book j,mask j)
    (mbqcOriginalRosterFixedRawKeyTape D raw last k h hk) (book k,MBQCOriginalCopyChoices.ofFunction mask k h) =
      (book last,MBQCOriginalCopyChoices.ofFunction (fun j => (R j).2.1) k h,
        MBQCOriginalCopyChoices.padTape (fun j => (R j).2.2) k h) := by
  intro R
  induction h generalizing k with
  | zero =>
    have hK : k = last := hk
    subst last
    rfl
  | succ h ih =>
    let next := mbqcOriginalRosterFixedRawKeyTape D raw last (k+1) h (by omega)
    let out := next ((R k).1,MBQCOriginalCopyChoices.ofFunction mask (k+1) h)
    change (out.1,((R k).2.1,out.2.1),(R k).2.2,out.2.2) =
      (book last,((R k).2.1,MBQCOriginalCopyChoices.ofFunction (fun j => (R j).2.1) (k+1) h),
        (R k).2.2,MBQCOriginalCopyChoices.padTape (fun j => (R j).2.2) (k+1) h)
    have h0 : (R k).1 = book (k+1) := hStep k (by omega) (by omega)
    have hOut : out = (book last,MBQCOriginalCopyChoices.ofFunction (fun j => (R j).2.1) (k+1) h,
        MBQCOriginalCopyChoices.padTape (fun j => (R j).2.2) (k+1) h) := by
      unfold out
      rw [h0]
      exact ih (k+1) (by omega) (fun j hj hJ => hStep j (by omega) hJ)
    rw [hOut]

/-- The global original private mask of each native graph turn is
the corresponding active copy's literal replayed tape bit. -/
noncomputable def mbqcOriginalRosterReplayMask {n : ℕ} (plans : List MBQCCopyPlan) (S : Type*)
    [Fintype S] [DecidableEq S] (cap : ℕ) (replay : Fin plans.length → MBQCCopyReplay)
    (step : ℕ → RoundStep n) (k : ℕ) : (mbqcOriginalRosterCuts plans S cap (fun j => (replay j).choice.mode) step k).Mask := by
  unfold mbqcOriginalRosterCuts
  split
  · rename_i hk
    exact mbqcOriginalRosterReplayMaskAt plans S hk cap replay (step k)
  · exact ()

private theorem rosterKeyCut_congr {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*}
    {s : RoundStep n} {D E : MBQCOriginalRosterCut plans S k s}
    (h : D = E) (raw : Qubits s.outW.length) (book : MBQCOriginalRosterKeys plans k)
    (a : D.Mask) (b : E.Mask) (hm : HEq a b) :
    ((D.keys raw) (book,a)).1 = ((E.keys raw) (book,b)).1 := by
  subst E
  rw [eq_of_heq hm]

private theorem cast_mpr_heq {A B : Type} (h : A = B) (b : B) : HEq (h.mpr b) b := by
  subst A
  rfl

theorem mbqcOriginalRosterReplayMask_at {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (replay : Fin plans.length → MBQCCopyReplay)
    (step : ℕ → RoundStep n) (k : ℕ) (hk : k < mbqcPlanEdgeRounds plans) :
    HEq (mbqcOriginalRosterReplayMask plans S cap replay step k)
      (mbqcOriginalRosterReplayMaskAt plans S hk cap replay (step k)) := by
  have hDec : k.decLt (mbqcPlanEdgeRounds plans) = isTrue hk := Subsingleton.elim _ _
  unfold mbqcOriginalRosterReplayMask
  simp only [hDec]
  exact cast_mpr_heq _ _

private theorem mbqcOriginalRosterCuts_replay_book {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (replay : Fin plans.length → MBQCCopyReplay)
    (hRows : ∀ j, (replay j).rows = plans[j].shape.rows) (step : ℕ → RoundStep n) (k : ℕ)
    (hk : k < mbqcPlanEdgeRounds plans) (raw : Qubits (step k).outW.length)
    (hReport : let i := mbqcOriginalEdgeCopy plans hk
      let r := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
      ∀ row col, (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[r]? = some (.horizontal row col) →
        (replay i).report row col = nativeMBQCClippedFirst cap raw) :
    let D := mbqcOriginalRosterCuts plans S cap (fun j => (replay j).choice.mode) step
    (((D k).keys raw) (mbqcOriginalRosterReplayKeys plans k replay,mbqcOriginalRosterReplayMask plans S cap replay step k)).1 =
      mbqcOriginalRosterReplayKeys plans (k+1) replay := by
  intro D
  have hStep := mbqcOriginalRosterCutAt_replay_keys (S := S) plans hk cap replay hRows (step k) raw hReport
  let E := mbqcOriginalRosterCutAt plans S hk cap (fun j => (replay j).choice.mode) (step k)
  have hD : D k = E := by
    unfold D mbqcOriginalRosterCuts
    rw [dif_pos hk]
  have hMask := mbqcOriginalRosterReplayMask_at (S := S) plans cap replay step k hk
  rw [rosterKeyCut_congr hD raw _ _ _ hMask]
  exact hStep

/-- The literal complete original raw tape and actual fresh masks
produce the same terminal long keys as the original verifier replay. -/
theorem mbqcOriginalRosterFixedRawKeyTape_replay {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (replay : Fin plans.length → MBQCCopyReplay)
    (hRows : ∀ j, (replay j).rows = plans[j].shape.rows)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (k h : ℕ) (hk : k+h ≤ mbqcPlanEdgeRounds plans)
    (hReport : ∀ j (hj : j < mbqcPlanEdgeRounds plans), k ≤ j → j < k+h →
      let i := mbqcOriginalEdgeCopy plans hj
      let r := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) j).2
      ∀ row col, (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[r]? = some (.horizontal row col) →
        (replay i).report row col = nativeMBQCClippedFirst cap (raw j)) :
    let D := mbqcOriginalRosterCuts plans S cap (fun j => (replay j).choice.mode) step
    let mask := mbqcOriginalRosterReplayMask plans S cap replay step
    let book j := mbqcOriginalRosterReplayKeys plans j replay
    ((mbqcOriginalRosterFixedRawKeyTape D raw (k+h) k h rfl) (book k,MBQCOriginalCopyChoices.ofFunction mask k h)).1 =
      book (k+h) := by
  intro D mask book
  apply nativeMBQCRosterKeyTape_book D raw book mask (k+h) k h rfl
  intro j hj hJ
  have hTime : j < mbqcPlanEdgeRounds plans := hJ.trans_le hk
  exact mbqcOriginalRosterCuts_replay_book (S := S) plans cap replay hRows step j hTime (raw j) (hReport j hTime hj hJ)

/-- The original finite raw history records each actual local
published angle and consumed Pauli pad at its own physical clock. -/
theorem mbqcOriginalRosterFixedRawKeyTape_replay_records_at {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (replay : Fin plans.length → MBQCCopyReplay)
    (hRows : ∀ j, (replay j).rows = plans[j].shape.rows)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (ed k h : ℕ) (hEnd : k+h = ed) (hk : ed ≤ mbqcPlanEdgeRounds plans)
    (hReport : ∀ j (hj : j < mbqcPlanEdgeRounds plans), k ≤ j → j < ed →
      let i := mbqcOriginalEdgeCopy plans hj
      let r := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) j).2
      ∀ row col, (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[r]? = some (.horizontal row col) →
        (replay i).report row col = nativeMBQCClippedFirst cap (raw j)) :
    let D := mbqcOriginalRosterCuts plans S cap (fun j => (replay j).choice.mode) step
    let mask := mbqcOriginalRosterReplayMask plans S cap replay step
    let book j := mbqcOriginalRosterReplayKeys plans j replay
    let R j := (D j).keys (raw j) (book j,mask j)
    (mbqcOriginalRosterFixedRawKeyTape D raw ed k h hEnd) (book k,MBQCOriginalCopyChoices.ofFunction mask k h) =
      (book ed,MBQCOriginalCopyChoices.ofFunction (fun j => (R j).2.1) k h,
        MBQCOriginalCopyChoices.padTape (fun j => (R j).2.2) k h) := by
  intro D mask book R
  apply nativeMBQCRosterKeyTape_records D raw book mask ed k h hEnd
  intro j hj hJ
  have hTime : j < mbqcPlanEdgeRounds plans := hJ.trans_le hk
  exact mbqcOriginalRosterCuts_replay_book (S := S) plans cap replay hRows step j hTime (raw j) (hReport j hTime hj hJ)

/-- The finite original record, expressed with its endpoint as the
start plus the number of actual graph rounds. -/
theorem mbqcOriginalRosterFixedRawKeyTape_replay_records {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (replay : Fin plans.length → MBQCCopyReplay)
    (hRows : ∀ j, (replay j).rows = plans[j].shape.rows)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (k h : ℕ) (hk : k+h ≤ mbqcPlanEdgeRounds plans)
    (hReport : ∀ j (hj : j < mbqcPlanEdgeRounds plans), k ≤ j → j < k+h →
      let i := mbqcOriginalEdgeCopy plans hj
      let r := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) j).2
      ∀ row col, (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[r]? = some (.horizontal row col) →
        (replay i).report row col = nativeMBQCClippedFirst cap (raw j)) :
    let D := mbqcOriginalRosterCuts plans S cap (fun j => (replay j).choice.mode) step
    let mask := mbqcOriginalRosterReplayMask plans S cap replay step
    let book j := mbqcOriginalRosterReplayKeys plans j replay
    let R j := (D j).keys (raw j) (book j,mask j)
    (mbqcOriginalRosterFixedRawKeyTape D raw (k+h) k h rfl) (book k,MBQCOriginalCopyChoices.ofFunction mask k h) =
      (book (k+h),MBQCOriginalCopyChoices.ofFunction (fun j => (R j).2.1) k h,
        MBQCOriginalCopyChoices.padTape (fun j => (R j).2.2) k h) :=
  mbqcOriginalRosterFixedRawKeyTape_replay_records_at (S := S) plans cap replay hRows step raw (k+h) k h rfl hk hReport

end QSampVerif
