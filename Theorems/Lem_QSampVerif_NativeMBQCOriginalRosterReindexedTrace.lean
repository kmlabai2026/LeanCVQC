import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterGraphReindex
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterPublicTrace

set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 9950

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection MBQCPadWord
open scoped Classical

namespace NativeFixedTranscript

/-- A fixed complete original outcome path keeps the same raw reply
word under every adaptive verifier and every starting transcript. -/
theorem adaptiveRecords_replies_congr (P : Prover) (next other : Transcript → Str) (start h : ℕ)
    (a : Path P start h) (past prior : Transcript) :
    (adaptiveRecords P next start h a past).map (fun r => r.2.2) =
      (adaptiveRecords P other start h a prior).map (fun r => r.2.2) := by
  induction h generalizing start past prior with
  | zero => rfl
  | succ h ih =>
    obtain ⟨head,tail⟩ := a
    simp only [adaptiveRecords,List.map_cons]
    rw [ih]

/-- The typed full prover reply tape in a fixed complete path stays
identical across all private verifier choices. -/
theorem nativePacketLiteralRaw_congr (P : Prover) (next other : Transcript → Str) (start h : ℕ)
    (a : Path P start h) (past prior : Transcript) :
    nativePacketLiteralRaw P start (adaptiveRecords P next start h a past) =
      nativePacketLiteralRaw P start (adaptiveRecords P other start h a prior) := by
  let f (r : RoundRecord P.n) := r.2.2
  have hReplies := adaptiveRecords_replies_congr P next other start h a past prior
  funext k j
  let L := adaptiveRecords P next start h a past
  let R := adaptiveRecords P other start h a prior
  have hGet (records : List (RoundRecord P.n)) :
      ((records[k]?.getD (none,[],[])).2.2) = ((records.map f)[k]?.getD []) := by
    rw [List.getElem?_map]
    cases records[k]? <;> rfl
  change ((L[k]?.getD (none,[],[])).2.2).getD j.val false =
    ((R[k]?.getD (none,[],[])).2.2).getD j.val false
  rw [hGet L,hGet R,show L.map f = R.map f from hReplies]

end NativeFixedTranscript

namespace HNTest.RSPMBQCSharedReplay

noncomputable section

/-- The row modes on the full original graph are the fixed chosen
copy modes throughout private key reindexing. -/
theorem mbqcOriginalRosterReplay_choice (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (tr : Transcript) (i : Fin plans.length) :
    (mbqcOriginalRosterReplay plans keys mask V x tr i).choice = plans[i].choice := by
  let j : Fin (dimensions plans).length := ⟨i.val,by simpa only [dimensions,List.length_map] using i.isLt⟩
  change (copy plans 0 j).choice = plans[i].choice
  rw [copy_info]

/-- With the reindexed public angle tape the reconstructed original
transcript is exact, including every unshortened prover reply. -/
theorem mbqcOriginalRosterGraphReindexed_publicTrace (P : Prover) (plans : List MBQCCopyPlan)
    (S : Type*) [Fintype S] [DecidableEq S] (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (start : ℕ) (a : Path P start (mbqcPlanEdgeRounds plans)) :
    let h := mbqcPlanEdgeRounds plans
    let next := retainedNext plans keys mask V x
    let records := adaptiveRecords P next start h a []
    let tr := records.map Prod.snd
    let step k := nativePacketProverStep P (start+k)
    let raw := nativePacketLiteralRaw P start records
    let B := mbqcOriginalRosterReplay plans keys mask V x tr
    let cap := V.msgBound x
    let mode j := (B j).choice.mode
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let maskAt := mbqcOriginalRosterReplayMask plans S cap B step
    let e := mbqcOriginalRosterFixedRawKeyTape D raw h 0 h (Nat.zero_add h)
    let y := e (mbqcOriginalRosterReplayKeys plans 0 B,MBQCOriginalCopyChoices.ofFunction maskAt 0 h)
    let angle := mbqcOriginalRosterAngles D (mbqcOriginalRosterCuts_defaultAngle plans S cap mode step) 0 h y.2.1
    tr = List.ofFn (fun j : Fin h => ((D j.val).message (angle j.val),List.ofFn (raw j.val))) := by
  intro h next records tr step raw B cap mode D maskAt e y angle
  let v := mbqcOriginalRosterGraphReadRecords plans S keys mask V x tr step raw
  let R := mbqcOriginalRosterGraphReadPath plans S keys mask V x tr step raw
  have hBook : y = (mbqcOriginalRosterReplayKeys plans h B,
      MBQCOriginalCopyChoices.ofFunction (fun j => (v j).1) 0 h, MBQCOriginalCopyChoices.padTape (fun j => (v j).2) 0 h) := by
    exact mbqcOriginalRosterFixedRawKeyTape_replay_records_at (S := S) plans cap B
      (mbqcOriginalRosterReplay_rows plans keys mask V x tr) step raw h 0 h (Nat.zero_add h) le_rfl
      (fun j hj _ _ row col hEdge => by
        obtain ⟨msg,hAt⟩ := mbqcOriginalRosterPath_reply_at P next start h a j hj
        exact mbqcOriginalRosterReplay_report plans keys mask V x tr hj row col msg (raw j) hAt hEdge)
  have hAngles := congrArg (fun data => data.2.1) hBook
  have hMessage (j : Fin h) : (D j.val).message (angle j.val) = R.msg j.val := by
    change (D j.val).message (mbqcOriginalRosterAngles D (mbqcOriginalRosterCuts_defaultAngle plans S cap mode step)
      0 h y.2.1 j.val) = (D j.val).message (v j.val).1
    rw [hAngles,mbqcOriginalRosterAngles_ofFunction D _ (fun k => (v k).1) 0 h j.val (Nat.zero_le _) (by simp only [Nat.zero_add]; exact j.isLt)]
  calc
    tr = List.ofFn (fun j : Fin h => (R.msg j.val,List.ofFn (raw j.val))) :=
      mbqcOriginalRosterGraphRead_publicTrace P plans S keys mask V x start a
    _ = _ := by
      have hWord : (fun j : Fin h => (R.msg j.val,List.ofFn (raw j.val))) =
          fun j : Fin h => ((D j.val).message (angle j.val),List.ofFn (raw j.val)) := by
        funext j
        exact Prod.ext (hMessage j).symm rfl
      exact congrArg List.ofFn hWord

end

end HNTest.RSPMBQCSharedReplay

end QSampVerif
