import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterGraphDensity

set_option autoImplicit false
set_option maxHeartbeats 6900000
set_option maxRecDepth 10000

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord CCZInjection Distillation
open scoped Classical Matrix

noncomputable section

private theorem physicalSuffix_message_congr {n : ℕ} {m : ℕ → ℕ} (step : ℕ → RoundStep n)
    (msg next : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → NativeMeasuredWord (m k)) (accept : ∀ k, Finset (NativeMeasuredWord (m k)))
    (k h : ℕ) (tape : FutureUseMasks m k h) (hMessage : ∀ j, k ≤ j → j < k+h → msg j = next j) :
    nativePacketPhysicalSuffix m step msg raw select accept k h tape =
      nativePacketPhysicalSuffix m step next raw select accept k h tape := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    obtain ⟨p,t⟩ := tape
    simp only [nativePacketPhysicalSuffix,hMessage k le_rfl (by omega)]
    rw [ih (k+1) t (fun j hj hJ => hMessage j (by omega) (by omega))]

/-- The path reindexed by the full original pad and mask equivalence
gives the exact original accepted graph density and the same terminal
long pad on every row, pointwise before taking any averages. -/
theorem mbqcOriginalRosterGraphPath_reindexed (P : Prover) (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (keys : List Key) (mask : Str) (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (a : Path P start (mbqcPlanEdgeRounds plans)) (ψ : QState P.n)
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns) :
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
    let m j := (D j).width
    let maskAt := mbqcOriginalRosterReplayMask plans S cap B step
    let book j := mbqcOriginalRosterReplayKeys plans j B
    let e := mbqcOriginalRosterFixedRawKeyTape D raw h 0 h (Nat.zero_add h)
    let y := e (book 0,MBQCOriginalCopyChoices.ofFunction maskAt 0 h)
    let default := mbqcOriginalRosterCuts_defaultAngle plans S cap mode step
    let angle := mbqcOriginalRosterAngles D default 0 h y.2.1
    let leaf := adaptivePath P next start h a [] ψ
    (mbqcOriginalRosterTerminalFlatKeys plans le_rfl hCols y.1 = mbqcOriginalTerminalReplayKey plans keys mask V x leaf.1) ∧
    (nativePacketPhysicalSuffix m step (fun j => (D j).message (angle j)) raw (fun j => (D j).select) (fun j => (D j).accept)
      0 h y.2.2 (amplitudeDensity ψ) =
      if validateCopies plans 0 keys mask V x leaf.1 = true then amplitudeDensity leaf.2 else 0) := by
  intro h next records tr step raw B cap mode D m maskAt book e y default angle leaf
  let v := mbqcOriginalRosterGraphReadRecords plans S keys mask V x tr step raw
  let R := mbqcOriginalRosterGraphReadPath plans S keys mask V x tr step raw
  let pad := MBQCOriginalCopyChoices.padTape (fun j => (v j).2) 0 h
  have hBook : y = (book h,MBQCOriginalCopyChoices.ofFunction (fun j => (v j).1) 0 h,pad) := by
    have hReindex := mbqcOriginalRosterFixedRawKeyTape_replay_records_at (S := S) plans cap B
      (mbqcOriginalRosterReplay_rows plans keys mask V x tr) step raw h 0 h (Nat.zero_add h) le_rfl
      (fun j hj _ _ row col hEdge => by
        obtain ⟨msg,hAt⟩ := mbqcOriginalRosterPath_reply_at P next start h a j hj
        exact mbqcOriginalRosterReplay_report plans keys mask V x tr hj row col msg (raw j) hAt hEdge)
    exact hReindex
  have hLeaf : leaf.1 = tr := by
    simpa only [List.nil_append] using congrArg Prod.fst (adaptivePath_eq_replay P next start h a [] ψ)
  constructor
  · rw [congrArg Prod.fst hBook,hLeaf]
    exact mbqcOriginalRosterReplay_terminal_book plans keys mask V x tr hCols
  · have hTape := congrArg (fun data => data.2.2) hBook
    have hAngles := congrArg (fun data => data.2.1) hBook
    have hMessage (j : ℕ) (hj : 0 ≤ j) (hJ : j < 0+h) : (D j).message (angle j) = R.msg j := by
      change (D j).message (mbqcOriginalRosterAngles D default 0 h y.2.1 j) = (D j).message (v j).1
      rw [hAngles,mbqcOriginalRosterAngles_ofFunction D default (fun j => (v j).1) 0 h j hj hJ]
    have hSuffix := physicalSuffix_message_congr step (fun j => (D j).message (angle j)) R.msg raw
      (fun j => (D j).select) (fun j => (D j).accept) 0 h pad hMessage
    rw [hTape,hSuffix]
    exact mbqcOriginalRosterGraphPath_density P plans S keys mask V x start a ψ

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
