import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterGraphDensity

set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 9700

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Classical

/-- The complete retained graph front transcript is the finite public
phase word with every original raw reply at exactly its original
clock. This is the history passed to the terminal prover. -/
theorem mbqcOriginalRosterGraphRead_publicTrace (P : Prover) (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (keys : List Key) (mask : Str) (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (a : Path P start (mbqcPlanEdgeRounds plans)) :
    let h := mbqcPlanEdgeRounds plans
    let next := retainedNext plans keys mask V x
    let records := adaptiveRecords P next start h a []
    let tr := records.map Prod.snd
    let step k := nativePacketProverStep P (start+k)
    let raw := nativePacketLiteralRaw P start records
    let R := mbqcOriginalRosterGraphReadPath plans S keys mask V x tr step raw
    tr = List.ofFn (fun j : Fin h => (R.msg j.val,List.ofFn (raw j.val))) := by
  intro h next records tr step raw R
  have hLen : records.length = h := adaptiveRecords_length P next start h a []
  have hTime : tr.length = h := (List.length_map ..).trans hLen
  have hRaw (k : ℕ) (hk : k < h) : ∃ msg, tr[k]? = some (msg,List.ofFn (raw k)) :=
    mbqcOriginalRosterPath_reply_at P next start h a k hk
  have hMessages : ∀ k < h, R.msg k = next (tr.take k) :=
    (mbqcOriginalRosterGraphRead_exact plans S keys mask V x tr step raw hTime.ge hRaw).1
  apply List.ext_getElem
  · rw [List.length_ofFn]
    exact hTime
  · intro j hj _
    have hFit : j < records.length := by simpa only [tr,List.length_map] using hj
    have hJ : j < h := hLen ▸ hFit
    let r := records[j]
    have hr : records[j]? = some r := List.getElem?_eq_getElem hFit
    have hMsg := (adaptiveRecords_at P next start h a [] j r hr).2.1
    have hSeen : r.2.1 = next (tr.take j) := by
      simpa only [List.length_nil,Nat.zero_add,List.nil_append] using hMsg
    have hReply := nativePacketLiteralRaw_at P next start h [] a j r hr
    rw [List.getElem_ofFn]
    change (records.map Prod.snd)[j] = _
    rw [List.getElem_map]
    change r.2 = (R.msg j,List.ofFn (raw j))
    exact Prod.ext (hSeen.trans (hMessages j hJ).symm) hReply.symm

end QSampVerif.HNTest.RSPMBQCSharedReplay
