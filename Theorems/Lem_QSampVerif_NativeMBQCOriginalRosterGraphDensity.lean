import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterGraphPath

set_option autoImplicit false
set_option maxHeartbeats 6850000
set_option maxRecDepth 10000

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord CCZInjection Distillation
open scoped Classical Matrix

noncomputable section

theorem mbqcOriginalRosterPath_reply_at (P : Prover) (next : Transcript → Str) (start h : ℕ) (a : Path P start h)
    (k : ℕ) (hk : k < h) :
    let L := adaptiveRecords P next start h a []
    ∃ msg, (L.map Prod.snd)[k]? = some (msg,List.ofFn (nativePacketLiteralRaw P start L k)) := by
  intro L
  have hLen : L.length = h := adaptiveRecords_length P next start h a []
  have hFit : k < L.length := hLen.symm ▸ hk
  let r := L[k]
  have hr : L[k]? = some r := List.getElem?_eq_getElem hFit
  have hRaw := nativePacketLiteralRaw_at P next start h [] a k r hr
  refine ⟨r.2.1,?_⟩
  rw [List.getElem?_map,hr,Option.map_some,hRaw]

/-- On every original arbitrary-prover preparation graph path, the
guarded physical packet density is exactly the original accepted
dyad. Missing native steps contribute their exact empty-reply effect. -/
theorem mbqcOriginalRosterGraphPath_density (P : Prover) (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (keys : List Key) (mask : Str) (V : ClassicalVerifier) (x : Str) (start : ℕ)
    (a : Path P start (mbqcPlanEdgeRounds plans)) (ψ : QState P.n) :
    let h := mbqcPlanEdgeRounds plans
    let next := retainedNext plans keys mask V x
    let records := adaptiveRecords P next start h a []
    let tr := records.map Prod.snd
    let step k := nativePacketProverStep P (start+k)
    let raw := nativePacketLiteralRaw P start records
    let R := mbqcOriginalRosterGraphReadPath plans S keys mask V x tr step raw
    let v := mbqcOriginalRosterGraphReadRecords plans S keys mask V x tr step raw
    let pad := MBQCOriginalCopyChoices.padTape (fun k => (v k).2) 0 h
    let leaf := adaptivePath P next start h a [] ψ
    nativePacketPhysicalSuffix _ R.step R.msg R.raw R.select R.accept 0 h pad (amplitudeDensity ψ) =
      if validateCopies plans 0 keys mask V x leaf.1 = true then amplitudeDensity leaf.2 else 0 := by
  intro h next records tr step raw R v pad leaf
  have hTime : tr.length = h := by
    rw [show tr = records.map Prod.snd from rfl,List.length_map]
    exact adaptiveRecords_length P next start h a []
  have hRecord (k : ℕ) (hk : k < h) : ∃ msg, tr[k]? = some (msg,List.ofFn (raw k)) :=
    mbqcOriginalRosterPath_reply_at P next start h a k hk
  have hRead : (∀ k < h, R.msg k = next (tr.take k)) ∧
      (R.passes 0 h pad ↔ validateCopies plans 0 keys mask V x tr = true) :=
    mbqcOriginalRosterGraphRead_exact plans S keys mask V x tr step raw hTime.ge hRecord
  have hExact : R.records 0 h = records.map nativePacketNormalizeRecord := by
    apply NativePacketReadPath.records_eq_normalized_adaptive P next start h [] a R rfl
    · intro k _
      rfl
    · intro k hk
      simpa only [List.length_nil,Nat.zero_add,List.nil_append] using hRead.1 k hk
  have hLeaf : leaf = (tr,records.foldl replayRecord ψ) := by
    simpa only [List.nil_append] using adaptivePath_eq_replay P next start h a [] ψ
  have hKet : (R.records 0 h).foldl replayRecord ψ = leaf.2 := by
    rw [hExact,nativePacketNormalizeRecords_replay,hLeaf]
  have hPass : R.passes 0 h pad ↔ validateCopies plans 0 keys mask V x leaf.1 = true := by
    rw [hLeaf]
    exact hRead.2
  change nativePacketPhysicalSuffix _ R.step R.msg R.raw R.select R.accept 0 h pad (Matrix.vecMulVec ψ (star ψ)) = _
  rw [NativePacketReadPath.physicalSuffix_eq_replay,hKet,if_congr hPass rfl rfl]
  rfl

end

end QSampVerif.HNTest.RSPMBQCSharedReplay
